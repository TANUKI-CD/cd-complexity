-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedHistoryNormalizedSubdivision
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.BorderVNP.PackedSelectedRecordRanges
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.PackedHistoryRectangleRange
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
import OAI.Computability.BorderVNP.GeometryFrameEncoding
import OAI.Computability.BorderVNP.ShortenPublicPopulationJoint
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.PackedBankEmitBound
import OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.ShortenDenseFitted
import OAI.Computability.BorderVNP.PackedSiteEpochs
import OAI.Computability.BorderVNP.PackedSubdivisionGateRows
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages

-- OAI/Computability/BorderVNP/PackedHistoryScheduleBudget.lean
section

/-! # Sparse arrays throughout the calibrated history of the actual bottom grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual reserved rectangle at the boundary below outer level t. -/
noncomputable def boundary (start t : ℕ) : Shape :=
  epochRows e S.fanIn S.rounds (interiors S) (seedCount S start) (bottom (D := D) start) t

/-- Both boundaries and every input subdivision fit the processor address range. -/
theorem eventually_boundaries {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let T := epochs s.τ n
      (∀ t ≤ T, (boundary S start t).volume V ≤ r*n) ∧
      ∀ t < T, ((boundary S start t).subdivide (interiors S)).volume V ≤ r*n := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let g := PublicCapacity.epochFactor e S.fanIn S.rounds (interiors S) (bins S)
  have hg : 1 ≤ g := epochFactor_pos e S.positiveFanIn _ _ _
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have gr : (s.τ:ℝ)*Real.logb 2 g ≤ (s.α:ℝ)/10 := s.rate hg (epochGrowth_bounds S x).2.2.2.2.1
  have all := eventually_rectangle_range s.alpha_small hτ.le hg gr (dirs+3)
  filter_upwards [all, eventually_grid_volume (Cube D) dirs, eventually_ranges S s (fun _ => 0) (fun _ => 0)]
    with n hmax hbottom hrange
  intro r hr start V T
  have hs := (hrange r hr).1
  have cap : g^T*(bottom (D := D) start).volume V ≤ r*n := hmax r _ (hbottom r hr)
  constructor
  · intro t ht
    exact (epochRows_le e S.positiveFanIn _ _ V _ _ hs (bottom (D := D) start) t).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg ht)).trans cap)
  · intro t ht
    let sub := (boundary S start t).subdivide (interiors S)
    have bound : (sub.parallel S.fanIn).volume V ≤ g^T*(bottom (D:=D) start).volume V :=
      joinedRows_le e S.positiveFanIn _ _ V _ _ hs _ ht S.rounds_pos
    have hsite := Nat.le_mul_of_pos_left sub.sites S.positiveFanIn
    have hedge := Nat.le_mul_of_pos_left sub.edges S.positiveFanIn
    have mono : sub.volume V ≤ (sub.parallel S.fanIn).volume V := by
      dsimp only [Shape.volume,Shape.parallel]
      omega
    exact mono.trans (bound.trans cap)

/-- On the fixed site schedule the actual calibrated copy and rectangular
growth rates pay for the entire accepted-word circuit and all of its count
pins, including every boundary pass and every repeated bottom input. -/
theorem eventually_schedule_history {a x : ℕ} (s : EpochScales S a x) (C exponent Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps S.fanIn S.rounds (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (S.fanIn^S.rounds) × O t) (Fin (S.fanIn^S.rounds) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (S.fanIn^S.rounds) × O t) ⊕ W t S.rounds) (O (t+1))),
        RectangleWork e (interiors S) V (logWidth r n) C exponent (seedCount S start) (bottom (D:=D) start) f inner pre post →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (S.fanIn^S.rounds) f T)).size +
          Fintype.card (Slot (S.fanIn^S.rounds) (fun t => Slot S.fanIn (G t) S.rounds) T) : ℕ) : ℝ) <
          r*(n:ℝ)^(92/100:ℝ) := by
  have hτ : 0<(s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have copies := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have growth := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  have ht : (s.τ:ℝ)*Real.logb 2 (S.fanIn^S.rounds : ℕ) ≤ (s.α:ℝ) :=
    copies.trans (by linarith [show 0 < (s.α:ℝ) by exact_mod_cast s.alpha_pos])
  obtain ⟨ω,hω,work⟩ := eventually_rectangular_history_92 e (interiors S) (bins S) C exponent Q
    s.alpha_small hτ s.tau_small S.positiveFanIn ht growth
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  refine ⟨ω,hω,?_⟩
  filter_upwards [work (dirs+3) (by positivity),eventually_grid_volume (Cube D) dirs,
    eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n bound bottomBound ranges
  intro r hr hr' T start V
  exact bound r hr hr' V (seedCount S start) (bottom (D:=D) start) (ranges r hr).1 (bottomBound r hr)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryMeasuredMachine.lean
section

/-! # Counting the gate lists and literal count pins of the enriched history machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {O : ℕ → Type} [∀ t, Fintype (O t)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
    {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits (SelectedSchedule.boundary S start) O t → Prop}

/-- The compiler's local cost receipts, measured on precisely the frames in
the enriched machine. All rounds, including the final rounded row directory,
use the reserved processor word width. -/
structure LocalSizes (A a B b J j : ℕ) (M : Machine deep good V (fun _ _ => 60*logWidth r n)) : Prop where
  subdivision : ∀ t ht, (M t ht).pre.size ≤ startCost (Fintype.card (Cube D)) (SelectedSchedule.interiors S) A a
    (fan S) (S.high (offset S start t)) (60*logWidth r n) (SelectedSchedule.boundary S start t)
  terminal : ∀ t ht, (M t ht).post.size ≤ finishCost B b (offset S start t) (60*logWidth r n)
    (SelectedSchedule.boundary S start (t+1))
  round : ∀ t ht i (hi : i<S.rounds),
    let W := rowWork J (CoverScale.sites (Cube D) start) (logWidth r n) j ((SelectedSchedule.before S start t i).parallel S.fanIn)
    ((M t ht).step i hi).size + (2*S.fanIn+4) ≤ W
  counts : ∀ t (_ : t<T) i (_ : i<S.rounds), Fintype.card (Count S start t (fun _ => 60*logWidth r n) i) ≤
    rowWork J (CoverScale.sites (Cube D) start) (logWidth r n) j ((SelectedSchedule.before S start t i).parallel S.fanIn)

variable (S) (A a B b J j Q : ℕ)

set_option maxHeartbeats 900000 in
/-- The same compiled enriched circuit used in the acceptance and tensor
theorems and its whole public guess bank jointly satisfy the strict 0.92
bound. Its inputs are the raw cost receipts of the actual row compilers. -/
theorem eventually_machine_history {p x : ℕ} (scale : EpochScales S p x) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scale.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ (deep : S.floor+1+S.drop*T ≤ start) (P : Type) [Fintype P] (bits : P → ℕ)
        (O : ℕ → Type) [∀ t, Fintype (O t)] (V : ℕ → ℕ → Type) [∀ t i, Fintype (V t i)]
        (good : ∀ t, State S start P bits (SelectedSchedule.boundary S start) O t → Prop)
        (M : Machine deep good V (fun _ _ => 60*logWidth r n)),
        LocalSizes (r:=r) (n:=n) A a B b J j M →
        ∀ {σ : Type} [Fintype σ] (f : Frame σ (O 0)), f.size≤2 →
          ((Q*(compile M.steps T le_rfl (repeatLeaf (fan S) f T)).size+
            Fintype.card (Slot (fan S) (Guess S start (fun _ _ => 60*logWidth r n)) T) : ℕ) : ℝ) <
            r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨H,h,hboundary⟩ := boundary_costs (Cube D) 60 (Fintype.card (Cube D)) (SelectedSchedule.interiors S)
    A a B b (fan S)
  let C := 3+H+J
  let exp := max h j
  obtain ⟨ω,hω,work⟩ := SelectedSchedule.eventually_schedule_history S scale C exp Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [work,SelectedSchedule.eventually_boundaries S scale,eventually_ge_atTop 1] with n bounds rows hn
  intro r hr hr' T start deep P _ bits O _ V _ good M cost σ _ f hf
  let L := logWidth r n
  let tiles := CoverScale.sites (Cube D) start
  have hL : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have promote {X k : ℕ} (s : Shape) (hX : X≤C) (hk : k≤exp) :
      rowWork X tiles L k s ≤ rowWork C tiles L exp s :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hX) (Nat.pow_le_pow_right hL hk)
  apply bounds r hr hr' σ O V (fun t => Count S start t (fun _ => 60*L)) f
    (fun t ht => (M t ht).step) (fun t ht => (M t ht).pre) (fun t ht => (M t ht).post)
  constructor
  · have hn' : 1 ≤ (SelectedSchedule.bottom (D:=D) start).volume tiles := by dsimp [Shape.volume]; omega
    have hc := Nat.le_mul_of_pos_right C hn'
    exact (show f.size+1≤C by dsimp [C]; omega).trans (hc.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL)))
  · intro t ht
    have depth : S.high (offset S start t) ≤ start+1 := by
      rw [(levels S deep ht).2.2]
      dsimp [EnrichedOuter.depth]
      omega
    let s := SelectedSchedule.boundary S start t
    have hraw := (hboundary (r:=r) (n:=n) (z:=start+1) s hr hn ((rows r hr).1 t ht.le) depth le_rfl).1
    exact (cost.subdivision t ht).trans (hraw.trans (promote s (by dsimp [C]; omega) (le_max_left ..)))
  · intro t ht
    have depth : offset S start t ≤ start+1 := by dsimp [offset,EnrichedOuter.depth]; omega
    let s := SelectedSchedule.boundary S start (t+1)
    have hraw := (hboundary (r:=r) (n:=n) (z:=start+1) s hr hn ((rows r hr).1 (t+1) ht) depth le_rfl).2
    exact (cost.terminal t ht).trans (hraw.trans (promote s (by dsimp [C]; omega) (le_max_left ..)))
  · intro t ht i hi
    have up := promote ((SelectedSchedule.before S start t i).parallel S.fanIn)
      (show J≤C by dsimp [C]; omega) (le_max_right h j)
    exact ⟨(cost.round t ht i hi).trans up,(cost.counts t ht i hi).trans up⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalRoutingCapacity.lean
section

/-! # Size of the final cable, placement and cell address directories

The rectangular terminal history and the four exterior cable slots per
team and original tile are both charged. The original bottom descriptions
are counted once per bundle, and the final cell catalog is bounded by the
initial deck cover. These are bounds on the actual padded field arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical

/-- All rows charged by the routing output compiler, including the padded
exterior intervals, original bundles and receiving group slots. -/
def routingRows (s : Shape) (cells original live : ℕ) : ℕ :=
  1+CellAddressCircuit.count s.sites (s.edges+4*live) live cells+original+live

/-- The three occurrences of an old edge come from the cable table and
its two ends. Four slots per team/tile bound the grouped exterior widths. -/
theorem routingRows_le (s : Shape) {C tiles original live : ℕ}
    (cells : C ≤ tiles) (bundles : original ≤ live) :
    routingRows s C original live ≤ 3*s.volume tiles+15*live := by
  unfold routingRows CellAddressCircuit.count Shape.volume; omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Uniform bound on the actual final arrays of the selected geometric schedule.
It includes empty cells, old cable holes, exterior holes, and the one-copy
private description rows behind the final receiving blocks. -/
theorem eventually_routing_rows {a x : ℕ} (scale : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let tiles := CoverScale.sites (Cube D) start
      let T := epochs scale.τ n
      let fan := S.fanIn^S.rounds
      let live := teams scale.α scale.τ fan n*tiles
      ∀ C ≤ tiles, (routingRows (boundary S start T) C (fan^T*tiles) live : ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let A : ℝ := dirs+3
  let g := PublicCapacity.epochFactor e S.fanIn S.rounds (interiors S) (bins S)
  have hg : 1 ≤ g := epochFactor_pos e S.positiveFanIn _ _ _
  have ht : 0 ≤ (scale.τ:ℝ) := by exact_mod_cast scale.tau_pos.le
  have hα : 0 ≤ (scale.α:ℝ) := by exact_mod_cast scale.alpha_pos.le
  have rate := scale.rate hg (epochGrowth_bounds S x).2.2.2.2.1
  have fan := epochCopies_pos S
  have copies := scale.rate fan (epochGrowth_bounds S x).2.1
  have gap := eventually_rpow_gap (show 2*(scale.α:ℝ)+(9/10:ℝ)<91/100 by linarith [scale.alpha_small]) (18*A)
  filter_upwards [eventually_grid_volume (Cube D) dirs,eventually_ranges S scale (fun _ => 0) (fun _ => 0),
    gap,eventually_ge_atTop 1] with n initial range absorb hn
  intro r hr start tiles T f live C hC
  let bot := bottom (D:=D) start
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le hn'
  have low : (bot.volume tiles : ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := initial r hr
  have tileCap : (tiles:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    apply le_trans _ low; exact_mod_cast (show tiles ≤ bot.volume tiles by unfold Shape.volume; omega)
  have hrow := epochRows_le e S.positiveFanIn S.rounds (interiors S) tiles (bins S)
    (seedCount S start) (range r hr).1 bot T
  have grow : ((g^T:ℕ):ℝ) ≤ (n:ℝ)^(2*(scale.α:ℝ)) := by
    push_cast
    apply (epoch_growth_le (by exact_mod_cast hg : 1 ≤ (g:ℝ)) hn ht rate).trans
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  have ts : (teams scale.α scale.τ f n:ℝ) ≤ (n:ℝ)^(2*(scale.α:ℝ)) :=
    teams_le fan hn ht (copies.trans (by linarith))
  have atLeast : 1 ≤ width n scale.α := Nat.le_floor (by simpa using Real.one_le_rpow hn' hα)
  have count : f^T*tiles ≤ live := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ atLeast)
  have raw := routingRows_le (boundary S start T) hC count
  have bc : ((boundary S start T).volume tiles:ℝ) ≤ ((g^T:ℕ):ℝ)*bot.volume tiles := by exact_mod_cast hrow
  calc
    _ ≤ 3*((boundary S start T).volume tiles:ℝ)+15*(live:ℝ) := by exact_mod_cast raw
    _ ≤ 3*((n:ℝ)^(2*(scale.α:ℝ))*(A*(r*(n:ℝ)^(9/10:ℝ))))+
        15*((n:ℝ)^(2*(scale.α:ℝ))*(A*(r*(n:ℝ)^(9/10:ℝ)))) := by
      apply add_le_add (mul_le_mul_of_nonneg_left (bc.trans (mul_le_mul grow low (by positivity) (by positivity))) (by norm_num))
      dsimp only [live]; push_cast
      exact mul_le_mul_of_nonneg_left (mul_le_mul ts tileCap (by positivity) (by positivity)) (by norm_num)
    _ = r*(18*A*(n:ℝ)^(2*(scale.α:ℝ)+(9/10:ℝ))) := by rw [Real.rpow_add pos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left absorb (by positivity)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedGridShape.lean
section

/-! # The grouped deck grid at the initial schedule boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover Epoch Packing Shortening.PublicCapacity Diagonal.ExternalSew

/-- At depth zero the schedule allocates exactly the site and cable rows of the grouped grid. -/
theorem gridShape_zero {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (gridDepth : ℕ) :
    SelectedSchedule.boundary S (gridDepth + 1) 0 =
      RowTrace.bottomShape (Fintype.card (BorderVNP.Epoch.Cube D)) gridDepth := by
  simp only [SelectedSchedule.boundary, epochRows, SelectedSchedule.bottom, RowTrace.bottomShape,
    CoverScale.sites, GridHosts.tileCount, Fintype.card_fun, Fintype.card_fin]

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalProgramRate.lean
section

/-! # Native clock for the emitted terminal rows of the actual grid history

The selected circuit uses a linear number of row operations up to fixed
powers of the machine word. The full original grid rectangle, exterior
four-slot cable table, original and live placements, and all output bits
are charged before applying the native advice clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal TeamScales Filter
open VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {a x : ℕ} (scale : EpochScales S a x)

/-- The physical geometry interpreter and its serialized advice take strictly
less than the paper's 0.93 bound. The true terminal rectangle controls the
row-dependent part, including scalar outputs and their actual bit widths.
The separately charged shared work permits a cumulative staging-width pass
through the interior history. -/
theorem eventually_terminal_program (D₁ D₂ : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ H A B : ℝ, 0≤H → 0≤A → 0≤B →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let start := CoverScale.initialDepth (Cube D) r n
      let tiles := CoverScale.sites (Cube D) start
      let T := epochs scale.τ n
      let fan := S.fanIn^S.rounds
      let live := teams scale.α scale.τ fan n*tiles
      ∀ C ≤ tiles, let R := routingRows (boundary S start T) C (fan^T*tiles) live
      ∀ {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] {active reserve o b : ℕ}
        (W shared : ℕ) (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (input : X → Bool),
        1≤b → (W:ℝ) ≤ B*(logWidth r n:ℝ)^D₂ →
        ((history.size+3*(reserve-active)+3+reserve+shared:ℕ):ℝ) ≤ H*r*(n:ℝ)^(92/100:ℝ) →
        ((emit.size+o*b:ℕ):ℝ) ≤ shared+A*R*(logWidth r n:ℝ)^D₁ →
        let table := geometryTable history order fit emit input
        ((GeometryAdviceRate.ticks table.size reserve o b W+packetWords table.size reserve o b*W:ℕ):ℝ) <
          r*(n:ℝ)^(93/100:ℝ) := by
  have hα : (93/100:ℝ)<1-(scale.α:ℝ)/3 := by linarith [scale.alpha_small]
  obtain ⟨ω,positive,clock⟩ := eventually_paper_clock D₁ D₂ hα
  refine ⟨ω,positive,fun H A B hH hA hB => ?_⟩
  filter_upwards [eventually_routing_rows S scale,clock (H+A) B (add_nonneg hH hA) hB,eventually_ge_atTop 1]
    with n rowN time hn
  intro r hr hrω start tiles T fan live C cfits R X Y V _ _ _ active reserve o b W shared history order fit emit input hb hw his rows table
  have lo := rowN r hr C cfits
  change (R:ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) at lo
  have hi := lo.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤n) (by norm_num : (91/100:ℝ)≤92/100)) (Nat.cast_nonneg r))
  have hL : (1:ℝ) ≤ logWidth r n := by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have one : (1:ℝ) ≤ (logWidth r n:ℝ)^D₁ := one_le_pow₀ hL
  have size : ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b:ℕ):ℝ) ≤
      (H+A)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D₁ := by
    rw [show history.size+emit.size+3*(reserve-active)+3+reserve+o*b =
      (history.size+3*(reserve-active)+3+reserve)+(emit.size+o*b) by omega,Nat.cast_add]
    have hsum : ((history.size+3*(reserve-active)+3+reserve:ℕ):ℝ)+((emit.size+o*b:ℕ):ℝ) ≤
        H*r*(n:ℝ)^(92/100:ℝ)+A*R*(logWidth r n:ℝ)^D₁ := by
      push_cast only [Nat.cast_add] at his rows ⊢
      linarith only [his,rows]
    calc
      _ ≤ H*r*(n:ℝ)^(92/100:ℝ)+A*R*(logWidth r n:ℝ)^D₁ := hsum
      _ ≤ H*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D₁ +
        A*((r:ℝ)*(n:ℝ)^(92/100:ℝ))*(logWidth r n:ℝ)^D₁ := add_le_add
          (le_mul_of_one_le_right (by positivity) one)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hA) (by positivity))
      _ = _ := by ring
  exact time r (history.size+emit.size+3*(reserve-active)+3) table.size reserve o b W hr hrω hb
    (exportRows_size history order fit emit input) size hw

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalRoutingFields.lean
section

/-! # Final site, edge, and port fields read from the retained history

The current edge pointers and widths are the actual sparse wires of the
returned route table. The owner is obtained by the product-deck ordinal
lookup. Grouped external ports refer to retained original site IDs. The
additional site-width wires can be produced by the retained computation
alongside the site route.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.CellAddressPhysical
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open private storedSite_occupied from OAI.Computability.BorderVNP.ShortenPublicEndpointDense
open scoped Classical

/-- One original site number per bottom bundle and tile, in row-major order. -/
def groupRow {groups tiles : ℕ} (offset : Fin groups → ℕ) (j : Fin (groups*tiles)) : ℕ :=
  let z : Fin groups × Fin tiles := finProdFinEquiv.symm j
  offset z.1+z.2.val

theorem groupRow_pair {groups tiles : ℕ} (offset : Fin groups → ℕ) (z : Fin groups × Fin tiles) :
    groupRow offset (finProdFinEquiv z) = offset z.1+z.2.val := by simp [groupRow]

/-- The static selector for an original private description. The clipping
case makes the table total on arbitrary schedules. True bundle/tile pairs
are always within the terminal rectangle by retained-row ancestry. -/
def originalPins {groups tiles V : ℕ} (pos : 0<V) (offset : Fin groups → ℕ) (i : Fin (groups*tiles)) : Fin V :=
  if h : groupRow offset i < V then ⟨groupRow offset i,h⟩ else ⟨0,pos⟩

/-- A genuine original description selects the physical row of its surviving
site on every branch, independently of the intermediate motions. -/
theorem originalPin_value {groups tiles V : ℕ} (pos : 0<V) (offset : Fin groups → ℕ)
    (z : Fin groups × Fin tiles) (row : Fin V) (name : offset z.1+z.2.val = row.val) :
    originalPins pos offset (finProdFinEquiv z) = row := by
  have within : groupRow offset (finProdFinEquiv z) < V := (groupRow_pair offset z).trans name ▸ row.isLt
  exact Fin.ext (by rw [originalPins,dite_eq_left within]; exact (groupRow_pair offset z).trans name)

variable {D q d V E n C w b : ℕ} {I : Type} {Move σ : Type*} [Fintype I] [Fintype Move] [Fintype σ]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)

/-- Routed input, retained site widths, decoded cell ordinals, and the two constant references. -/
abbrev Wires (Move : Type*) (q d V E w b : ℕ) :=
  ((RouteRows.Pins Move q (d+1) V E w ⊕ (Fin V × Fin w)) ⊕ (Fin V × Fin b)) ⊕ Bool

/-- One pass through the history output and the cell catalog, retaining every sparse row. -/
noncomputable def boundFrame (cf : C ≤ 2^b) (route : Frame σ (RouteRows.Pins Move q (d+1) V E w))
    (aux : Frame σ (Fin V × Fin w)) : Frame σ (Wires Move q d V E w b) :=
  let raw := parallelFrame route aux
  let pick := Frame.initial (Sum.inl : RouteRows.Pins Move q (d+1) V E w → _ ⊕ (Fin V × Fin w))
  let compute := ((frame enum number cf Move).subst pick).withInput.subst raw
  (constants _).subst compute

private def routed (i : RouteRows.Pins Move q (d+1) V E w) : Wires Move q d V E w b := .inl (.inl (.inl i))

/-- Fixed port pointers and lengths read through the two constant wires. All cable
and site values read the shared history computation. -/
def fields (vf : V ≤ 2^w) (cf : C ≤ 2^b) (portHost : Fin n → ℕ) (portBits : Fin n → ℕ) :
    Fields V E n C w b w (Wires Move q d V E w b) where
  sites := Fin.castLEEmb vf
  cells := Fin.castLEEmb cf
  owner i j := .inl (.inr (i,j))
  ptr
    | .inl (.inl i),j => routed (.inr (.inr (.inr (i,.inr (true,j)))))
    | .inl (.inr i),j => routed (.inr (.inr (.inr (i,.inr (false,j)))))
    | .inr i,j => .inr ((portHost i).testBit (w-1-j.val))
  edgeWidth i j := routed (.inr (.inr (.inr (i,.inl j))))
  auxWidth i j := .inl (.inl (.inr (i,j)))
  portWidth i j := .inr ((portBits i).testBit (w-1-j.val))

/-- The named old cable pointers, widths, holes, and dynamic final cell are obtained
from the returned route table; the auxiliary frame runs on the same assignment. -/
theorem route_represents {P K : Type*} {bits : P → ℕ} (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L)
    {S : Shape} (rows : Rows S N.layout) (dummy : Fin S.edges → N.layout.Site) (portID : P ↪ Fin n)
    (vf : S.sites ≤ 2^w) (cf : C ≤ 2^b) (portHost : Fin n → ℕ) (portBits : Fin n → ℕ)
    (portAddr : ∀ p, portHost (portID p) = (rows.site (N.layout.attach p)).val)
    (portWidth : ∀ p, portBits (portID p) = bits p) (portRoom : ∀ p, portBits p < 2^w)
    (portHole : ∀ i ∉ Set.range portID, portBits i = 0)
    (route : Frame σ (RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w))
    (aux : Frame σ (Fin S.sites × Fin w)) (x : σ → Bool)
    (ready : RouteRows.Ready enum N r rows dummy (route.eval x)) (size : N.layout.Site → ℕ)
    (atSite : ∀ v, value (fun j => aux.eval x (rows.site v,j)) = size v)
    (empty : ∀ i ∉ Set.range rows.site, value (fun j => aux.eval x (i,j)) = 0) :
    Packing.CellAddressPhysical.Represents N.layout (fun v => number (reduceMove d (r.origin v))) size
      rows.site rows.edge portID (fields vf cf portHost portBits)
      ((boundFrame enum number cf route aux).eval x) := by
  let Y := (boundFrame enum number cf route aux).eval x
  have raw (a : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w) :
      Y (routed a) = route.eval x a := by simp [Y,boundFrame,routed,constants_eval]
  have stage (i : Fin S.sites) (j : Fin w) : Y (.inl (.inl (.inr (i,j)))) = aux.eval x (i,j) := by
    simp [Y,boundFrame,constants_eval]
  have con (a : Bool) : Y (.inr a) = a := by simp [Y,boundFrame,constants_eval]
  have owners (i : Fin S.sites) (j : Fin b) :
      Y (.inl (.inr (i,j))) = (frame enum number cf (allowedMoves I L)).eval (route.eval x) (i,j) := by
    have selected : (Frame.initial (Sum.inl : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w →
        _ ⊕ (Fin S.sites × Fin w))).eval ((parallelFrame route aux).eval x) = route.eval x := by
      funext a; simp
    simp [Y,boundFrame,constants_eval,selected]
  change Packing.CellAddressPhysical.Represents N.layout _ size rows.site rows.edge portID _ Y
  have loc (e : N.layout.Edge) (side : Bool) :
      value (fun j => route.eval x (.inr (.inr (.inr (rows.edge e,.inr (side,j)))))) =
        (rows.site (if side then N.layout.src e else N.layout.dst e)).val :=
    (ready.names.addresses _ _).trans (congrArg Fin.val (storedSite_occupied ..))
  have edge (e : N.layout.Edge) :
      value (fun j => route.eval x (.inr (.inr (.inr (rows.edge e,.inl j))))) = N.layout.width e :=
    (ready.names.widths _).trans (Packing.Names.width_slot ..)
  constructor
  · intro v
    simpa only [fields,Function.comp_def,owners,Fin.castLEEmb_apply,Fin.val_castLE] using owner_value enum number cf N r rows dummy (route.eval x) ready v
  · intro e; simpa [fields,Function.comp_def,raw] using loc e true
  · intro e; simpa [fields,Function.comp_def,raw] using loc e false
  · intro p
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [portAddr,Nat.mod_eq_of_lt ((rows.site (N.layout.attach p)).isLt.trans_le vf)]
  · intro e; simpa only [fields,Function.comp_def,raw] using edge e
  · intro v; simpa only [fields,Function.comp_def,stage] using atSite v
  · intro p
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (portRoom (portID p)),portWidth]
  · intro i hi
    have val := (ready.names.widths i).trans (Packing.Names.unused_row N.layout rows.edge dummy i hi).2.2
    simpa only [fields,Function.comp_def,raw] using val
  · intro i hi; simpa only [fields,Function.comp_def,stage] using empty i hi
  · intro i hi
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (portRoom i),portHole i hi]

omit [Fintype I] in
/-- The sparse cell lookup is shared across all current endpoints. -/
theorem boundFrame_size (cf : C ≤ 2^b) (route : Frame σ (RouteRows.Pins Move q (d+1) V E w))
    (aux : Frame σ (Fin V × Fin w)) :
    (boundFrame enum number cf route aux).size ≤ route.size+aux.size+(frame (V:=V) (E:=E) (w:=w) enum number cf Move).size+2 := by
  simp only [boundFrame,Frame.subst_size,Frame.withInput_size,parallelFrame_size,Frame.initial_size,Nat.zero_add]
  exact Nat.add_le_add_left (constants_size _) _

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryProjectedProfile.lean
section

/-! # Original profile codes and augmented physical outputs on every shared input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing BorderVNP.Epoch BorderVNP.Epoch.Round
open Cover Shortening Packing Catalog Adaptive PublicCapacity DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W A : ℕ → Type}
    [∀ t, Fintype (W t)] [∀ t, Fintype (A t)] {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits shape W t → Prop}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ} (M : Machine deep good V w)

variable {X : Type*} [Fintype X] {reserve o b rw : ℕ}
variable (leaf : Admissible good 0) (bottom : VerifierNetwork.Frame X (W 0)) (x : X → Bool)
variable (initial : bottom.eval x = leaf.val.words)
variable (widths : ℕ → ℕ) (order : ∀ j, Guess S start w j ≃ Fin (widths j))
variable (fits : broadcastWidth (fan S) widths T ≤ reserve)

/-- Equality of the two physical guard predicates, including the canonical padding test. -/
theorem projected_profile_valid (pick : ∀ j, W j → A j) (aug : Steps (fan S) T A (Guess S start w))
    (project : StepsProject pick aug M.steps) (front : VerifierNetwork.Frame X (A 0))
    (front_eq : front.eval x ∘ pick 0 = bottom.eval x) (profile : Fin reserve → Bool) :
    let ord := broadcastOrder (fan S) widths order T
    validProfile ord fits (fun g => flag aug T le_rfl (repeatLeaf (fan S) front T) x g = true) profile ↔
      validProfile ord fits (fun g => flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true) profile := by
  intro ord
  apply and_congr _ Iff.rfl
  exact iff_of_eq (congrArg (· = true)
    (project.repeatLeaf T le_rfl front bottom x x front_eq (readProfile ord fits profile)).2)

/-- The original chronological bit code enumerates all physically accepted
augmented profiles, with exactly the same reserved word. -/
noncomputable def projectedNativeCode (pick : ∀ j, W j → A j) (aug : Steps (fan S) T A (Guess S start w))
    (project : StepsProject pick aug M.steps) (front : VerifierNetwork.Frame X (A 0))
    (front_eq : front.eval x ∘ pick 0 = bottom.eval x) :
    (packHistory leaf M.epoch T).Index ≃ {profile : Fin reserve → Bool //
      validProfile (broadcastOrder (fan S) widths order T) fits
        (fun g => flag aug T le_rfl (repeatLeaf (fan S) front T) x g = true) profile} :=
  (M.nativeCode leaf bottom x initial widths order fits).trans
    (Equiv.subtypeEquivRight fun profile =>
      (M.projected_profile_valid bottom x widths order fits pick aug project front front_eq profile).symm)

/-- Reserve decoding followed by the actual augmented circuit gives the field
array emitted on the original choice tuple. -/
theorem projected_emittedWords (aug : Steps (fan S) T A (Guess S start w)) (front : VerifierNetwork.Frame X (A 0))
    (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ A T) (Fin o × Fin b))
    {profile : Fin reserve → Bool} {q : (packHistory leaf M.epoch T).Index}
    (eq : (M.nativeCode leaf bottom x initial widths order fits q).val = profile) (i : Fin o) :
    emittedWords (compile aug T le_rfl (repeatLeaf (fan S) front T)) (broadcastOrder (fan S) widths order T)
      fits emit x profile i = ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x profile)
        (output aug T le_rfl (repeatLeaf (fan S) front T) x (M.packBits leaf T le_rfl q))) (i,j)) := by
  subst profile
  change ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x _)
    (output aug T le_rfl (repeatLeaf (fan S) front T) x (readProfile _ fits _))) (i,j)) = _
  rw [M.nativeCode_readProfile]

/-- The complete augmented profile program accepts precisely the original codes,
including the test on unused profile slots. It emits its own extra terminal
fields on the same chronological choices, with all true pin traces and costs. -/
theorem projected_native_profile_outputs (pick : ∀ j, W j → A j) (aug : Steps (fan S) T A (Guess S start w))
    (project : StepsProject pick aug M.steps) (front : VerifierNetwork.Frame X (A 0))
    (front_eq : front.eval x ∘ pick 0 = bottom.eval x)
    (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ A T) (Fin o × Fin b))
    (profile : Fin reserve → Bool) (body : Code) (guesses : ℕ) (pub : Arg → Word rw) (mac : TeamOpcode.Macros rw 8)
    (bank : Bank rw) (mem : Memory rw) (time dest : ℕ) {resident : (Fin guesses → Bool) → Memory rw → Prop} :
    let history := compile aug T le_rfl (repeatLeaf (fan S) front T)
    let ord := broadcastOrder (fan S) widths order T
    let ok := validProfile ord fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) profile
    let code := M.nativeCode leaf bottom x initial widths order fits
    ProfilePaths body guesses pub mac bank mem ok time dest (emittedWords history ord fits emit x profile) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (code q).val = profile) ∧
    ∀ q, (code q).val = profile → ∃ E : (Fin guesses → Bool) ≃ Returns body pub mac bank mem, ∀ g,
      (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ time ∧
      signedWeight (E g).val.1 = 1 ∧ resident g (E g).val.2.2 ∧ ∀ i,
      readings (E g).val.2.2 (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x profile) (output aug T le_rfl (repeatLeaf (fan S) front T) x (M.packBits leaf T le_rfl q))) (i,j)) := by
  intro history ord ok code paths
  have valid : ok ↔ ∃! q, (code q).val = profile := by
    exact (M.projected_profile_valid bottom x widths order fits pick aug project front front_eq profile).trans
      (M.nativeCode_valid leaf bottom x initial widths order fits profile)
  refine ⟨paths.passes.trans valid,fun q eq => ?_⟩
  have accepted : ok := valid.mpr ⟨q,eq,fun p hp => code.injective (Subtype.ext (hp.trans eq.symm))⟩
  obtain ⟨E,eff⟩ := paths.outputs accepted
  refine ⟨E,fun g => ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,paths.memory (E g) g (eff g).1,fun i => ?_⟩⟩
  exact ((eff g).2.2.2 i).trans (M.projected_emittedWords leaf bottom x initial widths order fits aug front emit eq i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankBirthOperandBounds.lean
section

/-! # Numerical bounds for the physical operands of fresh crossing sites

The intrinsic program uses the singleton cell at its site before any later
placement. Its bank therefore contains exactly its own work and incidence
words. The expanded tile counts bound both, even for an empty cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Inherited InheritedBank CellAddresses BankSite BankJoint BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev L := (output e p bin perm positive first q).layout
local notation "G" => L e p bin perm positive first q
local notation "work" => workAt e p bin perm positive first q

/-- The genuine expanded record cap on every tile of the selected crossing. -/
abbrev BirthTileCap {T : Type*} (tile : (L e p bin perm positive first q).Site → T) (prior payload : p.layout.Site → ℕ) (M : ℕ) : Prop :=
  ∀ t, localRecords G true (Sum.elim prior (fun _ => 0))
    (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
    (fun v => tile v = t) ≤ M

/-- A common bound on the work and incident wires in every singleton birth bank. -/
noncomputable def birthCapacity (M : ℕ) := (BankCharges.bound e+1)*M

variable {T : Type*} (tile : (L e p bin perm positive first q).Site → T) (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : BirthTileCap e p bin perm positive first q tile prior payload M)

include cap in
/-- Singleton bank addresses remain bounded at the exact start of a zero-width row. -/
theorem birthBank_le (v : (G).Site) :
    guessedSize G id v + siteSize G id v work + suppliedSize G id v ≤ birthCapacity e M := by
  have hw : work v ≤ BankCharges.bound e*M := by
    rcases v with v | ⟨a,z⟩
    · exact Nat.zero_le _
    · exact (Nat.le_add_left _ _).trans (BankCharges.site_le e p bin perm positive first q tile prior payload M cap a z)
  let old : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : (G).Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  have hi : incoming G v ≤ M :=
    (Nat.le_add_left _ _).trans ((payload_incoming_le G old pay v (fun z => tile z = tile v) rfl).trans (cap (tile v)))
  have hs : siteSize G id v work = work v := by rw [siteSize_eq]; simp [testedWidth]
  rw [hs]
  change guessedSize G id v + suppliedSize G id v ≤ M at hi
  unfold birthCapacity
  rw [Nat.add_mul,Nat.one_mul]
  omega

variable (a : S) {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns) (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation "fields" => raw e p bin perm positive first q a siteID edgeID portID

include cap in
/-- The actual origin or terminal location comes from a finite site offset, its
local zero box number, or a true incident cable at the selected end. -/
theorem birthLocation_le (z : Σ v : TemplateSite e, Location e v) : fields (.inr z) ≤ birthCapacity e M := by
  have bank := birthBank_le e p bin perm positive first q tile prior payload M cap
  rcases z with ⟨v,(_ | _ | b)⟩
  · let u : (G).Site := .inr ⟨a,v⟩
    have h := siteBase_fits G id u siteID work ⟨u,rfl⟩
    exact ((Nat.le_add_right _ _).trans h).trans ((Nat.le_add_right _ _).trans (bank u))
  · exact Nat.zero_le _
  · change (reference e v b).elim 0 _ ≤ _
    cases hr : reference e v b with
    | none => exact Nat.zero_le _
    | some z =>
      let wire : (G).Edge := .inr (.inr ⟨a,z.1⟩)
      let u := incidentSite G wire z.2
      exact (wireBase_le G id u edgeID portID work ⟨u,rfl⟩ (incidentWire G wire z.2)).trans (bank u)

include cap in
/-- All prepared origin, terminal and paid operand words fit a single linear
bound from the true tile cap, including the selected counts and physical bases. -/
theorem birthPrepared_le (hm : 0 < m) (r : Prepared e) : word e fields r ≤ birthCapacity e M := by
  obtain ⟨hh,hp⟩ := BankCharges.header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap a
  have h : BankCharges.bound e*M ≤ birthCapacity e M := by unfold birthCapacity; rw [Nat.add_mul]; omega
  rcases r with r | ⟨i,v,b⟩ | z
  · exact (hh r).trans h
  · exact (hp i v b).trans h
  · exact birthLocation_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID z

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankBirthScalarLimits.lean
section

/-! # A numerical scalar bound uniform over fresh crossing-site templates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  InheritedProfile BankSite BankJoint BankCharges BankPacket
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed maximum arithmetic coefficient of the frozen record tape, over every
first spoke and every physical site of the paid identity. -/
noncomputable def birthWordCoefficient :=
  Finset.univ.sup fun t : Fin D × Bool => Finset.univ.sup fun v : TemplateSite e => wordCoefficient e t v

/-- The two data-dependent arguments are the expanded tile load and the old
bin population. The latter covers the untrimmed ordinals of empty hook rows. -/
noncomputable def birthScalarLimit (M B : ℕ) :=
  3 + birthWordCoefficient e*(birthCapacity e M+1) + 2*birthCapacity e M + 2*B + 1

/-- All fixed-record fields are controlled by the same template constant. -/
theorem birthFrozen_le (t : Fin D × Bool) (v : TemplateSite e) (M B : ℕ) :
    wordCoefficient e t v * (birthCapacity e M+1) ≤ birthScalarLimit e M B := by
  have h : wordCoefficient e t v ≤ birthWordCoefficient e :=
    (Finset.le_sup (f := fun u : TemplateSite e => wordCoefficient e t u) (Finset.mem_univ v)).trans
      (Finset.le_sup (f := fun a : Fin D × Bool => Finset.univ.sup fun u : TemplateSite e => wordCoefficient e a u)
        (Finset.mem_univ t))
  have hc := Nat.mul_le_mul_right (birthCapacity e M+1) h
  unfold birthScalarLimit
  omega

/-- Numeric raw record bounds cover the marked integer tape, including the
fixed opcode of a profile command. -/
theorem birthScalar_of_records (M B : ℕ) (s : Site)
    (h : ∀ r ∈ s.rows, Packet.RecordFields r (birthScalarLimit e M B)) :
    s.ScalarBound (birthScalarLimit e M B) := by
  intro x hx
  apply (s.scalarBound_of_recordFields h x hx).trans
  unfold birthScalarLimit
  omega

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "raw₀" => InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID

include cap hm in
/-- Every public field of the actual origin at birth fits the common scalar
bound, before placement and regardless of the size of a zero-width selector. -/
theorem origin_scalarBound (B : ℕ) :
    (originSite e p bin perm positive first q a siteID edgeID portID).ScalarBound (birthScalarLimit e M B) := by
  apply birthScalar_of_records
  intro r hr
  simp only [originSite,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil] at hr
  change r ∈ (format e first (.inl ())).2.map (RecordCode.read (originWords e raw₀)) at hr
  exact (emitted_recordFields e first (.inl ()) (originWords e raw₀) (birthCapacity e M)
    (fun i => birthPrepared_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
      hm (pin e (.inl ()) i)) r hr).mono (birthFrozen_le e first (.inl ()) M B)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPaidScalarBound.lean
section

/-! # Actual operands of a repeated paid site at birth

Its full repeated bundle occupies two consecutive work areas. An incoming
bundle's intrinsic start may coincide with the end of its bank at width zero.
Both cases obey the same scalar cap as the origin and terminal profiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  InheritedProfile InheritedBank BankCharges BankPacket
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) (i : Fin e.count) (v : (e.net i).Site) {ne np : ℕ}
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (position : e.Entry → ℕ)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "ws" => PaidBox.widths (e.net i) v
local notation3 "c₀" => (q a).val i
local notation3 "start₀" => PaidSite.starts e p bin perm positive first q a i v edgeID portID
local notation3 "site₀" => PaidPhysical.site e p bin perm positive first q a i v
local notation3 "V₀" => (Sum.inr (Sum.inr ⟨i,v⟩) : TemplateSite e)

include cap hm in
/-- The physical source, affine copy headers and zero local box number of
every stored paid row fit the common numerical cap. This includes a paid
site of multiplicity zero, whose private table is still stored once. -/
theorem paid_scalarBound (B : ℕ) :
    (PaidSite.physical e p bin perm positive first q a i v edgeID portID position).ScalarBound
      (birthScalarLimit e M B) := by
  let S₀ := birthCapacity e M
  let C := BankCharges.bound e*M
  let data := PaidSite.source ws c₀ start₀
  let x := PaidBinding.fields ws c₀ 0 0 data
  have hb : C ≤ S₀ := by dsimp [C,S₀,birthCapacity]; rw [Nat.add_mul]; omega
  have hinc : incoming G site₀ ≤ M :=
    (Nat.le_add_left _ _).trans ((payload_incoming_le G (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) site₀
      (fun z => tile z = tile site₀) rfl).trans (cap (tile site₀)))
  have hwork : PaidSite.work ws c₀ ≤ C := by
    have hs := site_le e p bin perm positive first q tile prior payload M cap a V₀
    change _ + c₀*(1+2*PaidBox.arity e i v) ≤ C at hs
    change c₀*PaidBox.arity e i v + c₀*PaidBox.arity e i v ≤ C
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2] at hs
    omega
  have room := PaidSite.physical_room e p bin perm positive first q a i v edgeID portID
  obtain ⟨_,hh⟩ := header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap a
  have hx : ∀ b, x b ≤ S₀ := by
    rintro (_ | _ | h | r)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (hh i v h).trans hb
    · have start : start₀ r ≤ M := ((Nat.le_add_right _ _).trans (room r)).trans hinc
      change PaidSite.work ws c₀ + start₀ r ≤ S₀
      exact (Nat.add_le_add hwork start).trans_eq (by dsimp [C,S₀,birthCapacity]; rw [Nat.add_mul,Nat.one_mul])
  apply birthScalar_of_records
  intro r hr
  change r ∈ (PaidSite.born ws c₀ (incoming G site₀) start₀ (PaidBox.tableFactor e position i v)).directory.records at hr
  rw [PaidSite.directory] at hr
  change r ∈ (format e first V₀).2.map (RecordCode.read x) at hr
  exact (emitted_recordFields e first V₀ x S₀ hx r hr).mono (birthFrozen_le e first V₀ M B)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankTerminalScalarBound.lean
section

/-! # Magnitudes of all frozen and cable-dependent terminal operands

The ordinal in an empty interval can reach the end of the old bin. Charging
the original bin population also covers these rows, without requiring any
positive overlap at the terminal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    {S : Type} (bin : N.Edge → Option S) (perm : Fin D → Equiv.Perm S) (m : ℕ) (names : S → ℕ)

/-- Both the clipped width and the untrimmed ordinal are bounded by the
old bin's population, up to a factor two for the latter. -/
theorem descriptor_numeric {a : S} (z : {z : N.Edge // bin z = some a}) (b : Band D) :
    let d := descriptor N bin perm m names z b
    d.span ≤ count N bin a ∧ d.ordinal ≤ 2*count N bin a := by
  intro d
  have hc : (∑ i : {i : N.Edge // bin i = some a}, N.width i.val) = count N bin a := by
    simp [count,BinBits,Fintype.card_sigma]
  have hw : d.width ≤ count N bin a := (Finset.single_le_sum (f := fun i : {i : N.Edge // bin i = some a} =>
    N.width i.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)).trans_eq hc
  have hs : d.start ≤ count N bin a := by
    apply le_trans _ hc.le
    apply Finset.sum_le_sum
    intro i _
    change (if cableName N i.val < cableName N z.val then N.width i.val else 0) ≤ N.width i.val
    split <;> omega
  unfold CutDescriptor.span CutDescriptor.ordinal CutDescriptor.localStart overlapWidth cutOffset
  omega

omit [NeZero D] in
/-- Total old cable width bounds each actual bin, without an assumption
about the size of the names assigned to those bins. -/
theorem population_le_total (a : S) : count N bin a ≤ ∑ z, N.width z := by
  rw [count_eq_sum]
  apply Finset.sum_le_sum
  intro z _
  split <;> omega

end Shortening.SeedIntervals

namespace Packing.Inherited

open Crossing Crossing.Profile.Cell CellSparse Shortening Shortening.SeedIntervals Shortening.StaticRows
  Shortening.CombiningStep InheritedProfile BankSite BankJoint BankCharges BankPacket BankCircuit CellAddresses
open private slice_le from OAI.Computability.BorderVNP.PackedBankEmitBound
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (B : ℕ) (pool : ∀ s, count p.layout bin s ≤ B)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "raw₀" => InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID

include cap pool in
private theorem hook_fields_le (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) (src : Bool) :
    Packet.RecordFields (terminalHook e p bin perm positive first q a id work₀ siteID edgeID portID binName d z src)
      (birthScalarLimit e M B) := by
  let u := seedHook e p bin perm a d z src
  let v := incidentSite G u false
  let v' : {x : (G).Site // id x = v} := ⟨v,rfl⟩
  let wire := incidentWire G u false
  let sb := siteBase G id v siteID work₀ v'
  let wb := wireBase G id v edgeID portID work₀ v' wire
  let desc := descriptor p.layout bin perm m binName z (some (d,true))
  let L := terminalLayout (blocks p.layout bin perm m a) m (q a).val
  let row : Unit ⊕ Unit ⊕ Fin e.count := .inr (.inl ())
  let base := (L.port row).base
  let S₀ := birthCapacity e M
  have hbank := birthBank_le e p bin perm positive first q tile prior payload M cap v
  have hsb : sb ≤ S₀ := ((Nat.le_add_right _ _).trans (siteBase_fits G id v siteID work₀ v')).trans
    ((Nat.le_add_right _ _).trans hbank)
  have hwb : wb ≤ S₀ := (wireBase_le G id v edgeID portID work₀ v' wire).trans hbank
  have hbase : base ≤ S₀ := by
    have hs := site_le e p bin perm positive first q tile prior payload M cap a (.inr (.inl first))
    have hb := slice_le L row .base
    change base ≤ Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*L.stride at hb
    change _ + Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*L.stride ≤ _ at hs
    have h : BankCharges.bound e*M ≤ S₀ := by dsimp [S₀,birthCapacity]; rw [Nat.add_mul]; omega
    exact hb.trans ((Nat.le_add_left _ _).trans (hs.trans h))
  obtain ⟨hspan,hord⟩ := descriptor_numeric p.layout bin perm m binName z (some (d,true))
  change desc.span ≤ _ at hspan
  change desc.ordinal ≤ _ at hord
  have hp := pool (perm d a)
  change (1 ≤ _ ∧ desc.span ≤ _ ∧
    (sb+base+desc.ordinal*1 ≤ _ ∧ 0 ≤ _ ∧ 1 ≤ _) ∧ (wb ≤ _ ∧ 0 ≤ _ ∧ 1 ≤ _)) ∧ True
  dsimp only [S₀] at hsb hwb hbase
  simp only [birthScalarLimit,Nat.mul_one,and_true]
  repeat' constructor <;> omega

include cap pool in
/-- All actual scalar words of a fresh terminal, including every cable-dependent
hook row in the physical order. Empty intervals retain their computed ordinal. -/
theorem terminal_scalarBound (hm : 0 < m) (t : Fin D × Bool) :
    (terminalSite e p bin perm positive first q a siteID edgeID portID binName t).ScalarBound
      (birthScalarLimit e M B) := by
  apply birthScalar_of_records
  intro r hr
  simp only [terminalSite,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append] at hr
  rcases hr with ht | hh
  · change r ∈ (format e first (.inr (.inl t))).2.map (RecordCode.read (terminalWords e raw₀ t)) at ht
    exact (emitted_recordFields e first (.inr (.inl t)) (terminalWords e raw₀ t) (birthCapacity e M)
      (fun i => birthPrepared_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
        hm (pin e (.inr (.inl t)) i)) r ht).mono (birthFrozen_le e first (.inr (.inl t)) M B)
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    exact hook_fields_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
      binName B pool t.1 z _

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankFreshScalarBound.lean
section

/-! # A common numerical word bound at every actual birth in a crossing round -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows InheritedProfile
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The fixed identity determines the coefficient, and the numerical birth
bound grows linearly in the expanded tile load and the old bin population. -/
theorem birthScalarLimit_le (M B : ℕ) :
    birthScalarLimit e M B ≤ (birthWordCoefficient e + 8)*(BankCharges.bound e+1)*(M+B+1) := by
  unfold birthScalarLimit birthCapacity
  ring_nf
  omega

/-- The count of any old bin fits the public old edge count times its largest
width, including all the live old cables when empty rows are retained. -/
theorem population_le_edge_budget {P : Type*} {S : Type} {bits : P → ℕ} (N : Network D P bits)
    (bin : N.Edge → Option S) (a : S) {E W : ℕ}
    (he : Fintype.card N.Edge ≤ E) (hw : ∀ i, N.width i ≤ W) : count N bin a ≤ E*W := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (f := N.width) (g := fun _ => W) (fun i _ => hw i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  exact (population_le_total N bin a).trans (hs.trans (Nat.mul_le_mul_right W he))

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (position : e.Entry → ℕ) (B : ℕ) (pool : ∀ s, count p.layout bin s ≤ B)

include cap hm pool in
/-- The concrete replay can use a single uniform scalar bound on the origin,
every terminal and every paid site actually inserted by the round. -/
theorem roundSites_fresh_scalarBound (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)
    (v : TemplateSite e) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts (.inr ⟨a,v⟩)).ScalarBound
      (birthScalarLimit e M B) := by
  rcases v with _ | t | ⟨i,v⟩
  · exact origin_scalarBound e p bin perm positive first q tile prior payload M cap hm a siteID edgeID portID B
  · exact terminal_scalarBound e p bin perm positive first q tile prior payload M cap a siteID edgeID portID binName B pool hm t
  · exact paid_scalarBound e p bin perm positive first q tile prior payload M cap hm a i v edgeID portID position B

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankLocalPopulation.lean
section

/-! # Local old-bin populations from the true output tile capacities

Each assigned old cable is counted at its source. The sewn layout retains
the full width there, distributed over the actual bands and hooks. The
measured old midpoint places every such source in a bounded neighborhood
of the bin's tile. This also bounds the old ordinal of an empty hook row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep Epoch InheritedBank
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
local notation3 "G" => (output e p bin perm positive first q).layout

/-- Every bit of the original bin is present at one of its retained source
incidences in the chosen region, including loops and cables split across bands. -/
theorem population_le_sewn_region (prior payload : (G).Site → ℕ) (test : (G).Site → Prop) (a : S)
    (hsrc : ∀ z, bin z = some a → test (.inl (p.layout.src z))) :
    count p.layout bin a ≤ localRecords G true prior payload test := by
  classical
  let sourceMass (v : p.layout.Site) := ∑ z, if bin z = some a ∧ p.layout.src z = v then p.layout.width z else 0
  have partition : (∑ v, sourceMass v) = count p.layout bin a := by
    rw [count_eq_sum]
    unfold sourceMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : bin z = some a <;> simp [h]
  let charge (v : (G).Site) := localRecords G true prior payload (· = v)
  have hsource (v : p.layout.Site) : sourceMass v ≤ if test (.inl v) then charge (.inl v) else 0 := by
    by_cases ht : test (.inl v)
    · rw [ite_eq_left ht]
      have hinc : sourceMass v ≤ incidentWidth p.layout v := by
        unfold sourceMass incidentWidth
        rw [←Finset.sum_subtype (s := Finset.univ.filter (fun z : p.layout.Edge =>
          p.layout.src z = v ∨ p.layout.dst z = v)) (p := fun z => p.layout.src z = v ∨ p.layout.dst z = v)
          (fun z => by simp) p.layout.width, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro z _
        split_ifs <;> simp_all
      apply hinc.trans ((output_incidentWidth_le e p bin perm positive first q v).trans _)
      have hi := payload_incoming_le G prior payload (.inl v) (· = .inl v) rfl
      exact ((Nat.le_add_right _ _).trans_eq (incoming_eq_widths G (.inl v)).symm).trans
        ((Nat.le_add_left _ _).trans hi)
    · rw [ite_eq_right ht]
      apply Nat.le_zero.mpr
      apply Finset.sum_eq_zero
      intro z _
      split
      · next hz => exact False.elim (ht (hz.2 ▸ hsrc z hz.1))
      · rfl
  let region := Finset.univ.filter test
  have repr : (fun z => id z ∈ region) = test := by funext z; simp [region]
  have hr := localRecords_near G true prior payload id region
  rw [repr] at hr
  calc count p.layout bin a = ∑ v, sourceMass v := partition.symm
       _ ≤ ∑ v, if test (.inl v) then charge (.inl v) else 0 := Finset.sum_le_sum (fun v _ => hsource v)
       _ ≤ ∑ z : (G).Site, if test z then charge z else 0 :=
         Finset.sum_le_sum_of_injOn (fun v : p.layout.Site => (Sum.inl v : (G).Site)) Sum.inl_injective.injOn
           (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
       _ = ∑ z ∈ region, localRecords G true prior payload (fun w => id w = z) := by simp only [region,Finset.sum_filter,charge,id_eq]
       _ = localRecords G true prior payload test := hr.symm

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  Epoch Packing Packing.Inherited Packing.InheritedProfile
open private nearby_tiles from OAI.Computability.BorderVNP.PackedSiteEpochs
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {I B : Type} [Fintype I] [Fintype B]

/-- The neighbor count is fixed before all depths and all measured stages.
The conclusion bounds the original, pre-clipping bin population by the
*output* tile's physical expanded cap. -/
theorem measured_population_cap (h : ℝ) : ∃ V : ℕ, ∀ {k d d' : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (hk : 0 < k) (child : Fin k → PlacedPack D P bits K I d) (s : Stage m B d' child)
    {ν u v : ℝ} (_measure : s.Measurements hk h ν u v) (q : s.Index e)
    (prior payload : s.input.layout.Site → ℕ) (M : ℕ),
    BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun z => productTileName d' ((s.result e q).site z)) prior payload M →
    ∀ a, count s.input.layout s.label a ≤ V*M := by
  obtain ⟨V,hV⟩ := nearby_tiles (I := I) (ρ := h)
  refine ⟨V,?_⟩
  intro k d d' P _ bits hk child s ν u v measure q prior payload M cap a
  obtain ⟨near,hcard,hnear⟩ := hV d'
  let G := (s.result e q).pack.layout
  let tile (z : G.Site) := productTileName d' ((s.result e q).site z)
  let old : G.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : G.Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks s.input.layout s.label s.perm m z.1) (q z.1).val z.2)
  have sources (c : s.input.layout.Edge) (hc : s.label c = some a) : tile (.inl (s.input.layout.src c)) ∈ near a.1 := by
    obtain ⟨_,ht,hd⟩ := measure.midpoint c a hc
    have hlen := s.placed.bin_length c a hc
    have fit := (measure.fits.1 a).2
    have close : dist (s.placed.old (s.input.layout.src c)) (measure.oldMid c) ≤ h := by
      rw [dist_comm]
      linarith only [hd,hlen,fit]
    exact ht ▸ hnear _ _ close
  have hr := population_le_sewn_region e s.input s.label s.perm s.orient (0,false) q old pay (fun z => tile z ∈ near a.1) a sources
  apply (hr.trans_eq (localRecords_near G true old pay tile (near a.1))).trans
  have bound := Finset.sum_le_sum (s := near a.1) (fun t _ => cap t)
  exact bound.trans (by simpa using Nat.mul_le_mul_right M (hcard a.1))

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionGateSource.lean
section

/-! # Boolean source operands for the actual sparse subdivision commands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord eqWord_eval eqWord_size from OAI.Computability.BorderVNP.GeometryFrameEncoding
open private zero_value from OAI.Computability.BorderVNP.ShortenPublicRelative

/-- Physical widths, endpoint pointers, live flags and retained work-prefix lookups. -/
structure Fields (m np extra d d' w : ℕ) (σ : Type*) where
  /-- Cable widths, with zero in every unoccupied slot. -/
  edgeWidth : Fin m → Fin w → σ
  /-- Exterior widths, with zero in every unoccupied slot. -/
  portWidth : Fin np → Fin w → σ
  /-- Old endpoint owners, used to suppress the second record of a loop. -/
  oldPtr : End m np → Fin d → σ
  /-- Successor endpoint owners in the new site directory. -/
  newPtr : End ((extra+1)*m) np → Fin d' → σ
  /-- Actual old incidence starts, including the loop prefix. -/
  oldView : End m np → Fin w → σ
  /-- Actual new incidence starts. -/
  newView : End ((extra+1)*m) np → Fin w → σ
  /-- Live successor cable rows, including zero-width cables. -/
  present : Fin ((extra+1)*m) → σ
  /-- Work prefix returned by batched lookup on the old endpoint's site. -/
  work : End m np → Fin w → σ
  /-- Full old site extent returned by the same lookup. -/
  extent : End m np → Fin w → σ

variable {m np extra d d' w : ℕ} {σ : Type*} [Fintype σ] (F : Fields m np extra d d' w σ)

/-- Width wires of the old argument supplied by one retained candidate. -/
def widthPins : Old m np → Fin w → σ := Sum.elim (F.edgeWidth ∘ Prod.fst) F.portWidth

private def positive (r : Old m np) : Expr σ :=
  .not (eqWord (fun j => .input (widthPins F r j)) (fun _ => .const false))

private def distinct (i : Fin m) : Expr σ := .not (eqWord
  (fun j => .input (F.oldPtr (Layer.edgeEnd i true) j))
  (fun j => .input (F.oldPtr (Layer.edgeEnd i false) j)))

private def enable : Row m np extra → Expr σ
  | .inl (.inl (i,false)) => .and (positive F (.inl (i,false))) (distinct F i)
  | .inl r => positive F r
  | .inr (e,j) => .input (F.present (hop e j.succ))

/-- The old cable's actual last reserved hop exists on a long route. -/
def long (x : σ → Bool) : Old m np → Bool
  | .inl (i,_) => x (F.present (hop i (Fin.last extra)))
  | .inr _ => false

private def fetch {b : ℕ} (pins : End ((extra+1)*m) np → Fin b → σ)
    (r : Old m np) (j : Fin b) : Expr σ :=
  match r with
  | .inl (i,false) => mux (.input (F.present (hop i (Fin.last extra))))
      (.input (pins (oldTarget (.inl (i,false)) true) j)) (.input (pins (oldTarget (.inl (i,false)) false) j))
  | _ => .input (pins (oldTarget r false) j)

omit [Fintype σ] in
private theorem fetch_eval {b : ℕ} (pins : End ((extra+1)*m) np → Fin b → σ)
    (r : Old m np) (j : Fin b) (x : σ → Bool) :
    (fetch F pins r j).eval x = x (pins (oldTarget r (long F x r)) j) := by
  rcases r with ⟨i,side⟩ | p
  · cases side <;> cases h : x (F.present (hop i (Fin.last extra))) <;>
      simp [fetch,long,oldTarget,mux_eval,StatementCircuit.Expr.eval,h]
  · rfl

private def args (row : Row m np extra) (j : Fin w) : Layer.Arg → Expr σ :=
  match row with
  | .inl r => fun
    | .work => .input (F.work (oldEnd r) j)
    | .extent => .input (F.extent (oldEnd r) j)
    | .clip => .const false
    | .oldBase => .input (F.oldView (oldEnd r) j)
    | .newBase => fetch F F.newView r j
    | .width => .input (widthPins F r j)
  | .inr (e,k) => fun
    | .work | .extent | .clip => .const false
    | .oldBase => .input (F.newView (relayLeft e k) j)
    | .newBase => .input (F.newView (relayRight e k) j)
    | .width => .input (F.edgeWidth e j)

private def expr : Row m np extra × Layer.Column d' w → Expr σ
  | (r,.inl ()) => enable F r
  | (.inl r,.inr (.inl j)) => fetch F F.newPtr r j
  | (.inr (e,k),.inr (.inl j)) => .input (F.newPtr (relayLeft e k) j)
  | (r,.inr (.inr (a,j))) => args F r j a

/-- One sparse endpoint/relay operand row for each public rectangle position. -/
noncomputable def source : Frame σ (Row m np extra × Layer.Column d' w) := (Frame.initial id).step (expr F)

/-- The fixed rowwise selectors and width tests have linear word cost per output pin. -/
theorem source_size : (source F).size ≤
    Fintype.card (Row m np extra)*(1+d'+6*w)*(30*(d+w)+18) := by
  have hp (r : Old m np) : (positive F r).size ≤ 30*w+4 := by
    have h := eqWord_size (fun j => StatementCircuit.Expr.input (widthPins F r j))
      (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [positive,StatementCircuit.Expr.size]; omega
  have hd (i : Fin m) : (distinct F i).size ≤ 30*d+4 := by
    have h := eqWord_size (fun j => StatementCircuit.Expr.input (F.oldPtr (Layer.edgeEnd i true) j))
      (fun j => .input (F.oldPtr (Layer.edgeEnd i false) j)) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [distinct,StatementCircuit.Expr.size]; omega
  have bound (i : Row m np extra × Layer.Column d' w) : (expr F i).size ≤ 30*(d+w)+18 := by
    rcases i with ⟨(⟨e,side⟩ | p) | ⟨e,k⟩,c⟩
    all_goals rcases c with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals first | cases side <;> cases a | cases side | cases a | skip
    all_goals simp only [expr,enable,args,fetch,mux,StatementCircuit.Expr.size]
    all_goals try (have hf := hp (.inl (e,false)); have ht := hp (.inl (e,true)); have he := hd e; omega)
    all_goals try (have hh := hp (.inr p); omega)
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expr F) (30*(d+w)+18) bound
  have ha : Fintype.card Layer.Arg = 6 := by decide
  simpa only [source,Frame.initial_size,Nat.zero_add,Layer.Column,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_unit,Fintype.card_fin,ha,Nat.add_assoc] using h

omit [Fintype σ] in
private theorem positive_eval (r : Old m np) (x : σ → Bool) :
    (positive F r).eval x = true ↔ 0 < value (x ∘ widthPins F r) := by
  have h := eqWord_eval (fun j => StatementCircuit.Expr.input (widthPins F r j)) (fun _ => .const false) x
  simp only [wordValue,StatementCircuit.Expr.eval,zero_value] at h
  simpa only [positive,StatementCircuit.Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,Nat.pos_iff_ne_zero,Function.comp_def] using not_congr h

omit [Fintype σ] in
private theorem distinct_eval (e : Fin m) (x : σ → Bool) :
    (distinct F e).eval x = true ↔
      value (x ∘ F.oldPtr (Layer.edgeEnd e true)) ≠ value (x ∘ F.oldPtr (Layer.edgeEnd e false)) := by
  have h := eqWord_eval (fun j => StatementCircuit.Expr.input (F.oldPtr (Layer.edgeEnd e true) j))
    (fun j => .input (F.oldPtr (Layer.edgeEnd e false) j)) x
  simpa only [distinct,StatementCircuit.Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,wordValue,
    Function.comp_def] using not_congr h

/-- Exact sparse row acceptance for any input bit assignment. -/
theorem source_enable (r : Row m np extra) (x : σ → Bool) :
    (source F).eval x (r,.inl ()) = true ↔ r.elim (fun z => 0 < value (x ∘ widthPins F z) ∧
      z.elim (fun p => p.2 = true ∨ value (x ∘ F.oldPtr (Layer.edgeEnd p.1 true)) ≠
        value (x ∘ F.oldPtr (Layer.edgeEnd p.1 false))) (fun _ => True))
      (fun p => x (F.present (hop p.1 p.2.succ)) = true) := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  rcases r with (⟨e,side⟩ | p) | ⟨e,k⟩
  · cases side <;> simp [source,expr,ini,enable,StatementCircuit.Expr.eval,positive_eval,distinct_eval]
  · simp [source,expr,ini,enable,positive_eval]
  · simp [source,expr,enable,StatementCircuit.Expr.eval]

/-- Pointer of the newly selected endpoint, or the true predecessor's relay destination. -/
def owner (x : σ → Bool) (r : Row m np extra) : ℕ :=
  value (x ∘ F.newPtr (r.elim (fun a => oldTarget a (long F x a)) (fun p => relayLeft p.1 p.2)))

/-- The actual returned ownership field agrees with the successor endpoint table. -/
theorem source_owner (r : Row m np extra) (x : σ → Bool) :
    value (fun j => (source F).eval x (r,.inr (.inl j))) = owner F x r := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  cases r with
  | inl r => simp [source,expr,ini,owner,fetch_eval,Function.comp_def]
  | inr z => rcases z with ⟨e,k⟩; simp [source,expr,owner,StatementCircuit.Expr.eval,Function.comp_def]

/-- The scalar operands of the actual equality command. Relays have zero work
and both words are already in their one-copy physical incidence array. -/
def values (x : σ → Bool) : Row m np extra → Layer.Arg → ℕ
  | .inl r,.work => value (x ∘ F.work (oldEnd r))
  | .inl r,.extent => value (x ∘ F.extent (oldEnd r))
  | .inl r,.oldBase => value (x ∘ F.oldView (oldEnd r))
  | .inl r,.newBase => value (x ∘ F.newView (oldTarget r (long F x r)))
  | .inl r,.width => value (x ∘ widthPins F r)
  | .inr (e,j),.oldBase => value (x ∘ F.newView (relayLeft e j))
  | .inr (e,j),.newBase => value (x ∘ F.newView (relayRight e j))
  | .inr (e,_),.width => value (x ∘ F.edgeWidth e)
  | _,_ => 0

/-- Every output operand bit belongs to its selected field, including the dynamic last hop. -/
theorem source_value (r : Row m np extra) (a : Layer.Arg) (x : σ → Bool) :
    value (fun j => (source F).eval x (r,.inr (.inr (a,j)))) = values F x r a := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  rcases r with r | ⟨e,k⟩ <;> cases a <;>
    simp [source,expr,ini,args,values,fetch_eval,StatementCircuit.Expr.eval,Function.comp_def,zero_value]

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingArenaFields.lean
section

/-! # Reading the actual joint cube arena's eight padding literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeArena VPVNP.BurstRAM Tally
open private public_bounds from OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

/-- The padding verifier is a projection of the full native arena's literal field encoder. -/
theorem arena_operand (L : CubeArena.Layout) {j v : ℕ}
    (field : (arenaPointers L).operand L.n L.header.d L.b L.h L.K L.s j = some v) : L.operand j = some v := by
  unfold Pointers.operand at field
  split at field <;> simp_all [CubeArena.Layout.operand,arenaPointers,CubeArena.Layout.alphabet]

/-- The actual length-only 81-word cube extension spells every padding operand exactly,
using one whole-arena room bound and the fixed packet stride bound. -/
theorem arena_literal {w : ℕ} (L : CubeArena.Layout) (old : Fin 81 → Word w)
    (fit : L.stop < 2^w) (bankFit : bankWidth L.n L.b L.h L.K L.s < 2^w)
    (j : Fin 81) (v : ℕ) (field : (arenaPointers L).operand L.n L.header.d L.b L.h L.K L.s (31+j.val) = some v) :
    (L.extension old j).val = v := by
  obtain ⟨widths,powers,owners,triples,vertices⟩ := public_bounds L
  have singles := L.separated.2.1.trans vertices
  have Z : L.alphabet ≤ L.alphabet^2 := by
    by_cases zero : L.alphabet=0
    · simp [zero]
    · rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zero)
  have range : v < 2^w := by
    unfold Pointers.operand at field
    split at field <;> simp only [Option.some.injEq,reduceCtorEq] at field <;> try contradiction
    all_goals subst v
    all_goals first
      | exact bankFit
      | exact (show selectorWidth L.n L.K L.h ≤ bankWidth L.n L.b L.h L.K L.s from by unfold bankWidth supplyBase; omega).trans_lt bankFit
      | change L.alphabet < _; omega
      | dsimp only [arenaPointers]; omega
  simp [CubeArena.Layout.extension,arena_operand L field,TeamTapeInputEmit.word,Nat.mod_eq_of_lt range]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end
