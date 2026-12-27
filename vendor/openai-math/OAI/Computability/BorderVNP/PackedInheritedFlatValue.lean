-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.PackedGridWidthBudget
import OAI.Computability.BorderVNP.CellSparseExteriorNative
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import Mathlib.Data.Nat.Choose.Bounds
import OAI.Computability.BorderVNP.CubeGroupChargeBounds
import OAI.Computability.BorderVNP.DiagonalCubeNetwork
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology
import OAI.Computability.BorderVNP.PackedRetainedFields
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.PackedGridPadding

-- OAI/Computability/BorderVNP/DiagonalJointWords.lean
section

/-! # Word capacities on the stretched schedule

All counts of polynomial size in the full batch and length, including the
public tallies and private entry multiplicities, fit the selected word power.
The actual sorter-port estimate bounds that word by the processor length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized

universe u

/-- A squared logarithmic word transports all fixed polynomials in the
combined input and batch size, with one threshold for every positive batch. -/
theorem eventually_polynomial_words (C d E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      C*(r*n+1)^d < 2^((logWidth r n)^(E+2)) := by
  filter_upwards [eventually_ge_atTop (2^(C+d+2)),eventually_ge_atTop 1] with n threshold hn
  intro r hr
  let L := logWidth r n
  have logEq : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have wide : 2^(C+d+2) ≤ 2*n*r :=
    threshold.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr))
  have lower : C+d+2 ≤ L := by
    rw [logEq,← Nat.clog_pow 2 (C+d+2) (by decide)]
    exact Nat.clog_mono_right 2 wide
  have rn : r*n+1 ≤ 2*n*r := by
    rw [Nat.mul_comm r n]
    nlinarith only [Nat.mul_pos hn hr]
  have field : r*n+1 ≤ 2^L := rn.trans (logEq ▸ Nat.le_pow_clog (by decide) _)
  have widen : d*L+2*L ≤ L^2 := by
    have h := Nat.mul_le_mul_right L (show d+2 ≤ L by omega)
    simpa only [Nat.add_mul,pow_two] using h
  have square : C+L*d < L^2 := by rw [Nat.mul_comm L d]; omega
  have width : L^2 ≤ L^(E+2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    C*(r*n+1)^d ≤ 2^C*(2^L)^d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left field _)
    _ = 2^(C+L*d) := by rw [pow_add,pow_mul]
    _ < 2^(L^(E+2)) := Nat.pow_lt_pow_right (by decide) (square.trans_le width)

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The machine, tally, and private-multiplicity words fit their fields and
the true processor ceiling simultaneously. -/
theorem JointSchedule.eventually_word_capacity (b : JointSchedule.{u} s (E+1) d Q A B j) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let value := C*(r*n+1)^k
      logWidth r n ≤ b.physical.word n ∧ b.physical.word n ≤ n ∧
        value < 2^b.physical.word n ∧ value < 2^b.physical.tally n ∧
        value < 2^b.physical.multBits n := by
  filter_upwards [eventually_polynomial_words C k E,(b.machine.ports 1).stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n words ports hn
  let r := stretch b.ρ n
  let L := logWidth r n
  have hr := stretch_one b.ρ n
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth n r]
    exact (show 1 ≤ Nat.clog 2 2 by decide).trans
      (Nat.clog_mono_right _ (by nlinarith only [Nat.mul_le_mul hn hr] : 2 ≤ 2*n*r))
  have cap : L^(E+2) ≤ n := by
    change 1*TeamContraction.Wires.innerWidth r 64 (L^(E+2)) _ (L^(E+2)+1) ≤ n at ports
    unfold TeamContraction.Wires.innerWidth at ports
    omega
  have fit := words r hr
  exact ⟨Nat.le_self_pow (by omega) _,cap,fit,fit,fit⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointPacketOccurrences.lean
section

/-! # The global number of selected packet-vertex occurrences in the calibrated batch

Each vertex contributes at most one occurrence of a fixed gadget. The calibrated
physical packed-host volume bounds the number of vertices in all packets, including
packets belonging to other groups. This count fits the actual unsigned machine,
tally and private-multiplicity words simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- Each full packet has two vertices per unweighted padded incidence in its grouping
cut. Counting over all packets bounds the number of scalar occurrences globally. -/
theorem packet_vertex_card_le_padded (n d blocks width : ℕ) (hwidth : 0 < width) :
    Fintype.card (Packet n d blocks × Vertex (n+1)) ≤ 2*padded n d blocks width := by
  have count := packet_count n d blocks 1
  have weighted : padded n d blocks 1 ≤ padded n d blocks width := by
    unfold padded
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwidth)
  rw [Fintype.card_prod,show Fintype.card (Vertex (n+1)) = 2^(n+1) by simp [Vertex,ZMod.card]]
  simpa only [Nat.mul_one,pow_succ,← Nat.mul_assoc,Nat.mul_comm 2] using
    Nat.mul_le_mul_right 2 (count.trans weighted)

/-- Rounding the true occupied volume to a uniform number of blocks is monotone
in the chosen total budget, including zero-sized allocations. -/
theorem blocksFor_mono {W X : ℝ} (le : W ≤ X) (width Z : ℕ) :
    blocksFor W width Z ≤ blocksFor X width Z :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) (by positivity))

end Cube.Physical

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- At the actual §11.3 scales, the total number of possible packet-vertex
occurrences is at most `10*(r*n+1)^2`, and fits each of the three chosen words.
The native label budget is the product of the team count and the exterior volume. -/
theorem JointSchedule.eventually_packet_occurrences {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        let count := Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1))
        count ≤ 10*(r*n+1)^2 ∧ count < 2^b.physical.word n ∧
          count < 2^b.physical.tally n ∧ count < 2^b.physical.multBits n := by
  filter_upwards [b.eventually_placement cube 0,b.eventually_lengths 0,b.eventually_word_capacity 10 2,
    eventually_ge_atTop 1] with n placement lengths words hn
  intro r R ξ symbols W budget blocks count
  let Z := symbols ^ (cube.pred+1)
  let X := exterior ξ r n * R
  have room := placement.2.2.2.1
  change blocksFor (X:ℝ) (cube.h*cube.b) Z * (cube.h*cube.b) * Z^2 ≤ 5*X at room
  have mono : blocks ≤ blocksFor (X:ℝ) (cube.h*cube.b) Z := by
    apply blocksFor_mono
    simpa only [X,Nat.mul_comm R] using budget
  have pad : padded cube.pred (Cube.alphabet s.α n) blocks (cube.h*cube.b) ≤ 5*X :=
    (Nat.mul_le_mul_right (Z^2) (Nat.mul_le_mul_right (cube.h*cube.b) mono)).trans room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have teams : R ≤ n := by
    have bound := lengths.teams.2
    have exp : 2*(s.α:ℝ) ≤ 1 := by linarith only [s.alpha_small]
    have tight := bound.trans (Real.rpow_le_rpow_of_exponent_le one exp)
    rw [Real.rpow_one] at tight
    exact_mod_cast tight
  have tau : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have xi : 0 ≤ ξ := div_nonneg tau.le (by norm_num)
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have exp : 1-ξ ≤ 1 := by linarith only [xi]
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one exp)
    simpa [TeamScales.width] using upper
  have hr := stretch_one b.ρ n
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n hr).trans (Nat.le_succ _)
  have exteriorBound : exterior ξ r n ≤ r*n+1 := (Nat.mul_le_mul_left r lane).trans (Nat.le_succ _)
  have total : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul exteriorBound (teams.trans nn)
  have bounded : count ≤ 10*(r*n+1)^2 := calc
    count ≤ 2*padded cube.pred (Cube.alphabet s.α n) blocks (cube.h*cube.b) :=
      packet_vertex_card_le_padded _ _ _ _ cube.block_pos
    _ ≤ 2*(5*X) := Nat.mul_le_mul_left 2 pad
    _ ≤ 10*(r*n+1)^2 := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 total
  exact ⟨bounded,bounded.trans_lt words.2.2.1,bounded.trans_lt words.2.2.2.1,bounded.trans_lt words.2.2.2.2⟩

/-- Combine the calibrated global packet bound with the polynomial bound on the
expanded host records. This applies to each numbered path by its actual occurrence
inequality, and leaves the exponent and coefficients independent of the history. -/
theorem JointSchedule.eventually_payload_packet_capacity {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        ∀ payload count : ℕ, payload ≤ C*(r*n+1)^k →
          count ≤ payload+Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1)) →
          count ≤ (C+10)*(r*n+1)^(max k 2) ∧ count < 2^b.physical.word n ∧
            count < 2^b.physical.tally n ∧ count < 2^b.physical.multBits n := by
  filter_upwards [b.eventually_packet_occurrences cube,b.eventually_word_capacity (C+10) (max k 2)] with n packet cap
  intro r R ξ symbols W budget blocks payload count host paths
  have grow (k' : ℕ) (hh : k' ≤ max k 2) : (r*n+1)^k' ≤ (r*n+1)^(max k 2) :=
    Nat.pow_le_pow_right (by omega) hh
  have cubeRoom := (packet W budget).1.trans (Nat.mul_le_mul_left 10 (grow 2 (le_max_right ..)))
  have hostRoom := host.trans (Nat.mul_le_mul_left C (grow k (le_max_left ..)))
  have bound := paths.trans (Nat.add_le_add hostRoom cubeRoom)
  rw [← Nat.add_mul] at bound
  exact ⟨bound,bound.trans_lt cap.2.2.1,bound.trans_lt cap.2.2.2.1,bound.trans_lt cap.2.2.2.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalChosenTallyCapacity.lean
section

/-! # All numerical inputs of the native residue reader on the selected schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized Branch ResidueIndex ResidueBox
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BigOperators

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- Exact field widths required by the residue reader at one calibrated
length. The data are uniform over every subsequent matrix and path choice. -/
def ReaderTallyInputsAt {K : Type*} [Field K] (cube : FixedCube K)
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{u} scales (E+1) d Q A B j) (n : ℕ) : Prop :=
    ∀ k : ℕ, n = k+1 →
      let r := stretch b.ρ n
      let size := stretch b.σ n
      let R := b.physical.teamsPred n+1
      let h := pairedTableParameters (k+1) size
      let ξ := (scales.τ:ℝ)/5
      let symbols := Cube.alphabet scales.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
      let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
      ∀ (Gadget : Type) (deg : ℕ)
        (t : Tally (Fin R) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1)))
        (payload : ℕ), payload ≤ (r*n+1)^2 →
        (∀ g, (∑ team, t.counts team g) ≤ payload + Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1))) →
        Fits (radius (batchDegree R h r k) deg) (parameterShift t.exponents) ∧
        (∀ i, t.exponents i < 2^b.physical.tally n) ∧
        (∀ g, (∑ team, t.counts team g) < 2^b.physical.multBits n) ∧
        (∀ g, (∑ team, t.counts team g) < 2^b.physical.tally n)

/-- All parameter powers and scalar multiplicities on one complete assigned row
fit the actual chart and machine fields. The threshold precedes the field chart,
history, payload, pin, and the matrix reader. The measured host and packet counts
refer to this row's own terminal layout. -/
theorem JointSchedule.eventually_reader_tally_inputs {K : Type*} [Field K] (cube : FixedCube K)
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{u} scales (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, ReaderTallyInputsAt cube b n := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 288 7,
    b.eventually_payload_packet_capacity cube 1 2,eventually_ge_atTop 1] with n length words capacity hn
  intro k eqn
  subst n
  intro r size R h ξ symbols W occupied blocks Gadget deg t payload measured multiplicities
  have hr := stretch_one b.ρ (k+1)
  have nn : k+1 ≤ r*(k+1)+1 := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have sizeLe : size ≤ r := by
    have bound := length.replication
    have power := Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) (k+1+size+2)
    exact (show size ≤ k+1+size+2 by omega).trans (power.trans bound)
  have teams : R ≤ k+1 := by
    have exp : 2*(scales.α:ℝ) ≤ 1 := by linarith only [scales.alpha_small]
    have one : 1 ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast hn
    have tight := length.teams.2.trans (Real.rpow_le_rpow_of_exponent_le one exp)
    rw [Real.rpow_one] at tight
    exact_mod_cast tight
  have hs : size ≤ r*(k+1)+1 := sizeLe.trans ((Nat.le_mul_of_pos_right _ hn).trans (Nat.le_succ _))
  have cap (g : Gadget) := capacity W occupied payload (∑ team, t.counts team g)
    (by simpa only [one_mul] using measured) (multiplicities g)
  exact ⟨t.assigned_shift deg,t.assigned_power_lt hr (teams.trans nn) hs words.2.2.2.1,
    fun g => (cap g).2.2.2,fun g => (cap g).2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACubeArenaRate.lean
section

/-! # Word width for the length-only cube and routing allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Tally Filter

variable {ι : Type*} {scale : ι → ℕ}

/-- A single exponent bounds the scalar on every length in the specified family. -/
def Poly (scale f : ι → ℕ) := ∃ e : ℕ, ∀ i, f i ≤ (scale i+2)^e

/-- Domination preserves a uniform polynomial bound. -/
theorem Poly.mono {f g : ι → ℕ} (h : Poly scale g) (hg : ∀ i, f i ≤ g i) : Poly scale f := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun i ↦ (hg i).trans (he i)⟩

/-- Fixed integers are uniformly representable. -/
theorem Poly.const (k : ℕ) : Poly scale (fun _ ↦ k) :=
  ⟨k,fun i ↦ (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

/-- Adding two address spans gives another uniformly polynomial span. -/
theorem Poly.add {f g : ι → ℕ} (hf : Poly scale f) (hg : Poly scale g) : Poly scale (fun i ↦ f i+g i) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨max e d+1,fun i ↦ ?_⟩
  let B := scale i+2
  have bp : 0 < B := by dsimp [B]; omega
  have a : f i ≤ B^(max e d) := (he i).trans (Nat.pow_le_pow_right bp (le_max_left _ _))
  have b : g i ≤ B^(max e d) := (hd i).trans (Nat.pow_le_pow_right bp (le_max_right _ _))
  change _ ≤ B^(max e d+1)
  rw [pow_succ]
  calc _ ≤ B^(max e d)+B^(max e d) := Nat.add_le_add a b
       _ = B^(max e d)*2 := by omega
       _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [B]; omega)

/-- Array grids and fixed-width strides preserve uniform polynomial growth. -/
theorem Poly.mul {f g : ι → ℕ} (hf : Poly scale f) (hg : Poly scale g) : Poly scale (fun i ↦ f i*g i) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨e+d,fun i ↦ (Nat.mul_le_mul (he i) (hd i)).trans_eq (pow_add ..).symm⟩

/-- The cube dimension is fixed before the length threshold. -/
theorem Poly.pow {f : ι → ℕ} (hf : Poly scale f) (k : ℕ) : Poly scale (fun i ↦ (f i)^k) := by
  obtain ⟨e,he⟩ := hf
  exact ⟨e*k,fun i ↦ (Nat.pow_le_pow_left (he i) k).trans_eq (pow_mul ..).symm⟩

/-- Scalar bounds on the public input sizes. The packet, singleton, pair-view,
owner, address, and receiving-cell allocations are computed from these. -/
structure LengthBounds (scale : ι → ℕ) (H : ι → CubeHeaderInstall.Inputs)
    (cells cables maxRows teams stride : ι → ℕ) : Prop where
  /-- High-water address of the preceding geometry computation. -/
  address : Poly scale (fun i ↦ (H i).header)
  /-- Coordinate alphabet size. -/
  symbols : Poly scale (fun i ↦ (H i).d)
  /-- Number of coordinate rows. -/
  axes : Poly scale (fun i ↦ (H i).a)
  /-- Padded block count. -/
  blocks : Poly scale (fun i ↦ (H i).blocks)
  /-- Maximum declared row word. -/
  cap : Poly scale (fun i ↦ (H i).cap)
  /-- Allocated final cell rows. -/
  cellCount : Poly scale cells
  /-- Public geometric cable capacity. -/
  cableCount : Poly scale cables
  /-- Capacity of the native transmission directory. -/
  rowCount : Poly scale maxRows
  /-- Number of teams. -/
  teamCount : Poly scale teams
  /-- Length-only upper bound on one receiving-cell address range. -/
  cellWidth : Poly scale stride

/-- Every one of the native arrays fits a single polynomial in the original
input and batch sizes, with exponent independent of the individual lengths. -/
theorem LengthBounds.arena (H : ι → CubeHeaderInstall.Inputs) (cells cables maxRows teams stride : ι → ℕ)
    (hbound : LengthBounds scale H cells cables maxRows teams stride) (n b h K s : ℕ) :
    Poly scale (fun i ↦ (⟨H i,n,b,h,K,s,cells i,cables i,maxRows i,teams i,stride i⟩ : Layout).stop) := by
  have choose : Poly scale (fun i ↦ (H i).d.choose 2) := (hbound.symbols.pow 2).mono (fun i ↦ Nat.choose_le_pow _ _)
  dsimp only [Layout.stop,Layout.cellBank,Layout.pairBase,TableLayout.reserveEnd,Layout.records,
    Layout.hostDirectory,Layout.pairDirectory,Layout.ownerBase,Layout.teamTotals,Layout.groupWeights,
    Layout.powerBase,Layout.ordinalBase,Layout.widthBase,Layout.dataMean,Layout.cableMean,Layout.demands,
    Layout.nodes,Layout.heads,Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,
    CubeHeaderInstall.bankStop,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,
    Layout.vertexCap,Layout.alphabet,Physical.Owned.packetTrials,Layout.pairStride,CubeHeaderInstall.Inputs.volume]
  repeat' first
    | exact hbound.address | exact hbound.symbols | exact hbound.axes | exact hbound.blocks
    | exact hbound.cap | exact hbound.cellCount | exact hbound.cableCount | exact hbound.rowCount
    | exact hbound.teamCount | exact hbound.cellWidth | exact choose | exact Poly.const _
    | apply Poly.add | apply Poly.mul | apply Poly.pow

/-- A polynomially sized joint arena fits the paper's chosen logarithmic
hardware word, uniformly over all positive batch lengths. -/
theorem eventually_arena_word {L : ℕ × ℕ → Layout} (E : ℕ)
    (poly : Poly (fun p : ℕ × ℕ ↦ p.2*p.1) (fun p ↦ (L p).stop)) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (L (t,r)).stop < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := poly
  filter_upwards [Diagonal.eventually_polynomial_words (2^e) e E] with t word
  intro r hr
  have addr : (L (t,r)).stop ≤ (r*t+2)^e := he (t,r)
  have span : r*t+2 ≤ 2*(r*t+1) := by omega
  have bound := Nat.pow_le_pow_left span e
  rw [mul_pow] at bound
  exact (addr.trans bound).trans_lt (word r hr)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACubeArenaGeometryRate.lean
section

/-! # Polynomial word bounds for the actual cube header following geometry

The source scalars determine the secondary address and the declaration cap.
Bounding these derived quantities uses the geometry allocation and the actual
partition of padded bits into full packet incidences and singleton slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical CubeHeaderInstall

variable {ι : Type*} {scale : ι → ℕ}

/-- Both summands of the declaration cap are bounded by the ordered product
label pairs and their public padding widths. -/
theorem declarationCap_le (n d blocks b h s : ℕ) :
    declarationCap n d blocks b h s ≤
      (blocks*(d^(n+1))^2)*(h*s)+(d^(n+1))^2*(blocks*(h*b)) := by
  have packets := packet_count n d blocks 1
  simp only [padded,Nat.mul_one] at packets
  have packetBound := (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) n)).trans packets
  have slots := Fintype.card_congr (splitSlot n d blocks (h*b))
  rw [Fintype.card_sum] at slots
  have singles : Fintype.card (SingleSlot n d blocks (h*b)) ≤ (d^(n+1))^2*(blocks*(h*b)) := calc
    _ ≤ Fintype.card (Slot n d blocks (h*b)) := (Nat.le_add_left _ _).trans_eq slots.symm
    _ = _ := by simp [Slot,Label,pow_two]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ packetBound) singles

/-- With the template fixed, the complete declaration cap grows polynomially
in the alphabet and the number of padded blocks. -/
theorem declarationCap_poly {d blocks : ι → ℕ} (n b h s : ℕ)
    (symbols : Poly scale d) (padding : Poly scale blocks) :
    Poly scale (fun i => declarationCap n (d i) (blocks i) b h s) := by
  have z := (symbols.pow (n+1)).pow 2
  exact (((padding.mul z).mul (Poly.const (h*s))).add
    (z.mul (padding.mul (Poly.const (h*b))))).mono (fun _ => declarationCap_le ..)

/-- The native arena size for the header actually installed at the geometry
sentinel is bounded by polynomials in the public length parameters. -/
theorem geometryArena_poly (n b h K s : ℕ)
    (fresh profile gates outputs width word d blocks cells cables rows teams stride : ι → ℕ)
    (hf : Poly scale fresh) (hp : Poly scale profile) (hg : Poly scale gates)
    (ho : Poly scale outputs) (hw : Poly scale width) (hword : Poly scale word)
    (hd : Poly scale d) (hb : Poly scale blocks) (hc : Poly scale cells)
    (hwire : Poly scale cables) (hr : Poly scale rows) (ht : Poly scale teams)
    (hs : Poly scale stride) :
    Poly scale (fun i =>
      (⟨geometryInputs (fresh i) (profile i) (gates i) (outputs i) (width i) (word i)
          (d i) n (blocks i) b h s,n,b,h,K,s,cells i,cables i,rows i,teams i,stride i⟩ : Layout).stop) := by
  apply LengthBounds.arena
  refine ⟨?_,hd,Poly.const (n+1),hb,declarationCap_poly n b h s hd hb,hc,hwire,hr,ht,hs⟩
  have base := ((Poly.const 8).add ((Poly.const 4).mul hg)).add ((Poly.const 2).mul hp)
  have output := ho.mul (hw.add (Poly.const 1))
  have workspace := (base.add output).mul (hword.add (Poly.const 2))
  exact (hf.add workspace).mono (fun _ => GeometryAdvice.Allocation.stop_le ..)

/-- The hardware word occurring in the geometry allocation is itself a
polynomially bounded scalar for every fixed logarithmic power. -/
theorem scheduleWord_poly (order batch : ι → ℕ) (E : ℕ) :
    Poly (fun i => batch i*order i) (fun i => (TeamScales.logWidth (batch i) (order i))^E) := by
  apply Poly.pow
  refine ⟨2,fun i => ?_⟩
  change TeamScales.logWidth (batch i) (order i) ≤ (batch i*order i+2)^2
  rw [Shortening.PublicCapacity.public_logWidth]
  have le : Nat.clog 2 (2*order i*batch i) ≤ 2*order i*batch i :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    _ ≤ 2*order i*batch i := le
    _ = 2*(batch i*order i) := by ring
    _ ≤ (batch i*order i+2)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- Polynomially bounded words fit the selected logarithmic-power machine
simultaneously for every admissible instance of a sufficiently large length. -/
theorem Poly.eventually_word (order batch value : ι → ℕ) (E : ℕ)
    (space : Poly (fun i => batch i*order i) value) :
    ∃ N : ℕ, ∀ i, N ≤ order i → 1 ≤ batch i →
      value i < 2^((TeamScales.logWidth (batch i) (order i))^(E+2)) := by
  obtain ⟨e,he⟩ := space
  obtain ⟨N,word⟩ := Filter.eventually_atTop.mp (Diagonal.eventually_polynomial_words (2^e) e E)
  refine ⟨N,fun i orderLarge batchPos => ?_⟩
  have bound := Nat.pow_le_pow_left (show batch i*order i+2 ≤ 2*(batch i*order i+1) by omega) e
  rw [mul_pow] at bound
  exact ((he i).trans bound).trans_lt (word _ orderLarge _ batchPos)

/-- A single threshold works for every admissible geometric arena, including
multiple choices of geometry or batch at the same input length. -/
theorem eventually_geometry_word (order batch : ι → ℕ) (L : ι → Layout) (E : ℕ)
    (space : Poly (fun i => batch i*order i) (fun i => (L i).stop)) :
    ∃ N : ℕ, ∀ i, N ≤ order i → 1 ≤ batch i →
      (L i).stop < 2^((TeamScales.logWidth (batch i) (order i))^(E+2)) :=
  space.eventually_word order batch _ E

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCubeDeclarationRoom.lean
section

/-! # Capacity of the cube declaration on the calibrated physical layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- The public declaration bound, including its reserved singleton slots, is
at most a fixed multiple of the actual padded volume. -/
theorem declarationCap_le_padded (n d blocks b h s : ℕ) (pos : 0 < h*b) :
    declarationCap n d blocks b h s ≤ (h*s+1)*padded n d blocks (h*b) := by
  have room := RoutingISA.CubeArena.declarationCap_le n d blocks b h s
  have unweighted : blocks*(d^(n+1))^2 ≤ padded n d blocks (h*b) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos)
  calc
    _ ≤ _ := room
    _ ≤ padded n d blocks (h*b)*(h*s) + (d^(n+1))^2*(blocks*(h*b)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ unweighted) _
    _ = _ := by unfold padded; ring

end Cube.Physical

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- The uniform block rounding used by the physical packet embedding gives
a polynomial bound on all padded slots and room for every declaration code,
including the exclusive endpoint used by the native word decoder. -/
theorem JointSchedule.eventually_declaration_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        padded cube.pred symbols blocks (cube.h*cube.b) ≤ 5*(r*n+1)^2 ∧
          declarationCap cube.pred symbols blocks cube.b cube.h cube.width+1 < 2^b.physical.word n := by
  let C := (cube.h*cube.width+1)*5
  filter_upwards [b.eventually_placement cube 0,b.eventually_lengths 0,b.eventually_word_capacity (C+1) 2,
    eventually_ge_atTop 1] with n placement lengths words hn
  intro r R ξ symbols W budget blocks
  let Z := symbols^(cube.pred+1)
  let X := exterior ξ r n*R
  have room := placement.2.2.2.1
  change blocksFor (X:ℝ) (cube.h*cube.b) Z * (cube.h*cube.b) * Z^2 ≤ 5*X at room
  have mono : blocks ≤ blocksFor (X:ℝ) (cube.h*cube.b) Z := by
    apply blocksFor_mono
    simpa only [X,Nat.mul_comm R] using budget
  have pad : padded cube.pred symbols blocks (cube.h*cube.b) ≤ 5*X :=
    (Nat.mul_le_mul_right (Z^2) (Nat.mul_le_mul_right (cube.h*cube.b) mono)).trans room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have teams : R ≤ n := by
    have upper := lengths.teams.2.trans (Real.rpow_le_rpow_of_exponent_le one
      (by linarith only [s.alpha_small] : 2*(s.α:ℝ) ≤ 1))
    rw [Real.rpow_one] at upper
    exact_mod_cast upper
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have exp : 1-ξ ≤ 1 := by dsimp only [ξ]; linarith only [τpos]
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one exp)
    simpa [TeamScales.width] using upper
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n (stretch_one b.ρ n)).trans (Nat.le_succ _)
  have total : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left r lane).trans (Nat.le_succ _)) (teams.trans nn)
  have bits := pad.trans (Nat.mul_le_mul_left 5 total)
  have cap := (declarationCap_le_padded cube.pred symbols blocks cube.b cube.h cube.width cube.block_pos).trans
    (Nat.mul_le_mul_left _ bits)
  have cap' : declarationCap cube.pred symbols blocks cube.b cube.h cube.width ≤ C*(r*n+1)^2 := by
    simpa only [C,Nat.mul_assoc] using cap
  have positive : 1 ≤ (r*n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  refine ⟨bits,lt_of_le_of_lt ?_ words.2.2.1⟩
  simpa only [Nat.add_mul,Nat.one_mul] using Nat.add_le_add cap' positive

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACubeSelectedSize.lean
section

/-! # The actual padded cube dimensions in the arena word estimate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical

/-- A singleton comes from one ordered pair of labels and one padded bit.
Restricting to pairs which share a symbol can only reduce this cardinality. -/
theorem singleSlots_le (n d blocks bc : ℕ) : Fintype.card (SingleSlot n d blocks bc) ≤ padded n d blocks bc := by
  classical
  have sub := Fintype.card_subtype_le
    (fun p : Label (n+1) d × Label (n+1) d ↦ ¬∀ i, p.1 i ≠ p.2 i)
  have q := Nat.mul_le_mul_right (blocks*bc) sub
  simpa only [SingleSlot,Fintype.card_prod,Fintype.card_fin,Label,Fintype.card_fun,padded,pow_two,
    Nat.mul_comm (blocks*bc)] using q

/-- The declaration cap written in the physical header is bounded in terms
of the actual block count and label alphabet. -/
theorem declaration_le (n d blocks b h s : ℕ) :
    declarationCap n d blocks b h s ≤
      blocks*(d^(n+1))^2*(h*s) + blocks*(h*b)*(d^(n+1))^2 := by
  have count := packet_count n d blocks 1
  have p : Fintype.card (Packet n d blocks) ≤ blocks*(d^(n+1))^2 := by
    simpa only [padded,Nat.mul_one] using (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^n*1)).trans count
  exact Nat.add_le_add (Nat.mul_le_mul_right (h*s) p) (singleSlots_le n d blocks (h*b))

/-- The selected uniform block count is at most four times the integral
exterior-volume budget. This applies before the summand and profile are chosen. -/
theorem blocksFor_le_four (traffic bc Z : ℕ) :
    blocksFor (traffic:ℝ) bc Z ≤ 4*traffic := by
  unfold blocksFor
  apply Nat.ceil_le.mpr
  push_cast
  by_cases h : bc*Z^2=0
  · have zero : (bc:ℝ)*(Z:ℝ)^2=0 := by exact_mod_cast h
    rw [zero,div_zero]
    positivity
  · have pos : 0 < ((bc*Z^2:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_of_ne_zero h
    have one : 1 ≤ ((bc*Z^2:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_of_ne_zero h
    push_cast at pos one
    apply (div_le_iff₀ pos).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one (show 0 ≤ 4*(traffic:ℝ) by positivity)

variable {ι : Type*} {scale : ι → ℕ}

/-- The geometry allocator supplies the base; the selected square arrays,
declared cap and packet/singleton dimensions need no independent room oracle. -/
theorem selected_arena (base symbols traffic cells cables maxRows teams stride profile : ι → ℕ)
    (n b h K s : ℕ) (addr : Poly scale base) (d : Poly scale symbols) (V : Poly scale traffic)
    (cc : Poly scale cells) (ce : Poly scale cables) (cap : Poly scale maxRows)
    (R : Poly scale teams) (str : Poly scale stride) :
    let B := fun i ↦ blocksFor (traffic i : ℝ) (h*b) ((symbols i)^(n+1))
    let stat := fun i ↦ (⟨base i,symbols i,n+1,B i,profile i,declarationCap n (symbols i) (B i) b h s⟩ :
      CubeHeaderInstall.Inputs)
    Poly scale (fun i ↦ (⟨stat i,n,b,h,K,s,cells i,cables i,maxRows i,teams i,stride i⟩ : Layout).stop) := by
  intro B stat
  have hB : Poly scale B := ((Poly.const 4).mul V).mono (fun i ↦ blocksFor_le_four ..)
  have z := (d.pow (n+1)).pow 2
  have caps : Poly scale (fun i ↦ declarationCap n (symbols i) (B i) b h s) :=
    (((hB.mul z).mul (Poly.const (h*s))).add ((hB.mul (Poly.const (h*b))).mul z)).mono
      (fun i ↦ declaration_le ..)
  exact LengthBounds.arena stat cells cables maxRows teams stride
    ⟨addr,d,Poly.const _,hB,caps,cc,ce,cap,R,str⟩ n b h K s

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACubeSelectedRoom.lean
section

/-! # A uniform numerical room theorem for the selected native cube arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical Filter

/-- Source quantities available before selecting a terminal history. The two
rounded widths are computed by `selected` and never supplied independently. -/
structure Sizes where
  /-- End of the real geometry output. -/
  base : ℕ
  /-- Coordinate alphabet. -/
  symbols : ℕ
  /-- Complete exterior volume allowance, namely the number of teams times the exterior capacity. -/
  traffic : ℕ
  /-- Length-only final cell slots. -/
  cells : ℕ
  /-- Length-only final cable slots. -/
  cables : ℕ
  /-- Emitted literal and shared-row capacity. -/
  maxRows : ℕ
  /-- Actual number of teams. -/
  teams : ℕ
  /-- Host-bank stride. -/
  cellStride : ℕ
  /-- Length-only profile prefix. -/
  profile : ℕ

/-- The exact allocation with the paper's ceiling and its true declaration cap. -/
noncomputable def Sizes.selected (p : Sizes) (n b h K s : ℕ) : Layout :=
  let B := blocksFor (p.traffic:ℝ) (h*b) (p.symbols^(n+1))
  let H := (⟨p.base,p.symbols,n+1,B,p.profile,declarationCap n p.symbols B b h s⟩ :
    CubeHeaderInstall.Inputs)
  ⟨H,n,b,h,K,s,p.cells,p.cables,p.maxRows,p.teams,p.cellStride⟩

/-- A single upper envelope on the eight primitive size numbers of the allocation. -/
def Sizes.Le (p : Sizes) (z : ℕ) : Prop :=
  p.base≤z ∧ p.symbols≤z ∧ p.traffic≤z ∧ p.cells≤z ∧ p.cables≤z ∧ p.maxRows≤z ∧
    p.teams≤z ∧ p.cellStride≤z

/-- One exponent covers every eligible input, independently of the public
allocation, literal contents, team count and realized history. -/
theorem uniform_exponent (n b h K s : ℕ) : ∃ e : ℕ, ∀ (z : ℕ) (p : Sizes), p.Le z →
    (p.selected n b h K s).stop ≤ (z+2)^e := by
  let I := (z : ℕ) × {p : Sizes // p.Le z}
  let z : I → ℕ := Sigma.fst
  let p : I → Sizes := fun i ↦ i.2.val
  have bounded (f : Sizes → ℕ) (H : ∀ i : I, f (p i) ≤ z i) : Poly z (fun i ↦ f (p i)) :=
    ⟨1,fun i ↦ (H i).trans (by simp)⟩
  have real := selected_arena (fun i ↦ (p i).base) (fun i ↦ (p i).symbols) (fun i ↦ (p i).traffic)
    (fun i ↦ (p i).cells) (fun i ↦ (p i).cables) (fun i ↦ (p i).maxRows) (fun i ↦ (p i).teams)
    (fun i ↦ (p i).cellStride) (fun i ↦ (p i).profile) n b h K s
    (bounded _ fun i ↦ i.2.property.1) (bounded _ fun i ↦ i.2.property.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.2.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.2.2.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.2.2.2.2)
  obtain ⟨e,he⟩ := real
  exact ⟨e,fun U P hp ↦ he ⟨U,P,hp⟩⟩

/-- On the diagonal's positive batch sizes, any fixed polynomial envelope on
the true primitive quantities gives room for the whole concrete memory layout.
The cutoff precedes the batch length, public arrays and profile. -/
theorem eventually_selected_word (n b h K s B D E : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ (r : ℕ) (p : Sizes), 1≤r → p.Le (B*(r*t+1)^D) →
      (p.selected n b h K s).stop < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := uniform_exponent n b h K s
  filter_upwards [Diagonal.eventually_polynomial_words ((B+2)^e) (D*e) E] with t word
  intro r p hr hp
  let X := (r*t+1)^D
  have pos : 1≤X := Nat.one_le_pow _ _ (by omega)
  have extra : B*X+2≤(B+2)*X := by rw [Nat.add_mul]; omega
  have up := (he _ p hp).trans (Nat.pow_le_pow_left extra e)
  rw [mul_pow] at up
  exact up.trans_lt (by simpa only [X,← pow_mul] using word r hr)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointReader.lean
section

/-! # The field chart, native reader and startup arena for the chosen schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP BurstRAM TeamScales TeamContraction.ProcessorSlots Filter
open scoped Classical

universe u v

variable {D m : ℕ} [NeZero D] {F : Type v} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- A single advice polynomial for all later ground fields, at the actual
number of teams, candidate size, batch and occurrence width. It covers all
the public words. Every fixed polynomial in the ceiling fits the batch. -/
theorem JointSchedule.reader_inputs (b : JointSchedule s E d Q A B j)
    {ι : Type} [Fintype ι] (aux : ι → F) (q : ℕ) [CharP F q] :
    ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
    (∀ C k : ℕ, ∀ᶠ n : ℕ in atTop, C*(f (adviceScale b.σ b.ρ n)+1)^k < stretch b.ρ n) ∧
    ∀ᶠ n : ℕ in atTop,
      let T := f (adviceScale b.σ b.ρ n)
      b.physical.word n ≤ T ∧ b.physical.tally n ≤ T ∧
      ∀ k, k+1 = n → ∀ ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)),
      ∀ (K : Type u) [Field K] [CharP K q],
        BorderApprox (k+1) (stretch b.σ n) (map (Int.castRingHom K) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k (stretch b.σ n) ord) (chart : AdvisedBranch R),
          ReaderInputs chart (b.physical.teamsPred n+1) (stretch b.ρ n) (b.physical.multBits n) T := by
  let amount n := b.physical.teamsPred n+1+b.physical.multBits n+b.physical.tally n+b.physical.word n
  obtain ⟨W,x,resource⟩ := b.physical.resources
  obtain ⟨f,hf,room,charts⟩ := eventually_reader_inputs.{u,v} q G aux b.sigma_pos b.sigma_rho amount resource
  refine ⟨f,hf,room,?_⟩
  filter_upwards [charts] with n hn
  obtain ⟨cap,supply⟩ := hn
  dsimp only [amount] at cap
  refine ⟨by omega,by omega,?_⟩
  intro k hk ord K fk char small
  exact supply k hk _ le_rfl _ (by dsimp only [amount]; omega) _ (by dsimp only [amount]; omega) ord K small

variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4000 in
/-- A length threshold precedes every actual finite-field chart and its
chosen reader. Its encoded star and program, scalar staging clock, subtotals,
and workspace fit on the same sequence as the rounded shortening and parse. -/
theorem JointSchedule.eventually_reader_room (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k factor cut : ℕ)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n+1
      LengthBudget b cut n ∧
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k →
        (∀ base entry row col totals : ℕ, ∀ ext : Fin 81 → Word W,
          let packet := reader.nativePacket base entry row col totals ext
          factor*(packet.bits.length+jointBudget packet.bits.length W+reader.charge+1+
            R*((pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ ι))*H.tally n)) < r) ∧
        ∀ (L : Routing.WireLayout R r (TeamScales.link ((s.τ:ℝ)/5) R n)) (depth : ℕ),
          0 < L.header → SiteGeometry P lib s.α ((s.τ:ℝ)/5) r n (H.teamsPred n) W depth →
          let arena := reader.startupArena (n := n) P lib (siteFree P lib s.α r W n)
            (TeamScales.link ((s.τ:ℝ)/5) R n) L.header
          reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hx : 0 < (s.τ:ℝ)/5 := by positivity
  have hxa : (s.τ:ℝ)/5 ≤ (s.α:ℝ) := by linarith [s.tau_small]
  filter_upwards [b.eventually_lengths cut,b.eventually_word_capacity 1 1,
    b.physical.eventually_nativePackets (G := G) (aux := aux) (q := q) f hf c k factor,
    b.physical.eventually_chosenArena (G := G) (aux := aux) (q := q) f hf c k hx hxa P lib]
    with n hn word packet arena
  refine ⟨hn,?_⟩
  intro l size ord common chart prime alg reader charge
  refine ⟨packet chart reader charge,?_⟩
  intro L depth hdr geo
  exact arena chart reader charge L depth hdr geo word.1

set_option maxRecDepth 4000 in
/-- The selected reader's exact bit count and startup arena also fit for any
fixed physical program table, in particular the timed private interpreter.
Its literal length includes that table's actual encoded prefix. -/
theorem JointSchedule.eventually_physical_arena (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g)
    (physical : UniversalMachine.Program) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let W := b.physical.word n
      let R := b.physical.teamsPred n+1
      let link := b.physical.link n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) (b.physical.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ header ≤ r*link,
        let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
        let arena : StartupArena := ⟨R,r,TeamContraction.entryLiteral physical (W+1) n
          (prefixCapacity r 32 64 W n+1+free),link,header,reader.packetBitCount⟩
        reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hx : 0 < (s.τ:ℝ)/5 := by positivity
  have hxa : (s.τ:ℝ)/5 ≤ (s.α:ℝ) := by linarith [s.tau_small]
  filter_upwards [b.physical.eventually_nativePackets (G := G) (aux := aux) (q := q) f hf c k 1,
    (b.program.table P lib physical).stretched b.rho_omega.le,b.eventually_word_capacity 1 1,
    b.eventually_lengths 0,StartupArena.eventually_fits hx hxa,eventually_ge_atTop 1]
    with n pkt tables words sizes alloc hn
  intro r T W R link l size ord common chart prime alg reader charge header hheader free arena
  have geo := tables (b.physical.teamsPred n)
  have hfree : arena.literal = literal s.α n := geo.literalSize
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have hp := pkt chart reader charge 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at hp
  rw [one_mul,reader.packetAt_length] at hp
  have copied : reader.packetBitCount ≤ r := by omega
  have big := sizes.teams.1
  have pos : 1 ≤ block ((s.τ:ℝ)/5) n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (show 0 ≤ 1-(s.τ:ℝ)/5/3 by linarith [s.tau_small,s.alpha_small])
  have hlink : link = TeamScales.link ((s.τ:ℝ)/5) R n := by
    dsimp [link,R]
    rw [(b.sizes hn).1]
    rfl
  have hfit := alloc r R header reader.packetBitCount W (stretch_one ..) big
    (hlink ▸ hheader) (copied.trans (Nat.le_mul_of_pos_right _ pos)) words.1
  have eq : arena = (⟨R,r,literal s.α n,TeamScales.link ((s.τ:ℝ)/5) R n,
      header,reader.packetBitCount⟩ : StartupArena) := by
    change (⟨R,r,arena.literal,link,header,reader.packetBitCount⟩ : StartupArena) = _
    rw [hfree,hlink]
  exact ⟨copied,eq.symm ▸ hfit⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPhysicalRoomReader.lean
section

/-! # The final reader and the unary source roster on the selected schedule

The selected board has one physical query bit per pin or subtotal digit and
one free input per finite-field guess. The packet bound also charges the
entire rectangular subtotal roster across all teams. This supplies a
length-only bound on all unary source slots even before choosing any path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueEntryInput ResidueRates ResiduePins DiagonalResidueRAM
open VPVNP VPVNP.BurstRAM TeamScales TeamContraction.ProcessorSlots Filter
open scoped Classical

variable {F : Type*} [Field F] {D m : ℕ} {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q l size : ℕ}
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G aux q l size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]

variable {R r W pin : ℕ}

local notation "par" => pairedTableParameters (l+1) size
local notation "labels" => Fintype.card (G.Entry ⊕ ι)
local notation "query" => Board.Physical par pin W (G.Entry ⊕ ι)
local notation "guesses" reader => Guess (Fin par) (ChosenReader.gridRank reader)
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p)


/-- The combined physical input, private guess, gate and machine word counts
are bounded by the charge of this particular chosen board circuit. -/
theorem ChosenReader.dimensions_le_charge (reader : ChosenReader chart R r W W W pin) :
    Fintype.card query + Fintype.card (guesses reader) + reader.gates + W ≤ reader.charge := by
  let x : ReaderSizes := ⟨par,adviceGateBudget (2*(l+1)) l size,labels,W,pin,W,
    Module.finrank (ZMod common.p) chart.E,reader.gridRank,W,common.p,common.p^reader.power,
    chart.pinRadius R r,(common.p^reader.power-1)*chart.degreeSum,reader.gridCard⟩
  have u : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have v : Fintype.card (guesses reader) = x.guessBits := by
    simp [ReaderSizes.guessBits,ResidueEntryBudget.guessWidth,x]
  rw [u,v]
  change x.publicBits+x.guessBits+reader.gates+x.word ≤ x.stagedCharge reader.gates
  have square := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+reader.gates+x.word+1)
  dsimp only [ReaderSizes.stagedCharge]
  omega

/-- Bounds for the source records, actual scalar RAM dimensions and circuit
literal, expressed in one scale used by the signed arena. -/
structure ChosenReader.PhysicalRoom (reader : ChosenReader chart (R+1) r W W W pin) (ceiling : ℕ) : Prop where
  parameters : par ≤ ceiling
  gadgets : labels ≤ ceiling
  word : W ≤ ceiling
  queryBits : Fintype.card query ≤ ceiling
  choiceBits : Fintype.card (guesses reader) ≤ ceiling
  gates : reader.gates ≤ ceiling
  pinBits : (par+2)*pin ≤ ceiling
  packet : reader.packetBitCount ≤ ceiling
  exponentWidth : Nat.clog 2 (r*(2*l+1)+1) ≤ W
  powerSlots : (R+1)*(par*Nat.clog 2 (r*(2*l+1)+1)) ≤ ceiling

/-- The finite type of weighted occurrences is the real batch, parameter
and binary-digit product counted in the source roster. -/
theorem ChosenReader.PhysicalRoom.power_card {reader : ChosenReader chart (R+1) r W W W pin} {C : ℕ}
    (room : reader.PhysicalRoom C) :
    Fintype.card (CellEntries.PowerSlot (Fin (R+1)) (Fin par) (Nat.clog 2 (r*(2*l+1)+1))) ≤ C := by
  simpa only [CellEntries.PowerSlot,Fintype.card_prod,Fintype.card_fin] using room.powerSlots

variable [NeZero D] {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
    {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single length threshold gives the final signed allocator its linear
ceiling, uniformly before the field chart, scalar circuit, word operands,
and assigned term are chosen. The startup packet and the whole unary roster
in fact each fit within the batch itself. -/
theorem JointSchedule.eventually_reader_physical_room (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n = l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r W W W (T+6)),
        reader.charge ≤ c*(T+1)^k →
          reader.PhysicalRoom (r*n+1) ∧ reader.packetBitCount < r ∧
          R*(pairedTableParameters (l+1) size*Nat.clog 2 (r*(2*l+1)+1)) < r := by
  filter_upwards [b.physical.eventually_nativePackets (G:=G) (aux:=aux) (q:=q) f hf c k 1,
    b.eventually_word_capacity 1 1] with n packets words
  intro l eqn
  subst n
  intro r R W T size ord common chart prime alg reader bound
  let h := pairedTableParameters (l+1) size
  let u := Fintype.card (Board.Physical h (T+6) W (G.Entry ⊕ ι))
  let width := Nat.clog 2 (r*(2*l+1)+1)
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have paid := packets chart reader bound 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+reader.charge+1+R*((h+labels)*W)) < r at paid
  rw [one_mul,reader.packetAt_length] at paid
  have costs := reader.dimensions_le_charge
  have hr := stretch_one b.ρ (l+1)
  have rn : r ≤ r*(l+1)+1 := (Nat.le_mul_of_pos_right r (Nat.succ_pos l)).trans (Nat.le_succ _)
  have wpos : 0 < W := by
    have cap : 1*(r*(l+1)+1)^1 < 2^W := words.2.2.1
    by_contra! bad
    rw [show W=0 by omega] at cap
    simp at cap
  have hw : width ≤ W := by
    apply LE.le.trans _ words.1
    rw [Shortening.PublicCapacity.public_logWidth]
    apply Nat.clog_mono_right
    change r*(2*l+1)+1 ≤ 2*(l+1)*r
    have pos : 1 ≤ r := hr
    nlinarith only [pos]
  have rect : R*(h*width) ≤ R*((h+labels)*W) :=
    Nat.mul_le_mul_left R (Nat.mul_le_mul (Nat.le_add_right ..) hw)
  have slots : R*(h*width) < r := by omega
  have us : u = 2*((h+2)*(T+6))+(h+labels)*W := by simp [u]
  have dims : h+labels ≤ u := (Nat.le_mul_of_pos_right _ wpos).trans (us ▸ Nat.le_add_left ..)
  change u + _ + reader.gates + W ≤ reader.charge at costs
  refine ⟨⟨?_,?_,?_,show u ≤ _ by omega,?_,?_,show (h+2)*(T+6) ≤ _ by omega,?_,hw,slots.le.trans rn⟩,?_,slots⟩
  all_goals omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedProfileClock.lean
section

/-! # The chosen reader and the reserved geometry circuit on the same team clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots RoutingISA
open PackedHistoryCircuit.Normalized
open scoped Classical

universe u
variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

private theorem eventually_exterior_ticks {ξ : ℝ} (positive : 0 < ξ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, factor*exterior ξ r n ≤ ticks ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1-ξ < 1-ξ/2 by linarith) factor] with n bound
  intro r
  apply Nat.le_floor
  have low := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1-ξ))
  change ((width n (1-ξ)):ℝ) ≤ _ at low
  simp only [exterior,Nat.cast_mul]
  calc
    _ = (r:ℝ)*((factor:ℝ)*(width n (1-ξ):ℝ)) := by ring
    _ ≤ (r:ℝ)*((factor:ℝ)*(n:ℝ)^(1-ξ)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg r)

/-- Any fixed share of the team clock pays for the real signed reader boot,
all broadcast comparisons, the full team pin scan and the geometry interpreter.
The measured geometry time includes the reserved, physically lowered gates. -/
theorem JointSchedule.eventually_signed_profile_clock (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv) (c k factor : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n+1
      let T := adv (adviceScale b.σ b.ρ n)
      let ξ := (s.τ:ℝ)/5
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) (b.physical.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k →
        ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame geometry : ℕ), f.Fits W frame →
          f.processors = r → f.teams = R → f.link = link ξ R n →
          geometry ≤ r*width n (95/100:ℝ) →
          let p := reader.packetAt loc
          factor*(jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*literal s.α n)+1)+geometry)) ≤
            ticks ξ r n := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have gap : (s.τ:ℝ)/5 < (s.α:ℝ)/3 := by linarith [s.tau_small]
  filter_upwards [b.physical.eventually_nativePackets (G := e) (aux := aux) (q := q) adv poly c k 1,
    eventually_literals_le gap 17,eventually_exterior_ticks (show 0 < (s.τ:ℝ)/5 by positivity) (500*factor),
    eventually_ge_atTop 1] with n packets lits time hn
  intro r W R T ξ l size ord common chart _ _ reader charge loc f frame geometry fit procs teams peer geo p
  have jp := packets chart reader charge loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*(p.bits.length+jointBudget p.bits.length W+_+1+_) < r at jp
  have read := f.readTicks_le_exterior fit ξ n (teams ▸ peer)
  rw [procs,teams] at read
  have positive : 0 < link ξ R n := peer ▸ fit.width
  have count : R ≤ width n (1-ξ) := (Nat.div_pos_iff.mp positive).2
  have hr : 1 ≤ r := stretch_one ..
  have xr : r ≤ exterior ξ r n := Nat.le_mul_of_pos_right _ (by have : 1 ≤ R := Nat.succ_pos _; omega)
  have xt : R ≤ exterior ξ r n := count.trans (Nat.le_mul_of_pos_left _ hr)
  have once : 17*(r*literal s.α n) ≤ exterior ξ r n := by rw [← Nat.mul_assoc]; exact lits r
  have wg : width n (95/100:ℝ) ≤ width n (1-ξ) := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (by dsimp only [ξ]; linarith [s.tau_small,s.alpha_small]))
  have gc : geometry ≤ exterior ξ r n := geo.trans (Nat.mul_le_mul_left r wg)
  have fixed : pinSetup.slots ≤ 100 := by decide
  have bound : jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*literal s.α n)+1)+geometry)
      ≤ 500*exterior ξ r n := by omega
  calc
    _ ≤ factor*(500*exterior ξ r n) := Nat.mul_le_mul_left factor bound
    _ = (500*factor)*exterior ξ r n := by ring
    _ ≤ _ := time r

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeTimedArenaSchedule.lean
section

/-! # The selected residue reader's two native modes on the calibrated schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots
open Branch Crossing MvPolynomial RoutingISA RoutingISA.Evaluator TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}
variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4500 in
/-- On the true joint length sequence, the selected residue reader's packet and
the ordinary scalar bank fit on every team. Its sewn contraction therefore has
exactly the reference and positive evaluator terms, simultaneously for every chart,
placement of the remaining evaluator fields, private site descriptions and live pin. -/
theorem JointSchedule.eventually_chosen_packet_modes (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {Qstate Γ : Type} [Fintype Qstate] {μ g : ℕ} (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Qstate Γ μ g) (mark : Fin 8 → Γ) (distinct : ∀ i, (lib i).alphabet.blank ≠ mark i) :
    let P := (withStartup eval).program
    let physical := TimedProcessor.machine P lib mark
    let ξ := (s.τ:ℝ)/5
    ∀ᶠ t : ℕ in atTop, let n := t+1
      let r := stretch b.ρ n
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n
      let T := f (adviceScale b.σ b.ρ n)
      let e := Wires.sortExponent (block ξ n)
      ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
        let free := freeWidth physical s.α 32 64 r W n
        let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
        ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
          AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount
            (fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))) := by
  intro P physical ξ
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < ξ := by dsimp [ξ]; positivity
  have small : ξ ≤ 1 := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  have eta : 2*(s.α:ℝ) ≤ 1-ξ := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  filter_upwards [eventually_modes_of_geometry positive small eta eval he lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually ((b.program.table P lib physical).stretched b.rho_omega.le),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_lengths 0),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_physical_arena (G:=G) (aux:=aux) (q:=q) f hf c k P lib physical)]
    with t modes tables sizes room
  intro n r H W R T e
  have hn : 1 ≤ n := Nat.succ_pos t
  have teamBound : R+1 ≤ width n (2*(s.α:ℝ)) := Nat.le_floor sizes.teams.2
  have linkEq : H.link n = link ξ (R+1) n := by
    dsimp only [H,R,ξ]
    rw [(b.sizes hn).1]
    rfl
  have geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e := tables R
  have identity := modes s.α R r W e (stretch_one ..) teamBound geo
  refine ⟨geo,?_⟩
  intro l size ord common chart prime alg reader charge L hdr free arena valuation entry totals extension
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have hcap : L.header ≤ r*H.link n := by have := L.fits edge; omega
  obtain ⟨copies,_,ceiling⟩ := room chart reader charge L.header hcap
  have allocated : arena.next+r*n < 2^W := by
    dsimp only [arena,programArena]
    rw [←linkEq]
    exact ceiling
  exact identity.allocated eval lib mark geo L.header reader.packetBitCount _
    three hdr (linkEq ▸ hcap) (fun u => (reader.packetAt_length _).le) copies
    ((Nat.le_add_right arena.next (r*n)).trans_lt allocated)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedResourceRate.lean
section

/-!
# Actual one-copy resource scales for a private verifier grid

The common congestion width covers each input interval and bounds the fine
site capacity. On the rounded initial cover, its magnitude is the per-site
verifier volume times the cubic word-length routing cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- The width installed on every directed neighbor channel of the wired grid. -/
noncomputable def seedChannelWidth (n r q depth : ℕ) :=
  cableWidth (Fin q → Deck (depth+2)) (endpointBudget (r*n) (batchVolume n r) (GridHosts.tileCount q depth))
    (q*(1+3*depth^3))

/-- Both fine-site occupancy terms and the true grouped input width fit in
the actual common channel budget. -/
theorem seed_capacity_le (n r q depth : ℕ) :
    GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
    seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  let V := GridHosts.tileCount q depth
  let g := blockWidth (r*n) V
  let s := blockWidth (batchVolume n r) V
  let h := q*(1+3*depth^3)
  have hs : g+s ≤ 8*(3*(g+s))*(h+1) := by nlinarith
  change g ≤ 8*(3*(g+s))*(h+1)+Nat.clog 2 V ∧
    g+s+(8*(3*(g+s))*(h+1)+Nat.clog 2 V) ≤ 2*(8*(3*(g+s))*(h+1)+Nat.clog 2 V)
  omega

/-- The explicit ParseBatch verifier volume obeys the paper's input budget
uniformly over processor counts in the stated subexponential range. -/
theorem eventually_batch_volume {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      (batchVolume n r : ℝ) ≤ volume τ r n := by
  obtain ⟨ω,hω,hpoly⟩ := exists_polylog_budget 3 (show 0 < τ/40 by positivity)
  refine ⟨ω,hω,?_⟩
  filter_upwards [hpoly,eventually_rpow_gap (show τ/40 < τ/20 by linarith) (180000000*64),
    eventually_ge_atTop 1] with n hp hc hn
  intro r hr hmax
  let L := logWidth r n
  have hlen : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have hL : 1 ≤ L := hlen ▸ ((by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith : 2 ≤ 2*n*r)))
  have hlog : Nat.clog 2 (2*n*r)+3 ≤ 4*L := by omega
  have hcube : (((Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ 64*(L:ℝ)^3 := by
    have h := Nat.pow_le_pow_left hlog 3
    rw [mul_pow] at h
    exact_mod_cast h
  have hterm : 180000000*((Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤ (n:ℝ)^(τ/20) := by
    calc
      _ ≤ (180000000*64:ℝ)*(L:ℝ)^3 := by linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hp r hr hmax) (by positivity)).trans hc
  unfold batchVolume volume
  push_cast
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [Real.rpow_add hn',Real.rpow_one]
  convert! mul_le_mul_of_nonneg_left hterm (show 0 ≤ (r:ℝ)*n by positivity) using 1 <;> push_cast <;> ring

private theorem site_count (q depth : ℕ) : sites (Fin q) (depth+1) = GridHosts.tileCount q depth := by
  unfold sites GridHosts.tileCount
  simp only [← Nat.card_eq_fintype_card]

set_option maxHeartbeats 1500000 in
/-- The actual fixed channel width on the chosen initial cover. The level and
both rounding operations are preserved. The constant is uniform in n and r. -/
theorem seedChannelWidth_le {q n r depth : ℕ} [NeZero q] {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ht : 0 ≤ τ)
    (small : (GridHosts.tileCount q depth : ℝ) ≤ r*(n : ℝ)^(9/10:ℝ))
    (large : (r : ℝ)*(n : ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q depth)
    (volumeBound : (batchVolume n r : ℝ) ≤ volume τ r n) :
    (seedChannelWidth n r q depth : ℝ) ≤
      ((96*(4*q+1)+1 : ℝ)*factor (Fin q)) * (n:ℝ)^(1/10+τ/20) * (logWidth r n : ℝ)^3 := by
  let V := GridHosts.tileCount q depth
  let H := seedChannelWidth n r q depth
  let L := (logWidth r n : ℝ)
  let A := (96*(4*q+1)+1 : ℝ)
  let B := (factor (Fin q) : ℝ)
  have hV : (sites (Fin q) (depth+1) : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by rw [site_count]; exact small
  have hraw := grid_width_budget (Fin q) (q := q) (d := depth) hn hr ht hV volumeBound
  dsimp only at hraw
  rw [site_count] at hraw
  have hraw' : (V:ℝ)*H ≤ A*volume τ r n*L^3 := by
    simpa only [V,H,A,L,seedChannelWidth,GridPlacement.cableWidth,← Nat.card_eq_fintype_card] using hraw
  have hB : 0 < B := by
    change 0 < (factor (Fin q) : ℝ)
    exact_mod_cast (Nat.zero_lt_of_lt (one_lt_factor (Fin q)))
  have hv : (r:ℝ)*(n:ℝ)^(9/10:ℝ) ≤ V*B := (div_lt_iff₀ hB).mp large |>.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hp : 0 < (r:ℝ)*(n:ℝ)^(9/10:ℝ) := mul_pos hr' (Real.rpow_pos_of_pos hn' _)
  apply (le_of_mul_le_mul_left _ hp)
  calc
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)*H ≤ (V*B)*H := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
    _ = B*((V:ℝ)*H) := by ring
    _ ≤ B*(A*volume τ r n*L^3) := mul_le_mul_of_nonneg_left hraw' hB.le
    _ = (r:ℝ)*(n:ℝ)^(9/10:ℝ)*(A*B*(n:ℝ)^(1/10+τ/20)*L^3) := by
      rw [volume,show (1:ℝ)+τ/20 = 9/10+(1/10+τ/20) by ring,Real.rpow_add hn']; ring

/-- Eventual one-copy capacities for the level actually selected from the
initial scale, with no choices depending on the private witness. -/
theorem eventually_seed_capacity (q : ℕ) [NeZero q] {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      (seedChannelWidth n r q depth : ℝ) ≤
        ((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^3 ∧
      GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
      seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  obtain ⟨ω,hω,hbatch⟩ := eventually_batch_volume ht
  refine ⟨ω,hω,?_⟩
  filter_upwards [hbatch,eventually_rpow_gap (show (0:ℝ)<9/10 by norm_num) (sites (Fin q) 1),
    eventually_ge_atTop 1] with n hB hcover hn
  intro r hr hmax depth hd
  have hR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hcover' : (sites (Fin q) 1 : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using hcover : (sites (Fin q) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hR)
  have h := initial_sites (Fin q) hcover'
  rw [← hd,site_count] at h
  exact ⟨seedChannelWidth_le hn hr ht.le h.2 h.1 (hB r hr hmax),seed_capacity_le ..⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedFlatValue.lean
section

/-! # Retaining the final site programs at flat copy-and-port labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Adaptive

variable {k D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {R : Type*} (b : ℕ)
    [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R) (rows : p.layout.Edge ↪ Fin M)
    (portID : Port k P b ↪ Fin np) (v : p.layout.Site)

private abbrev L := (flattenPack b p).layout

private theorem flatWireOrd (c : Incident p.layout v) (j : Fin (p.layout.width c.val)) :
    sourceOrder (L b p) rows (Flat.portRows b portID) v (.inl ⟨c,j⟩) =
      Fin.cast (Flat.incoming_eq b p v).symm (sourceOrder p.layout rows portID v (.inl ⟨c,j⟩)) := by
  apply Fin.ext
  exact (wireOrdinal (L b p) _ _ _ c j).trans
    ((congrArg (·+j.val) (Flat.wireStart_eq b p rows portID v c)).trans (wireOrdinal p.layout _ _ _ c j).symm)

private theorem flatPortOrd (u : Attached p.layout v) (j : Fin (width bits k b u.val)) :
    sourceOrder (L b p) rows (Flat.portRows b portID) v (.inr ⟨Flat.attached b p v u,Fin.cast (width_portEquiv bits k b u.val) j⟩) =
      Fin.cast (Flat.incoming_eq b p v).symm (sourceOrder p.layout rows portID v (.inr ⟨u,j⟩)) := by
  apply Fin.ext
  exact (portOrdinal (L b p) _ _ _ (Flat.attached b p v u) _).trans
    ((congrArg (·+j.val) (Flat.portStart_eq b p rows portID v u)).trans (portOrdinal p.layout _ _ _ u j).symm)

/-- The final port relabeling reads the full nested input vector, including every exterior lane. -/
theorem flat_inputWords (z : ∀ c : Incident p.layout v, Fin (p.layout.width c.val) → Bool)
    (x : ∀ u : Attached (L b p) v, Fin (bits u.val.2) → Bool) (j : Fin (incoming p.layout v)) :
    inputWords (L b p) rows (Flat.portRows b portID) v z x (Fin.cast (Flat.incoming_eq b p v).symm j) =
      inputWords p.layout rows portID v z (fun u t => x (Flat.attached b p v u) (Fin.cast (width_portEquiv bits k b u.val) t)) j := by
  obtain ⟨t,rfl⟩ := (sourceOrder p.layout rows portID v).surjective j
  rcases t with ⟨c,j⟩ | ⟨u,j⟩
  · rw [←flatWireOrd]
    exact (inputWords_wire (L b p) _ _ _ z x c j).trans (inputWords_wire p.layout rows portID v z _ c j).symm
  · rw [←flatPortOrd]
    exact (inputWords_port (L b p) _ _ _ z x _ _).trans (inputWords_port p.layout rows portID v z
      (fun u t => x (Flat.attached b p v u) (Fin.cast (width_portEquiv bits k b u.val) t)) u j).symm

/-- The last epoch's program realizes its table on the actual flat copy ports. -/
theorem Site.Models.flattenPack [AddCommMonoid R] (s : Site) (hsize : s.incoming = Inherited.incoming p.layout v)
    (weight : List (Bool × Option ℕ) → R) (models : s.Models p.layout rows portID v hsize weight p.table) :
    let flat := Adaptive.flattenPack b p
    s.Models flat.layout rows (Flat.portRows b portID) v
      (hsize.trans (Flat.incoming_eq b p v).symm) weight flat.table := by
  dsimp only
  intro z x
  have hbits (j : Fin s.incoming) := flat_inputWords b p rows portID v z x (Fin.cast hsize j)
  exact (congrArg (s.value weight) (funext hbits)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
