-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.TransmissionChosenPacket
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.CoverLorentzFrames
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.RoutingISATableProof
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.GeometryOutputPrefix

-- OAI/Computability/BorderVNP/DiagonalSchedulePrivateBudget.lean
section

/-! # The complete private cell evaluation within the common machine window

The input contains the original table directory and exterior assignment. Its
measured native execution fits the two physical limits and sums to the true
cell weight. The same choice of batch exponent admits the field installations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales CellSparse RoutingISA CompactMachine
open scoped BigOperators
universe u

/-- The complete finite typed cell driver at this batch and processor length,
from original-format and scalar-width bounds on the supplied directory. -/
def PrivateCellBudgetAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w U : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
    ∀ c : CellInput, c.external.length ≤ E → c.directory.StaticBounds A M →
    c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
    c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass c.directory ≤ A*(M+1)^2 → Packet.RawFields c.directory c.privateWires U →
    U.size+1 ≤ B*(logWidth r n+1)^j → (∀ rec ∈ c.directory.records, (Packet.record rec).length ≤ H) →
    (∀ fs ∈ c.directory.boxes, ∀ f ∈ fs, f.TableBound T) →
    (∀ bs ∈ c.directory.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) → c.directory.ProfileWidths →
    (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ width n (1/2) ∧
    TypedBatch.cellClock w c ≤ n^25 ∧
      ∑ o ∈ choices TypedBatch.cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
        o.2.value = c.weight

/-- Choose the batch exponent once for all four machine bounds and the real
signed private cell contraction. Only the fixed input-format constants precede it. -/
theorem exists_machineBudget_with_private {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω ∧
      AdmissibleRange ω (PrivateCellBudgetAt A T B j H R k) := by
  obtain ⟨v,hv,machine⟩ := exists_machineBudget.{u} hα ha hτ ht E d A B j
  obtain ⟨w,hw,privateCell⟩ := TypedBatch.eventually_private_cell A T B j H R k
  have cell : AdmissibleRange w (PrivateCellBudgetAt A T B j H R k) := by
    filter_upwards [privateCell] with n check
    intro r hr room M E' word U hm he hword hlen
    exact check r M E' word U hr room hm he hword hlen
  exact ⟨min v w,lt_min hv hw,machine.shrink (min_le_left ..),cell.shrink (min_le_right ..)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPhysicalSchedule.lean
section

/-! # The fixed cube, calibrated epochs and physical program on one stretch schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized TeamScales VPVNP.BurstRAM

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- Fix the prime-field cube, calibrated shortening and rational exponents.
The later integer overheads may depend on that calibration. All processor and
circuit exponents are fixed before any length, finite branch field or program
input is supplied. The selected schedule uses word power at least two. -/
theorem exists_physical_schedule (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule e, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) ∧
    ∀ extra : ℕ, ∃ s : EpochScales S (cube.pred+1) extra,
    ∀ E d Q A T B j H R k : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{u} s (E+1) d Q A B j, b.ω ≤ limit ∧
      AdmissibleRange b.ω (PrivateCellBudgetAt A T B j H R k) ∧
      ∀ cut : ℕ, ∀ᶠ n : ℕ in atTop,
        LengthBudget b cut n ∧ PrivateCellBudgetAt A T B j H R k n (stretch b.ρ n) := by
  obtain ⟨cube,hc⟩ := exists_fixedCube K minimum
  obtain ⟨S,run⟩ := exists_enriched_executions.{v} e hm
  refine ⟨cube,hc,S,run,?_⟩
  intro extra
  obtain ⟨s⟩ := exists_epochScales S (cube.pred+1) extra (by omega)
  refine ⟨s,?_⟩
  intro E d Q A T B j H R k limit hlimit
  obtain ⟨v,hv,_,cell⟩ := exists_machineBudget_with_private.{u}
    (by exact_mod_cast s.alpha_pos) s.alpha_small (by exact_mod_cast s.tau_pos) s.tau_small
    (E+1) d A T B j H R k
  obtain ⟨b,hb⟩ := exists_jointSchedule.{u} s (by omega) (E+1) d Q A B j (lt_min hlimit hv)
  have fit := cell.shrink (hb.trans (min_le_right ..))
  exact ⟨b,hb.trans (min_le_left ..),fit,fun cut => (b.eventually_lengths cut).and (fit.stretched b.rho_omega.le)⟩

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The actual frame, record caps, program's complete routing clock, serialized
geometry, sorter lanes and validator fit at one length. The program and costs
precede the common threshold. The tested descriptor, private input and the
counts of its execution may vary afterward. -/
theorem JointSchedule.eventually_runs (b : JointSchedule.{u} s E d Q A B j) (cut c : ℕ)
    (P₁ P₂ : ℝ) (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      LengthBudget b cut n ∧
      historyWorkAt S.fanIn S.rounds d Q s.α s.τ (epochGrowth S extra) P₁ n r ∧
      sewnWorkAt s.α s.τ (epochGrowth S extra) P₁ d n r ∧
      evaluatorWorkAt a d (epochCopies S) s.α s.τ P₁ P₂ n r ∧
      jointGeometryAt P lib E d (epochCopies S) s.α s.τ P₁ P₂ n r ∧
      c*TeamContraction.Wires.innerWidth r 64 w
        (TeamContraction.Wires.sortExponent (block ((s.τ:ℝ)/5) n)) (w+1) ≤ n :=
  (b.eventually_lengths cut).and (((b.publicWork.history P₁ h₁).stretched b.rho_omega.le).and
    (((b.publicWork.sewn P₁ h₁).stretched b.rho_omega.le).and
      (((b.publicWork.evaluator P₁ P₂ h₁ h₂).stretched b.rho_omega.le).and
        (((b.geometry P₁ P₂ h₁ h₂ P lib).stretched b.rho_omega.le).and
          ((b.machine.ports c).stretched b.rho_omega.le)))))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionChosenStartup.lean
section

/-! # The chosen finite-branch reader in the real signed site and its RAM startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins

/-- All local addresses of a chosen reader installation. The row and column addresses
are the actual substituted and live pin arrays; totals is the real summed exponent bank. -/
structure ReaderPlacement (w : ℕ) where
  /-- Beginning of the shared gate valuation bank. -/
  valuation : ℕ
  /-- Destination of the decoded entry program. -/
  entry : ℕ
  /-- Substituted row index. -/
  row : ℕ
  /-- Copy of the actual column index. -/
  column : ℕ
  /-- Summed exponent and multiplicity bank. -/
  totals : ℕ
  /-- Ordinary and extended scalar frame base. -/
  frame : ℕ
  /-- Contiguous residue-entry, extended-frame and H* bit packet. -/
  dense : ℕ
  /-- Destination of the common broadcast read from the actual exterior blocks. -/
  broadcast : ℕ
  /-- Exact 81 runtime extended-frame fields. -/
  extension : Fin 81 → Word w

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines m g a link n e : ℕ} {Q Γ : Type} [Fintype Q]

local notation "indexWidth" => (pairedTableParameters (k+1) s + 2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData teams r reg 32 W a) (places : Fin (teams+1) → ReaderPlacement W)
variable (fit : Fits P lib r W a teams link n e)

/-- The native packet, with source addresses taken from this particular physical team's
three pin/subtotal arrays and its reference taken from the chosen reader on the curve. -/
noncomputable def ChosenReader.packetAt (loc : ReaderPlacement W) : ReferencePacket W indexWidth :=
  reader.nativePacket loc.valuation loc.entry loc.row loc.column loc.totals loc.extension

/-- Concrete ordinary operand bank which points to precisely the chosen reader's packet,
actual pin arrays and the real layout of its processor tapes. -/
noncomputable def ChosenReader.siteOperands (header : ℕ) (u : Fin (teams+1)) : PacketOperands :=
  let p := reader.packetAt (places u)
  let G := wiring P lib S indexWidth link n e fit
  let A : AdviceLayout := ⟨adviceOffset P lib r W n,p.bits.length,(places u).dense⟩
  operandsAtSite G u (places u).row (places u).column (A.dst+p.offset)
    (places u).frame header (places u).broadcast A p

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStart P lib r W n
local notation "packs" => fun v : Fin (teams+1) => reader.packetAt (places v)
local notation "operands" => reader.siteOperands P lib S places fit

/-- Install all ordinary operands, the chosen reader packet, the two wider advice stripes
and the actual original private descriptions in a single signed wiring. -/
noncomputable def ChosenReader.startupSites (header : ℕ) : SiteData teams r reg 32 W a :=
  (S.withOperands (operands header)).joint D start packs boot geom bootBits geomBits strings

-- Unused fixed-machine specializations omitted: site_operand_run, joint_startup and joint_header_startup.

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionChosenArena.lean
section

/-! # Allocating the complete chosen-reader startup from the physical team dimensions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines m g a link n e : ℕ} {Q Γ : Type} [Fintype Q]

local notation "h" => pairedTableParameters (k+1) s
local notation "indexWidth" => (h+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData teams r reg 32 W a) (fit : Fits P lib r W a teams link n e)

/-- The number of physical processors carrying a non-padding packet bit is determined
before allocating any base address or choosing the contents of the extended frame. -/
noncomputable def ChosenReader.packetBitCount : ℕ :=
  W*(6+3*reader.gates+Fintype.card (Board.Physical h pinWidth tally (paid.Entry ⊕ ι))+81)+indexWidth

/-- Serializing a chosen reader at arbitrary addresses always has the same exact length. -/
theorem ChosenReader.packetAt_length (loc : ReaderPlacement W) :
    (reader.packetAt loc).bits.length = reader.packetBitCount := by
  unfold ChosenReader.packetAt ChosenReader.nativePacket ChosenReader.packetBitCount
  exact ReferencePacket.certificate_charge _ _ _ _ _ _

/-- The literal size includes the program prefix, all initialization parameters,
the distributed advice bit and the entire free region. -/
noncomputable def ChosenReader.startupArena (free peers header : ℕ) : StartupArena :=
  ⟨teams+1,r,entryLiteral (TeamSite.Processor.machine P lib) (W+1) n (prefixCapacity r 32 reg W n+1+free),
    peers,header,reader.packetBitCount⟩

/-- Reader base addresses within the team arena. Valuations, decoded entry and summed
totals can be allocated beyond the startup arena by the subsequent pipeline. -/
def ReaderPlacement.inArena (A : StartupArena) (valuation entry totals : ℕ) (extension : Fin 81 → Word W) :
    ReaderPlacement W :=
  ⟨valuation,entry,A.ibase,A.hbase,totals,A.frame,A.dense,A.broadcastBase,extension⟩

variable (valuation entry totals : Fin (teams+1) → ℕ) (extension : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)

local notation "arena" => reader.startupArena (n := n) P lib a link L.header
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "off" => adviceOffset P lib r W n
local notation "operands" => reader.siteOperands P lib S place fit L.header

/-- The allocator's tuple is the ordinary operand bank actually encoded on each processor. -/
theorem ChosenReader.siteOperands_arena (u : Fin (teams+1)) :
    operands u = (arena).operands u off (reader.packetAt (place u)) := by
  let A := arena
  let G := wiring P lib S indexWidth link n e fit
  let p := reader.packetAt (place u)
  change operandsAtSite G u A.ibase A.hbase (A.dense+p.offset) A.frame L.header A.broadcastBase
    ⟨off,p.bits.length,A.dense⟩ p = A.operands u off p
  rw [show p.bits.length = A.copied from reader.packetAt_length (place u)]
  rfl

/-- The nonempty broadcast fits into an actual unordered block and the chosen packet
fits on its physical processors. The single allocation ceiling now bounds all addresses
used by the broadcast, advice decoder, pin substitution, and identity checker. -/
theorem ChosenReader.arena_fits (u : Fin (teams+1)) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let B := operands u
    let p := reader.packetAt (place u)
    B.Fits W ∧ B.broadcast.Fits W B.frameBase ∧ B.advice.Fits B.broadcast W B.frameBase ∧
      ExtendedFrame.Fits W B.frameBase B.advice.dst p.entry.length ∧
      LoopFits W B.layout ∧ IdentityFits B.layout W ∧ B.layout.width ≤ B.layout.count := by
  have three := L.three
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have block : L.header ≤ link*r := by
    have load := L.fits edge
    rw [Nat.mul_comm]; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_left (hdr.trans_le block)
  have peers : 0 < link := Nat.pos_of_mul_pos_right (hdr.trans_le block)
  have slot : off < (arena).literal := by
    change _ < entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1+a)
    unfold adviceOffset entryLiteral
    omega
  intro B p
  have all := (arena).fits u off p three procs (Nat.zero_le _ |>.trans_lt slot) peers hdr block slot
    (reader.packetAt_length (place u)).le copies ceiling
  dsimp only [B]
  rw [reader.siteOperands_arena P lib S fit valuation entry totals extension L u]
  exact all

-- Unused fixed-machine specializations omitted: arena_header_startup.

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionChosenArenaRate.lean
section

/-! # A uniform physical startup allocation for the selected stretch reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP VPVNP.BurstRAM Filter
open TeamContraction.ProcessorSlots

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K dim labels} {aux : ι → K} {q : ℕ}
variable {pc reg routines m g : ℕ} {Q Γ : Type} [Fintype Q]

set_option maxRecDepth 3500 in
/-- For each charged chart family one length threshold works for every later chart,
selected program, actual exterior routing and team. The chosen packet fits on the
literal advice slots, and the complete startup arena leaves a full batch of n-word
processor regions free below the physical word ceiling. -/
theorem StretchSchedule.eventually_chosenArena (sched : StretchSchedule) (f : ℕ → ℕ)
    (poly : PolynomiallyBounded f) (A C : ℕ) {α ξ : ℝ} (hx : 0 < ξ) (hxa : ξ ≤ α)
    (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, let r := stretch sched.ρ n
      let T := f (adviceScale sched.σ sched.ρ n)
      let teams := sched.teamsPred n
      let W := sched.word n
      let link := TeamScales.link ξ (teams+1) n
      let free := siteFree P lib α r W n
      ∀ {k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
        {R : CommonField G aux q k s ord} (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
        (reader : ChosenReader chart (teams+1) r (sched.multBits n) (sched.tally n) W (T+6)),
        reader.charge ≤ A*(T+1)^C →
        ∀ (L : Routing.WireLayout (teams+1) r link) (e : ℕ), 0 < L.header →
        SiteGeometry P lib α ξ r n teams W e → TeamScales.logWidth r n ≤ W →
        let arena := reader.startupArena (n := n) P lib free link L.header
        reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  filter_upwards [sched.eventually_nativePackets (G := G) (aux := aux) (q := q) f poly A C 1,
    StartupArena.eventually_fits hx hxa] with n packets space
  intro r T teams W link free k s ord R chart _ _ reader charge L e hdr geometry wide arena
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have cost := packets chart reader charge 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at cost
  rw [one_mul,reader.packetAt_length] at cost
  have copied : reader.packetBitCount ≤ r := by omega
  have three := L.three
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have header : L.header ≤ r*link := by have := L.fits edge; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_right (hdr.trans_le header)
  have peers : 0 < link := Nat.pos_of_mul_pos_left (hdr.trans_le header)
  have positive : 0 < TeamScales.block ξ n := by
    have row := geometry.localInput
    have used := Nat.mul_pos (by omega : 0 < teams) peers
    change 2*TeamScales.literal α n + teams*link ≤ 3*TeamScales.block ξ n at row
    omega
  have bounds := space r (teams+1) L.header reader.packetBitCount W procs three header
    (copied.trans (Nat.le_mul_of_pos_right r positive)) wide
  have size : arena.literal = TeamScales.literal α n := geometry.literalSize
  have eq : arena = (⟨teams+1,r,TeamScales.literal α n,link,L.header,reader.packetBitCount⟩ : StartupArena) := by
    change (⟨teams+1,r,arena.literal,link,L.header,reader.packetBitCount⟩ : StartupArena) = _
    rw [size]
  exact ⟨copied,eq.symm ▸ bounds⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryPrefixBudget.lean
section

/-! # Clock for the selected stretch reader's physical history prefix

The packet decoder, repeated broadcast reads, local pin guess, and guarded history
circuit share one team clock. The header length is bounded by the actual unordered
link allocation. The width of each guessed pin field is the complete literal size of
the wired program. The stretch exponent is fixed before the chart and the public frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP BurstRAM VerifierNetwork Filter
open TeamContraction TeamContraction.ProcessorSlots TeamScales RoutingISA RoutingISA.Pins
open GeometryAdvice PackedHistoryCircuit

private theorem rounded_exterior_clock {ξ : ℝ} (hx : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2000 * exterior ξ r n ≤ TeamScales.ticks ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1-ξ < 1-ξ/2 by linarith) 2000] with n gap
  intro r
  apply Nat.le_floor
  have floor := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)) (1-ξ))
  change ((width n (1-ξ)):ℝ) ≤ _ at floor
  simp only [exterior,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = (r:ℝ) * (2000 * (width n (1-ξ):ℝ)) := by ring
    _ ≤ (r:ℝ) * (2000 * (n:ℝ)^(1-ξ)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (by positivity)

private theorem width_positive {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) : 1 ≤ logWidth r n := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have two : 2 ≤ 2*(n:ℝ)*r := by nlinarith
  have log : (1:ℝ) ≤ Real.logb 2 (2*(n:ℝ)*r) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr two
  exact_mod_cast (show (1:ℝ) ≤ logWidth r n from log.trans (Nat.le_ceil _))

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K dim labels} {aux : ι → K} {q : ℕ}
variable {pc reg routines m g : ℕ} {Q Γ : Type} [Fintype Q]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5500000 in
/-- On the polylogarithmic word schedule, every sufficiently large stretch input fits
the genuine processor geometry and every charged terminal profile uses strictly less
than a quarter of the rounded team clock. All private chart and frame choices are made
after the common input-length threshold. -/
theorem eventually_chosen_profile_clock (D E : ℕ) {α ξ : ℝ} (hα : (95/100:ℝ)<1-α/3)
    (hx : 0<ξ) (order : ξ<α/3) :
    ∃ ω : ℝ, 0<ω ∧ ∀ (sched : StretchSchedule), sched.ρ ≤ ω →
      ∀ (f : ℕ → ℕ), PolynomiallyBounded f → ∀ (A C : ℕ) (H : ℝ), 0 ≤ H →
      ∀ (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, let r := stretch sched.ρ n
      let T := f (adviceScale sched.σ sched.ρ n)
      let teams := sched.teamsPred n
      let W := sched.word n
      let link := TeamScales.link ξ (teams+1) n
      let free := siteFree P lib α r W n
      let e := Wires.sortExponent (block ξ n)
      W = logWidth r n ^ (E+1) →
      ∃ geom : SiteGeometry P lib α ξ r n teams W e,
      ∀ {k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
        {R : CommonField G aux q k s ord} (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
        (reader : ChosenReader chart (teams+1) r (sched.multBits n) (sched.tally n) W (T+6)),
        reader.charge ≤ A*(T+1)^C →
        ∀ (L : Routing.WireLayout (teams+1) r link), 0 < L.header →
        ∀ {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V], ∀ {active reserve o b : ℕ} (history : Frame (X ⊕ Y) (V ⊕ Unit))
          (profile : Y ≃ Fin active) (fit : active ≤ reserve)
          (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool),
        1 ≤ b → b ≤ W →
        ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b : ℕ):ℝ) ≤
          H*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D →
        let arena := reader.startupArena (n := n) P lib free link L.header
        let table := geometryTable history profile fit emit x
        reader.packetBitCount ≤ r ∧ Allocation.stop arena.next reserve table.size o b W < 2^W ∧
        ∀ (S : SiteData teams r reg 32 W free) (valuation entry totals : Fin (teams+1) → ℕ)
          (ext : Fin (teams+1) → Fin 81 → Word W) (u : Fin (teams+1)),
        let places := fun v => ReaderPlacement.inArena arena (valuation v) (entry v) (totals v) (ext v)
        let B := reader.siteOperands P lib S places geom.fits L.header u
        let packet := reader.packetAt (places u)
        4*(jointBudget packet.bits.length W+B.broadcast.readTicks+2+
          (pinSetup.slots+17*B.layout.count+1+GeometryAdviceRate.ticks table.size reserve o b W)) <
          TeamScales.ticks ξ r n := by
  obtain ⟨wg,hg,geometry⟩ := eventually_profile_geometry D (E+1) hα
  have xa : ξ ≤ α := by linarith
  obtain ⟨ws,hs,sites⟩ := eventually_siteGeometry E (show α<3 by linarith)
    hx (show ξ<3/2 by linarith) xa
  refine ⟨min wg ws,lt_min hg hs,?_⟩
  intro sched rho f poly A C H hH P lib
  filter_upwards [sites P lib,geometry H 1 hH (by norm_num) (TeamSite.Processor.machine P lib) 32 reg,
    sched.eventually_nativePackets (G := G) (aux := aux) (q := q) f poly A C 1,
    sched.eventually_chosenArena (G := G) (aux := aux) (q := q) f poly A C hx xa P lib,
    eventually_literals_le order 17,rounded_exterior_clock hx,eventually_ge_atTop 1] with
    n site pay packets space literals clock hn
  intro r T teams W link free e word
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have floor := Nat.floor_le (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) ((n:ℝ)^sched.ρ))
  change (r:ℝ) ≤ 2^((n:ℝ)^sched.ρ) at floor
  have small (a : ℝ) (ha : sched.ρ ≤ a) : (r:ℝ) ≤ 2^((n:ℝ)^a) :=
    floor.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le nn ha))
  have hr : 1 ≤ r := Nat.le_floor (by
    norm_cast
    exact Real.one_le_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _))
  have geom : SiteGeometry P lib α ξ r n teams W e := word ▸ site r hr (small ws (rho.trans (min_le_right _ _))) teams
  refine ⟨geom,?_⟩
  intro k s ord R chart _ _ reader charge L hdr X Y V _ _ _ active reserve o b history profile fit emit x hb _ size arena table
  have wide : logWidth r n ≤ W := by rw [word,pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos (width_positive hn hr) _)
  have hw : 1 ≤ W := (width_positive hn hr).trans wide
  have space' := space chart reader charge L e hdr geom wide
  have arenaRoom : arena.next+r*n < 2^W := space'.2.2
  have ceiling : arena.next < 2^W := (Nat.le_add_right _ _).trans_lt arenaRoom
  have pub := pay r W arena.next history profile fit emit x hr (small wg (rho.trans (min_le_left _ _))) hb hw
    size (by rw [word,Nat.cast_pow,one_mul])
  have stop : Allocation.stop arena.next reserve table.size o b W ≤ arena.next+r*n := pub.2.1
  refine ⟨space'.1,stop.trans_lt arenaRoom,?_⟩
  intro S valuation entry totals ext u places B packet
  have runs := reader.arena_fits P lib S geom.fits valuation entry totals ext L u hdr space'.1 ceiling
  have reads := B.broadcast.readTicks_le_exterior runs.2.1 ξ n rfl
  change B.broadcast.readTicks ≤ 90*(exterior ξ r n+(teams+1)+1) at reads
  let loc := places u
  have jp := packets chart reader charge loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*(packet.bits.length+jointBudget packet.bits.length W+_+1+_) < r at jp
  have pin : B.layout.count = r * literal α n := by
    change (reader.siteOperands P lib S places geom.fits L.header u).layout.count = _
    rw [reader.siteOperands_arena P lib S geom.fits valuation entry totals ext L u]
    change r * arena.literal = _
    rw [show arena.literal = literal α n from geom.literalSize]
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by have := L.three; omega⟩,⟨1,by have := L.three; omega⟩),Nat.zero_lt_one⟩
  have blockFit : L.header ≤ r*link := by have := L.fits edge; omega
  have peers : 0 < link := Nat.pos_of_mul_pos_left (hdr.trans_le blockFit)
  have count : teams+1 ≤ width n (1-ξ) := (Nat.div_pos_iff.mp peers).2
  have xr : r ≤ exterior ξ r n := Nat.le_mul_of_pos_right _ (by omega)
  have xt : teams+1 ≤ exterior ξ r n := count.trans (Nat.le_mul_of_pos_left _ hr)
  have once : 17*B.layout.count ≤ exterior ξ r n := by rw [pin,← Nat.mul_assoc]; exact literals r
  have hg' : width n (95/100:ℝ) ≤ width n (1-ξ) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le nn (by linarith))
  have gc : GeometryAdviceRate.ticks table.size reserve o b W ≤ exterior ξ r n :=
    (Nat.le_add_right _ _).trans (pub.1.trans (Nat.mul_le_mul_left r hg'))
  have fixed : pinSetup.slots ≤ 100 := by decide
  have target := clock r
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionChosenPhysical.lean
section

/-! # The chosen reader starts on the actual physical program table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}

local notation "h" => pairedTableParameters (k+1) s
local notation "indexWidth" => (h+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a)

section Operands
variable (places : Fin (teams+1) → ReaderPlacement W) (fit : fitsWith physical reg 32 r W a teams link n e)

/-- Concrete ordinary operand bank which points to precisely the chosen reader's packet,
actual pin arrays and the real layout of its processor tapes. -/
noncomputable def ChosenReader.siteOperandsWith (header : ℕ) (u : Fin (teams+1)) : PacketOperands :=
  let p := reader.packetAt (places u)
  let G := wiringWith physical P S indexWidth link n e fit
  let A : AdviceLayout := ⟨adviceOffsetWith physical r 32 reg W n,p.bits.length,(places u).dense⟩
  operandsAtSite G u (places u).row (places u).column (A.dst+p.offset)
    (places u).frame header (places u).broadcast A p

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStartWith physical r 32 reg W n
local notation "packs" => fun v : Fin (teams+1) => reader.packetAt (places v)
local notation "operands" => reader.siteOperandsWith physical P S places fit

/-- Install all ordinary operands, the chosen reader packet, the two wider advice stripes
and the actual original private descriptions in a single signed wiring. -/
noncomputable def ChosenReader.startupSitesWith (header : ℕ) : SiteData teams r reg 32 W a :=
  (S.withOperands (operands header)).joint D start packs boot geom bootBits geomBits strings

variable {Q Γ : Type} [Fintype Q] {m g : ℕ} (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- The first free bit in the ordinary interpreter is the actual physical offset
of that interpreter's complete fixed prefix. -/
theorem freeStartWith_ordinary : freeStartWith (TeamSite.Processor.machine P lib) r 32 reg W n =
    freeStart P lib r W n := (freeStart_eq P lib n).symm

/-- The original signed site data is recovered on the original interpreter. -/
theorem ChosenReader.startupSitesWith_ordinary (fit₀ : Fits P lib r W a teams link n e) (header : ℕ) :
    reader.startupSitesWith (TeamSite.Processor.machine P lib) P S places fit₀ D boot geom bootBits geomBits strings header =
      reader.startupSites P lib S places fit₀ D boot geom bootBits geomBits strings header := by
  unfold ChosenReader.startupSitesWith ChosenReader.startupSites
  rw [freeStartWith_ordinary P lib]
  rfl

end Operands

variable (fit : fitsWith physical reg 32 r W a teams link n e)

/-- The literal size includes the program prefix, all initialization parameters,
the distributed advice bit and the entire free region. -/
noncomputable def ChosenReader.startupArenaWith (free peers header : ℕ) : StartupArena :=
  ⟨teams+1,r,entryLiteral physical (W+1) n (prefixCapacity r 32 reg W n+1+free),
    peers,header,reader.packetBitCount⟩

variable (valuation entry totals : Fin (teams+1) → ℕ) (extension : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)

local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "off" => adviceOffsetWith physical r 32 reg W n
local notation "operands" => reader.siteOperandsWith physical P S place fit L.header

/-- The allocator's tuple is the ordinary operand bank actually encoded on each processor. -/
theorem ChosenReader.siteOperands_arenaWith (u : Fin (teams+1)) :
    operands u = (arena).operands u off (reader.packetAt (place u)) := by
  let A := arena
  let G := wiringWith physical P S indexWidth link n e fit
  let p := reader.packetAt (place u)
  change operandsAtSite G u A.ibase A.hbase (A.dense+p.offset) A.frame L.header A.broadcastBase
    ⟨off,p.bits.length,A.dense⟩ p = A.operands u off p
  rw [show p.bits.length = A.copied from reader.packetAt_length (place u)]
  rfl

/-- The nonempty broadcast fits into an actual unordered block and the chosen packet
fits on its physical processors. The single allocation ceiling now bounds all addresses
used by the broadcast, advice decoder, pin substitution, and identity checker. -/
theorem ChosenReader.arena_fitsWith (u : Fin (teams+1)) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let B := operands u
    let p := reader.packetAt (place u)
    B.Fits W ∧ B.broadcast.Fits W B.frameBase ∧ B.advice.Fits B.broadcast W B.frameBase ∧
      ExtendedFrame.Fits W B.frameBase B.advice.dst p.entry.length ∧
      LoopFits W B.layout ∧ IdentityFits B.layout W ∧ B.layout.width ≤ B.layout.count := by
  have three := L.three
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have block : L.header ≤ link*r := by
    have load := L.fits edge
    rw [Nat.mul_comm]; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_left (hdr.trans_le block)
  have peers : 0 < link := Nat.pos_of_mul_pos_right (hdr.trans_le block)
  have slot : off < (arena).literal := by
    change _ < entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1+a)
    unfold adviceOffsetWith entryLiteral
    omega
  intro B p
  have all := (arena).fits u off p three procs (Nat.zero_le _ |>.trans_lt slot) peers hdr block slot
    (reader.packetAt_length (place u)).le copies ceiling
  dsimp only [B]
  rw [reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u]
  exact all

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header

-- Compare both wirings with the common program prefix. Comparing the two
-- records directly can unfold their entire literals during kernel checking.
private theorem sameWiringProgram
    {pc' reg' routines' R' r' w' a' link' n' e' : ℕ}
    (machine : UniversalMachine.Program) (program : TeamOpcode.Program pc' reg' 32 routines')
    (V : SiteData R' r' reg' 32 w' a') (d : ℕ)
    (hfit : fitsWith machine reg' 32 r' w' a' R' link' n' e') :
    (wiringWith machine program V d link' n' e' hfit).program =
    UniversalMachine.programPrefix machine := rfl

private theorem samePinLayout {d len mid : ℕ} {Edge : Type}
    (G H : Wiring teams r len d link mid n Edge)
    (eqp : G.program = H.program) (u : Fin (teams+1)) (ib hb sb : ℕ) :
    G.pinLayout u ib hb sb = H.pinLayout u ib hb sb := by
  unfold Wiring.pinLayout
  rw [eqp]

private theorem sameTransferFrame {d len mid : ℕ} {Edge : Type}
    (G H : Wiring teams r len d link mid n Edge)
    (eqp : G.program = H.program) (u : Fin (teams+1)) (header dst : ℕ) :
    G.transferFrame u header dst = H.transferFrame u header dst := by
  unfold Wiring.transferFrame
  rw [eqp]

set_option maxRecDepth 3500 in
/-- On the actual signed site, arbitrary nonheader wires are allowed during the initial packet and header copy. -/
theorem ChosenReader.arena_header_startupCommonWith (bits : List Bool) (length : bits.length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits bits length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let T := sites
    let B := operands u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let ext := wire
    let F := G.processorFields u pin ext B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    ∃ es z mz, Runs pub mac JointHeader.bootHeader bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W+f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      JointHeader.BootHeaderState F f B.advice p pub bits z mz ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  have bounds := reader.arena_fitsWith physical P S fit valuation entry totals extension L u hdr copies ceiling
  intro T B p pub G ext F f initial
  have scalar := B.packetFrame (S.publicWords u) bounds.1
  have base : (pub 0).val = B.frameBase := B.frameBase_word (S.publicWords u) bounds.1
  let G₀ := wiringWith physical P S indexWidth link n e fit
  have prog : G.program = G₀.program :=
    (sameWiringProgram physical P T indexWidth fit).trans
      (sameWiringProgram physical P S indexWidth fit).symm
  have hl : G.pinLayout u B.layout.ibase B.layout.hbase B.layout.starbase = B.layout :=
    (samePinLayout G G₀ prog u B.layout.ibase B.layout.hbase B.layout.starbase).trans
      (show G₀.pinLayout u B.layout.ibase B.layout.hbase B.layout.starbase = B.layout from rfl)
  have hf : f = B.broadcast :=
    (sameTransferFrame G G₀ prog u L.header B.broadcastBase).trans
      (show G₀.transferFrame u L.header B.broadcastBase = B.broadcast from rfl)
  have ready : PacketFrame (G.pinLayout u B.layout.ibase B.layout.hbase B.layout.starbase)
      f B.advice p.entry.length W (fun _ => 0) (operand pub) := by
    rw [hl,hf]
    exact scalar
  have room : f.Fits W (pub 0).val := by rw [hf,base]; exact bounds.2.1
  have advice : B.advice.Fits f W (pub 0).val := by rw [hf,base]; exact bounds.2.2.1
  -- Normalize the repeated packet installation before comparing the processor fields.
  let packets := fun v => reader.packetAt (place v)
  have installed : T.withPacket packets = T := rfl
  have startRun := JointHeader.packet_header_runCommonWith physical P T
    packets link n e fit u pin L bits length wire common
    B.layout.ibase B.layout.hbase B.layout.starbase B.broadcastBase pub mac bank B.advice
  rw [installed] at startRun
  obtain ⟨es,z,mz,run,cost,events,post⟩ := startRun
    ready room advice (base.symm ▸ bounds.2.2.2.1)
    rfl le_rfl rfl (base.symm ▸ Nat.le_add_right _ _) (Or.inl (by
      change (arena).dense+(reader.packetAt (place u)).bits.length ≤ (arena).dense+reader.packetBitCount
      rw [reader.packetAt_length]))
  exact ⟨es,z,mz,run,cost,events,post,joint_image_with physical P (S.withOperands operands)
    D (fun v => reader.packetAt (place v)) boot geom bootBits geomBits strings fit
    u pin ext B.layout.ibase B.layout.hbase B.layout.starbase regions⟩

/-- The real signed processor executes the jointly allocated chosen-reader and broadcast
startup on every team. All machine fit and copy disjointness obligations follow from the
physical packet count, a nonempty broadcast and the contiguous arena ceiling. -/
theorem ChosenReader.arena_header_startupWith (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let T := sites
    let B := operands u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let ext := JointHeader.exterior L bits length payload
    let F := G.processorFields u pin ext B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    ∃ es z mz, Runs pub mac JointHeader.bootHeader bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W+f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      JointHeader.BootHeaderState F f B.advice p pub bits z mz ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  exact reader.arena_header_startupCommonWith physical P S fit valuation entry totals extension L D boot geom
    bootBits geomBits strings bits length (JointHeader.exterior L bits length payload)
    (JointHeader.exterior_header L bits length payload) u pin mac bank regions hdr copies ceiling

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLeadPacketPinBounds.lean
section

/-! # The chosen reference packet and both real pin arrays on any substituted tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex DiagonalResidueRAM VPVNP VPVNP.BurstRAM
open TeamContraction ProcessorSlots RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin pc reg routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pin)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
    (S : SiteData R r reg 32 w a) (fit : fitsWith physical reg 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "bits" => (pairedTableParameters (k+1) s+2)*pin
local notation "query" => Board.Physical (pairedTableParameters (k+1) s) pin tally (e.Entry ⊕ ι)

/-- On the actual shared-header wiring the reader's physical stride, complete input
rectangle, two disjoint pin copies, and dense payload all fit the same startup
reservation. This holds after substituting arbitrary site literals and reader addresses. -/
theorem ChosenReader.chosen_packet_pin_bounds (u : Fin (R+1)) (header : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) :
    let A := reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
    let place := fun v : Fin (R+1) => ReaderPlacement.inArena A (valuation v) (entry v) (totals v) (extension v)
    let packet := reader.packetAt (place u)
    let G := wiringWith physical P S bits link n ec fit
    let pins := G.pinLayout u A.ibase A.hbase (A.dense+packet.offset)
    A.next < 2^w → pins.stride < 2^w ∧ pins.count < 2^w ∧ bits ≤ pins.count ∧
      LoopFits w pins ∧ Separated pins ∧ bits ≤ A.count ∧ (6+3*reader.gates+Fintype.card query)*w ≤ A.copied := by
  intro A place packet G pins room
  have ok := reader.arena_fitsWith physical P S fit valuation entry totals extension L u header copies room
  have op := reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u
  rw [op] at ok
  have loop : LoopFits w pins := ok.2.2.2.2.1
  have index : bits ≤ pins.count := ok.2.2.2.2.2.2
  have teamFit := L.three
  let pair : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have block : L.header ≤ r*link := by have load := L.fits pair; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_right (header.trans_le block)
  have stride : pins.stride = A.stride := by
    change A.literal+(A.teams-1)*A.link+A.literal=2*A.literal+(A.teams-1)*A.link
    omega
  have occupied : pins.processors*pins.stride=A.frame := by rw [stride]; rfl
  have before : A.frame ≤ A.ibase := by unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense; omega
  have count : pins.count=A.count := rfl
  have tail : A.hbase=A.ibase+A.count := rfl
  have nextAddr : A.next=A.hbase+A.count := rfl
  have strFits : pins.stride ≤ A.frame := occupied ▸ Nat.le_mul_of_pos_left _ procs
  have diff := Separated.of_intervals pins
    (show pins.processors*pins.stride ≤ A.ibase from occupied ▸ before)
    (show pins.processors*pins.stride ≤ A.hbase from occupied ▸ before.trans (Nat.le_add_right _ _))
    (Or.inl (show A.ibase+pins.count ≤ A.hbase from count ▸ le_rfl))
  have len : packet.entry.length=6+3*reader.gates+Fintype.card query := payload_length ..
  have copy : packet.entry.length*w ≤ packet.bits.length := by
    calc
      packet.entry.length*w ≤ (packet.entry.length+81)*w := Nat.mul_le_mul_right w (Nat.le_add_right ..)
      _ = packet.offset := Nat.mul_comm ..
      _ ≤ packet.offset+bits := Nat.le_add_right ..
      _ = packet.bits.length := packet.bits_length.symm
  rw [reader.packetAt_length] at copy
  exact ⟨by omega,by omega,index,loop,diff,count ▸ index,len ▸ copy⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveFiber.lean
section

/-! # Summing the true positive-mode exterior fibers and the independent pin guess -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open TeamContraction Routing
open scoped BigOperators Classical

variable {I A : Type*} [Fintype I] [AddCommMonoid A] {d : ℕ}

/-- The actual assigned-path type can depend on all raw guessed pin bits.
Rejected binary pins have zero residue contribution, while every encoded
index keeps precisely its own assigned paths. -/
theorem PinCodec.sum_decode_paths (codec : PinCodec I d) (Path : (Fin d → Bool) → Type*)
    [∀ b, Fintype (Path b)] (value : ∀ b, Path b → I → A) :
    (∑ b, ∑ a : Path b, (codec.decode b).elim 0 (value b a)) =
      ∑ i, ∑ a : Path (codec.encode i), value (codec.encode i) a i := by
  let f := fun i => ∑ a : Path (codec.encode i), value (codec.encode i) a i
  refine Eq.trans ?_ (codec.sum_decode f)
  apply Finset.sum_congr rfl
  intro b _
  cases h : codec.decode b with
  | none => simp
  | some i =>
    have eq := (codec.decode_eq_some b i).mp h
    subst b
    rfl

namespace PositiveFiber

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (live : Fin d → Bool) (codec : PinCodec I d)
    (Path : (Fin d → Bool) → Type*) [∀ b, Fintype (Path b)]
    (layout : ∀ b, Path b → WireLayout (R+1) r link)
    (banks : ∀ b a ext, WireSnapshots G live ext (layout b a) w)
    (fixed : ∀ b, Path b → Block (R+1))
    (header : ∀ b a, Fin (layout b a).header → Bool)
    (high payload : ∀ b, Path b → Fin (R+1) → Fin (R+1) → ℕ → Bool)

/-- The actual passing predicate for a completely assigned term, in the
prefix, source, relay and padding snapshots of each processor. -/
abbrev Passes (ext : Exterior R r link → Bool) (b : Fin d → Bool) (a : Path b) :=
  (banks b a ext).Passes (fixed b a) (header b a) (high b a) (payload b a)

/-- Even though every assignment chooses its own wire layout, program
snapshots and reader source memory, it contributes once, at its checked
shared exterior. Reduction modulo the prime may reject padded pin codes
after the native count is taken. -/
theorem sum {A : Type*} [AddCommMonoid A] (hw : 0 < w)
    (v : (Exterior R r link → Bool) → ∀ b, Path b → A) (amount : ∀ b, Path b → I → A)
    (read : ∀ ext b a, Passes G live Path layout banks fixed header high payload ext b a →
      v ext b a = (codec.decode b).elim 0 (amount b a)) :
    (∑ ext : Exterior R r link → Bool, ∑ b : Fin d → Bool, ∑ a : Path b,
      if Passes G live Path layout banks fixed header high payload ext b a then v ext b a else 0) =
    ∑ i, ∑ a : Path (codec.encode i), amount (codec.encode i) a i := by
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (codec.sum_decode_paths Path amount)
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  refine Eq.trans ?_ (sum_physical_snapshots hw (banks b a) (fixed b a) (header b a) (high b a)
    (payload b a) ((codec.decode b).elim 0 (amount b a)))
  apply Finset.sum_congr rfl
  intro ext _
  split <;> first | rfl | exact read ext b a ‹_›

end PositiveFiber
end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankRoundRowSize.lean
section

/-! # Scalar field count of every stored row throughout a crossing round

Retained cuts add equalities. The new profile sites draw their rows from the
fixed alphabet of the paid crossing identity, and the paid boxes add only
equalities and a box reference. A single row bound thus propagates through
all selected rounds without a factor depending on the number of rounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Rebasing the stored ordinal of a paid box preserves its number of fields. -/
@[simp] theorem Record.packet_length_rebaseBox (r : Record) (base : ℕ) :
    (Packet.record (r.rebaseBox base)).length = (Packet.record r).length := by cases r <;> rfl

end CellSparse

namespace Packing.Inherited

open CellSparse Crossing Shortening Shortening.CombiningStep Shortening.StaticRows
  BankPacket BankJoint InheritedProfile
open scoped Classical

/-- Bound on the number of fields passed to the individual public row printer. -/
def Site.RowBound (s : Site) (R : ℕ) : Prop := ∀ r ∈ s.rows, (Packet.record r).length ≤ R

/-- A retained site adds one nine-field equality per translated interval. -/
theorem Site.rowBound_retain (s : Site) {R : ℕ} (h : s.RowBound R) (hR : 9 ≤ R)
    (n : ℕ) (cuts : List Slice) : (s.retain n cuts).RowBound R := by
  intro r hr
  rw [s.retain_rows,List.mem_append] at hr
  rcases hr with hr | hr
  · exact h r hr
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    exact hR

/-- The absolute placement preserves the same per-row bound in the merged packet. -/
theorem Site.rowBound_placed (s : Site) {R : ℕ} (h : s.RowBound R) (off base : ℕ) :
    ∀ r ∈ s.placedRows off base, (Packet.record r).length ≤ R := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  simpa only [Record.packet_length_rebaseBox,Record.packet_length_shift] using h t ht

namespace PaidSite

/-- Every field list in a newly installed paid box is an equality or a single box reference. -/
theorem born_rowBound {n : ℕ} (w : Fin n → ℕ) (c input : ℕ) (starts : Fin n → ℕ) (f : Factor) :
    (born w c input starts f).RowBound 9 := by
  intro r hr
  change r ∈ (born w c input starts f).directory.records at hr
  rw [directory] at hr
  change r ∈ (Paid.rows w).map (RecordCode.read (PaidBinding.fields w c 0 0 (source w c starts))) at hr
  rw [Paid.read_rows,PaidBox.decode,List.map_append,List.mem_append] at hr
  rcases hr with hr | hr
  · rw [List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact Nat.le_refl 9
    · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hr
      subst r
      exact (by decide : 5 ≤ 9)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact Nat.le_refl 9

end PaidSite

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- A fixed coefficient chosen from the paid alphabet and initial grid rows
also bounds every actual row at every successor site. -/
theorem roundSites_rowBound {R : ℕ} (hR : 16*(e.count+1) ≤ R) (ho : ∀ v, (old v).RowBound R)
    (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).RowBound R := by
  have h9 : 9 ≤ R := by omega
  change SiteShape e p S at v
  rcases v with oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (old oldV).rowBound_retain (ho _) h9 _ _
  · let s := originSite e p bin perm positive first q a siteID edgeID portID
    let x := originWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID)
    have hr : s.rows = (origin m first).map (RecordCode.read x) := by
      simp [s,originSite,Site.rows,emitted,BankJoint.rows,x]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr] at h
    exact (origin_read_row_size m x first r h).trans hR
  · let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let x := terminalWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID) t
    let tail := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    have hr : s.rows = (terminal m).map (RecordCode.read x) ++ tail := by
      simp [s,terminalSite,Site.rows,emitted,BankJoint.rows,x,tail]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr,List.mem_append] at h
    rcases h with h | h
    · exact (terminal_read_row_size m x r h).trans hR
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      exact h9
  · intro r hr
    exact (PaidSite.born_rowBound _ _ _ _ _ r hr).trans h9

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalCellRowBounds.lean
section

/-! # Fixed public row sizes in the final owner-sorted directory

The directory merges the live site programs in their physical order, then
ties the staged site input to the final incident wires. The following bounds
apply to the actual directory consumed by the private cell compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellSparse InheritedBank CellAddresses

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (owner : Fin s → ℕ)
  (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (state : N.Site → Site) (c : ℕ) (reports : List (List ℕ))

local notation "dir" => directory owner N cell siteID edgeID portID state c reports

/-- The final translated rows have the same bound as the local rows. Each
extra incidence binding is a single equality occupying nine scalars. -/
theorem directory_rowBound {R : ℕ} (hR : 9 ≤ R) (h : ∀ v ∈ sites siteID owner c, (state v).RowBound R) :
    ∀ r ∈ (dir).records, (Packet.record r).length ≤ R := by
  intro r hr
  obtain ⟨v,hv,hmem⟩ := List.mem_flatMap.mp hr
  rcases List.mem_append.mp hmem with hp | ht
  · exact (state v).rowBound_placed (h v hv) _ _ r hp
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    exact hR

/-- All actual final profiles have selector widths admitted by the native
packet-to-statement compiler. Box relocation and final ties preserve this
property. -/
theorem directory_profileWidths (h : ∀ v ∈ sites siteID owner c, (state v).Schema) :
    (dir).ProfileWidths := by
  intro r hr
  obtain ⟨v,hv,hmem⟩ := List.mem_flatMap.mp hr
  rcases List.mem_append.mp hmem with hp | ht
  · obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hp
    have hw := (h v hv t hm).2
    cases t <;> exact hw
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    exact trivial

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryBootPaths.lean
section

/-! # Attaching the common-header and branch instructions to the geometry returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots JointHeader DiagonalResidueRAM

/-- The actual contiguous startup arena protects the input, the 112 frame words and the
entire common header from the subsequent substituted and live-copy writes. -/
theorem arena_pin_clear {w d : ℕ} (arena : StartupArena) (u : Fin arena.teams) (off : ℕ)
    (packet : ReferencePacket w d) :
    let L := (arena.operands u off packet).layout
    PinClear L 0 (L.processors*L.stride) ∧ PinClear L arena.frame 112 ∧
      PinClear L arena.broadcastBase arena.header := by
  intro L
  have str : L.stride = arena.stride := by
    change arena.literal+(arena.teams-1)*arena.link+arena.literal = 2*arena.literal+(arena.teams-1)*arena.link
    omega
  have iv : L.ibase = arena.frame+112+arena.copied+arena.header := rfl
  have hv : L.hbase = arena.frame+112+arena.copied+arena.header+arena.count := rfl
  have total : L.processors*L.stride = arena.frame := by rw [str]; rfl
  have bcast : arena.broadcastBase = arena.frame+112+arena.copied := rfl
  simp only [PinClear,total,bcast,iv,hv]; omega

/-- The physical startup, copy, positive branch-word probe and conditional jump extend the
actual returning evaluation paths bijectively. They leave the returned words intact and add
their own measured number of ticks plus the two dispatch instructions. -/
theorem ProfilePaths.with_startup {w o k time dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ} {resident : (Fin k → Bool) → Memory w → Prop}
    (f : BroadcastFrame) {trace ready saved} (boot : Runs pub mac bootHeader bank mem trace ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0)
    (inside : ProfilePaths body k pub mac (Function.update ready 10 (saved f.dst)) saved ok time dest words resident) :
    ProfilePaths (withStartup body) k pub mac bank mem ok (traceCost trace+2+time) dest words resident := by
  obtain ⟨u,mu,pre,header,events,start,read⟩ := Runs.seq_iff.mp boot
  let dispatch := dispatchPrefix f saved pre header
  have effects := dispatchPrefix_effects f start read
  have code : selected f body saved = body := ite_eq_right mode
  have eqv : ∃ e : Returns (selected f body saved) pub mac (Function.update ready 10 (saved f.dst)) saved ≃
      Returns (withStartup body) pub mac bank mem, ∀ z, (e z).val = (dispatch++z.val.1,z.val.2) :=
    ⟨startupReturnEquiv f body start read stable, startupReturnEquiv_val f body start read stable⟩
  rw [code] at eqv
  obtain ⟨ext,added⟩ := eqv
  have timeD : traceCost dispatch ≤ traceCost trace+2 := by
    rw [events,Transmission.cost_append,start.deterministic_cost (by decide),read.deterministic_cost (by decide)]
    exact effects.1.cost
  have bitsD : dispatch.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (effects.1.choices e he))
  refine ⟨ext.nonempty_congr.symm.trans inside.passes,?_,?_⟩
  · intro accepted
    obtain ⟨E,eff⟩ := inside.outputs accepted
    refine ⟨E.trans ext,fun g => ?_⟩
    simp only [Equiv.trans_apply,added,List.flatMap_append,bitsD,List.nil_append,Transmission.cost_append]
    have sign : signedWeight (dispatch++(E g).val.1) = 1 := by
      have plus : signedWeight dispatch = 1 := effects.2
      simpa only [signedWeight,List.map_append,List.prod_append,one_mul] using congrArg₂ (·*·) plus (eff g).2.2.1
    exact ⟨(eff g).1,Nat.add_le_add timeD (eff g).2.1,sign,(eff g).2.2.2⟩
  · intro path g choices
    obtain ⟨z,rfl⟩ := ext.surjective path
    rw [added,List.flatMap_append,bitsD,List.nil_append] at choices
    rw [added]; exact inside.memory z g choices

/-- Enlarge a verified runtime bound while retaining the same complete history equivalence. -/
theorem ProfilePaths.mono {w o k time later dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ} {resident : (Fin k → Bool) → Memory w → Prop}
    (p : ProfilePaths body k pub mac bank mem ok time dest words resident) (h : time ≤ later) :
    ProfilePaths body k pub mac bank mem ok later dest words resident := by
  refine ⟨p.passes,fun good => ?_,p.memory⟩
  obtain ⟨E,hr⟩ := p.outputs good
  exact ⟨E,fun g => ⟨(hr g).1,((hr g).2.1).trans h,(hr g).2.2⟩⟩

/-- Project the physical resident-memory assertion to a form used by the subsequent stages. -/
theorem ProfilePaths.map_memory {w o k time dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ}
    {source target : (Fin k → Bool) → Memory w → Prop}
    (p : ProfilePaths body k pub mac bank mem ok time dest words source) (h : ∀ g m, source g m → target g m) :
    ProfilePaths body k pub mac bank mem ok time dest words target :=
  ⟨p.passes,p.outputs,fun z g bits => h g _ (p.memory z g bits)⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryEvaluation.lean
section

/-! # The adaptive history prefix inside the assembled signed evaluator

Split the real evaluation table after its guarded geometry reader, before the private
placement and directory passes. Every successful chronological path runs a history prefix
followed by a continuation on exactly the memory and register bank left by that prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator GeometryAdvice
open private seq_assoc from OAI.Computability.BorderVNP.GeometryAdvicePrepare

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- All actual remaining signed instructions after the adaptive pack geometry is available. -/
def afterGeometry (placement groups arguments occurrences : Code) : Code :=
  .block [placement,Packing.Directory.ISA.program,groups,route,arguments,callOwnedCells,occurrences,
    DiagonalTallyRAM.complete,leadEntry]

private theorem evaluation_split (placement groups arguments occurrences : Code) {s m es t mt} :
    Runs pub mac (evaluate (.seq reconstruct placement) groups arguments occurrences) s m es t mt ↔
      Runs pub mac (.seq pinGeometry (afterGeometry placement groups arguments occurrences)) s m es t mt := by
  let tail := Code.block [Packing.Directory.ISA.program,groups,route,arguments,callOwnedCells,occurrences,
    DiagonalTallyRAM.complete,leadEntry]
  change Runs _ _ (.seq preparePins (.seq (.seq reconstruct placement) tail)) _ _ _ _ _ ↔
    Runs _ _ (.seq (.seq preparePins reconstruct) (.seq placement tail)) _ _ _ _ _
  have rewire {z mz gs} : Runs pub mac (.seq (.seq reconstruct placement) tail) z mz gs t mt ↔
      Runs pub mac (.seq reconstruct (.seq placement tail)) z mz gs t mt := seq_assoc.symm
  rw [← seq_assoc]
  simp only [Runs.seq_iff (a := preparePins),rewire]

/-- After the canonical nonzero evaluation tag, a physical startup run is characterized by
its actual dispatch events followed by a run of the selected body with the copied header. -/
theorem evaluation_startup_iff (f : BroadcastFrame) (body : Code) {s m pre z mz head ready saved es t mt}
    (start : Runs pub mac unitStartup s m pre z mz) (copy : Runs pub mac readBroadcast z mz head ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0) :
    Runs pub mac (withStartup body) s m es t mt ↔
      ∃ gs, es = dispatchPrefix f saved pre head++gs ∧
        Runs pub mac body (Function.update ready 10 (saved f.dst)) saved gs t mt := by
  have select : selected f body saved = body := ite_eq_right mode
  have extend : ∃ E : Returns (selected f body saved) pub mac (Function.update ready 10 (saved f.dst)) saved ≃
      Returns (withStartup body) pub mac s m, ∀ v, (E v).val = (dispatchPrefix f saved pre head++v.val.1,v.val.2) :=
    ⟨startupReturnEquiv f body start copy stable,startupReturnEquiv_val f body start copy stable⟩
  rw [select] at extend
  obtain ⟨E,eq⟩ := extend
  constructor
  · intro h
    obtain ⟨v,hv⟩ := E.surjective ⟨(es,t,mt),h⟩
    have joined := (eq v).symm.trans (congrArg Subtype.val hv)
    obtain ⟨events,state⟩ := Prod.mk.inj joined
    refine ⟨v.val.1,events.symm,?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp state; exact v.property
  · rintro ⟨gs,rfl,go⟩
    let v : Returns body pub mac (Function.update ready 10 (saved f.dst)) saved := ⟨(gs,t,mt),go⟩
    have run := (E v).property
    rw [eq v] at run; exact run

/-- Every true evaluator run in evaluation mode splits after the history reader. The
chronological trace is an exact concatenation; the remaining instructions receive the true
prefix's register bank and memory, including its physical row outputs. -/
theorem evaluation_geometry_iff (f : BroadcastFrame) (placement groups arguments occurrences : Code)
    {s m boot ready saved es t mt} (initial : Runs pub mac JointHeader.bootHeader s m boot ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0) :
    Runs pub mac (assemble ExtendedFrame.install (.seq reconstruct placement) groups arguments occurrences) s m es t mt ↔
      ∃ y : Returns (withStartup pinGeometry) pub mac s m, ∃ gs, es = y.val.1++gs ∧
        Runs pub mac (afterGeometry placement groups arguments occurrences) y.val.2.1 y.val.2.2 gs t mt := by
  obtain ⟨z,mz,pre,head,_,start,copy⟩ := Runs.seq_iff.mp initial
  rw [← withStartup_evaluate,evaluation_startup_iff f _ start copy stable mode]
  constructor
  · rintro ⟨bs,rfl,go⟩
    obtain ⟨a,ma,fs,gs,rfl,front,last⟩ := Runs.seq_iff.mp ((evaluation_split placement groups arguments occurrences).mp go)
    have prefixRun := (evaluation_startup_iff f pinGeometry start copy stable mode).mpr ⟨fs,rfl,front⟩
    exact ⟨⟨(_,a,ma),prefixRun⟩,gs,(List.append_assoc ..).symm,last⟩
  · rintro ⟨y,gs,rfl,last⟩
    obtain ⟨fs,joined,first⟩ := (evaluation_startup_iff f pinGeometry start copy stable mode).mp y.property
    exact ⟨fs++gs,by rw [joined,List.append_assoc],(evaluation_split placement groups arguments occurrences).mpr (first.seq last)⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
