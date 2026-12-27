-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
import OAI.Computability.BorderVNP.GeometryGateCeiling
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.CubeScatterPaddingBanksOutside
import OAI.Computability.BorderVNP.DiagonalRoutingHeaderOperands
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.CoverFrameProducts
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch

-- OAI/Computability/BorderVNP/DiagonalChosenSignedCalendar.lean
section

/-! # Common choice of the physical signed verifier, packet, and native time budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover Epoch Packing DeckGrid PackedHistoryCircuit RoutingISA VPVNP
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter TeamScales
open Packing.Inherited FrozenTape ExternalSew TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open RoutingISA.SignedTaskArena _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E deg Q a₀ b₀ j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) deg Q a₀ b₀ j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ)

/-- The selected physical geometry ceiling, signed packet installation and per-directory emissions at one length. -/
def CalendarOutputAt (c k factor A n : ℕ) : Prop :=
  let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let tiles := GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
  let T := epochs scales.τ n
  let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
  let copies := TeamScales.width n scales.α
  let R := b.physical.teamsPred n
  NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r
    (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
    (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
  SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram G) adv c k factor
    (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n ∧
  ∀ {teams time pins link inner : ℕ} {Edge : Type} (wiring : Wiring teams r time pins link inner n Edge)
    (order : Fin tiles ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (desc : ℕ) (number : G.Entry → ℕ),
    let dir := b.signedStartupDirectory n desc
    let physical : Directory.Layout := {dir with sites := tiles, entries := (fan S)^T*tiles}
    physical = dir ∧ SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
      (logWidth r n) E A g (Boundary.seedFormat wiring order position copies) physical rfl number

/-- A positive common header has a canonical zero-traffic layout on exactly the same physical links. -/
def CalendarBlankAt (c k n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let R := b.physical.teamsPred n
  let T := adv (adviceScale b.σ b.ρ n)
  let symbols := alphabet scales.α n
  let X := (R+1)*exterior ((scales.τ:ℝ)/5) r n
  let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
  let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
  let reserve := SeedPlan.profileReserve r n
  let tally := b.physical.tally n
  ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {C : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch C)
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
    reader.charge ≤ c*(T+1)^k →
    let dim := pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1) dim tally
    ∃ blank : Routing.WireLayout (R+1) r (b.physical.link n),
      blank.header = len ∧ 0<blank.header ∧ blank.width=(fun _ _ => 0) ∧
      ∀ (later : Routing.WireLayout (R+1) r (b.physical.link n)) (same : later.header=blank.header)
        (bits : List Bool) (old : bits.length=blank.header),
        exterior blank bits old (fun _ _ _ => false) =
          exterior later bits (old.trans same.symm) (fun _ _ _ => false)

/-- The complete addressed signed task for every charged chart on this length. -/
def CalendarTaskAt (c k headerFactor C power n : ℕ) : Prop :=
  ∀ l, n=l+1 →
  let r := stretch b.ρ n
  let R := b.physical.teamsPred n
  let W := b.physical.word n
  let link := b.physical.link n
  let lit := literal scales.α n
  let start := CoverScale.initialDepth (Epoch.Cube D) r n
  let V := CoverScale.sites (Epoch.Cube D) start
  let T := epochs scales.τ n
  let entries := (epochCopies S)^T*V
  let reserve := SeedPlan.profileReserve r n
  let symbols := alphabet scales.α n
  let X := (R+1)*exterior ((scales.τ:ℝ)/5) r n
  let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
    cube.b cube.h cube.width
  let lim := adv (adviceScale b.σ b.ρ n)
  ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
    let par := pairedTableParameters (l+1) size
    let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
    let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
    let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
    let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
    ∀ (desc ceiling outputs field : ℕ) (dirs : GeometryDirectories), 1≤field →
      GeometryAdviceRate.packetWords ceiling reserve outputs field*W ≤ r*width n (95/100:ℝ) →
      let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
      let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
      let raw := rawAddress initial reserve cube.pred symbols cap
      task.ScalarRoom W query guesses reader.gates (C*(r*n+1)^power) ∧
        task.endAddress W query guesses reader.gates < 2^W ∧
        initial.next ≤ task.cube.header.header ∧ raw+(R+1)*(par+scalars)*W = initial.ibase ∧
        initial.frame+30 < 2^W ∧ initial.ibase+(par+2)*(lim+6) ≤ task.tallyBits ∧
        initial.hbase+(par+2)*(lim+6) ≤ task.tallyBits ∧
        initial.dense+(6+3*reader.gates+query)*W ≤ task.tallyBits

/-- All five phase budgets with coefficients from the actual fixed signed program. -/
noncomputable def EpochScales.chosenSignedWindows (scales : EpochScales S (cube.pred+1) extra)
    (E n r : ℕ) :=
  let selector := Cube.Tally.selectorWidth cube.pred cube.copies cube.h
  let routeK := 512*(cube.pred+1+selector+1)
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let args := Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
  let finish := Evaluator.ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width args
  let read := Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  scales.signedWindows (E+2) routeK fixed finish read n r

/-- At an admitted length all the phase, field-reader, packet, sparse-burst,
and frozen-site estimates refer to this same scheduled batch. -/
structure SignedCalendarAt (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) (hm : 0 < m) (header C A₀ a B₀ b₁ J j outputCoeff addr pow cut : ℕ)
    (adv : ℕ → ℕ) (c k factor n : ℕ) : Prop where
  /-- Cut, initial capacity, and primitive table bounds at this length. -/
  length : LengthBudget b cut n
  /-- Checked sparse geometry frames and their measured total work. -/
  receipt : selectedReceiptAt.{0,1} S scales C p n (stretch b.ρ n)
  /-- One true augmented seed machine with its measured phase sizes and public tape bound. -/
  seed : SignedSeedAt G scales hm header Q A₀ a B₀ b₁ J j n (stretch b.ρ n)
  /-- Private cell validator on original received inputs. -/
  privateCell : PrivateCellBudgetAt 3076 (tableLimit G) (breadth+10) (sourcePower+1) (16*(G.count+1)) 1 (E+2) n (stretch b.ρ n)
  /-- The greatest genuine paid-or-cube scalar index fits the checked
  digit bound of the private validator. -/
  sourceDigits : let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    (g-1).size+1 ≤ breadth*(logWidth (stretch b.ρ n) n+1)^sourcePower
  /-- Every cell's reported multiplicity consumes one full hardware word. -/
  reportDigits : b.physical.word n ≤ (logWidth (stretch b.ρ n) n+1)^(E+2)
  /-- Measured copy lengths and sparse private interpreter steps. -/
  sparse : SparseExterior.PrivateCallsAt 3076 (tableLimit G) (breadth+10) (sourcePower+1) (16*(G.count+1)) 1 (E+2) n (stretch b.ρ n)
  /-- Curve and integer multiplicities fit the real tape fields. -/
  tally : ReaderTallyInputsAt cube b n
  /-- Real signed program and its timed reference packet on the fixed geometry. -/
  sites : SignedSitesAt G cube b φ q adv c k n
  /-- The five numerical charges together lie inside the timed simulator. -/
  time : let r := stretch b.ρ n
    let win := scales.chosenSignedWindows cube E n r
    win.core+win.before+win.argumentsCalls+win.finish+win.reader ≤ ticks ((scales.τ:ℝ)/5) r n
  /-- Charged frozen output, installed reader, and true word bounds on every original roster. -/
  output : CalendarOutputAt cube b φ q adv c k factor outputCoeff n
  /-- An initial zero-traffic layout for the true positive header and every later routed word. -/
  blank : CalendarBlankAt cube b φ q adv c k n
  /-- Signed address space and common raw header on the physical task. -/
  task : CalendarTaskAt cube b φ q adv c k header addr pow n

/-- Select the cube, shortening, fixed-source bounds and stretched batch before
any polynomial advice bound, field reader, candidate or pin assignment. Afterwards
one length threshold obtains every physical estimate for that characteristic. -/
theorem exists_chosen_signed_calendar (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q]
    (hm : 0 < m) (minimum : ℕ) :
    ringChar F = q ∧
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∀ extra : ℕ, ∃ scales : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E : ℕ, ∃ outputCoeff : ℕ, ∀ headerExtra Qextra sourceDigitCoeff sourceDigitPower : ℕ,
    let header := 8+headerExtra
    let Q := Qextra+1
    let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let breadth := max ((g-1).size+1) sourceDigitCoeff
    ∃ A₀ a B₀ b₁ J j : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourceDigitPower+1),
      b.ω ≤ limit ∧ ∀ cut : ℕ, ∀ adv : ℕ → ℕ, PolynomiallyBounded adv → ∀ c k factor : ℕ,
      ∃ addr pow : ℕ, ∀ᶠ n : ℕ in atTop,
        SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₁ J j outputCoeff addr pow cut adv c k factor n := by
  refine ⟨ringChar.eq F q,?_⟩
  obtain ⟨cube,width,S,physical,select⟩ := exists_signed_seed_schedule G φ q hm minimum
  refine ⟨cube,width,S,physical,?_⟩
  intro extra
  obtain ⟨scales,C,p,choose⟩ := select extra
  refine ⟨scales,C,p,?_⟩
  intro E
  obtain ⟨outputCoeff,outputs⟩ := scales.exists_charged_signed_output cube φ q E
  refine ⟨outputCoeff,?_⟩
  intro headerExtra Qextra sourceDigitCoeff sourceDigitPower header Q g breadth
  let sel := Cube.Tally.selectorWidth cube.pred cube.copies cube.h
  let routeK := 512*(cube.pred+1+sel+1)
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let packet := Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
  let finish := Evaluator.ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width packet
  let read := Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  obtain ⟨A₀,a,B₀,b₁,J,j,batch⟩ := choose header E (5*(E+2)) Q 3076 (tableLimit G) (breadth+10)
    (sourceDigitPower+1) (16*(G.count+1)) 1 (E+2) (E+2) routeK fixed finish read
  refine ⟨A₀,a,B₀,b₁,J,j,?_⟩
  intro limit positive
  obtain ⟨b,cap,all⟩ := batch limit positive
  refine ⟨b,cap,?_⟩
  intro cut adv poly c k factor
  obtain ⟨addr,pow,tasks⟩ := b.eventually_frozen_signed_task cube φ q adv poly c k header
  refine ⟨addr,pow,?_⟩
  have output := outputs b (le_max_left ..) adv poly c k factor
  have blank := b.eventually_blank_signed_layout (aux := φ ∘ cube.table) (q := q) cube adv poly c k
  filter_upwards [all cut adv poly c k,output,blank,tasks] with n bounds emit free fits
  let r := stretch b.ρ n
  have digits : (g-1).size+1 ≤ breadth*(logWidth r n+1)^sourceDigitPower :=
    (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
  have report : b.physical.word n ≤ (logWidth r n+1)^(E+2) :=
    Nat.pow_le_pow_left (Nat.le_succ (logWidth r n)) _
  refine ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,digits,report,bounds.2.2.2.2.1,
    bounds.2.2.2.2.2.1,bounds.2.2.2.2.2.2.1,bounds.2.2.2.2.2.2.2,emit,free,?_⟩
  exact fun l hn => fits l hn ⟨bounds.2.2.1.choose⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPostRate.lean
section

/-! # The two signed post-call bounds used at an admitted calendar length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open VPVNP TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.SignedTaskArena
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} (cube : FixedCube K) {extra E dlog Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) dlog Q A B j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c charge : ℕ)

/-- The original parameter exponent slots and the complete positive reader fit
one batch at this length, simultaneously for every admissible chart. -/
def CalendarPostRateAt (n : ℕ) : Prop :=
  ∀ l, n=l+1 →
    let r := stretch b.ρ n
    let teams := b.physical.teamsPred n+1
    let w := b.physical.word n
    let limit := adv (adviceScale b.σ b.ρ n)
    ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
      {common : CommonField paid (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
      [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
      (reader : ChosenReader chart teams r w w w (limit+6)), reader.charge≤c*(limit+1)^charge →
      let par := pairedTableParameters (l+1) size
      let scalars := Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
      teams*(par*Nat.clog 2 (r*(2*l+1)+1))≤r ∧
        512*(teams+1)*(par+scalars+1)*(w+1)+(7+reader.charge)≤r

/-- The uniform post-call estimates of the signed scheduler impose a single
length cutoff before the finite-field reader or its positive prefix is chosen. -/
theorem JointSchedule.eventually_calendar_post_rate (growth : PolynomiallyBounded adv) :
    ∀ᶠ n : ℕ in atTop, CalendarPostRateAt cube b φ q adv c charge n := by
  filter_upwards [b.eventually_startup_post_rates (aux:=φ ∘ cube.table) (q:=q) cube adv growth c charge] with n fits
  intro l index r teams w limit size ord common chart _ _ reader charged par scalars
  exact fits l index chart reader charged 0 0 0 0 0 0 0 0 0 0 (cube.cubeID paid) ⟨0,0,0,0,0⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenSignedScalarNumbers.lean
section

/-! # Exact scalar numbers in the selected signed task's physical report bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule TeamScales
open TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.SignedTaskArena _root_.OAI.Computability.BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} (G : PaidIdentity F D m)
    (cube : FixedCube K)
local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "gadgets" => Fintype.card (G.Entry ⊕ entries)

/-- Even when the paid-entry dictionary is empty, the chosen cube has a real
selector and a zero wire label in each basis, hence a real scalar coordinate. -/
theorem FixedCube.scalarDictionary_positive : 0 < gadgets := by
  let selector : Selector cube.pred cube.copies cube.h := (⟨0,cube.copies_pos⟩,fun _ => default)
  let vertex : Vertex (cube.pred+1) := default
  let scalar : entries := ⟨selector,vertex,⟨fun _ _ => 0,fun _ _ => 0⟩,⟨fun _ _ => 0,fun _ _ => 0⟩⟩
  exact Fintype.card_pos_iff.mpr ⟨Sum.inr scalar⟩

/-- The two injections into this shared paid/cube scalar directory use the
same numbering as the emitted task, including its highest legal coordinate. -/
theorem FixedCube.scalarNumber_le_last (z : G.Entry ⊕ entries) : cube.scalarNumber G z ≤ gadgets-1 :=
  Nat.le_pred_of_lt ((Fintype.equivFin _ z).isLt)

variable [NeZero D] {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- The actual frozen task, for every candidate and all packet allocations, has
a fixed positive report-gadget arity. Its largest legal identifier has constant
bit width on the joint schedule (polynomial logarithmic exponent zero). -/
theorem JointSchedule.frozenSignedTask_scalarNumbers (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (n l size headerFactor : ℕ) (initial : StartupArena) (dir : Directory.Layout)
    (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    let breadth := (gadgets-1).size+1
    task.p.report.gadgets=gadgets ∧ 0 < task.p.report.gadgets ∧
      (∀ z : G.Entry, cube.scalarNumber G (.inl z) ≤ task.p.report.gadgets-1) ∧
      (∀ i : entries, cube.cubeID G i ≤ task.p.report.gadgets-1) ∧
      (task.p.report.gadgets-1).size+1 ≤ breadth*(logWidth (stretch b.ρ n) n+1)^0 := by
  exact ⟨rfl,cube.scalarDictionary_positive G,fun z => cube.scalarNumber_le_last G (.inl z),
    fun i => cube.scalarNumber_le_last G (.inr i),by simp only [pow_zero,Nat.mul_one]; rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReportScannerRoom.lean
section

/-! # The two word bounds of the frozen retained-site scanner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover PackedHistoryCircuit.Normalized Filter TeamScales Packing
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.SignedTaskArena

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E deg Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) deg Q A B j)

/-- The actual header of each original opaque report fits one selected word.
The header and body together fit the scanner's source-length operand. These
bounds precede the chart, bundle order, report values and local run. -/
theorem JointSchedule.eventually_frozen_report_scanner_room (headerFactor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l size (initial : StartupArena) (dir : Directory.Layout)
        (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
      let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
      task.p.siteWidth ≤ b.physical.word n ∧ task.p.siteWidth + task.p.bodyCap < 2^b.physical.word n := by
  filter_upwards [b.eventually_signed_description_fit headerFactor,eventually_ge_atTop (2^headerFactor)] with n desc hn
  let r := stretch b.ρ n
  let L := logWidth r n
  have positive : 1≤n := (Nat.one_le_pow _ _ (by decide : 1≤2)).trans hn
  have small : n<2^L := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r (stretch_one ..))
  have factor : headerFactor ≤ L := by
    by_contra! less
    exact (hn.trans_lt small).not_ge (Nat.pow_le_pow_right (by decide : 0<2) less.le)
  have Lpos : 1≤L := by
    by_contra! h
    have zero : L=0 := by omega
    rw [zero,pow_zero] at small
    omega
  have words : L ≤ b.physical.word n := Nat.le_self_pow (by omega : E+2 ≠ 0) _
  have wordSquare : L^2 ≤ b.physical.word n :=
    Nat.pow_le_pow_right Lpos (by omega : 2≤E+2)
  intro l size initial dir profile ceiling outputs field dirs task
  constructor
  · exact (Nat.mul_le_mul_right L factor).trans ((pow_two L).symm.le.trans wordSquare)
  · exact ((Nat.le_add_right _ _).trans desc).trans_lt
      (small.trans_le (Nat.pow_le_pow_right (by decide : 0<2) words))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedFrozenTask.lean
section

/-! # The scheduled and deployed signed evaluator have the same task layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {paid : PaidIdentity F D m}
    {schedule : SiteSchedule paid} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {scales : EpochScales schedule (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) dlog Q A B j)

/-- At the selected batch size, depth and epoch count, the length-only task
is the physical layout above the reserved geometry table. Its marked sites
and description size come from the actual initial seed. Its two scalar blocks
are the paid entries followed by the cube entries. -/
theorem JointSchedule.frozenSignedTask_eq_selected {k r R rw d T cells : ℕ} {α ξ : ℝ}
    (size headerFactor : ℕ) (initial : StartupArena) (dir : Directory.Layout)
    (reserve ceiling outputs field : ℕ) (dirs : GeometryDirectories)
    (batch : r = stretch b.ρ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (wordSize : rw = b.physical.word (k+1)) (depthEq : d+1 = CoverScale.initialDepth (Epoch.Cube D) r (k+1))
    (time : T = epochs scales.τ (k+1)) (alpha : α = (scales.α : ℝ)) (rate : ξ = (scales.τ : ℝ)/5)
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth schedule (d+1) T+1)) ≃ Fin cells) :
    b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs =
      let V := CoverScale.sites (Epoch.Cube D) (d+1)
      let axes := Fintype.card (Epoch.Cube D)
      let arenaBase := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field rw
      let cubeArena := (CubeArena.selectedSizes arenaBase (_root_.OAI.Computability.BorderVNP.Cube.alphabet α (k+1))
          ((R+1)*exterior ξ r (k+1)) cells ((boundary schedule (d+1) T).edges+4*((R+1)*V))
          dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width
      let parameters := physicalParameters cubeArena dirs (k+1) ((EnrichedOuter.fan schedule)^T*V)
          (DeckGrid.seedSiteCapacity (k+1) r axes d) (pairedTableParameters (k+1) size) (Nat.clog 2 (r*(2*k+1)+1))
          (Fintype.card (paid.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)) rw
          (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget
            (DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))))
      SignedTaskArena.Layout.mk cubeArena (cube.cubeID paid) parameters := by
  have count : CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth schedule (d+1) T) = cells := by
    simpa only [CoverScale.sites,Fintype.card_fin] using Fintype.card_congr number
  subst r R rw T α ξ cells
  dsimp only [JointSchedule.frozenSignedTask]
  rw [←depthEq]
  rfl

/-- The gap before the opaque private descriptions has the same quadratic
length on the scheduled signed task as on the deployed one. -/
theorem JointSchedule.frozenSignedTask_privateGap (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    (b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs).p.privateGap = n^2 := rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenSourceParameters.lean
section

/-! # Scalar and directory parameters of the original selected source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- The five geometry directories that were serialized into the physical
signed-task parameters. -/
def Parameters.sourceDirectories (p : Parameters) : GeometryDirectories :=
  ⟨p.sorted,p.padded,p.stops,p.bundlePayload,p.bundleInverse⟩

end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- Recovering the directory and counts from the deployed layout yields
the very physical parameters used by the canonical report source. -/
theorem JointSchedule.frozenSignedTask_sourceParameters (l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    let sa := b.frozenSignedTask cube (l+1) l size headerFactor initial dir profile ceiling outputs field dirs
    physicalParameters sa.cube sa.p.sourceDirectories (l+1) sa.p.report.bundles sa.p.report.marked
      (pairedTableParameters (l+1) size) (Nat.clog 2 (stretch b.ρ (l+1)*(2*l+1)+1))
      (Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.word (l+1)) sa.p.siteWidth sa.p.bodyCap = sa.p := rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReportArena.lean
section

/-! # Identifying the issued signed report arena with the frozen task's cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Cover Crossing Epoch PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Packing RoutingISA TeamScales _root_.OAI.Computability.BorderVNP.Cube GeometryAdvice TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m} {S : SiteSchedule G}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The finite numbering of the attained geometry and the frozen physical
lengths define the same routed packet, vertex and receiving-cell banks. -/
theorem JointSchedule.frozenSignedTask_reportCube (k size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : SignedTaskArena.GeometryDirectories)
    {r R d T cells : ℕ} (length : r=stretch b.ρ (k+1))
    (level : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=d+1)
    (epochsEq : T=epochs s.τ (k+1)) (teams : R=b.physical.teamsPred (k+1))
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells) :
    let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field (b.physical.word (k+1))
    (b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs).cube =
      (CubeArena.selectedSizes base (alphabet s.α (k+1)) ((R+1)*exterior ((s.τ:ℝ)/5) r (k+1))
        cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Epoch.Cube D) (d+1)))
        dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width := by
  have count : cells=CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d+1) T) := by
    simpa only [CoverScale.sites,Fintype.card_fin] using (Fintype.card_congr number).symm
  dsimp only [frozenSignedTask]
  rw [←length,level,←epochsEq,←teams,count]

/-- The complete signed task also agrees. Both forms use the very same
finite scalar numbering and length-only report reservation. -/
theorem JointSchedule.frozenSignedTask_reportLayout (k size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : SignedTaskArena.GeometryDirectories)
    {r R d T cells : ℕ} (length : r=stretch b.ρ (k+1))
    (level : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=d+1)
    (epochsEq : T=epochs s.τ (k+1)) (teams : R=b.physical.teamsPred (k+1))
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells) :
    let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field (b.physical.word (k+1))
    let frozen := b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs
    let reported := (CubeArena.selectedSizes base (alphabet s.α (k+1)) ((R+1)*exterior ((s.τ:ℝ)/5) r (k+1))
        cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Epoch.Cube D) (d+1)))
        dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width
    frozen=⟨reported,cube.cubeID G,frozen.p⟩ := by
  have count : cells=CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d+1) T) := by
    simpa only [CoverScale.sites,Fintype.card_fin] using (Fintype.card_congr number).symm
  dsimp only [frozenSignedTask]
  rw [←length,level,←epochsEq,←teams,count]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedRawWriterRoom.lean
section

/-! # Unchecked-declaration arithmetic on the actual selected signed cube arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA RoutingISA.CubeArena ExternalSew
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- Arithmetic bounds used before the accepting cube/label tests. In particular they
apply to declarations whose replay returns zero or whose later data checks fail. -/
structure SelectedRawWriterRoom (ar : CubeArena.Layout) (dir : Directory.Layout)
    (w X next profile gates outputs width : ℕ) : Prop where
  template : ar.header = CubeHeaderInstall.geometryInputs (next+7*dir.candidates) profile gates outputs width w
    ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
  million : 1000000 < 2^w
  scaled : 1000000*X*dir.teams < 2^w
  totalScaled : 1000000*(dir.teams*X)*dir.teams < 2^w
  rawSpace : 1000000*(ar.stop+3*dir.teams*(dir.processors*dir.literal))+2*ar.stop < 2^w
  labels : ∀ wires ≤ 2*dir.teams*X,
    _root_.OAI.Computability.BorderVNP.Cube.LabelIndex.wordEnvelope ar.alphabet
      (wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w

  two : 2 ≤ ar.header.d
  replay : ∀ frame, frame+112 ≤ ar.header.header → ar.ReplayRoom w frame

  placement : let origin := GeometryAdvice.Allocation.dest (next+7*dir.candidates) profile gates outputs width
    let tabs := Packing.RoutingOutputs.bases origin ar.cables ar.cells dir.entries
    dir.description ≤ dir.literal →
    ar.cables*3+Packing.RoutingOutputs.count ar.cables ar.cells dir.entries (dir.teams*dir.sites)+
      (ar.cells+(dir.entries+ar.cells)+37) ≤ outputs →
    ∀ extent ≤ ar.cellStride,
      Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent) < 2^w

/-- The scale selected before the field, chart and raw declaration pays the exact
directory volume of the frozen program, the largest candidate histogram and all
intermediate label-index products. Only the allocated end of the geometry table
enters the address bound; its real gate program can use any index up to that end. -/
theorem JointSchedule.eventually_selected_raw_writer_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := exterior ξ r n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*((R+1)*V)
      ∀ desc next profile gates outputs width : ℕ,
        let dir := freeDirectory R r (literal s.α n) (b.physical.link n) V (blockWidth (r*n) V) ((epochCopies S)^T*V) desc
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base (_root_.OAI.Computability.BorderVNP.Cube.alphabet s.α n) ((R+1)*X) cells cables dir.candidates (R+1) r n profile
        base ≤ 2*r*n → SelectedRawWriterRoom (sizes.selected cube.pred cube.b cube.h cube.copies cube.width)
          dir w X next profile gates outputs width := by
  let order := cube.pred+1
  let limit := LocalRow.templateLimit cube.pred cube.b cube.h cube.copies cube.width
  filter_upwards [b.eventually_cube_primitives cube,b.eventually_selected_histogram_room cube,
    b.eventually_word_capacity 1000000 3,b.eventually_word_capacity 9216 (4+6*order),
    b.eventually_word_capacity limit 0,b.eventually_declaration_room cube,b.eventually_selected_placement_words,
    eventually_ge_atTop 2] with n prim hist big env fixed caps placement large
  have hn : 1 ≤ n := by omega
  intro r R w ξ X start V T cells cables desc next profile gates outputs width dir base sizes baseFit
  let Z := r*n+1
  let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
  have hr : 1 ≤ r := stretch_one ..
  have nz : n ≤ Z := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have team : R+1 ≤ Z := prim.2.2.1.trans nz
  have traffic : (R+1)*X ≤ Z^2 := prim.2.2.2.2.1
  have aPos : 0 ≤ (s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have literalFit : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show (1:ℝ)-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have volume : (R+1)*(r*literal s.α n) ≤ Z^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul team ((Nat.mul_le_mul_left _ literalFit).trans (Nat.le_succ _))
  have scaled : 1000000*((R+1)*X)*(R+1) < 2^w := by
    have small := Nat.mul_le_mul traffic team
    calc
      _ = 1000000*(((R+1)*X)*(R+1)) := by ring
      _ ≤ 1000000*(Z^2*Z) := Nat.mul_le_mul_left _ small
      _ = 1000000*Z^3 := by ring
      _ < _ := big.2.2.1
  have largeN : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have sy : 2 ≤ ar.header.d := Nat.lt_ceil.mpr (by
    simp only [Nat.cast_one]; exact Real.one_lt_rpow largeN (by linarith only [αpos]))
  refine ⟨rfl,prim.2.2.2.2.2.2.1,?_,scaled,?_,?_,sy,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left X (Nat.succ_pos _)))).trans_lt scaled
  · change 1000000*(ar.stop+3*(R+1)*(r*literal s.α n))+2*ar.stop < 2^w
    have mass := Nat.mul_le_mul_left (3*(R+1)) (Nat.mul_le_mul_left r literalFit)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000000
      (Nat.add_le_add_left mass ar.stop)) (2*ar.stop)).trans_lt (hist dir next profile gates outputs width baseFit)
  · intro wires fit
    have zy : 1 ≤ Z^order := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have zz : 1 ≤ Z^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have labels : ar.alphabet ≤ Z^order :=
      Nat.pow_le_pow_left (prim.2.1.trans nz) order
    have vol : wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))+1 ≤ 6*Z^2 := by
      change wires+((R+1)*(3*(r*literal s.α n)))+1 ≤ _
      change wires ≤ 2*(R+1)*X at fit
      have wide : wires ≤ 2*((R+1)*X) := by simpa [Nat.mul_assoc] using fit
      have v := Nat.mul_le_mul_left 3 volume
      have eqn : (R+1)*(3*(r*literal s.α n)) = 3*((R+1)*(r*literal s.α n)) := by ring
      omega
    change 4*(wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))+1)^2*(ar.alphabet+1)^6 < 2^w
    calc
      _ ≤ 4*(6*Z^2)^2*(2*Z^order)^6 := Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left vol 2)) (Nat.pow_le_pow_left (by omega) 6)
      _ = 9216*Z^(4+6*order) := by rw [pow_add Z 4 (6*order), Nat.mul_comm 6 order, pow_mul Z order 6]; ring
      _ < _ := env.2.2.1
  · intro frame before
    have space : 1000000*(ar.stop+3*(R+1)*(r*n))+2*ar.stop < 2^w :=
      hist dir next profile gates outputs width baseFit
    have fixedWord : limit < 2^w := by simpa using fixed.2.2.1
    have cap := (caps (((R+1)*X:ℕ):ℝ) (le_refl _)).2
    change ar.ReplayRoom w frame
    refine ⟨rfl,by omega,Nat.mul_pos prim.2.2.2.2.2.1 cube.block_pos,
      FixedCube.packet_bank_pos cube,before,by omega,fixedWord,?_⟩
    exact Nat.lt_trans (Nat.lt_succ_self _) cap
  · intro origin tabs short table extent fits
    exact placement desc next profile gates outputs width cables cells (short.trans literalFit) baseFit table extent fits

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenRawLabelEnvelope.lean
section

/-! # The chosen signed seed pays the native label scanner on its actual public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {σ : Type} [Fintype σ] (x : σ → Bool)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
local notation "M" => plan.compiled.machine
local notation "leaf" => plan.frozenLeaf G₀ order position W code siteID edgeID portID table x

local notation3 (prettyPrint := false) "geom" => (plan.execute G₀ order position σ).choose.eval x

variable {X c : ℕ} (widths : plan.SewnWidths count link X (1/2))
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins:=pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "state" => ((packHistory leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((state).route.origin v))

include widths in
/-- Integral width of the real numbered-cell network, after installing any late private
literals on the signed template and selecting any path back to the frozen initial state. -/
theorem frozen_signed_intercell_width : intercellWidth net cell ≤ (R+1)*X := by
  let tile (v : (net).Site) := reduceMove (depth S (d+1) T) ((state).route.origin v)
  have ren : intercellWidth net cell = intercellWidth net tile := by
    unfold intercellWidth
    congr 1
    funext edge
    exact propext (not_congr number.injective.eq_iff)
  rw [ren]
  exact (widths G₀ order position table geom (leaf).property q).2.2 le_rfl

include widths in
/-- All intermediate arithmetic of the candidate label program is in range
when fed the actual numbered sewn network used by the terminal writer. -/
theorem frozen_signed_label_envelope {ar : RoutingISA.CubeArena.Layout} {dir : Directory.Layout}
    {w₀ next profile gates outs field : ℕ}
    (room : SelectedRawWriterRoom ar dir w₀ X next profile gates outs field) (teams : dir.teams = R+1) :
    BorderVNP.Cube.LabelIndex.wordEnvelope ar.alphabet
      (intercellWidth net cell+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w₀ := by
  apply room.labels
  rw [teams]
  have cap := plan.frozen_signed_intercell_width p fit W position code siteID edgeID portID table x free
    count widths q number
  exact cap.trans (Nat.mul_le_mul_right X (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenSuppliedRoom.lean
section

/-! # The real sewn port bank and all original opaque rows fit the selected cell stride -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {σ : Type} [Fintype σ] (x : σ → Bool)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
local notation "M" => plan.compiled.machine
local notation "leaf" => plan.frozenLeaf G₀ order position W code siteID edgeID portID table x

local notation3 (prettyPrint := false) "geom" => (plan.execute G₀ order position σ).choose.eval x

variable {c : ℕ} (loads : plan.SewnCellLoads count link)
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins:=pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "state" => ((packHistory leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((state).route.origin v))

include loads in
/-- The supplied bank is bounded by the expanded records of this very frozen leaf, including
all physical ports at its reached, numbered cell. -/
theorem frozen_signed_supplied_width (v : Fin c) :
    Packing.CellAddresses.suppliedSize net cell v ≤ TeamScales.width (k+1) (1/5) := by
  let tile (z : (net).Site) := reduceMove (depth S (d+1) T) ((state).route.origin z)
  have test : (fun z : (net).Site => cell z=v) = (fun z => tile z=number.symm v) :=
    funext fun _ => propext number.eq_symm_apply.symm
  have measured := (loads G₀ order position W code siteID edgeID portID table geom (leaf).property q (number.symm v)).2
  have supplied (prior payload : (net).Site → ℕ) :
      Packing.CellAddresses.suppliedSize net cell v ≤ localRecords net true prior payload (fun z => tile z=number.symm v) := by
    rw [←test]
    exact (Nat.le_add_left ..).trans (Packing.CellAddresses.wireCapacity_le net cell v prior payload)
  exact (supplied _ _).trans measured

include loads in
/-- Both size premises of private publication for the actual receiving cell. The full
scanner visits every original row. The cell writer retains just its own placed rows. -/
theorem frozen_signed_placement_extents {J bytes gap extent : ℕ} (original : Fin J → (net).Site)
    (full : ∀ supplied ≤ TeamScales.width (k+1) (1/5), supplied+gap+J*bytes ≤ extent) :
    ∀ v, (Packing.CellAddresses.suppliedSize net cell v+gap+
      (∑ j, if cell (original j)=v then bytes else 0) ≤ extent) ∧
      Packing.CellAddresses.suppliedSize net cell v+gap+J*bytes ≤ extent := by
  intro v
  have bound := full _ <| plan.frozen_signed_supplied_width p fit W position code siteID edgeID portID table x free
    count loads q number v
  have localRows : (∑ j, if cell (original j)=v then bytes else 0) ≤ J*bytes := by
    calc
      _ ≤ ∑ _ : Fin J, bytes := Finset.sum_le_sum fun j _ => by split <;> simp
      _ = _ := by simp
  exact ⟨(Nat.add_le_add_left localRows _).trans bound,bound⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual stride pays for the supplied lanes, the signed report gap and
all original descriptions, even in a scanner that visits the entire original
roster independently of the actual placement. -/
theorem JointSchedule.eventually_frozen_supplied_directory (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let axes := Fintype.card (Cube D)
      let tiles := GridHosts.tileCount axes d
      let J := (epochCopies S)^T*tiles
      let bytes := seedDescriptionWidth n r axes d (header*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
      ∀ gap supplied : ℕ, gap ≤ n^2 → supplied ≤ TeamScales.width n (1/5:ℝ) →
        supplied+gap+J*bytes ≤ 3*(r*n)^2+1 := by
  filter_upwards [b.eventually_programSeedStorage header,b.eventually_lengths 0,eventually_ge_atTop 15] with n stored geom hn
  intro r d T axes tiles J bytes gap supplied hg hsup
  have pos : 1≤n := by omega
  have hr : 1≤r := stretch_one ..
  have rn : n≤r*n := Nat.le_mul_of_pos_left n hr
  have exponent : 2*(s.α:ℝ)≤1 := by linarith [s.alpha_small]
  have num : b.physical.teamsPred n+1 ≤ n := by
    exact_mod_cast geom.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) exponent).trans_eq (Real.rpow_one _))
  have teams : width n s.α * (epochCopies S)^T ≤ n := by
    rw [(b.sizes pos).1] at num
    exact num
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast pos
  have one : width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have alpha : 0≤(s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have ls : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1-(s.α:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _))
  have paid : J*bytes ≤ width n s.α*(epochCopies S)^T*r*(literal s.α n/2) := stored.2.2.2.2
  have tot : J*bytes ≤ (r*n)^2 := by
    calc
      _ ≤ n*r*n := paid.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r teams) ((Nat.div_le_self _ _).trans ls))
      _ ≤ _ := by rw [Nat.mul_comm n r,pow_two]; exact Nat.mul_le_mul_left _ rn
  have small : supplied ≤ (r*n)^2 := by
    exact (hsup.trans one).trans (rn.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hr pos)))
  have reserved := hg.trans (Nat.pow_le_pow_left rn 2)
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenIntervalBudget.lean
section

/-! # Physical report interval bounds at the chosen frozen task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open ExternalSew EnrichedOuter RoutingISA RoutingISA.SignedTaskArena TeamContraction.ProcessorSlots
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K)
    {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- Quantities consumed by the original report-directory traversal. All
bounds apply to the same word width, exponent and physical cell stride. -/
structure FrozenIntervalBudget (S : SiteSchedule e) (n r d T copies header link w exponent : ℕ)
    (p : SignedTaskArena.Parameters) : Prop where
  batch : 1 ≤ r
  short : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link
  word : 60*logWidth r n ≤ w
  gap : p.privateGap = n^2
  gadgets : 0<p.report.gadgets
  scale :
    let axes := Fintype.card (Cube D)
    let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
    let mass := S.publicProgramFactor^T*initialMass (D:=D) n r d copies header
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) p.report.countWidth
      p.report.gadgets mass (max (tableLimit e) (max 8 cap)) (signedMarkedLimit copies cap coeff mass)
      ((logWidth r n+1)^exponent)
  storage :
    let axes := Fintype.card (Cube D)
    let count := (epochCopies S)^T*GridHosts.tileCount axes d
    let size := seedDescriptionWidth n r axes d (header*logWidth r n)
      (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
    ∀ {cells : ℕ} (home : Fin count → Fin cells) (c : Fin cells) (g x : ℕ), g≤n^2 →
      x≤TeamScales.width n (1/5) → x+g+(∑ i, if home i=c then size else 0) ≤ 3*(r*n)^2+1

/-- One sufficiently large length pays for the receives of every returned
team and every source selected later. The published task uses the actual
cube-scalar numbering, reserved gap, gadget count and native word.
The sewn-record bound is available on the same threshold and supplies
the scalar premise of `storage` on every attained cell. -/
theorem JointSchedule.eventually_frozen_interval_budget (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (header : ℕ) (large : E+2 ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let copies := TeamScales.width n s.α
      let w := b.physical.word n
      let link := b.physical.link n
      (∀ work (plan : SeedPlan S n r d T copies header work)
        (count : (fan S)^T*copies=b.physical.teamsPred n+1), plan.SewnCellLoads count link) ∧
        ∀ l size (initial : StartupArena) (dir : Packing.Directory.Layout)
          (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
          let task := b.frozenSignedTask cube n l size header initial dir profile ceiling outputs field dirs
          FrozenIntervalBudget S n r d T copies header link w (E+2) task.p ∧
            (∀ z : e.Entry, cube.scalarNumber e (.inl z) ≤ task.p.report.gadgets-1) ∧
            (∀ z : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
              cube.cubeID e z ≤ task.p.report.gadgets-1) := by
  let g := Fintype.card (e.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  filter_upwards [b.eventually_signed_received_scale header g large,b.eventually_frozen_supplied_directory header,
    b.eventually_signed_grid,b.eventually_signedSewnCellLoads header,b.eventually_directory_word,eventually_ge_atTop (2^60)]
    with n scale bank grid loads wide hn
  intro r d T copies w link
  constructor
  · intro work plan count
    exact (loads work plan).choose_spec
  intro l size initial dir profile ceiling outputs field dirs task
  have numbers := b.frozenSignedTask_scalarNumbers e cube n l size header initial dir profile ceiling outputs field dirs
  have hr : 1≤r := stretch_one ..
  have logLo : 60 ≤ logWidth r n := by
    rw [Shortening.PublicCapacity.public_logWidth,← Nat.clog_pow 2 60 (by decide)]
    exact Nat.clog_mono_right _ (hn.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr)))
  have word : 60*logWidth r n ≤ w := by
    apply le_trans _ wide.2
    rw [pow_two]
    exact Nat.mul_le_mul_right _ logLo
  refine ⟨⟨hr,grid.2.2,word,rfl,numbers.2.1,scale,?_⟩,numbers.2.2.1,numbers.2.2.2.1⟩
  intro axes count bytes cells home c gap x hg hx
  have rows : (∑ i : Fin count, if home i=c then bytes else 0) ≤ count*bytes := by
    calc
      _ ≤ ∑ _ : Fin count, bytes := Finset.sum_le_sum fun i _ => by split <;> simp
      _ = _ := by simp
  exact (Nat.add_le_add_left rows _).trans (bank gap x hg hx)

end Diagonal

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
local notation "budget" => boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)
local notation "word₀" => 60*logWidth r (k+1)
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
local notation "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S:=S) (start:=d+1) (P:=Fin tiles)
  (bits:=fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape:=boundaryShape S (d+1)) (w:=word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words)
  good : Admissible goodState 0)

variable {c : ℕ} (loads : plan.SewnCellLoads count link)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins:=pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "state" => ((packHistory (Pack:=Admissible goodState) (K:=fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((state).route.origin v))

include W code siteID edgeID portID loads in
/-- Each numbered cell of the attained signed network reads at most the
supplied-word allowance. The bound holds for every accepted public word
spelling of the seed before the report scanner reads private choices. -/
theorem supplied_width_on_source_words (v : Fin c) :
    Packing.CellAddresses.suppliedSize net cell v ≤ TeamScales.width (k+1) (1/5) := by
  let tile (z : (net).Site) := reduceMove (depth S (d+1) T) ((state).route.origin z)
  have test : (fun z : (net).Site => cell z=v) = (fun z => tile z=number.symm v) :=
    funext fun _ => propext number.eq_symm_apply.symm
  have measured := (loads G₀ order position W code siteID edgeID portID table words good q (number.symm v)).2
  have supplied (prior payload : (net).Site → ℕ) :
      Packing.CellAddresses.suppliedSize net cell v ≤ localRecords net true prior payload (fun z => tile z=number.symm v) := by
    rw [←test]
    exact (Nat.le_add_left ..).trans (Packing.CellAddresses.wireCapacity_le net cell v prior payload)
  exact (supplied _ _).trans measured

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenPrivateFunding.lean
section

/-! # Admissible private report funding before selection of an execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open ExternalSew EnrichedOuter RoutingISA RoutingISA.SignedTaskArena TeamContraction.ProcessorSlots
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K)
    {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}


/-- Simultaneous funding for each frozen task and each original sewn grid at length `n`. -/
def FrozenPrivateFundingAt (b : JointSchedule.{0} s (E+1) dlog Q A B j) (header n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let T := epochs s.τ n
  let copies := TeamScales.width n s.α
  let w := b.physical.word n
  let link := b.physical.link n
  (∀ work (plan : SeedPlan S n r d T copies header work)
    (count : (fan S)^T*copies=b.physical.teamsPred n+1), plan.SewnCellLoads count link) ∧
    ∀ l size (initial : StartupArena) (dir : Packing.Directory.Layout)
      (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
      let task := b.frozenSignedTask cube n l size header initial dir profile ceiling outputs field dirs
      FrozenIntervalBudget S n r d T copies header link w (E+2) task.p ∧
        (∀ z : e.Entry, cube.scalarNumber e (.inl z) ≤ task.p.report.gadgets-1) ∧
        (∀ z : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
          cube.cubeID e z ≤ task.p.report.gadgets-1)

/-- The private report budget holds uniformly before choosing the original grid, reader or pin. -/
theorem JointSchedule.eventually_frozen_private_funding (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (header : ℕ) (large : E+2 ≤ dlog) : ∀ᶠ n : ℕ in atTop, FrozenPrivateFundingAt cube b header n :=
  b.eventually_frozen_interval_budget cube header large

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReaderBounds.lean
section

/-! # Reader widths on the selected frozen seed and its actual packet volume -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E K₀ Gadget : Type} [Field K] [Field E] [Field K₀]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {σ : Type} [Fintype σ] (x : σ → Bool)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) (Fintype.card (Cube D)) d)
local notation "G₁" => SewnTape.wiring p fit free pins
local notation "M" => plan.compiled.machine
local notation "leaf" => plan.frozenLeaf G₀ order position W code siteID edgeID portID table x
local notation "bank" => canonicalBank (G := G₁) hg (gridRoom G₁ (Fintype.card_pos : 0 < tiles))

variable (cube : FixedCube K₀) {extra E₀ deg Q₀ A B j cut : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (E₀+1) deg Q₀ A B j)
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D := D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))

/-- The row-major finite enumeration used in the assigned packet expansion. -/
noncomputable local instance readerTeamFinite {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

variable (packet : ∀ q, PacketPlacement (Port (fan S) (Fin copies × Unit) T)
      cube.pred (BorderVNP.Cube.alphabet scales.α (k+1)) cube.b cube.h cube.copies (EnrichedTape.network p fit position free count plan.compiled.machine
        (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x) rfl q))
    (cubePos : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
local notation "volume" => ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1) : ℕ)
local notation "alphabet" => BorderVNP.Cube.alphabet scales.α (k+1)
local notation "Paths" => EnrichedTape.assignedPath p fit W position free count M leaf rfl y hy pos hg packet cubePos bank
local notation "terms" => EnrichedTape.assigned p fit W position free count M leaf rfl y hy pos hg packet cubePos bank

include length room batch candidate groups depthEq time small in
/-- Every original assigned path satisfies the four numerical reader tests, using the
actual initial program's expanded bank fields and the common exterior reservation.
The packet equality is the block count of the selected finite cube labeling. -/
theorem frozen_assigned_reader_bounds
    (packed : ∀ q, (packet q).blocks = BorderVNP.Cube.Physical.blocksFor volume (cube.h*cube.b) (alphabet^(cube.pred+1)))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (raw : Fin pins → Bool) (u : Paths raw) (degree : ℕ) :
    let z := terms ord raw u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift z.exponents) ∧
    (∀ l, z.exponents l < 2^b.physical.tally (k+1)) ∧
    (∀ g, (∑ team, z.counts team g) < 2^b.physical.multBits (k+1)) ∧
    (∀ g, (∑ team, z.counts team g) < 2^b.physical.tally (k+1)) := by
  have cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ) := by
    rw [depthEq,batch]
    exact length.cover.2.2.2.1
  have expanded := plan.frozenLeaf_bankCap G₀ order position W code siteID edgeID portID table x
  exact EnrichedTape.assigned_reader_bounds (D := D) (m := m) (k := k) (s := s) (r := r) (R := R)
    («axes» := Fintype.card (Cube D)) (gridDepth := d) (start := d+1) (copies := copies) (T := T)
    (regs := regs) (rw := w) (ec := ec) (width := width) (a := a) (order := order) (pins := pins) (link := link)
    (Gadget := Gadget) (E := E) (K := K) (cs := cube.width) p fit W position free count M leaf rfl y hy pos hg packet cubePos bank
    cube scales b room batch candidate groups rfl rfl _ cover small expanded time.le ord raw u volume le_rfl (packed u.1) degree

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedReaderClock.lean
section

/-! # Native reader time on a lead-team return with arbitrary other claims -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena RoutingISA.Evaluator
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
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

/-- Charge the true immutable gate table on the memory of any returning signed
finish. The lead pin run supplies the row and column bits, and the returned
allocator supplies the possibly wrapped words from the other teams' claims. -/
theorem ChosenReader.returnedClaimTicks {sites t link inner length : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) {loadedBank : Bank w} (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    {startBank : Bank w} {startMem : Memory w} {claim : List (List Bool)} {claimWidth : ℕ}
    {rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ}
    (receipt : PositiveFields.FinishInput 0 rows claimWidth pub mac startBank startMem claim)
    (finish : Returns (Evaluator.finishExpansion Evaluator.signedOccurrences) pub mac startBank startMem)
    (bankOut : finish.val.2.2=out) :

    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr loadedBank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    receipt.post.localBase+(par+Fintype.card J)+(T+1)*(par+Fintype.card J)+(par+Fintype.card J)+(par+Fintype.card J)+1=l.tallyBits →
    ∀ next : Returns Evaluator.leadEntry pub mac finish.val.2.1 out, traceCost next.val.1 ≤ 7+reader.charge := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom output next
  have pklen : packet.entry.length = 6+3*reader.gates+u := payload_length ..
  have small : readings pub 0+24<2^w := by change (pub 0).val+24<2^w; omega
  have pinSource := SignedTaskArena.lead_pin_words W col row ext A.ibase A.hbase star pub mac boot bank
    loaded.input loaded.frame.pins small stride total room fits sep selected tape
  have control := SignedTaskArena.reader_packet_after loaded op
    (fun k hk ↦ frame ▸ kept.control k (List.mem_cons_of_mem 0 hk)) (fun j hj ↦ kept.dense j hj)
  have addr := l.reader_layout (w:=w) (pin:=pin) (row:=A.ibase) (col:=A.hbase) (dense:=A.dense)
    (v:=v) (k:=reader.gates) gdim (by simpa only [pdim] using rowRoom) (by simpa only [pdim] using colRoom)
  rw [pdim] at addr
  apply reader.leadTicks_le pub mac finish.val.2.1 out (l.valuation w) start A.dense A.ibase A.hbase l.tallyBits
    extension _ next
  intro _
  refine ⟨addr denseRoom endRoom,frame ▸ fr,pklen ▸ control.1,control.2,?_⟩
  let a := receipt.post.arenaFor receipt.operands.length receipt.raw (par+Fintype.card J) (T+1) (0 : Fin (T+1)).val claimWidth
  let value (c : Fin (par+Fintype.card J)) := (∑ i : Fin (T+1), DiagonalTallyRAM.claimWord (w:=w) a.frame claim i.val c.val).val
  let power (i : Fin par) := value (Fin.castAdd (Fintype.card J) i)
  let gadget (g : J) := value (Fin.natAdd par (Fintype.equivFin J g))
  refine ⟨_,sourceAddress_value out A.ibase A.hbase l.tallyBits row col power gadget
    (fun j => (kept.row j.val j.isLt).trans (pinSource.1 j)) (fun j => (kept.col j.val j.isLt).trans (pinSource.2 j)) ?_ ?_⟩
  · intro i j
    have bit := (receipt.returned finish).2 (Fin.castAdd (Fintype.card J) i) j.val j.isLt
    rw [output,bankOut] at bit
    simpa only [power,value,a,Fin.val_zero,Fin.val_castAdd,Nat.add_assoc,word,wordBit] using bit
  · intro g j
    have bit := (receipt.returned finish).2 (Fin.natAdd par (Fintype.equivFin J g)) j.val j.isLt
    rw [output,bankOut] at bit
    simpa only [gadget,value,a,Fin.val_zero,Fin.val_natAdd,Nat.add_assoc,word,wordBit] using bit

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedReaderClock.lean
section

/-! # Charging the actual lead reader before agreement of all shared tallies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open RoutingISA.Evaluator DiagonalTallyRAM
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

/-- On a returning lead-team finish the serialized sums of the actual common
claims supply binary inputs to this chosen reader. Its charged clock covers
every return, including a subtotal which a different team rejects. -/
theorem ChosenReader.leadTicks_after_finish {sites t link inner length : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    (subt : ℕ) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) {loadedBank : Bank w} (boot : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    {pre : Bank w} {postCells : Memory w} (claims : List (List Bool))
    (rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ)
    (h : PositiveFields.FinishInput 0 rows subt pub mac pre postCells claims) (arena : h.post=l.after)
    (z : Returns (finishExpansion signedOccurrences) pub mac pre postCells) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr loadedBank boot →
    pub 20=word w start → (pub 0).val=A.frame →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    A.next ≤ l.cube.header.header → bits ≤ A.count → packet.entry.length*w ≤ A.copied →
    l.endAddress w u v reader.gates < 2^w →
    (∀ k < l.after.start, k≠(pub 0).val+35 → h.selected k=postCells k) →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 postCells →
    ∀ ret : Returns leadEntry pub mac z.val.2.1 z.val.2.2, traceCost ret.val.1 ≤ 7+reader.charge := by
  intro u v start packet source pins loaded op frame stride total width fits sep geometry index advice endFit protect before ret
  have packetLen : packet.entry.length=6+3*reader.gates+u := payload_length ..
  have room := l.reader_room A geometry index (packetLen ▸ advice) endFit
  have alloc := h.allocation
  have cap := h.capacity
  rw [arena] at alloc cap
  have kept := ReaderKept.after_finish A packet.entry.length bits l h.raw (par+Fintype.card J) (T+1) 0 subt pub mac pre h.bank
    boot selected.val.2.2 postCells h.selected h.earlier h.operands claims h.prepare protect alloc z.property frame advice
    index geometry cap before
  have dimEq : l.dim=par+Fintype.card J := by rw [Layout.dim,pdim,←gdim]
  exact reader.returnedClaimTicks l A pdim gdim extension W star ext row col f off copied pub mac hdr bank boot
    z.val.2.2 selected tape h z rfl loaded op frame room.1 stride total width fits sep kept room.2.1 room.2.2.1
    room.2.2.2 endFit (by rw [arena,Layout.tallyBits,dimEq,teams]) ret

end Diagonal

end BorderVNP
end Computability
end OAI

end
