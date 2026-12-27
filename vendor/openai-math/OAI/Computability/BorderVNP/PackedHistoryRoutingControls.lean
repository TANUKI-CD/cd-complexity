-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedFieldBoundSites
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.PackedFrozenSeedRead
import OAI.Computability.BorderVNP.PackedFinalTieTerminal
import OAI.Computability.BorderVNP.DiagonalRoutingHeaderOperands
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds

-- OAI/Computability/BorderVNP/DiagonalSignedSeedSchedule.lean
section

/-! # A common calibration for the signed grid, sparse private calls and live field reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing TeamScales RoutingISA PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] (G : PaidIdentity F D m)

/-- The complete initial payload on this same physical grid fits the
half-power budget used to bound all scalar multiplicities in the reader. -/
theorem JointSchedule.eventually_signed_seed_mass {S : SiteSchedule G} {a extra E deg Q A B j : ℕ}
    {scales : EpochScales S a extra} (b : JointSchedule scales E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      1+initialMass (D:=D) n r (CoverScale.initialDepth (Cube D) r n-1) (width n scales.α) header ≤
        width n (1/2:ℝ) := by
  filter_upwards [b.eventually_programSeedStorage header,eventually_ge_atTop 1] with n paid hn
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let mass := initialMass (D:=D) n r d (width n scales.α) header
  let T := epochs scales.τ n
  have pos : 0 < S.publicProgramFactor^T := Nat.pow_pos (by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity)
  have old : mass ≤ S.publicProgramFactor^T*mass := Nat.le_mul_of_pos_left _ pos
  have fit : 7*(S.publicProgramFactor^T*mass) ≤ width n (1/5:ℝ) := paid.2.1
  have nonzero : 0 < mass := by
    have base (a b c : ℕ) : 0 < a+12+b+c := by omega
    exact base _ _ _
  have widen : width n (1/5:ℝ) ≤ width n (1/2:ℝ) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  change 1+mass ≤ width n (1/2:ℝ)
  omega

/-- The actual grouped verifier before its private literals, coefficients and
raw input pins are filled. The start depth and copy count are chosen by the same
scales as the native processor. -/
def SignedSeedAt {S : SiteSchedule G} {a extra : ℕ} (scales : EpochScales S a extra)
    (hm : 0 < m) (header Q A a₀ B b₀ J j n r : ℕ) : Prop :=
  let d := CoverScale.initialDepth (Cube D) r n-1
  let T := epochs scales.τ n
  let copies := width n scales.α
  let w := 60*logWidth r n
  let mass := initialMass (D := D) n r d copies header
  ∃ plan : SeedPlan S n r d T copies header Q, ∃ wr : WidthRanges S (d+1) T w,
    EnrichedOuter.Machine.LocalSizes (r := r) (n := n) A a₀ B b₀ J j plan.compiled.machine ∧
    plan.TapeWithin S wr hm ∧ 2*(S.publicProgramFactor^T*mass) < 2^w ∧ Compiled.HookRoom S T w mass ∧
    1+mass ≤ width n (1/2:ℝ)

/-- Select the shortening, actual sparse interpreter and two stretch exponents
once. At every subsequent reader charge, one length threshold supplies the wired
seed, measured public compiler, sparse private clock, all numerical tally fields,
and the checked signed startup for every chart in the stated characteristic. -/
theorem exists_signed_seed_schedule (φ : K →+* F) (q : ℕ) (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∀ extra : ℕ, ∃ scales : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ header E d Q A T B j H R k phaseDegree routeK fixed finishCost readerCost : ℕ, ∃ A₀ a₀ B₀ b₀ J₀ j₀ : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{0} scales (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      ∀ (cut : ℕ) (f : ℕ → ℕ), PolynomiallyBounded f → ∀ c t : ℕ, ∀ᶠ n : ℕ in atTop,
        let r := stretch b.ρ n
        let time := scales.signedWindows phaseDegree routeK fixed finishCost readerCost n r
        LengthBudget b cut n ∧ selectedReceiptAt.{0,1} S scales C p n r ∧
        SignedSeedAt G scales hm header Q A₀ a₀ B₀ b₀ J₀ j₀ n r ∧ PrivateCellBudgetAt A T B j H R k n r ∧
        SparseExterior.PrivateCallsAt A T B j H R k n r ∧
        ReaderTallyInputsAt cube b n ∧ SignedSitesAt G cube b φ q f c t n ∧
        time.core+time.before+time.argumentsCalls+time.finish+time.reader ≤ ticks ((scales.τ:ℝ)/5) r n := by
  obtain ⟨cube,width,S,physical,choose⟩ := exists_selected_physical_schedule K G hm minimum
  refine ⟨cube,width,S,physical,?_⟩
  intro extra
  obtain ⟨scales,C,p,batches⟩ := choose extra
  refine ⟨scales,C,p,?_⟩
  intro header E d Q A T B j H R k phaseDegree routeK fixed finishCost readerCost
  obtain ⟨A₀,a₀,B₀,b₀,J₀,j₀,v,hv,seeds⟩ := eventually_native_seed S hm scales physical header Q
  refine ⟨A₀,a₀,B₀,b₀,J₀,j₀,?_⟩
  intro limit pos
  obtain ⟨z,hz,hooks⟩ := eventually_calibrated_hook_word_room S scales (Nat.succ_pos _) header
  obtain ⟨y,hy,phases⟩ := scales.signed_clock_range phaseDegree routeK fixed finishCost readerCost (Nat.succ_pos _)
  obtain ⟨u,hu,calls⟩ := SparseExterior.eventually_private_cell A T B j H R k
  have hp : AdmissibleRange u (SparseExterior.PrivateCallsAt A T B j H R k) := by
    filter_upwards [calls] with n all
    intro r hr small M E w p U
    exact all r M E w p U hr small
  obtain ⟨b,cap,_,_,lengths⟩ := batches E d Q A T B j H R k (min limit (min u (min v (min z y))))
    (lt_min pos (lt_min hu (lt_min hv (lt_min hz hy))))
  have bounds : b.ω ≤ limit ∧ b.ω ≤ u ∧ b.ω ≤ v ∧ b.ω ≤ z ∧ b.ω ≤ y := by
    simpa only [le_min_iff] using cap
  obtain ⟨lim,process,seed,hookFit,phaseFit⟩ := bounds
  refine ⟨b,lim,?_⟩
  intro cut f hf c t
  have call := (hp.shrink process).stretched b.rho_omega.le
  have windows := (phases.shrink phaseFit).stretched b.rho_omega.le
  obtain ⟨N,native⟩ := eventually_atTop.1 (b.eventually_fixed_signed_sites G cube φ q f hf c t)
  filter_upwards [lengths cut,seeds,hooks,b.eventually_inheritedWidthInputs header,b.eventually_signed_seed_mass G header,call,
    b.eventually_reader_tally_inputs cube,windows,eventually_ge_atTop (N+1)] with n measured init hook widths mass driver digits times hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let r := stretch b.ρ (l+1)
  have grow (a : ℝ) (ha : b.ω ≤ a) : (r : ℝ) ≤ 2^(((l+1 : ℕ):ℝ)^a) := by
    apply (Nat.floor_le (by positivity : 0 ≤ (2 : ℝ)^(((l+1 : ℕ):ℝ)^b.ρ))).trans
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos l) (b.rho_omega.le.trans ha))
  obtain ⟨plan,wr,localSize,tape⟩ := init r (stretch_one ..) (grow v seed)
  let depth := CoverScale.initialDepth (Cube D) r (l+1)-1
  have hd : depth+1 = CoverScale.initialDepth (Fin (Fintype.card (Cube D))) r (l+1) := by
    simp [depth,CoverScale.initialDepth,CoverScale.factor,CoverScale.sites]
  have address := hook r (stretch_one ..) (grow z hookFit) depth hd
  exact ⟨measured.1,measured.2.1,⟨plan,wr,localSize,tape,widths.2,(fun t ht i => (address t ht i).1),mass⟩,
    measured.2.2,driver,digits,native l (by omega),times⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFixedSignedWitness.lean
section

/-! # The signed query network before the actual later literals and field advice -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Packing Packing.DeckGrid Cover TeamScales TeamContraction ProcessorSlots
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open RoutingISA RoutingISA.Evaluator CellEntries PackedHistoryCircuit.Normalized
open FieldProcessor (Scale freeWidth)
open scoped BigOperators Classical

/-- A single named verifier reads all later literal data of this native site
table on its original registered interior and exterior wiring. -/
def PrewiredSignedQuery {pc : ℕ} (D k size R r w ec a pins link axes depth : ℕ)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r w a R link (k+1) ec)
    (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2))) : Prop :=
    ∃ witness : WiredWitness
      (tapeTemplate (R := R) (r := r) (link := link) (k := k) (regs := 64) (w := w) (e := ec) (width := w+1)
        (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a)) physical fit pins)
      (Fin.last k) D axes depth order (0 : ParseTable.State (Fin (k+1) × Bool) size),
    ∀ (position : (Fin axes → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
      (L Gadget : Type) [CommRing L] (values : Gadget → L)
      (data : SiteData R r 64 32 w a) (team : Fin (R+1)) (pin : Fin pins → Bool)
      (ext : Exterior R r link → Bool),
      let installed := wiringWith physical P data pins link (k+1) ec fit
      (∑ z : witness.Hidden position, (witness.seedGrid position).value
        (fun v wires x => interpret values (witness.seedTags position z v wires x))
        (fun t _ => publicBits installed team pin ext t)) =
      MvPolynomial.map (Int.castRingHom L) (∑ int : Wires.Edge r 64 w ec (w+1) → Bool,
        ∏ t, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) size) (installed.word pin ext int team t))

set_option maxHeartbeats 1400000 in
/-- Polynomially many requested coefficient slots can be wired before
any literal or pin choice on this actual program. -/
theorem prewiredSignedQuery {pc : ℕ} (D k size R r w ec a pins link axes depth : ℕ)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r w a R link (k+1) ec)
    (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2)))
    (hr : (k+1+size+2)^24 ≤ r) : PrewiredSignedQuery D k size R r w ec a pins link axes depth physical P fit order := by
  obtain ⟨witness⟩ := exists_tapeWitness (R := R) (r := r) (link := link) (k := k)
    (regs := 64) (w := w) (e := ec) (width := w+1) (D := D) (pins := pins)
    (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a)) physical fit order size hr
  refine ⟨witness,?_⟩
  intro position L Gadget _ values data team pin ext
  exact WiredWitness.tape_seed_value (D := D) (q := axes) (depth := depth) (R := R) (r := r)
    (pins := pins) (link := link) (k := k) (regs := 64) (w := w) (e := ec) (width := w+1)
    (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a))
    (order := order) (s := size) (Gadget := Gadget) (E := L)
    physical fit witness position values (data.enrichedFree physical P (k+1) ec link) team pin ext

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    (cube : FixedCube K) {S : SiteSchedule G} {extra E d Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule scales (E+1) d Q A B j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
/-- Choose the named private verifier for the actual signed table, sorter and
selected team geometry before the field-specific reader packet, the machine's
literal contents, or either pin is known. All those later choices use its
original site names, routed fine assignments and degree-component query. -/
theorem LengthBudget.fixed_signed_query {cut k : ℕ} (bound : LengthBudget b cut (k+1))
    (axes depth pins : ℕ) (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2))) :
    let n := k+1
    let r := stretch b.ρ n
    let size := stretch b.σ n
    let R := b.physical.teamsPred n
    let w := b.physical.word n
    let ξ := (scales.τ:ℝ)/5
    let link := TeamScales.link ξ (R+1) n
    let ec := Wires.sortExponent (block ξ n)
    let eval := signedBody (cube.cubeID G)
    let P := (withStartup eval).program
    let physical := cube.signedSiteProgram G
    let a := freeWidth physical scales.α 32 64 r w n
    ∀ geo : Scale physical ((withStartup eval).slots+1) 64 32 scales.α ξ r n R w ec,
    PrewiredSignedQuery D k size R r w ec a pins link axes depth physical P geo.fits order := by
  intro n r size R w ξ link ec eval P physical a geo
  exact prewiredSignedQuery D k size R r w ec a pins link axes depth physical P geo.fits order bound.replication

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockSparseCalls.lean
section

/-! # Native argument and directory charges after sparse exterior encoding

The supplemental descriptor writer executes first. The exterior encoder reads
its output and replaces the external pointer and length of each owned task.
The last initializer reads these replacements and publishes the actual bursts
in the private directory. The charge applies at the end of initialization,
including paths whose subsequent private calls reject.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse Finset

/-- The typed entry's instruction count plus the private directory traversals
and reads of the published packed arguments. -/
def typedDirectoryTicks {w : ℕ} (tasks : ℕ → TypedBatch.Task) (f : Frame) (mt : Memory w) (count : ℕ) :=
  TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
    (∑ i ∈ range count, TypedBatch.rowCharge (fun j => (tasks j).cell.cost w) i)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+∑ i ∈ range count, ((tasks i).cell.burst w).length)

/-- At any return from the physical typed entry the cost of its event stream
and the probe lengths in its resulting directory are bounded together. -/
theorem typedDirectory_charge {w table count n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} {tasks : ℕ → TypedBatch.Task} {cells : ℕ → CellInput}
    (input : TypedDirectoryInput pub m table count n tasks cells) (run : Runs pub mac TypedBatch.entry s m es t mt) :
    traceCost es+privateDirectoryTicks pub mt ≤ typedDirectoryTicks tasks (Frame.ofMemory pub m) mt count := by
  obtain ⟨fs,u,first,cost,_⟩ := TypedBatch.entry_run pub mac s m tasks input.frame input.width input.base input.length
    input.space input.allocated input.stored input.room
  obtain ⟨events,_,image⟩ := run.unique_of_deterministic (by decide) first
  subst mt
  rw [events]
  have burst := input.placed.total_burst_le input.allocated (fun i hi => (input.room i hi).2) input.control
  unfold privateDirectoryTicks typedDirectoryTicks
  simp only [input.control.survives.1]
  exact Nat.add_le_add cost (Nat.add_le_add_left burst _)

open CellPacket.Supplement.Batch

/-- The instruction allowance of the consecutive supplemental and sparse passes,
plus the typed and private argument-directory charge on their real output. -/
def sparseCallTicks {w : ℕ} (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (tasks : ℕ → TypedBatch.Task) (f : Frame) (mt : Memory w) (count : ℕ) :=
  (17+62*count)+(SparseExterior.setup.slots+(∑ i ∈ range l.count, (owned i).charge w)+1)+
    typedDirectoryTicks tasks f mt count

/-- The actual compressed initializer charge is the supplemental native
charge for those rewritten placements together with the exterior pass. -/
theorem sparseCallTicks_eq_nativeCharge {w : ℕ} {Site : Type} (l : SparseExterior.Layout)
    (os : ℕ → SparseExterior.Owned) (source : ℕ → Owned Site) (f : Frame) (mt : Memory w) (count : ℕ) :
    sparseCallTicks l os (fun i => (os i).typed l (source i).typed) f mt count =
      nativeCharge (fun i => (os i).supplemental l (source i)) f mt count+
      (SparseExterior.setup.slots+(∑ i ∈ range l.count, (os i).charge w)+1) := by
  dsimp only [sparseCallTicks,typedDirectoryTicks,nativeCharge,SparseExterior.Owned.supplemental_typed]
  omega

/-- Replay the three native programs in their actual order. The sparse pass
reads the descriptor-writer output and the typed initializer uses the rewritten
task table in the exterior writer's precise memory image. -/
theorem sparse_preparedDirectory_charge {w table controls count n : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s m es t mt} (merge : ℕ → CellPacket.Supplement.Batch.Cell)
    (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (len : readings m ((pub 0).val+90)=count) (base : readings m ((pub 0).val+89)=table)
    (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls) (space : table+7*count ≤ 2^w)
    (controlSpace : controls+4*count ≤ 2^w)
    (source : ∀ i < count, Stored (merge i) table controls i m ∧ Room (merge i) w)
    (apart : ∀ i < count, ∀ j < i, ∀ a ∈ (merge i).sources table controls i, (merge j).Outside a)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) (tasks : ℕ → TypedBatch.Task)
    (cells : ℕ → CellInput) (fp : (pub 0).val=l.frame) (header : l.control+36 < 2^w) :
    let patched := written m merge count
    l.Loaded (readings patched) → (∀ i < l.count, (owned i).Initial l i patched) →
    (∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) →
    ∀ (compressed : Memory w), readings compressed=SparseExterior.written l owned (readings patched) l.count →
      TypedDirectoryInput pub compressed table count n tasks cells →
      Runs pub mac (.block [entry,SparseExterior.prepare,TypedBatch.entry]) s m es t mt →
      traceCost es+privateDirectoryTicks pub mt ≤ sparseCallTicks l owned tasks (Frame.ofMemory pub compressed) mt count := by
  intro patched loaded initial safe compressed image typed run
  obtain ⟨xs,u,first,cx,_,_⟩ := entry_run (pub:=pub) (mac:=mac) s m merge frame pointer len base ctrl
    space controlSpace source apart
  obtain ⟨ys,v,mv,second,cy,updated,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) u patched l owned fp loaded
    (fp ▸ frame) header initial safe
  have actual : mv=compressed := funext fun a => Fin.ext (congrFun (updated.trans image.symm) a)
  subst mv
  obtain ⟨zs,z,last,_,_⟩ := TypedBatch.entry_run pub mac v compressed tasks typed.frame typed.width typed.base typed.length
    typed.space typed.allocated typed.stored typed.room
  have ct := typedDirectory_charge typed last
  have all := first.seq (second.seq last)
  obtain ⟨events,_,out⟩ := run.unique_of_deterministic (by decide) all
  rw [events,out]
  simp only [Transmission.cost_append,sparseCallTicks]
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockSourceWindows.lean
section

/-! # Actual source layouts inside the common integer phase windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

private theorem nat_le_ceiling {j : ℕ} {x : ℝ} (h : (j:ℝ) ≤ x) : j ≤ ⌈x⌉₊ :=
  (Nat.cast_le (α:=ℝ)).mp (h.trans (Nat.le_ceil x))

private theorem nat_le_multiple_ceiling {j K : ℕ} {x : ℝ} (h : (j:ℝ) ≤ K*x) : j ≤ K*⌈x⌉₊ := by
  have b := h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil x) (Nat.cast_nonneg K))
  exact_mod_cast b

/-- Compare all five actual phase charges with the length-only windows. The
public subtotal words and output rows are measured separately, so this also
covers the signed scanner's sparse report payload. -/
theorem eventually_measuredSourceWindows {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hξ : ξ ≤ 1)
    (a D bits B C fixed F H : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hD : 1 ≤ D) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w words k u o b entries cells bundles core powers rectangle reader : ℕ)
      (l : LabelIndex.Layout) (m : ℕ → ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      let P := publicWork a α r n R
      let L := localWork a D α ξ r n R
      let geo := GeometryAdviceRate.ticks k u o b w
      let source := phaseCharges core geo fixed R V entries cells bundles (descriptorTicks l m z a g t)
        (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1) F H w words powers X rectangle reader
      let windows := uniformWindows r R X ⌈P⌉₊ ⌈L⌉₊ (512*(a+bits+1)) fixed F H
      1 ≤ r → 1 ≤ R → R ≤ M → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) → l.labels=Z → l.labels=z+1 →
      g.cells=l.cells → t.groups=g.groups → t.r+1 ≤ g.groups → g.groups ≤ l.labels →
      header.d=g.groups → header.a=a → header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n^D →
      (w+1)*words ≤ ⌈P⌉₊ → o ≤ ⌈P⌉₊ → (geo:ℝ) ≤ P →
      entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → rectangle+reader ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+g.groups.choose 2)+r+1) →
      source.core ≤ windows.core ∧ source.before ≤ windows.before ∧ source.argumentsCalls ≤ windows.argumentsCalls ∧
        source.finish ≤ windows.finish ∧ source.reader ≤ windows.reader := by
  filter_upwards [eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,
    MeanChoice.eventually_scanEnvelope hα a small 1 C,eventually_ge_atTop 1] with n rate grid hn
  intro r R V z w words k u o b entries cells bundles core powers rectangle reader l m g t header M Z X P L geo source windows
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word wordCharge out geom privateRows cellFit bundlesFit
    slots both coreCap
  have MCap := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨desc,decl⟩ := rate r R V M z w l m g t header hr hR Vcap MCap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word
  have descP := nat_le_ceiling desc
  change descriptorTicks l m z a g t ≤ ⌈P⌉₊ at descP
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have baseP : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ P := le_add_of_nonneg_right (by positivity)
  have oneP : 1 ≤ ⌈P⌉₊ := by
    apply nat_le_ceiling
    rw [Nat.cast_one]
    exact (one_le_mul_of_one_le_of_one_le rpos (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ)))).trans baseP
  have rv : R*V ≤ MeanChoice.scanEnvelope 1 V M Z := by
    have h := Nat.mul_le_mul (RM.trans (Nat.le_succ M)) (Nat.le_succ V)
    simp only [MeanChoice.scanEnvelope,one_mul]
    rw [Nat.mul_comm (V+1)]
    exact h.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.zero_lt_succ _) _))
  have rvP := nat_le_ceiling (((Nat.cast_le (α:=ℝ)).mpr rv).trans ((grid r V M hr Vcap MCap).le.trans
    (by norm_num1; exact baseP)))
  have gP := nat_le_ceiling geom
  have tableP : l.labels^2 ≤ ⌈P⌉₊ := by
    have a₀ : (Z:ℝ) ≤ (Z:ℝ)+R := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have a₁ := (pow_le_pow_left₀ (Nat.cast_nonneg _) a₀ 2).trans
      (pow_le_pow_right₀ (show 1≤(Z:ℝ)+R by linarith [Nat.cast_nonneg (α:=ℝ) Z]) (by decide : 2≤10))
    rw [ZZ]
    apply nat_le_ceiling
    push_cast
    exact a₁.trans (le_add_of_nonneg_left (by positivity))
  have data : l.deliveryCount ≤ descriptorTicks l m z a g t := by
    unfold descriptorTicks; change _ ≤ _+(41+l.deliveryCount*43+5)+_; omega
  have shared : g.groups.choose 2 ≤ l.labels^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul groupCount ((Nat.sub_le ..).trans groupCount))
  have capCore : core ≤ 2048*(X+(R+1)^3+2*⌈P⌉₊+r+1) := by
    have dat := data.trans descP
    have sh := shared.trans tableP
    omega
  have cU : Z^2+X+1 ≤ 2*⌈L⌉₊ := by
    apply nat_le_multiple_ceiling
    push_cast
    exact cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR
  let Q := logWidth r n^D
  have qw : 1 ≤ Q := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
  have XQ : X*Q ≤ ⌈L⌉₊ := by
    apply nat_le_ceiling
    dsimp only [Q,L,localWork,X]
    push_cast
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have xword : (w+1)*X ≤ 2*⌈L⌉₊ := by
    have bound : w+1 ≤ 2*Q := by change w ≤ Q at word; omega
    calc
      _ ≤ (2*Q)*X := Nat.mul_le_mul_right _ bound
      _ = 2*(X*Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 XQ
  have logQ : logWidth r n ≤ Q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths hr hn).1 hD
  have rX : r ≤ X := Nat.le_mul_of_pos_right _ (Nat.le_floor (by simpa using Real.one_le_rpow npos (sub_nonneg.mpr hξ)))
  exact phaseCharges_le_uniform oneP capCore gP rvP privateRows cellFit bundlesFit out descP
    (nat_le_multiple_ceiling decl) ((cableSweep_le ..).trans (Nat.mul_le_mul_left 4 descP)) cU wordCharge
    xword (slots.trans ((Nat.mul_le_mul rX logQ).trans XQ)) (by omega) (by omega)

/-- Convert the physical source scales into the five length-only windows,
including history-dependent widths, counts and allocations. The cost of
the live geometry interpreter is supplied by its gate/bit complexity
theorem and may include output columns beyond the two typed sections. -/
theorem eventually_sourceWindows {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hξ : ξ ≤ 1)
    (a D bits B C fixed F H : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hD : 1 ≤ D) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w p d k u o b entries cells bundles core powers rectangle reader : ℕ)
      (l : LabelIndex.Layout) (m : ℕ → ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      let P := publicWork a α r n R
      let L := localWork a D α ξ r n R
      let geo := GeometryAdviceRate.ticks k u o b w
      let source := phaseCharges core geo fixed R V entries cells bundles (descriptorTicks l m z a g t)
        (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1) F H w (2^p+2^d) powers X rectangle reader
      let windows := uniformWindows r R X ⌈P⌉₊ ⌈L⌉₊ (512*(a+bits+1)) fixed F H
      1 ≤ r → 1 ≤ R → R ≤ M → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) → l.labels=Z → l.labels=z+1 →
      g.cells=l.cells → t.groups=g.groups → t.r+1 ≤ g.groups → g.groups ≤ l.labels →
      header.d=g.groups → header.a=a → header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n^D →
      1 ≤ w → 1 ≤ b → Total p d ≤ o → (geo:ℝ) ≤ P →
      entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → rectangle+reader ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+g.groups.choose 2)+r+1) →
      source.core ≤ windows.core ∧ source.before ≤ windows.before ∧ source.argumentsCalls ≤ windows.argumentsCalls ∧
        source.finish ≤ windows.finish ∧ source.reader ≤ windows.reader := by
  filter_upwards [eventually_measuredSourceWindows hα hτ hξ a D bits B C fixed F H small alphaCap hD G K hG hK
    growth fan] with n charge
  intro r R V z w p d k u o b entries cells bundles core powers rectangle reader l m g t header M Z X P L geo source windows
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word hw hb emitted geom
  obtain ⟨wordCost,out⟩ := geometrySubarrays_le (k:=k) (u:=u) hw hb emitted
  have bound := nat_le_ceiling geom
  exact charge r R V z w (2^p+2^d) k u o b entries cells bundles core powers rectangle reader l m g t header
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word (wordCost.trans bound) (out.trans bound) geom

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSourceWindows.lean
section

/-! # The measured signed source on the selected physical team and grid parameters -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock BorderVNP.Cube
open scoped Classical

variable {F : Type} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- The genuine source emitter includes the two sorted packet sections after the
routing and control columns. Bounding its interpreter therefore pays their full
word widths, even when most entries are padding. The finish scan may process a
different number of report words on this history. -/
theorem signed_emitted_and_report_words {p d gates pins cables route cells original controls field w reportWords : ℕ}
    {budget : ℝ} (width : 1≤w) (bits : 1≤field)
    (finish : (w+1)*reportWords≤⌈budget⌉₊) :
    let output := cables*3+(route+((cells+(original+cells))+(controls+CellPacketGeometry.Total p d)))
    (GeometryAdviceRate.ticks gates pins output field w : ℝ) ≤ budget →
    (w+1)*max (2^p+2^d) reportWords ≤ ⌈budget⌉₊ ∧ output ≤ ⌈budget⌉₊ := by
  intro output geometry
  have cost : GeometryAdviceRate.ticks gates pins output field w ≤ ⌈budget⌉₊ := by
    exact_mod_cast geometry.trans (Nat.le_ceil budget)
  have columns : CellPacketGeometry.Total p d ≤ output :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  obtain ⟨words,out⟩ := geometrySubarrays_le (k:=gates) (u:=pins) width bits columns
  refine ⟨?_,out.trans cost⟩
  rcases le_total (2^p+2^d) reportWords with h | h
  · simpa only [max_eq_right h] using finish
  · simpa only [max_eq_left h] using words.trans cost

/-- At the chosen grid depth, actual team count, physical word width and stretched
batch, the measured source charges fit the very windows used by the positive
continuation. The public report field can have the sparse scanner's actual size.
The threshold precedes the substituted pin, every public receipt and all reader data. -/
theorem JointSchedule.eventually_signed_source_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree bits rowFactor fixed emitted H : ℕ) (exponent : E+2 ≤ degree) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let R := b.physical.teamsPred n+1
    let w := b.physical.word n
    let ξ := (s.τ:ℝ)/5
    let V := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
    let M := max ((epochGrowth S extra)^epochs s.τ n) R
    let Z := Routing.labelCount a s.α n
    let X := exterior ξ r n
    let P := RoutingISA.Evaluator.publicWork a s.α r n R
    let windows := s.signedWindows degree (512*(a+bits+1)) fixed emitted H n r
    ∀ (words k pins outputs field entries cells bundles core powers rectangle reader : ℕ)
        (l : LabelIndex.Layout) (mem : ℕ → ℕ) (weights : GroupWeights.Layout) (teams : TeamNative.Layout)
        (header : HeaderDecode.Layout),
      let geo := GeometryAdviceRate.ticks k pins outputs field w
      let costs := phaseCharges core geo fixed R V entries cells bundles
        (descriptorTicks l mem (Z-1) a weights teams) (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1)
        emitted H w words powers X rectangle reader
      1+l.cells+l.cableCount+l.deliveryCount ≤ rowFactor*(V+1)*(M+1) → l.labels=Z → 1≤Z →
      weights.cells=l.cells → teams.groups=weights.groups → teams.r+1≤weights.groups → weights.groups≤l.labels →
      header.d=weights.groups → header.a=a → header.cw≤w → header.rw≤w →
      (w+1)*words≤⌈P⌉₊ → outputs≤⌈P⌉₊ → (geo:ℝ)≤P → entries≤R*V → cells≤outputs → bundles≤outputs →
      powers≤r*logWidth r n → rectangle+reader≤r →
      core≤2048*(X+(R+1)^3+(l.deliveryCount+weights.groups.choose 2)+r+1) →
      costs.core≤windows.core ∧ costs.before≤windows.before ∧ costs.argumentsCalls≤windows.argumentsCalls ∧
        costs.finish≤windows.finish ∧ costs.reader≤windows.reader := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have phases := eventually_measuredSourceWindows hα hτ (by linarith [s.tau_small,s.alpha_small] : (s.τ:ℝ)/5 ≤ 1)
    a degree bits rowFactor 1 fixed emitted H s.alpha_cube s.alpha_small.le (by omega) (epochGrowth S extra)
    (epochCopies S) (epochGrowth_bounds S extra).1 (epochCopies_pos S) s.growth.le s.copy_rate
  filter_upwards [phases,b.eventually_lengths 0,eventually_ge_atTop 1] with n all lengths pos
  intro r R w ξ V M Z X P windows words k pins outputs field entries cells bundles core powers rectangle reader
    l mem weights teams header geo costs rows labels alphabet cellsEq groups team groupCount dEq axes cw rw wordCharge
    out paid privateRows cellFit bundlesFit powerFit readerFit coreFit
  have same := (b.sizes pos).1
  have rr : 1 ≤ r := stretch_one ..
  have rM : R ≤ max ((epochGrowth S extra)^epochs s.τ n) (TeamScales.teams s.α s.τ (epochCopies S) n) :=
    same.le.trans (le_max_right ..)
  have cap : (V:ℝ) ≤ (1:ℕ)*r*(n:ℝ)^(9/10:ℝ) := by
    simpa only [Nat.cast_one,one_mul] using lengths.cover.2.2.2.1
  have wordFit : w ≤ logWidth r n^degree := Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths rr pos).1 exponent
  have actual := all r R V (Z-1) w words k pins outputs field entries cells bundles core powers rectangle reader
    l mem weights teams header rr (Nat.succ_pos _) rM cap (by simpa only [←same] using rows) labels (by omega)
    cellsEq groups team groupCount dEq axes cw rw wordFit wordCharge out paid privateRows cellFit bundlesFit powerFit readerFit coreFit
  change _ ≤ (uniformWindows r R X _ _ _ fixed emitted H).core ∧ _ at actual
  simpa only [costs,windows,EpochScales.signedWindows,←same] using actual

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockFinish.lean
section

/-! # The post-call window on an actual returning signed trace

The tally of one team can return on a noncanonical global guess. The
trace bound uses only this team's checked row, obtained by inverting its
own run. This gives the same uniform finish window prior to proving global
agreement of the common fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports
open BorderVNP.Cube BorderVNP.Cube.Tally

variable {w n b h K s : ℕ}

/-- Physical inputs to the selected-ID writer at the actual private-call return. -/
structure IDInputs (pub : Arg → Word w) (m : Memory w) (id : TableEntry n b h K s → ℕ)
    (f : DiagonalTallyPacketEmit.Frame) (v : Fin f.count → DiagonalTallyPacketEmit.Visit n b h K s)
    (table dst : ℕ) : Prop where
  resident : f.resident (readings pub) (readings m)
  fit : f.Fits (readings m) w (pub 0).val
  recipe : f.recipeAt (readings m) n b h K s
  triples : ∀ i, (v i).tripleAt (readings m) (f.triples+3*i.val)
  banks : ∀ i, VertexAt m (v i).base (v i).selector (v i).vertex (v i).ends (v i).supply
  zero : (m f.zeroAddr).val=0
  one : (m f.oneAddr).val=1
  below : ∀ i, ∀ r ∈ Cube.Tally.recipe (v i).selector (v i).vertex b s,
    r.address (v i).base f.zeroAddr f.oneAddr < f.descriptors
  tableWord : (m ((pub 0).val+47)).val=table
  dstWord : (m ((pub 0).val+71)).val=dst
  deck : ∀ k < 2^argumentWidth n b h K s,
    (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k
  tableRoom : table+2^argumentWidth n b h K s ≤ f.descriptors
  apart : f.refs+f.count*f.width ≤ dst
  dstRoom : dst+f.count < 2^w

private theorem aligned_cost (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    {s m es t mt} (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (ready : AlignedAllocationInput a pub m os xs p) (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    traceCost es ≤ alignTallies.slots+allocateTallies.slots+a.work w os := by
  have matchRow := alignedAllocateAndEvaluate_sound a pub mac s m os xs p ready run
  obtain ⟨e₀,r₀,m₀,align,c₀,image,_⟩ := alignTallies_runs pub mac s m _ _ ready.seed.2.1 ready.seed.2.2.1
    (by have := ready.frameFit; omega) (Nat.le_add_left _ _)
  change readings m₀ = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have input := ready.after_align image
  obtain ⟨e₁,r₁,m₁,alloc,c₁,mem,dir,frame,ptr⟩ := allocateTallies_runs a pub mac r₀ m₀ p input.seed input.fit input.frameFit
  have source := a.source_after_allocation pub m₀ m₁ os xs p input.fit mem dir frame ptr input.operands input.operandsDisjoint
    input.broadcastDisjoint input.count input.coords input.sums input.raw input.number input.lengths
  obtain ⟨e₂,r₂,m₂,ev,c₂,_,_⟩ := evaluateTallies_runs a pub mac r₁ m₁ os xs p source matchRow
  have assembled : Runs pub mac alignedAllocateAndEvaluate s m (e₀++(e₁++e₂)) r₂ m₂ := align.seq (alloc.seq ev)
  obtain ⟨eq,_,_⟩ := run.unique_of_deterministic (by decide) assembled
  rw [eq]
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at c₀ c₁ c₂ ⊢
  omega

/-- The ID lookup, cube suffix and aligned tallies incur the explicit
post-call allowance. The source following the suffix is the real native
memory image. No cost or successful global row equality is assumed. -/
theorem finish_traceCost (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (id : TableEntry n b h K s → ℕ) (f : DiagonalTallyPacketEmit.Frame)
    (visits : Fin f.count → DiagonalTallyPacketEmit.Visit n b h K s) (table dst demand : ℕ)
    (a : Arena) {l : ReportLayout} (cells : List (ReportCell l)) (q : ReportCursor)
    (sf : DiagonalTallyCubeSuffix.Frame) (same : sf.count=f.count)
    (trueAddr : ℕ) (ids : Fin sf.count → ℕ) (xs : List (List Bool)) (ptr pubWords powers : ℕ)
    (countFields : cells.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords) (use : teamWeighted cells ≤ powers)
    (s₀ : Bank w) (m : Memory w) (load : IDInputs pub m id f visits table dst)
    (suffix : ∀ mu : Memory w, (∀ i : Fin f.count,(mu (dst+i.val)).val=id ((visits i).entry demand)) →
      (∀ j,j<f.descriptors ∨ dst+f.count≤j → mu j=m j) → sf.resident (pub 0).val (readings mu))
    (dirRoom : (pub 0).val+95<2^w) (rowRoom : sf.start+5*sf.count<2^w) (idRoom : sf.ids+sf.count<2^w)
    (ready : ∀ mu mv : Memory w, (∀ i : Fin f.count,(mu (dst+i.val)).val=id ((visits i).entry demand)) →
      (∀ j,j<f.descriptors ∨ dst+f.count≤j → mu j=m j) →
      readings mv=sf.image (pub 0).val (readings mu) →
      AlignedAllocationInput a pub mv (cellOperands cells q++sf.packetOperands (pub 0).val trueAddr ids) xs ptr)
    {es t mt} (run : Runs pub mac (finishExpansion signedOccurrences) s₀ m es t mt) :
    traceCost es ≤ packetIDTicks f.count f.width+
      (64*(pubWords+powers+f.count)+512*(a.teams+1)*(a.dim+1)*(w+1)) := by
  obtain ⟨_,_,es₀,es₁,rfl,rOcc,rComp⟩ := Runs.seq_iff.mp run
  obtain ⟨u,mu,ei,er,rfl,rID,rNext⟩ := Runs.seq_iff.mp rOcc
  obtain ⟨v,mv,esf,ea,rfl,rSuffix,rAlign⟩ := Runs.seq_iff.mp rNext
  obtain ⟨ys,uy,my,found,bid,values,keep,_⟩ := DiagonalTallyPacketEmit.producePacketIDs_runs_separated pub mac s₀ m
    f visits id table dst demand load.resident load.fit load.recipe load.triples load.banks load.zero load.one
    load.below load.tableWord load.dstWord load.deck load.tableRoom load.apart load.dstRoom
  obtain ⟨he,hu,hm⟩ := found.unique_of_deterministic (by decide) rID
  subst ys
  subst uy
  subst my
  obtain ⟨zs,vz,mz,store,bsuf,image,_⟩ := DiagonalTallyCubeSuffix.appendCubeOperands_runs sf pub mac u mu
    (suffix mu values keep) dirRoom rowRoom idRoom
  obtain ⟨hz,hv,hmem⟩ := store.unique_of_deterministic (by decide) rSuffix
  subst zs
  subst vz
  subst mz
  have source := ready mu mv values keep image
  have joined := alignedAllocateAndEvaluate_iff_finish.mpr (rAlign.seq rComp)
  have ba := aligned_cost a pub mac _ _ ptr source joined
  have sparse := alignedWork_le a cells q sf.count
    (fun i => packetOperand sf.parameters (sf.ids+i.val) sf.zeroAddr ((pub 0).val+82) trueAddr (ids i))
    (fun _ => rfl) pubWords powers w countFields use source.count.symm source.fit.width
  change _ ≤ 64*(pubWords+powers+sf.count)+512*(a.teams+1)*(a.dim+1)*(w+1) at sparse
  have c := ba.trans sparse
  rw [same] at c bsuf
  unfold packetIDTicks
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at bid bsuf c ⊢
  omega

/-- The explicit native finish charge is at most its length-only phase
allowance when the reported vertex count comes from the owned row traversal. -/
theorem finish_window {n b h K s width pubWords powers vertices units teams dim w : ℕ}
    (positive : 1 ≤ units)
    (visited : vertices ≤ TeamRowClock.physicalCoefficient n b h K s*units) :
    packetIDTicks vertices width+(64*(pubWords+powers+vertices)+512*(teams+1)*(dim+1)*(w+1)) ≤
      cubeCoefficient n b h K s width*units+
        64*(pubWords+powers+TeamRowClock.physicalCoefficient n b h K s*units)+512*(teams+1)*(dim+1)*(w+1) := by
  have q := packetID_window n b h K s width vertices units positive visited
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteScheduledWriters.lean
section

/-! # The two descriptor writers reached by the actual signed schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube RoutingISA.Transmission VPVNP.BurstRAM

/-- The native schedule preceding the two transmission writers, through the installation of the pair directory. -/
def beforeWriters (n bits : ℕ) : List Code := [LabelIndex.directoryProgram, NativeIntervals.prepare, CubePowers.install,
  CubeHeaderInstall.install n bits, HeaderDecode.program, CubeLengths.minimum, GroupWeights.checkedSchedule,
  CellBanks.install, PairDirectory.directory]

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- A decomposition of the actual signed schedule at the two writer entry states. -/
structure WriterHistory (n bits : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (es : List (TeamRAM.Event w)) (t : Bank w) (mt : Memory w) where
  /-- Registers on entering the data-demand writer. -/
  dataRegs : Bank w
  /-- RAM after installation of the receiving-cell and label-pair directories. -/
  dataInput : Memory w
  /-- Registers after publishing the data prefix. -/
  sharedRegs : Bank w
  /-- RAM containing the seven-word data records before appending shared rows. -/
  sharedInput : Memory w
  /-- Events through the final pair-directory installation. -/
  prefixTrace : List (TeamRAM.Event w)
  /-- Events that lower and publish the data-demand prefix. -/
  dataTrace : List (TeamRAM.Event w)
  /-- Events that append the strict-pair records and publish the total count. -/
  sharedTrace : List (TeamRAM.Event w)
  prefixRun : Runs pub mac (.block (beforeWriters n bits)) r m prefixTrace dataRegs dataInput
  dataRun : Runs pub mac DataWriter.program dataRegs dataInput dataTrace sharedRegs sharedInput
  sharedRun : Runs pub mac SharedRows.program sharedRegs sharedInput sharedTrace t mt
  chronological : es = prefixTrace ++ (dataTrace ++ sharedTrace)

/-- Any real return of the entire scheduling program decomposes at these actual boundaries. -/
theorem scheduleGroups_writerHistory (run : Runs pub mac (scheduleGroups n bits) r m es t mt) :
    Nonempty (WriterHistory n bits pub mac r m es t mt) := by
  change Runs pub mac (.block ((beforeWriters n bits) ++ [DataWriter.program,SharedRows.program])) r m es t mt at run
  obtain ⟨u,mu,fs,gs,et,prefixRun,tail⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : beforeWriters n bits ≠ []) (by decide : [DataWriter.program,SharedRows.program] ≠ [])).mp run)
  obtain ⟨v,mv,ds,ss,ts,dataRun,sharedRun⟩ := Runs.seq_iff.mp tail
  exact ⟨⟨u,mu,v,mv,fs,ds,ss,prefixRun,dataRun,sharedRun,ts ▸ et⟩⟩

/-- Conversely these native returns give the return of the entire public schedule with its exact trace. -/
theorem WriterHistory.runs (H : WriterHistory n bits pub mac r m es t mt) : Runs pub mac (scheduleGroups n bits) r m es t mt := by
  rw [H.chronological]
  apply (Runs.block_append_iff (List.cons_ne_nil _ _ : beforeWriters n bits ≠ []) (by decide : [DataWriter.program,SharedRows.program] ≠ [])).mpr
  exact H.prefixRun.seq (H.dataRun.seq H.sharedRun)

/-- The native data compiler's address and width constraints on its genuine input image. -/
structure DataReady (pub : Arg → Word w) (m : Memory w) : Prop where
  frame : (pub 0).val+72 < 2^w
  teams : 0 < (DataWriter.layout (readings pub) (readings m)).pins.teams
  stride : (DataWriter.layout (readings pub) (readings m)).pins.stride < 2^w
  output : let d := DataWriter.layout (readings pub) (readings m)
           d.output+d.count*7 < 2^w
  separate : DataWriter.Separate (DataWriter.layout (readings pub) (readings m)) (readings m)
  rows : let d := DataWriter.layout (readings pub) (readings m)
         ∀ i < d.count, DataWriter.RowFits w d (readings m) i

/-- The actual compiler return is the complete seven-word record prefix, plus its published row count. -/
theorem WriterHistory.dataImage (H : WriterHistory n bits pub mac r m es t mt) (ok : DataReady pub H.dataInput) :
    H.sharedInput = DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput := by
  obtain ⟨_,_,run,_⟩ := DataWriter.program_runs pub mac H.dataRegs H.dataInput ok.frame ok.teams ok.stride ok.output ok.separate ok.rows
  exact (H.dataRun.unique_of_deterministic (by decide) run).2.2

/-- The real completed schedule contains the shared suffix written directly after the populated data prefix. -/
theorem WriterHistory.emitted (H : WriterHistory n bits pub mac r m es t mt) (ok : DataReady pub H.dataInput)
    (g : SharedRows.Layout) (base : (pub 0).val = g.frame)
    (fit : g.Fits w (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput)))
    (fields : g.Fields (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput))) :
    g.Emitted (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput)) (readings mt) := by
  have eqn := H.dataImage ok
  rw [← eqn] at fit fields ⊢
  exact (((SharedRows.run_program pub mac g H.sharedRegs H.sharedInput fit base fields).asTest (by decide)).sound H.sharedRun).2

/-- The matching forward construction. The inputs are measured at the real return of the prefix;
both descriptor writers then run with no additional choices. -/
theorem scheduleGroups_complete_writers {u : Bank w} {mu : Memory w} {ps : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.block (beforeWriters n bits)) r m ps u mu) (ok : DataReady pub mu)
    (g : SharedRows.Layout) (base : (pub 0).val = g.frame)
    (fit : g.Fits w (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu)))
    (fields : g.Fields (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu))) :
    ∃ es t mt, Runs pub mac (scheduleGroups n bits) r m es t mt ∧
      g.Emitted (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu)) (readings mt) := by
  obtain ⟨ds,v,rd,_⟩ := DataWriter.program_runs pub mac u mu ok.frame ok.teams ok.stride ok.output ok.separate ok.rows
  obtain ⟨ss,t,mt,rs,_,image⟩ := SharedRows.run_program pub mac g v _ fit base fields
  exact ⟨_,t,mt,(WriterHistory.mk u mu v _ ps ds ss prefixRun rd rs rfl).runs,image⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenRoutingNames.lean
section

/-! # The actual original and grouped source addresses of the signed profile return

The static slot ownership uses the row numbers of the selected seed before
the profile is known. The single protected box at each such original slot
is exactly the ordered factor list printed in that seed's private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation3 (prettyPrint := false) "geometry" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "original" v => W.seedStored position tag sites edges ports channels groups v

variable (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)
    (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := (fan S)^T*tiles}
local notation3 (prettyPrint := false) "state" => ((packHistory leaf plan.compiled.machine.epoch T).term q).val
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation3 (prettyPrint := false) "hosts" => originalDescriptionRows plan.compiled.machine leaf q publicDir rfl order

/-- The static old-row table used by the emitter is exactly the array of
physical rows of the original sites retained by this attained history. -/
theorem frozen_original_pins :
    (@TerminalCells.originalPins ((fan S)^T) tiles (boundaryShape S (d+1) T).sites sitePos offs) =
      (state).rows.site ∘ hosts := by
  funext j
  exact TerminalCells.originalDescription_selector publicDir plan.compiled leaf rfl order (fun _ => rfl)
    ((Boundary.seedState_rows S G d order position copies table geometry).1) q sitePos j

variable {R m₂ C d₂ k₂ w₂ : ℕ} {Z : Type} [Fintype Z] (F : Packing.CellAddressCircuit.Fields (boundaryShape S (d+1) T).sites m₂
    ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) C d₂ k₂ w₂ Z)
    (z : Z → Bool) (origin : ℕ) (mem : ℕ → ℕ)

local notation "port" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding

/-- The runtime writer receives the real old sites and all actual grouped
ports from the same native output; coordinates of the live source are the
row-major pair of the team and its original grid tile. -/
theorem frozen_routing_image
    (source : RoutingOutputs.Image F (@TerminalCells.originalPins ((fan S)^T) tiles _ sitePos offs) id z origin mem) :
    let live := Function.Embedding.refl (Fin (R+1) × Fin tiles)
    RoutingOutputs.Image F ((state).rows.site ∘ hosts) (port ∘ live ∘ finProdFinEquiv.symm) z origin mem := by
  intro live
  rw [←plan.frozen_original_pins G order position W tag sites edges ports table x q dir sitePos]
  have same : (port ∘ live ∘ finProdFinEquiv.symm) = id := by funext a; exact finProdFinEquiv.apply_symm_apply a
  rwa [same]

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingCompiled.lean
section

/-! # Native routing export on the output of the actual compressed history

The public geometry history runs once, followed by the two hardwired sewing
constants and the full routing/placement frame. Only the underlying profile
pins of the history are inputs to the native advice interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort CellAddressCircuit

variable {s m n C d k w J A o u W : ℕ} {σ γ : Type*} [Fintype σ] [Fintype γ]
    (F : Fields s m n C d k w σ)

/-- Select the precise compiled image from all native result words. -/
theorem of_packed_words (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (y : σ → Bool) (origin : ℕ) (mz : Memory W)
    (raw : ∀ i : Fin (m*3+(count m C J A+o)), mz (origin+i.val) =
      word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j)))) :
    Image F old ports y origin (readings mz) ∧
      ∀ i : Fin o, mz (origin+m*3+count m C J A+i.val) = word W (value fun j => rest.eval y (.inl (i,j))) := by
  have convert (v : Fin w → Bool) : (word W (value v)).val = value v :=
    word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i c
    have a := raw ((CableTriples.index i c).castAdd _)
    simp only [full,GeometryOutput.prepend_first,Fin.val_castAdd,CableTriples.index_val] at a
    simpa only [readings,Nat.add_assoc] using ((congrArg Fin.val a).trans (convert _)).trans
      (CableTriples.frame_value F hk le_rfl y i c)
  · intro col
    have a := raw (Fin.natAdd (m*3) ((order col).castAdd o))
    simp only [full,GeometryOutput.prepend_rest,GeometryOutput.prepend_first,Fin.val_castAdd,Fin.val_natAdd] at a
    simpa only [readings,bases,Nat.add_assoc] using ((congrArg Fin.val a).trans (convert _)).trans
      (tail_value F hk old ports y col)
  · intro i
    simpa only [full,GeometryOutput.prepend_rest,Fin.val_natAdd,Nat.add_assoc] using
      raw (Fin.natAdd (m*3) (Fin.natAdd (count m C J A) i))

/-- Run the selected sparse history and every downstream routing word in the same
native gate program. The history's output fields are derived from its profile bits. -/
theorem history_export_runs (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (history : Frame γ σ) (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s0 : Bank W) (m0 : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let program := (full F hk old ports rest).subst history
    let t := compile program pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let y := history.eval input
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m0 f st L P l base start src t x →
    rest.eval y (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s0 m0 es z mz ∧
      traceCost es ≤ GeometryAdvice.cost W u t.size (m*3+(count m C J A+o)) w ∧
      Image F old ports y l.dest (readings mz) ∧
      (∀ i : Fin o, mz (l.dest+m*3+count m C J A+i.val) = word W (value fun j => rest.eval y (.inl (i,j)))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m0 addr := by
  intro program t input y place phys valid
  have good : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = true := by
    rw [GeometryOutput.compiled_valid]
    simpa only [program,Frame.subst_eval,full,GeometryOutput.prepend_valid] using valid
  obtain ⟨es,z,mz,run,ct,_,out⟩ := reconstruct_runs pub mac s0 m0 f st L P l base start src t x fit space place phys good
  have raw (i : Fin (m*3+(count m C J A+o))) : mz (l.dest+i.val) =
      word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j))) := by
    apply (out.words i).trans
    apply congrArg (word W)
    apply congrArg value
    funext j
    exact (bit_eval program pins i j _).trans (Frame.subst_eval ..)
  obtain ⟨image,remaining⟩ := of_packed_words F hk width old ports rest y l.dest mz raw
  exact ⟨es,z,mz,run,ct,image,remaining,fun addr ha hb hc hd he =>
    (out.outside addr (Or.inl ha) (Or.inl hb) (Or.inl hc) (Or.inl hd)).trans (st.image_outside m0 (Or.inl he))⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalRoutingReturn.lean
section

/-! # Routing and delivery arrays at the end of a native history evaluation

The table interpreter reads the reserved profile, computes the history
state once and runs the routing fields on those same wires. Its actual
output words therefore give the physical image at the allocated base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA GeometryFrameEncoding VerifierNetwork Packing
open DiagonalResidueRAM RoutingOutputs CellAddressCircuit ParseBatchSort

variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]
    {active reserve s m n C d k w J A o W : ℕ}

/-- Shared field and row computations appended once to the final history state. -/
noncomputable def terminalEmitter (F : Fields s m n C d k w Z) (hk : k ≤ w)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o w))
    (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) Z) :=
  ((full F hk old ports rest).select Sum.inl).subst source

/-- A returning concrete geometry evaluation produces all physically addressed
routing outputs and preserves the ordinary frame and lower live inputs. -/
theorem GeometryReturn.routing_image
    (history : VerifierNetwork.Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
    (F : Fields s m n C d k w Z) (hk : k ≤ w) (hw : w ≤ W)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o w))
    (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (x : X → Bool) (word : Fin reserve → Bool)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)} :
    let emit := terminalEmitter F hk old ports rest source
    let v := fun j => history.eval (Sum.elim x (readProfile order fit word)) (.inl j)
    let y := source.eval (Sum.elim (Sum.elim x word) v)
    GeometryReturn pub mac bank mem fresh dest clock (emittedWords history order fit emit x word) es after result →
      Runs pub mac GeometryAdvice.reconstruct bank mem es after result ∧ traceCost es ≤ clock ∧
      Image F old ports y dest (readings result) ∧
      (∀ i : Fin o, result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        DiagonalResidueRAM.word W (value fun j => rest.eval y (.inl (i,j)))) ∧
      ∀ a < fresh, result a = mem a := by
  intro emit v y run
  have raw (i : Fin (m*3+(RoutingOutputs.count m C J A+o))) : result (dest+i.val) =
      DiagonalResidueRAM.word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hw))]
    simpa only [emit,emittedWords,terminalEmitter,VerifierNetwork.Frame.subst_eval,VerifierNetwork.Frame.select_eval,
      v,y,readings] using run.words i
  obtain ⟨image,other⟩ := of_packed_words F hk hw old ports rest y dest result raw
  exact ⟨run.run,run.time,image,other,run.preserved⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryRoutingImage.lean
section

/-! # The routed sparse memory image for each accepted original history

The terminal emitter writes cable triples, source and destination offsets, private and
live pairs, and the remaining public output words. The physical prefix produces those
arrays on the very same path that reads the chosen original pack history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator GeometryFrameEncoding
open Shortening.Adaptive Packing Packing.RoutingOutputs DiagonalResidueRAM ParseBatchSort

variable {s m n c d k b j a o : ℕ} {Z : Type*} [Fintype Z]

/-- The full routing word emitter, sharing the single guard already computed by the public
history circuit. Selecting its word wires costs zero gates. -/
noncomputable def routingEmitter (F : CellAddressCircuit.Fields s m n c d k b Z) (hk : k ≤ b)
    (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o b)) :
    VerifierNetwork.Frame Z (Fin (m*3+(RoutingOutputs.count m c j a+o)) × Fin b) := (full F hk old ports rest).select Sum.inl

variable {K T reserve W : ℕ} {A : ℕ → Type*} {V G : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (G i)]
variable {X : Type*} [Fintype X]

set_option maxHeartbeats 950000 in
/-- The row image, exact array of remaining public words, and surviving low-memory data
of every complete native prefix agree with the terminal state of the unique original pack
history. Each true private substitution is counted exactly once at the physical reader. -/
theorem bounded_routing_images (epoch : ∀ i, (Fin K → A i) → ProfileSum (A (i+1)))
    (good : ∀ i, A i → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {v // good 0 v}) (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A V) (steps : Steps K T V G) (correct : LocalCorrect C (fun i z v => rep i z v.val) steps)
    (bottom : VerifierNetwork.Frame X (V 0)) (x : X → Bool) (base : rep 0 (bottom.eval x) leaf.val)
    (widths : ℕ → ℕ) (order : ∀ i, G i ≃ Fin (widths i)) (fit : broadcastWidth K widths T ≤ reserve)
    (F : CellAddressCircuit.Fields s m n c d k b ((X ⊕ Fin reserve) ⊕ V T)) (hk : k ≤ b) (hb : b ≤ W)
    (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V T) (Outputs o b))
    (body : Code) (guesses : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (time dest : ℕ) (word : Fin reserve → Bool) {resident : (Fin guesses → Bool) → Memory W → Prop} :
    let hist := compile steps T le_rfl (repeatLeaf K bottom T)
    let ord := broadcastOrder K widths order T
    let ok := validProfile ord fit (fun g => hist.eval (Sum.elim x g) (.inr ()) = true) word
    let emit := routingEmitter F hk old ports rest
    let accepted := acceptedOuterBounded epoch good closed leaf C rep steps correct bottom x base
    let E := acceptedBroadcastOfEquiv ord fit _ accepted
    ProfilePaths body guesses pub mac bank mem ok time dest (emittedWords hist ord fit emit x word) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (E q).val = word) ∧
    ∀ q, (E q).val = word → ∃ z : V T → Bool, rep T z ((packHistory leaf.val epoch T).term q) ∧
      ∃ R : (Fin guesses → Bool) ≃ Returns body pub mac bank mem, ∀ g,
        let v := R g
        let y := Sum.elim (Sum.elim x word) z
        v.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost v.val.1 ≤ time ∧ signedWeight v.val.1 = 1 ∧
        Image F old ports y dest (readings v.val.2.2) ∧
        (∀ i : Fin o, v.val.2.2 (dest+m*3+RoutingOutputs.count m c j a+i.val) = DiagonalResidueRAM.word W
          (value fun t => rest.eval y (.inl (i,t)))) ∧ resident g v.val.2.2 := by
  intro hist ord ok emit accepted E paths
  obtain ⟨exactly,hs⟩ := bounded_history_paths epoch good closed leaf C rep steps correct bottom x base widths order fit
    emit body guesses pub mac bank mem time dest word paths
  refine ⟨exactly,fun q eq => ?_⟩
  obtain ⟨z,represented,R,eff⟩ := hs q eq
  refine ⟨z,represented,R,fun g => ?_⟩
  let y := Sum.elim (Sum.elim x word) z
  have raw (i : Fin (m*3+(RoutingOutputs.count m c j a+o))) : (R g).val.2.2 (dest+i.val) = DiagonalResidueRAM.word W
      (value fun t => (full F hk old ports rest).eval y (.inl (i,t))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hb))]
    simpa only [emit,routingEmitter,Frame.select_eval,y,readings] using (eff g).2.2.2 i
  have img := of_packed_words F hk hb old ports rest y dest (R g).val.2.2 raw
  exact ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,img.1,img.2,paths.memory (R g) g (eff g).1⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingSewn.lean
section

/-! # Export of the genuine final sewn network from its measured public history

The static exterior rectangle supplies exactly four possible interval rows per
original grid block. Only occupied pieces have positive width. The original site
pins are fixed across histories, while their present owners come from the shared
history's output. No new guesses are introduced by the routing export.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressPhysical Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {D s old n C d k w J o u W : ℕ} {σ γ : Type*} [Fintype σ] [Fintype γ]

/-- The native output represents the physical grouped and sewn network, with both
interior and exterior cables in the checked ordinal order and every free port in
team-major order. Only the previous (pre-sewing) sparse history is required. -/
theorem sewn_export_runs (p : Params) (hp : p.Valid) {A P₀ : Type} {bits : A → ℕ}
    (N : Network D A bits) (lane : P₀ ↪ Σ a, Fin (bits a))
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P₀} (hosts : BlockHosts (FineView.layout N lane) phys p.g)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin old) (portID : A ↪ Fin n)
    (F : Fields s old n C d k w σ) (source : Frame γ σ) (name : ℕ → ℕ → ℕ)
    (hostNames : ∀ (t : Fin (p.R+1)) i, i < p.sites → name t.val i = (F.sites (siteID (hosts.host (t,i)))).val)
    (groupFits : p.g < 2^w) (hk : k ≤ w) (width : w ≤ W) (oldPins : Fin J → Fin s)
    (rest : Frame (σ ⊕ Bool) (Outputs o w)) (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s0 : Bank W) (m0 : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let M := finalLayout p hosts
    let B := fields F p name
    let hist := withSewnFields source
    let t := compile ((full B hk oldPins id rest).subst hist) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let y := hist.eval input
    Represents N cell aux siteID edgeID portID F (source.eval input) →
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m0 f st L P l base start src t x →
    rest.eval y (.inr ()) = true →
      Represents M cell aux siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding B y ∧
      ∃ es z mz, Runs pub mac reconstruct s0 m0 es z mz ∧
        traceCost es ≤ GeometryAdvice.cost W u t.size ((old+p.slots)*3+(count (old+p.slots) C J ((p.R+1)*p.sites)+o)) w ∧
        Image B oldPins id y l.dest (readings mz) ∧
        (∀ i : Fin o, mz (l.dest+(old+p.slots)*3+count (old+p.slots) C J ((p.R+1)*p.sites)+i.val) =
          word W (ParseBatchSort.value fun j => rest.eval y (.inl (i,j)))) ∧
        ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m0 addr := by
  intro M B hist t input y before place actual valid
  exact ⟨frame_represents p hp N lane hosts cell aux siteID edgeID portID F source input before name hostNames groupFits,
    history_export_runs B hk width oldPins id rest hist pins x pub mac s0 m0 f st L P l base start src fit space
      place actual valid⟩

/-- The same history is charged once when appended to the actual full export, with
all private-marker and original staging outputs. -/
theorem sewn_export_size {s old n C d k w J o L R : ℕ} (p : Params)
    (F : Fields s old n C d k w σ) (source : Frame γ σ) (name : ℕ → ℕ → ℕ) (hk : k ≤ w)
    (oldPins : Fin J → Fin s) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (rows : 1+CellAddressCircuit.count s (old+p.slots) ((p.R+1)*p.sites) C+J+((p.R+1)*p.sites) ≤ R)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let B := fields F p name
    ((full B hk oldPins id (withPrivateViews B oldPins rest)).subst (withSewnFields source)).size ≤
      source.size+2+rest.size+15000*R*(L+1)^3 := by
  intro B
  rw [Frame.subst_size]
  exact (Nat.add_le_add (withSewnFields_size source) (full_size_le B hk oldPins id rest rows widths)).trans (by omega)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingControls.lean
section

/-! # Publishing the secondary task controls from the geometry advice

Each bit of a length-dependent control word references one of the same two
constant wires already present in the public sewing stage. Thus the allocation
addresses in the controls do not influence the length of the compiled gate
program. The fixed RAM interpreter places the vector immediately after the
owned-cell and original-site views.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort
open ParseBatchCounts (numberWords value_encode)
open CellAddressCircuit Diagonal.ExternalSew.FieldExport RoutingISA DiagonalResidueRAM

variable {σ γ : Type*} [Fintype σ] [Fintype γ] {s m n C d k w J A v o W u : ℕ}

/-- Only constant output references depend on the control-word values. -/
noncomputable def controlWords (controls : Fin v → Fin (2^w)) : Frame (σ ⊕ Bool) (Fin v × Fin w) :=
  Frame.initial fun ij => .inr ((numberWords w).symm (controls ij.1) ij.2)

/-- Prefix the caller's remaining results with the control words without adding gates. -/
noncomputable def withControls (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w)) :
    Frame (σ ⊕ Bool) (Outputs (v+o) w) :=
  rest.withInput.select (Sum.elim
    (fun p => Fin.addCases (fun i => Sum.inl (.inr ((numberWords w).symm (controls i) p.2)))
      (fun i => Sum.inr (.inl (i,p.2))) p.1) (fun j => Sum.inr (.inr j)))

@[simp] theorem withControls_first (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) (i : Fin v) (j : Fin w) :
    (withControls controls rest).eval y (.inl (i.castAdd o,j)) = (controlWords controls).eval y (i,j) := by
  simp [withControls,controlWords]

@[simp] theorem withControls_rest (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) (i : Fin o) (j : Fin w) :
    (withControls controls rest).eval y (.inl (Fin.natAdd v i,j)) = rest.eval y (.inl (i,j)) := by simp [withControls]

@[simp] theorem withControls_valid (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) : (withControls controls rest).eval y (.inr ()) = rest.eval y (.inr ()) := by
  simp [withControls]

@[simp] theorem withControls_size (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w)) :
    (withControls controls rest).size = rest.size := rfl

/-- The wired reference is interpreted as the exact unsigned length-dependent word. -/
theorem control_value (source : Frame γ σ) (y : γ → Bool) (controls : Fin v → Fin (2^w)) (i : Fin v) :
    value (fun j => (controlWords controls).eval ((withSewnFields source).eval y) (i,j)) = (controls i).val := by
  simp only [controlWords,Frame.initial_eval,withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inr,id_eq]
  exact value_encode _

/-- Canonical address for frame 92, after the live placement and the three marker arrays. -/
def controlsBase (origin m C J A : ℕ) := (bases origin m C J).livePairs+2*A+C+J+C

/-- All addressed control words, including the tail capacity, sort directories,
arena starts and field widths, come from the actual geometry output. -/
theorem controls_at (F : Fields s m n C d k w (σ ⊕ Bool)) (source : Frame γ σ) (y : γ → Bool)
    (old : Fin J → Fin s) (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (origin : ℕ) (mz : Memory W) (width : w ≤ W)
    (out : ∀ i : Fin ((C+(J+C))+(v+o)), mz (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F old (withControls controls rest)).eval
        ((withSewnFields source).eval y) (.inl (i,j)))) (i : Fin v) :
    readings mz (controlsBase origin m C J A+i.val) = (controls i).val := by
  have raw := out (Fin.natAdd (C+(J+C)) (i.castAdd o))
  simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_first,
    Fin.val_natAdd,Fin.val_castAdd,control_value] at raw
  have addr : controlsBase origin m C J A+i.val =
      origin+m*3+count m C J A+(C+(J+C)+i.val) := by dsimp [controlsBase,bases,count]; omega
  rw [addr]
  exact (congrArg Fin.val raw).trans (word_val _ _ ((controls i).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) width)))

open BinPackingGames.Foundations.Complexity.CookLevin
open private spliceCore from OAI.Computability.VPVNP.VerifierMachineSelector

private theorem subst_gates {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (a b : Frame Y Z) (source : Frame X Y) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (a.subst source).core.fragment.gates = (b.subst source).core.fragment.gates := by
  simp only [Frame.subst,spliceCore,CircuitBatch.Fragment.append,h]

private theorem prepend_gates {X : Type*} [Fintype X] {p q w : ℕ} (first : Frame X (Fin p × Fin w))
    (a b : Frame X (Outputs q w)) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (GeometryOutput.prepend first a).core.fragment.gates = (GeometryOutput.prepend first b).core.fragment.gates := by
  simp only [GeometryOutput.prepend,Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,
    Frame.subst,spliceCore,CircuitBatch.Fragment.append,h]

private theorem compile_gates {X T : Type*} [Fintype X] {o w : ℕ} (a b : Frame X (Outputs o w))
    (pins : X → T ⊕ Bool) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (compile a pins).size = (compile b pins).size := by
  simp only [compile,Frame.circuitSize,CookCircuit.transcriptSize,CircuitBatch.Frame.toCircuit,
    CircuitBatch.Fragment.toCircuit,h]

/-- Allocators may calculate the program size on a dummy control vector, then
publish addresses derived from that size. The actual gate count is identical. -/
theorem compiled_size_controls (F : Fields s m n C d k w (σ ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s)
    (ports : Fin A → Fin n) (rest : Frame (σ ⊕ Bool) (Outputs o w)) (source : Frame γ σ)
    (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (a b : Fin v → Fin (2^w)) :
    (compile ((full F hk old ports (withPrivateViews F old (withControls a rest))).subst (withSewnFields source)) pins).size =
    (compile ((full F hk old ports (withPrivateViews F old (withControls b rest))).subst (withSewnFields source)) pins).size := by
  apply compile_gates
  apply subst_gates
  apply prepend_gates
  apply prepend_gates
  apply prepend_gates
  rfl

/-- The extended length-only packet points field 92 at the addressed control vector.
The other routing fields are supplied by the ordinary routing extension. -/
def controlsExtension (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81) : Word W :=
  if i.val+31 = 92 then word W (controlsBase origin m C J A) else extension other origin m C J i

/-- Every other field retains its previous routing or stage-specific value. -/
theorem controlsExtension_other (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81)
    (ne : i.val+31 ≠ 92) : controlsExtension other origin m C J A i = extension other origin m C J i :=
  ite_eq_right ne

/-- The fixed extended-frame installer places the true control pointer at frame 92. -/
theorem installed_control_pointer (other : Fin 81 → Word W) (origin m C J A head : ℕ) (m0 : Memory W)
    (room : controlsBase origin m C J A < 2^W) :
    readings (ExtendedFrame.installed m0 head (controlsExtension other origin m C J A)) (head+92) =
      controlsBase origin m C J A := by
  have h := ExtendedFrame.installed_at m0 head (controlsExtension other origin m C J A) (61 : Fin 81)
  have val := (congrArg Fin.val h).trans (word_val _ _ room)
  simpa only [readings,Nat.add_assoc,show 31+(61 : Fin 81).val = 92 by decide] using val

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryRoutingControls.lean
section

/-! # The profile evaluator publishes the real routing image and secondary controls

The emitter uses the sewn state pins and the two shared constant wires. The cable, slot
and owned-cell arrays precede the 28 control words. Neither their literal values nor
addresses derived from the final gate count alter the length of the native program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport
open BinPackingGames.Foundations.Complexity.CookLevin
open private spliceCore from OAI.Computability.VPVNP.VerifierMachineSelector
open OAI.Computability.BorderVNP.Packing.RoutingOutputs (compile_gates subst_gates prepend_gates)

variable {X Y V S Z : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype S] [Fintype Z]
variable {s m n c d k w W j a o active reserve : ℕ}
variable (F : CellAddressCircuit.Fields s m n c d k w (S ⊕ Bool)) (hk : k ≤ w)
variable (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o w))

/-- Complete terminal word array over the real selected history pins. -/
noncomputable def controlEmitter (source : VerifierNetwork.Frame Z S) (controls : Fin 28 → Fin (2^w)) :=
  (routingEmitter F hk old ports (withPrivateViews F old (withControls controls rest))).subst (withSewnFields source)

/-- The actual profile decoder's output words supply all the sparse rows and the same
addressed secondary control vector, including the local report buffer capacity at slot 8. -/
theorem profile_controls (source : VerifierNetwork.Frame Z S) (controls : Fin 28 → Fin (2^w)) (input : Z → Bool)
    (origin : ℕ) (mem : Memory W) (width : w ≤ W)
    (out : ∀ i, readings mem (origin+i.val) = value (fun b => (controlEmitter F hk old ports rest source controls).eval input (i,b))) :
    let y := (withSewnFields source).eval input
    Image F old ports y origin (readings mem) ∧
    (∀ i : Fin ((c+(j+c))+(28+o)), mem (origin+m*3+RoutingOutputs.count m c j a+i.val) =
      DiagonalResidueRAM.word W (value fun b => (withPrivateViews F old (withControls controls rest)).eval y (.inl (i,b)))) ∧
    ∀ i : Fin 28, readings mem (controlsBase origin m c j a+i.val) = (controls i).val := by
  intro y
  have raw (i : Fin (m*3+(RoutingOutputs.count m c j a+((c+(j+c))+(28+o))))) : mem (origin+i.val) =
      DiagonalResidueRAM.word W (value fun b => (full F hk old ports (withPrivateViews F old (withControls controls rest))).eval y (.inl (i,b))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width))]
    simpa only [controlEmitter,routingEmitter,Frame.subst_eval,Frame.select_eval,y,readings] using out i
  obtain ⟨image,fields⟩ := of_packed_words F hk width old ports _ y origin mem raw
  exact ⟨image,fields,controls_at F source input old controls rest origin mem width fields⟩

/-- Choosing the actual secondary control addresses after computing the program size on
a dummy vector is exact, even after the zero-padding test and original history guard. -/
theorem geometryTable_size_controls (history : VerifierNetwork.Frame (X ⊕ Y) (V ⊕ Unit))
    (order : Y ≃ Fin active) (fit : active ≤ reserve) (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) S)
    (x : X → Bool) (left right : Fin 28 → Fin (2^w)) :
    (geometryTable history order fit (controlEmitter F hk old ports rest source left) x).size =
      (geometryTable history order fit (controlEmitter F hk old ports rest source right) x).size := by
  have same : (controlEmitter F hk old ports rest source left).core.fragment.gates =
      (controlEmitter F hk old ports rest source right).core.fragment.gates := by
    apply subst_gates
    change (full F hk old ports (withPrivateViews F old (withControls left rest))).core.fragment.gates =
      (full F hk old ports (withPrivateViews F old (withControls right rest))).core.fragment.gates
    apply prepend_gates
    apply prepend_gates
    apply prepend_gates
    rfl
  apply compile_gates
  apply subst_gates
  simp only [Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,Frame.subst,
    spliceCore,CircuitBatch.Fragment.append,Frame.initial,CircuitBatch.Frame.initial,CircuitBatch.Fragment.empty,
    List.map_nil,List.append_nil,same]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
