-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.CubeISALengthScan
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.CubeScatterPaddingSetup
import OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.DiagonalReportOrder
import OAI.Computability.BorderVNP.FragmentRowsState

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockRuns.lean
section

/-! # Measured native grouping work on the actual boundary memories

The eleven boundary checks are the frame reads, representability and
non-aliasing premises of the individual word programs. A failed validation
has no returning run. Every returning execution with the indicated layout
satisfies the clock derived from the counted native loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube

/-- Concrete placements of the public arrays at their stages. -/
structure Placements where
  /-- Processed cable interval directory. -/
  intervals : NativeIntervals.Layout
  /-- Scalar data used to install the secondary header. -/
  header : CubeHeaderInstall.Inputs
  /-- Base of the copied broadcast. -/
  broadcast : ℕ
  /-- Address of the little-endian powers table. -/
  powers : ℕ
  /-- Histogram of local traffic by symbol. -/
  groups : GroupWeights.Layout
  /-- Owner and team load arrays. -/
  teams : TeamNative.Layout
  /-- True per-team exterior budget. -/
  exterior : ℕ
  /-- Computed two-word cell entries. -/
  banks : CellBanks.Layout
  /-- The full product-label pair directory. -/
  pairs : PairDirectory.Layout
  /-- Shared intervals appended to the data demand prefix. -/
  shared : SharedRows.Layout

private theorem bounded_cost {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {post : NatState → Prop} (r : Runs pub mac c s m es t mt)
    (det : c.deterministic=true) (b : BoundedRun pub mac c s m k post) : traceCost es ≤ k := by
  obtain ⟨fs,u,mu,r',h,_⟩ := b
  obtain ⟨rfl,_,_⟩ := r'.unique_of_deterministic det r
  exact h

private theorem checked_cost {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {ok : Prop} {post : NatState → Prop} (r : Runs pub mac c s m es t mt)
    (det : c.deterministic=true) (test : TestRun pub mac c s m k ok post) : traceCost es ≤ k :=
  bounded_cost r det (test.complete (test.sound r).1)

/-- A word fragment and its clock derived from raw operands at entry. -/
structure Pass {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) where
  /-- Native instructions. -/
  code : Code
  /-- Computed allowance. -/
  ticks : ℕ
  /-- Required addresses, field contents and representable values. -/
  ready : Memory w → Prop
  /-- Bound on every returning execution at a ready memory. -/
  measured : ∀ {s m es t mt}, ready m → Runs pub mac code s m es t mt → traceCost es ≤ ticks

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- The actual frame satisfies each successive operand precondition on all
memories returned by the preceding fragments. -/
def AtEntries : List (Pass pub mac) → Bank w → Memory w → Prop
  | [], _, _ => True
  | p :: ps, s, m => p.ready m ∧ ∀ es t mt, Runs pub mac p.code s m es t mt → AtEntries ps t mt

private theorem block_cost (ps : List (Pass pub mac)) (nonempty : ps ≠ []) {s m es t mt}
    (ready : AtEntries pub mac ps s m) (run : Runs pub mac (.block (ps.map Pass.code)) s m es t mt) :
    traceCost es ≤ (ps.map Pass.ticks).sum := by
  induction ps generalizing s m es t mt with
  | nil => contradiction
  | cons p tail ih =>
    cases tail with
    | nil => simpa using p.measured ready.1 run
    | cons q qs =>
      obtain ⟨e,u,mu,f,rfl,first,rest⟩ := CellDispatch.seq_split run
      simpa only [traceCost,VPVNP.RAMBuckets.cost_append,List.map_cons,List.sum_cons] using
        Nat.add_le_add (p.measured ready.1 first) (ih (by simp) (ready.2 e u mu first) rest)

private def labels (z : ℕ) (m₀ : Memory w) : Pass pub mac :=
  let base := (pub 0).val
  let old := readings m₀
  let l := LabelIndex.layout base old
  let lab := old (base+48)
  ⟨LabelIndex.directoryProgram,LabelIndex.directoryTicks l z old,fun m =>
    m=m₀ ∧ LabelIndex.Endpoints l old ∧ LabelIndex.Allocated l ∧ l.labels=z+1 ∧
    lab+l.cells ≤ l.heads ∧ base+56 < l.heads ∧ l.dataMean+l.labels ≤ 2^w ∧
    LabelIndex.wordEnvelope l.labels (LabelIndex.inputWidth l old) < 2^w,
    by
      rintro s m es t mt ⟨rfl,ep,alloc,sz,sep,frame,room,cap⟩ run
      obtain ⟨fs,u,mu,other,b,_⟩ := LabelIndex.native_table_codes pub mac z s m ep alloc sz sep frame room cap
      obtain ⟨rfl,_,_⟩ := other.unique_of_deterministic LabelIndex.directoryProgram_deterministic run
      exact b⟩

private def intervals (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let i := p.intervals
  ⟨NativeIntervals.prepare,NativeIntervals.setup.slots+(4*l.labels^2+2)+(2+l.cableCount*(NativeIntervals.cableStep.slots+1)),
    fun m => i.Fits w (readings m) ∧ (pub 0).val=i.frame ∧ i.Fields (readings m) ∧ i.alphabet=l.labels ∧ i.count=l.cableCount,
    by
      rintro s m es t mt ⟨fit,base,fields,z,rows⟩ run
      simpa only [← z,← rows] using bounded_cost run (by decide) (NativeIntervals.run_prepare pub mac i s m fit base fields)⟩

private def powers (p : Placements) : Pass pub mac :=
  let d := p.header.d
  let a := p.header.a
  ⟨CubePowers.install,16+5*a,fun m =>
    readings m (readings pub 0+59)=d ∧ readings m (readings pub 0+60)=a ∧
    readings m (readings pub 0+62)=p.powers ∧ 1 ≤ d ∧ readings pub 0+62 < 2^w ∧ p.powers+a < 2^w ∧ d^a < 2^w,
    by
      rintro s m es t mt ⟨hd,ha,hb,positive,base,room,count⟩ run
      exact bounded_cost run (by decide) (CubePowers.install_run pub mac s m d a p.powers hd ha hb positive base room count)⟩

private def installHeader (n bits : ℕ) (p : Placements) : Pass pub mac :=
  let h := p.header
  ⟨CubeHeaderInstall.install n bits,h.cost n bits,fun m => h.Loaded (readings pub) (readings m) ∧ h.Fits w n bits (readings pub 0),
    by
      rintro s m es t mt ⟨load,fit⟩ run
      exact bounded_cost run (CubeHeaderInstall.install_deterministic ..) (CubeHeaderInstall.install_run pub mac s m h load fit)⟩

private def decodeHeader (p : Placements) : Pass pub mac :=
  let d := p.header.decoder p.broadcast
  ⟨HeaderDecode.program,HeaderDecode.cost d + HeaderTotals.cost d.a (d.d*d.d),fun m =>
    HeaderDecode.Fits d w ∧ HeaderDecode.AtFrame d (readings pub) (readings m) ∧
    readings pub 0+63 < 2^w ∧ d.header+12 < 2^w ∧ d.totals+d.a ≤ 2^w ∧
    (d.dense+d.entries ≤ d.totals ∨ d.totals+d.a ≤ d.dense) ∧ d.d*d.d*d.cap < 2^w,
    by
      rintro s m es t mt ⟨fit,fields,base,header,totals,apart,sumFits⟩ run
      exact checked_cost run (by decide) (HeaderDecode.program_run _ _ _ fit fields base header totals apart sumFits)⟩

private def minimum (p : Placements) : Pass pub mac :=
  ⟨CubeLengths.minimum,CubeLengths.minSetup.slots+CubeLengths.pivot.slots+p.header.a*(CubeLengths.minBody.slots+1)+2,
    fun m => CubeLengths.Fits w (readings pub) (readings m) ∧
      (CubeLengths.layout (readings pub) (readings m)).coordinates=p.header.a,
    by
      rintro s m es t mt ⟨fit,axes⟩ run
      simpa only [axes] using checked_cost run (by decide) (CubeLengths.minimum_run s m fit)⟩

private def assign (p : Placements) : Pass pub mac :=
  let g := p.groups
  let t := p.teams
  let X := p.exterior
  ⟨GroupWeights.checkedSchedule,GroupWeights.checkedTicks g t,fun m =>
    readings pub 0=g.frame ∧ GroupWeights.CheckedFrame g t (readings m) w X ∧
    ∑ i ∈ Finset.range g.groups,g.weight (readings m) i < 2^w,
    by
      rintro s m es u mu ⟨base,h,sumFits⟩ run
      let first := GroupWeights.run_schedule pub mac g t s m base h.fields h.setup h.fits h.allocated h.frameFit h.frame
        h.groups h.weights h.keepAssign sumFits
      let test := GroupWeights.checked_test pub mac g t s m X first _ rfl (base ▸ h.budgetFields)
        (base ▸ h.budgetFits) (base ▸ h.keepBudget)
      exact checked_cost run (by decide) test⟩

private def cellBanks (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let b := p.banks
  ⟨CellBanks.install,CellBanks.setup.slots+l.cells*15+1,fun m =>
    readings pub 0=b.frame ∧ b.Fields (readings m) ∧ b.Fits w ∧ b.cells=l.cells,
    by
      rintro s m es t mt ⟨base,fields,fit,cells⟩ run
      simpa only [cells] using bounded_cost run (by decide) (CellBanks.install_run pub mac b s m base fields fit)⟩

private def pairs (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let v := p.pairs
  ⟨PairDirectory.directory,30+l.labels*l.labels*(24+27*p.header.a),fun m =>
    v.Fits w ∧ (pub 0).val=v.frame ∧ v.Fields (readings m) ∧ v.Z=l.labels ∧ v.axes=p.header.a,
    by
      rintro s m es t mt ⟨fit,base,fields,z,axes⟩ run
      simpa only [PairDirectory.Layout.count,z,axes] using
        (PairDirectory.directory_image_of_run pub mac v fit base fields run).1⟩

private def data (l : LabelIndex.Layout) : Pass pub mac :=
  ⟨Transmission.DataWriter.program,Transmission.DataWriter.setup.slots+l.deliveryCount*(Transmission.DataWriter.step.slots+1)+5,
    fun m => let d := Transmission.DataWriter.layout (readings pub) (readings m)
      (pub 0).val+72 < 2^w ∧ 0 < d.pins.teams ∧ d.pins.stride < 2^w ∧
      d.output+d.count*7 < 2^w ∧ Transmission.DataWriter.Separate d (readings m) ∧
      (∀ i < d.count, Transmission.DataWriter.RowFits w d (readings m) i) ∧ d.count=l.deliveryCount,
    by
      rintro s m es t mt ⟨base,teams,stride,endFit,apart,rowFit,count⟩ run
      obtain ⟨fs,u,other,b⟩ := Transmission.DataWriter.program_runs pub mac s m base teams stride endFit apart rowFit
      obtain ⟨rfl,_,_⟩ := other.unique_of_deterministic (by decide) run
      simpa only [count] using b⟩

private def sharedRows (p : Placements) : Pass pub mac :=
  let x := p.shared
  ⟨SharedRows.program,SharedRows.budget p.groups.groups,fun m =>
    x.Fits w (readings m) ∧ (pub 0).val=x.frame ∧ x.Fields (readings m) ∧ x.groups=p.groups.groups,
    by
      rintro s m es t mt ⟨fit,base,fields,g⟩ run
      simpa only [g] using bounded_cost run (by decide) (SharedRows.run_program pub mac x s m fit base fields)⟩

/-- The native stage checks in the precise sequence of `scheduleGroups`. -/
def passes (z n bits : ℕ) (m : Memory w) (p : Placements) : List (Pass pub mac) :=
  let l := LabelIndex.layout (pub 0).val (readings m)
  [labels pub mac z m,intervals pub mac l p,powers pub mac p,installHeader pub mac n bits p,
    decodeHeader pub mac p,minimum pub mac p,assign pub mac p,cellBanks pub mac l p,pairs pub mac l p,
    data pub mac l,sharedRows pub mac p]

/-- Every returning execution incurs at most the sum of the two measured
components. The only hypotheses on the path are the public input, word-room
and layout predicates at each preceding fragment's output. -/
theorem scheduleGroups_traceCost (z n bits : ℕ) (p : Placements) {s m es t mt}
    (ready : AtEntries pub mac (passes pub mac z n bits m p) s m)
    (run : Runs pub mac (scheduleGroups n bits) s m es t mt) :
    let l := LabelIndex.layout (pub 0).val (readings m)
    traceCost es ≤ descriptorTicks l (readings m) z p.header.a p.groups p.teams +
      declarationTicks (p.header.decoder p.broadcast) n bits := by
  let ps := passes pub mac z n bits m p
  have charged := block_cost pub mac ps (by simp [ps,passes]) ready run
  apply charged.trans_eq
  simp only [ps,passes,labels,intervals,powers,installHeader,decodeHeader,minimum,assign,cellBanks,
    pairs,data,sharedRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    descriptorTicks,declarationTicks,CubeHeaderInstall.Inputs.cost,CubeHeaderInstall.Inputs.decoder]
  ac_rfl

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingOperands.lean
section

/-! # The padding verifier's operands in the actual primary and secondary headers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM DiagonalResidueRAM Tally

/-- Native allocations whose pointers are read from the literal primary extension. -/
structure Pointers where
  /-- The base-d powers array. -/
  powers : ℕ
  /-- One owner number per grouping symbol. -/
  owners : ℕ
  /-- One occupied width per directed pair. -/
  widths : ℕ
  /-- Three native address fields per directed pair. -/
  triples : ℕ
  /-- First word of the complete singleton reservation. -/
  singles : ℕ

/-- Padding and host-scatter extension fields shared by the actual 81-word decoder. -/
def Pointers.operand (P : Pointers) (n d b h K s : ℕ) : ℕ → Option ℕ
  | 56 => some (d^(n+1)) | 57 => some P.widths | 62 => some P.powers | 77 => some P.owners
  | 88 => some P.singles | 91 => some P.triples | 93 => some (bankWidth n b h K s)
  | 94 => some (selectorWidth n K h) | _ => none

/-- Decode any of these eight real scalar words through both overlays in the supplied
literal stream. This lemma also applies when another frame builder spells the same words. -/
theorem Pointers.resident_at {w : ℕ} (P : Pointers) (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h K s : ℕ)
    {field v : ℕ}
    (installed : ∀ j : Fin 81, 31+j.val=field → m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (old j).val = v)
    (chosen : P.operand n d b h K s field = some v) :
    readings m ((pub 0).val+field) = v := by
  have active : field ∈ [56,57,62,77,88,91,93,94] := by unfold operand at chosen; split at chosen <;> simp_all
  have bounds : 31 ≤ field ∧ field ≤ 111 := by simp at active; omega
  let j : Fin 81 := ⟨field-31,by omega⟩
  have e : j.val+31 = field := by dsimp [j]; omega
  have raw := installed j (by omega)
  unfold jointFields at raw
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j (by simp [e] at active ⊢; omega),
    pinFields_other _ _ _ _ _ _ _ _ j (by simp [e] at active ⊢; omega)] at raw
  have addr : (pub 0).val+31+j.val = (pub 0).val+field := by omega
  rw [addr] at raw
  exact (congrArg Fin.val raw).trans (literal j v (by simpa only [Nat.add_comm 31,e] using chosen))

/-- Read from a complete freshly installed extension. -/
theorem Pointers.resident {w : ℕ} (P : Pointers) (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h K s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (old j).val = v)
    {field v : ℕ} (chosen : P.operand n d b h K s field = some v) :
    readings m ((pub 0).val+field) = v :=
  Pointers.resident_at P pub m old fresh profile gates outputs width off ell d n blocks b h K s (fun j _ => installed j) literal chosen

/-- The dynamic declaration decoder preserves its static block-count and packet pointer,
including when either packet rectangle is empty. -/
theorem secondary_banks (stat : CubeHeaderInstall.Inputs) (n bits broadcast : ℕ) (old : ℕ → ℕ) :
    let final := (stat.decoder broadcast).finalImage (stat.image n bits old)
    final (stat.header+7) = stat.blocks ∧ final (stat.header+8) = stat.packetBase := by
  intro final
  have preserve (j : ℕ) (lo : 7 ≤ j) (hi : j ≤ 8) :
      final (stat.header+j) = stat.value n bits j := by
    change (stat.decoder broadcast).finalImage _ _ = _
    rw [HeaderDecode.Layout.finalOutside _ _ (by change _ ≠ stat.header+5; omega)
      (Or.inl (by change _ < stat.header+13+stat.entries; omega))
      (Or.inl (by change _ < stat.header+13+2*stat.entries; omega))]
    simp [Inputs.image,show stat.header+j < stat.header+13 by omega]
  exact ⟨preserve 7 le_rfl (by decide),preserve 8 (by decide) le_rfl⟩

/-- Read the selected coordinate divisor from the actual image of the native powers install. -/
theorem installed_power {n d base : ℕ} (old : ℕ → ℕ) (i : Fin (n+1)) :
    CubePowers.image d base (n+1) old (base+i.val) = d^i.val := by simp [CubePowers.image,i.isLt]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingPublished.lean
section

/-! # Recovering the native padding layout from the literal and computed frame words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM Tally

/-- Inputs of the geometry allocation used by the genuine joint extension. -/
structure Bootstrap (w : ℕ) where
  /-- Base of the geometry allocation. -/
  fresh : ℕ
  /-- Encoded profile length. -/
  profile : ℕ
  /-- Number of emitted geometry gates. -/
  gates : ℕ
  /-- Number of gathered geometry outputs. -/
  outputs : ℕ
  /-- Encoding width of a geometry word. -/
  width : ℕ
  /-- Geometry stream offset and length. -/
  off : ℕ
  /-- Length of the geometry stream. -/
  ell : ℕ
  /-- Caller-supplied extension before the geometry and cube scalar overlays. -/
  old : Fin 81 → Word w

variable {w n d blocks b h K s : ℕ}

/-- The actual secondary header allocated by the geometry program. -/
def Bootstrap.stat (B : Bootstrap w) (d n blocks b h s : ℕ) :=
  geometryInputs B.fresh B.profile B.gates B.outputs B.width w d n blocks b h s

/-- The actual literal array decoded by the primary extension routine. -/
def Bootstrap.extension (B : Bootstrap w) (d n blocks b h s : ℕ) :=
  jointFields B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h s

/-- Native table and bank layout in terms of the scalar geometry and placed allocations. -/
def Pointers.layout (P : Pointers) (frame team packet : ℕ) (axis : Fin (n+1)) (d blocks b h K s : ℕ) : Layout :=
  ⟨frame,d,d^(n+1),d^axis.val,P.owners,P.widths,P.triples,P.singles,packet,blocks,h*b,
    bankWidth n b h K s,selectorWidth n K h,team⟩

/-- Primary extension slots read by the padding routine. -/
def fixedFields : List ℕ := [56,57,59,61,62,63,77,88,91,93,94]

/-- Concrete readouts of the ordinary boot, joint literal array, decoded declaration and power install.
They may be transported to a later memory by agreement at their displayed addresses. -/
structure Published (P : Pointers) (B : Bootstrap w) (pub : Arg → Word w) (m : Memory w)
    (team : ℕ) (axis : Fin (n+1)) (d blocks b h K s : ℕ) : Prop where
  /-- The team number at primary word zero. -/
  core : readings m (readings pub 0) = team
  /-- The eleven literal words read by the verifier survive to its entry. -/
  extended : ∀ j : Fin 81, 31+j.val ∈ fixedFields → m ((pub 0).val+31+j.val) = B.extension d n blocks b h s j
  /-- The eight designated literal words in the caller's physical arena extension. -/
  literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v
  /-- Actual chosen coordinate in the returned dynamic declaration. -/
  axisWord : readings m ((B.stat d n blocks b h s).header+5) = axis.val
  /-- The two secondary words in the image returned by `prepare_after_geometry`. -/
  secondary : ∃ broadcast old, ∀ j ∈ [7,8],
    let stat := B.stat d n blocks b h s
    readings m (stat.header+j) = (stat.decoder broadcast).finalImage (stat.image n (selectorWidth n K h) old) (stat.header+j)
  /-- The selected power-table word from the complete native powers install. -/
  power : ∃ old, readings m (P.powers+axis.val) = CubePowers.image d P.powers (n+1) old (P.powers+axis.val)

/-- The numeric room supplied by the two genuine startup passes, including both loop bounds. -/
structure Bootstrap.Room (B : Bootstrap w) (P : Pointers) (pub : Arg → Word w) (d n blocks b h K s : ℕ) : Prop where
  /-- Verified secondary header allocation and primary frame extent. -/
  install : (B.stat d n blocks b h s).Fits w n (selectorWidth n K h) (readings pub 0)
  /-- Word for the geometry profile length. -/
  profile : B.profile < 2^w
  /-- Word for the actual block width. -/
  block : h*b < 2^w
  /-- Extent of the powers installation. -/
  powers : P.powers+(n+1) ≤ 2^w
  /-- The runtime pair counter including its last value. -/
  square : d^(n+1)*d^(n+1) < 2^w

/-- Reading the actual prepared frame gives precisely the physical layout, and all
addresses used by the fixed setup are representable. -/
theorem Published.decode {P : Pointers} {B : Bootstrap w} {pub : Arg → Word w} {m : Memory w}
    {team : ℕ} {axis : Fin (n+1)} (words : Published P B pub m team axis d blocks b h K s)
    (room : B.Room P pub d n blocks b h K s) :
    let stat := B.stat d n blocks b h s
    Layout.fromFrame (readings pub 0) (readings m) =
      P.layout (readings pub 0) team stat.packetBase axis d blocks b h K s ∧
    HeaderFits w (readings pub 0) (readings m) := by
  intro stat
  have take (f v : ℕ) (hh : P.operand n d b h K s f = some v) :=
    P.resident_at pub m B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h K s
      (fun j eq => words.extended j (by rw [eq]; unfold Pointers.operand at hh; split at hh <;> simp_all [fixedFields]))
      words.literal hh
  have z := take 56 _ rfl
  have wi := take 57 _ rfl
  have po := take 62 _ rfl
  have ow := take 77 _ rfl
  have si := take 88 _ rfl
  have tr := take 91 _ rfl
  have bw := take 93 _ rfl
  have sw := take 94 _ rfl
  have scalar (k v : ℕ) (hk : k ∈ fixedFields)
      (chosen : CubeHeaderInstall.operand stat.header d (n+1) (h*b) blocks B.profile
        (Physical.declarationCap n d blocks b h s) k = some v) (fit : v < 2^w) :
      readings m ((pub 0).val+k) = v :=
    resident_operand_at pub m B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h s
      (fun j eq => words.extended j (eq ▸ hk)) chosen fit
  have hd : readings m (readings pub 0+59) = d := by
    apply scalar 59 d (by decide) rfl
    have hs : d*d < 2^w := room.install.square
    by_cases zero : d=0
    · simp [zero]
    · exact (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero zero)).trans_lt hs
  have head : readings m (readings pub 0+63) = stat.header := by
    apply scalar 63 stat.header (by decide) rfl
    have room' : stat.header+13+2*stat.entries+stat.a < 2^w := room.install.bank
    omega
  have block := scalar 61 (h*b) (by decide) rfl room.block
  obtain ⟨origin,old,store⟩ := words.secondary
  obtain ⟨hb,hp⟩ := secondary_banks stat n (selectorWidth n K h) origin old
  have blocksAt : readings m (stat.header+7) = blocks := (store 7 (by simp)).trans hb
  have packetAt : readings m (stat.header+8) = stat.packetBase := (store 8 (by simp)).trans hp
  obtain ⟨initial,pe⟩ := words.power
  have power : readings m (P.powers+axis.val) = d^axis.val := pe.trans (installed_power initial axis)
  change readings m (readings pub 0+61) = h*b at block
  have zz : readings m (readings pub 0+56) = d^(n+1) := z
  have pw : readings m (readings pub 0+62) = P.powers := po
  refine ⟨?_,?_⟩
  · dsimp only [Layout.fromFrame,Pointers.layout]
    rw [hd,zz,head,words.axisWord,pw,power,show readings m (readings pub 0+77)=P.owners from ow,
      show readings m (readings pub 0+57)=P.widths from wi,show readings m (readings pub 0+91)=P.triples from tr,
      show readings m (readings pub 0+88)=P.singles from si,blocksAt,packetAt,block,
      show readings m (readings pub 0+93)=bankWidth n b h K s from bw,
      show readings m (readings pub 0+94)=selectorWidth n K h from sw,words.core]
  · refine ⟨by have := room.install.primary; omega,?_,?_,by rw [zz]; exact room.square⟩
    · rw [head]; have bound := room.install.bank
      change stat.header+13+2*stat.entries+stat.a < 2^w at bound
      omega
    · rw [pw,head,words.axisWord]; exact (Nat.add_lt_add_left axis.isLt _).trans_le room.powers

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingTableReadback.lean
section

/-! # Native greedy, directed interval and packet-directory readout for padding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress Crossing Physical NativeIntervals PairDirectory VPVNP.MotifBase Tally
open private key_surj from OAI.Computability.BorderVNP.CubeLabelNative

variable {n blocks b h K s : ℕ}

/-- Words retained from the three actual native producers when the padding verifier
starts. Only the addressed owner and data words are needed. -/
structure TableReadback (P : Pointers) (d n : ℕ) (final : ℕ → ℕ) (teams : TeamNative.Layout)
    (scheduled : ℕ → ℕ) (interval : NativeIntervals.Layout) (widths : ℕ → ℕ)
    (pair : PairDirectory.Layout) (table : ℕ → ℕ) : Prop where
  /-- The greedy owner words. -/
  owner : ∀ g : Fin d, final (P.owners+g.val) = scheduled (teams.owners+g.val)
  /-- The occupied-width array written by the native crossing interval scan. -/
  width : ∀ key < d^(n+1)*d^(n+1), final (P.widths+key) = widths (interval.widths+key)
  /-- The three-word array filled by the native packet directory. -/
  fields : ∀ key < d^(n+1)*d^(n+1), ∀ f < 3, final (P.triples+3*key+f) = table (pair.table+3*key+f)

/-- The full physical header follows from the actual greedy scheduler for the passing
declaration, the directed-width readout, and the actual native three-word directory image. -/
theorem TableReadback.header {P : Pointers} {weights : GroupWeights.Layout} {teams : TeamNative.Layout}
    {orig scheduled final widths table origTable : ℕ → ℕ} {interval : NativeIntervals.Layout}
    {pair : PairDirectory.Layout} (words : TableReadback P weights.groups n final teams scheduled interval widths pair table)
    (result : GroupWeights.ScheduleResult weights teams orig scheduled)
    {decl : LengthDeclaration n weights.groups} (select : Packet n weights.groups blocks → Selector n K h)
    (pass : passesLengths b s select decl) (label : Fin weights.cells → Label (n+1) weights.groups)
    {X : Type*} [Fintype X] (recv : X → Fin weights.cells) (dataWidth : X → ℕ)
    (image : GroupWeights.PhysicalImage weights orig blocks b K h decl label recv dataWidth)
    (tableImage : PairDirectory.Image pair origTable pair.count table)
    (shape : pair.d = weights.groups ∧ pair.axes = n+1 ∧ pair.blocks = blocks)
    (team : Fin (teams.r+1)) (frame packetBase : ℕ) :
    TailHeader decl.1 (greedyOwner teams.r b s label recv dataWidth select) Fin.valEmbedding team
      (P.layout frame team.val packetBase decl.1 weights.groups blocks b h K s)
      final (fun k => widths (interval.widths+k)) blocks b h K s := by
  refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,?_,fun k hk => words.width k hk,?_⟩
  · intro g
    exact (words.owner g).trans (greedyOwner_stored result select pass label recv dataWidth image g)
  · intro u v
    let k := code u*weights.groups^(n+1)+code v
    have key : k < weights.groups^(n+1)*weights.groups^(n+1) := by
      have bound := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
      change code v + weights.groups^(n+1)*code u < _ at bound
      simpa only [k,Nat.mul_comm,Nat.add_comm] using bound
    have z : pair.Z = weights.groups^(n+1) := by simp [PairDirectory.Layout.Z,shape.1,shape.2.1]
    have lt (x : Label (n+1) weights.groups) : code x < pair.Z := z ▸ (finFunctionFinEquiv x).isLt
    obtain ⟨kind,first,vertex⟩ := tableImage.lookup (code u) (code v) (lt u) (lt v)
    simp only [z,shape.1,shape.2.1,shape.2.2] at kind first vertex
    have zero := words.fields k key 0 (by decide)
    simp only [Nat.add_zero] at zero
    exact ⟨zero.trans kind,
      (words.fields k key 1 (by decide)).trans first,(words.fields k key 2 (by decide)).trans vertex⟩

/-- Every used width from the final native square table satisfies the actual physical
slot cap, including all pairs whose interval is empty. -/
theorem occupied_le {D m d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
    (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
    (image : interval.Image before interval.count dir)
    (cap : ∀ p, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) p ≤ blocks*(h*b))
    (key : ℕ) (hk : key < d^(n+1)*d^(n+1)) : dir (interval.widths+key) ≤ blocks*(h*b) := by
  obtain ⟨u,v,rfl⟩ := key_surj hk
  have codeEq : pairCode (productCode n d interval.alphabet hz) (u,v) = code u*d^(n+1)+code v := by
    change (finFunctionFinEquiv u).val*interval.alphabet+(finFunctionFinEquiv v).val = _
    rw [← hz]; rfl
  rw [← codeEq,rows.image_load image (u,v)]
  exact cap _

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACubeArena.lean
section

/-! # One length-only address allocation for the public and routed cube computation

The secondary header starts at the end of the emitted geometry. The packet and
singleton bits and the directory of owned vertex triples precede all public
tables and ordered pair views. The sparse receiving cell banks follow the
transmission directory and the pair views. Reservation of an unused word
incurs no time cost in the sparse RAM model.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Length-only cube, geometric directory, and physical receiving-bank dimensions. -/
structure Layout where
  /-- Secondary header placed by the geometry allocator. -/
  header : CubeHeaderInstall.Inputs
  /-- One fewer than the fixed cube dimension. -/
  n : ℕ
  /-- Physical base demand width. -/
  b : ℕ
  /-- Number of edge slots in the fixed identity. -/
  h : ℕ
  /-- Fixed library of cube selectors. -/
  K : ℕ
  /-- Fixed relative supply width. -/
  s : ℕ
  /-- Number of allocated packed cell rows. -/
  cells : ℕ
  /-- Number of geometric cable slots, including empty rows. -/
  cables : ℕ
  /-- Capacity for emitted data and shared-range descriptors. -/
  maxRows : ℕ
  /-- Number of actual communicating teams. -/
  teams : ℕ
  /-- Spacing between the physical cell-input banks. -/
  cellStride : ℕ

/-- Product alphabet cardinality. -/
def Layout.alphabet (l : Layout) := l.header.d^(l.n+1)

/-- The high-water word of the native packet bank, including unused trials. -/
def Layout.packetEnd (l : Layout) :=
  CubeHeaderInstall.bankStop l.header l.n (bankWidth l.n l.b l.h l.K l.s)

/-- Raw singleton bits begin after the row checker’s descriptor and its edge-digit workspace. -/
def Layout.singleBank (l : Layout) := l.packetEnd+8+l.h

/-- Address of the directory of local packet vertices. -/
def Layout.vertexBase (l : Layout) :=
  l.singleBank+l.alphabet^2*(l.header.blocks*(l.h*l.b))

/-- The directory reserves every packet candidate at each outer role and
every binary corner. The accepted traversal writes only owned, valid triples. -/
def Layout.vertexCap (l : Layout) :=
  l.header.d^2*Physical.Owned.packetTrials l.n l.header.d l.header.blocks*2^(l.n+1)

/-- Base of the native label chooser's six arrays, after the vertex triples. -/
def Layout.publicBase (l : Layout) := l.vertexBase+3*l.vertexCap

/-- Head pointers in the public sparse cable incidence lists. -/
def Layout.heads (l : Layout) := l.publicBase+l.cells

/-- Two four-word adjacency nodes per cable slot. -/
def Layout.nodes (l : Layout) := l.heads+l.cells

/-- Delivery totals at each actual receiving cell. -/
def Layout.demands (l : Layout) := l.nodes+8*l.cables

/-- Ordered-pair mean accumulators used in the label chooser. -/
def Layout.cableMean (l : Layout) := l.demands+l.cells

/-- One mean for incoming literal width per label. -/
def Layout.dataMean (l : Layout) := l.cableMean+l.alphabet^2

/-- Directed label-pair widths computed from the chosen labels and physical cables. -/
def Layout.widthBase (l : Layout) := l.dataMean+l.alphabet

/-- One ordinal within a directed pair per geometric cable. -/
def Layout.ordinalBase (l : Layout) := l.widthBase+l.alphabet^2

/-- Little-endian digit place values for each axis. -/
def Layout.powerBase (l : Layout) := l.ordinalBase+l.cables

/-- Team-load histogram starts after the powers. -/
def Layout.groupWeights (l : Layout) := l.powerBase+(l.n+1)

/-- Accumulated group weights for each team. -/
def Layout.teamTotals (l : Layout) := l.groupWeights+l.header.d

/-- Greedy owner numbers for each grouping symbol. -/
def Layout.ownerBase (l : Layout) := l.teamTotals+l.teams

/-- Classification and packet family index of every ordered pair of product labels. -/
def Layout.pairDirectory (l : Layout) := l.ownerBase+l.header.d

/-- Two-word rows giving each cell's assigned team and absolute physical bank. -/
def Layout.hostDirectory (l : Layout) := l.pairDirectory+3*l.alphabet^2

/-- Seven-word transmission rows begin after the physical receiving-cell directory. -/
def Layout.records (l : Layout) := l.hostDirectory+2*l.cells

/-- View of the actual routing table at a particular realized row count. -/
def Layout.table (l : Layout) (frame count : ℕ) :=
  TableLayout.reserve frame l.records l.teams l.maxRows count

/-- Pair views start after all four compiled routing-address arrays. -/
def Layout.pairBase (l : Layout) := TableLayout.reserveEnd l.records l.teams l.maxRows

/-- Each oriented group-pair view has room for its entire transmitted selector
prefix and the largest legal declared crossing suffix. -/
def Layout.pairStride (l : Layout) :=
  l.header.volume l.n (selectorWidth l.n l.K l.h)+l.header.cap+1

/-- First opaque receiving-cell bank. -/
def Layout.cellBank (l : Layout) := l.pairBase+l.header.d^2*l.pairStride

/-- First free address available for the static cube tables or subsequent tasks. -/
def Layout.stop (l : Layout) := l.cellBank+l.cells*l.cellStride

/-- The bounds between the actual computation, singleton bits, vertex triples,
public tables, and ordered streams hold for all dimensions and lengths. -/
theorem Layout.separated (l : Layout) :
    l.packetEnd+8+l.h = l.singleBank ∧ l.singleBank ≤ l.vertexBase ∧
    l.vertexBase+3*l.vertexCap = l.publicBase ∧ l.publicBase ≤ l.pairBase ∧
    l.pairBase+l.header.d^2*l.pairStride = l.cellBank ∧ l.cellBank ≤ l.stop := by
  refine ⟨rfl,Nat.le_add_right ..,rfl,?_,rfl,Nat.le_add_right ..⟩
  simp only [pairBase,TableLayout.reserveEnd,records,hostDirectory,pairDirectory,ownerBase,teamTotals,
    groupWeights,powerBase,ordinalBase,widthBase,dataMean,cableMean,demands,nodes,heads,Nat.add_assoc]
  exact Nat.le_add_right ..

/-- The true routing allocation uses exactly the announced pointers and lies
completely below every ordered pair view. -/
theorem Layout.table_allocated (l : Layout) {w frame count : ℕ} (R : 2 < l.teams)
    (low : frame+31 ≤ l.records) (rows : count ≤ l.maxRows) (high : l.stop < 2^w) :
    (l.table frame count).Allocated w ∧
      (l.table frame count).ordinals+(l.table frame count).count ≤ l.pairBase := by
  have near : l.pairBase ≤ l.stop := by unfold stop cellBank; omega
  exact ⟨TableLayout.reserve_allocated R low rows (near.trans_lt high),TableLayout.reserve_extent rows⟩

/-- Upper bound for every bit in a valid ordered pair view, including a
selector-length prefix and a declared crossing count. -/
theorem Layout.view_lt_cellBank (l : Layout) (x y : Fin l.header.d) {j : ℕ}
    (hj : j < l.pairStride) :
    l.pairBase+l.pairStride*(x.val*l.header.d+y.val)+j < l.cellBank := by
  have ix := x.isLt
  have iy := y.isLt
  have row : x.val*l.header.d+y.val < l.header.d^2 := by
    calc
      _ < (x.val+1)*l.header.d := by rw [Nat.add_mul]; omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ ix
  have step := Nat.mul_le_mul_left l.pairStride row
  unfold cellBank
  rw [Nat.mul_comm (l.header.d^2) l.pairStride]
  rw [Nat.mul_succ] at step
  omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingArenaRoom.lean
section

/-! # Padding guard allocations in the complete cube routing arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA CubeArena VPVNP.BurstRAM Tally

/-- The five pointers used by the padding verifier in the shared cube arena. -/
def arenaPointers (L : CubeArena.Layout) : Pointers :=
  ⟨L.powerBase,L.ownerBase,L.widthBase,L.pairDirectory,L.singleBank⟩

private theorem public_bounds (L : CubeArena.Layout) :
    L.widthBase+L.alphabet^2 ≤ L.stop ∧ L.powerBase+(L.n+1) ≤ L.stop ∧
    L.ownerBase+L.header.d ≤ L.stop ∧ L.pairDirectory+3*L.alphabet^2 ≤ L.stop ∧
    L.vertexBase ≤ L.stop := by
  have e : L.records ≤ L.stop := by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
    omega
  unfold CubeArena.Layout.records CubeArena.Layout.hostDirectory CubeArena.Layout.pairDirectory
    CubeArena.Layout.ownerBase CubeArena.Layout.teamTotals CubeArena.Layout.groupWeights
    CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase at *
  have hv : L.vertexBase ≤ L.widthBase := by
    unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
      CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
    omega
  omega

/-- One bound on the actual arena's high-water address gives all physical array and
arithmetic extents for the native padding verifier. -/
theorem physicalRoom_of_arena {w : ℕ} (L : CubeArena.Layout) (frame team : ℕ)
    (axis : Fin (L.n+1)) (hd : 0 < L.header.d) (fit : L.stop < 2^w) :
    PhysicalRoom ((arenaPointers L).layout frame team L.header.packetBase axis L.header.d L.header.blocks L.b L.h L.K L.s)
      w L.n L.header.d L.header.blocks L.b L.h L.K L.s := by
  obtain ⟨widths,_,owners,triples,vertices⟩ := public_bounds L
  have hZ : 0 < L.alphabet := pow_pos hd _
  have pos : 0 < L.alphabet^2 := pow_pos hZ _
  have stride := Nat.le_mul_of_pos_left (L.header.blocks*(L.h*L.b)) pos
  have singles : L.singleBank+L.alphabet^2*(L.header.blocks*(L.h*L.b)) ≤ L.stop := vertices
  have packet : L.packetEnd ≤ L.stop :=
    (show L.packetEnd ≤ L.singleBank from by unfold CubeArena.Layout.singleBank; omega).trans
      (L.separated.2.1.trans vertices)
  have widthEnd := widths.trans_lt fit
  constructor
  · change L.header.d^(L.n+1)*L.header.d^(L.n+1) < 2^w
    change L.alphabet*L.alphabet < _
    rw [← pow_two]
    omega
  · omega
  · exact owners.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,Layout.count,← pow_two,CubeArena.Layout.alphabet] using widths.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,Layout.count,← pow_two,CubeArena.Layout.alphabet] using triples.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,← pow_two,CubeArena.Layout.alphabet] using singles.trans fit.le
  · exact packet.trans fit.le

/-- The installed secondary header and a fitted cube arena also bound the selected
power-table address and the outer-loop count. -/
theorem bootstrapRoom_of_arena {w : ℕ} (L : CubeArena.Layout) (B : Bootstrap w) (pub : Arg → Word w)
    (axis : Fin (L.n+1)) (hd : 0 < L.header.d) (fit : L.stop < 2^w)
    (header : L.header = B.stat L.header.d L.n L.header.blocks L.b L.h L.s)
    (installed : L.header.Fits w L.n (selectorWidth L.n L.K L.h) (readings pub 0))
    (profile : B.profile < 2^w) (bc : L.h*L.b < 2^w) :
    B.Room (arenaPointers L) pub L.header.d L.n L.header.blocks L.b L.h L.K L.s := by
  have room := physicalRoom_of_arena L 0 0 axis hd fit
  exact ⟨header ▸ installed,profile,bc,(public_bounds L).2.1.trans fit.le,room.pairs⟩

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACubeArenaFields.lean
section

/-! # Length-only literal fields for the joint cube, routing and lookup allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Scalar installed at an absolute extended-frame position. The geometric
reconstruction fields, actual header and report-scan controls have their own
encoders and remain available through the caller's vector. -/
noncomputable def Layout.operand (l : Layout) : ℕ → Option ℕ
  | 47 => some (CubeConstants.idBase l.stop l.n l.b l.h l.K l.s)
  | 48 => some l.publicBase
  | 49 => some l.heads
  | 50 => some l.nodes
  | 51 => some l.demands
  | 52 => some l.cableMean
  | 53 => some l.dataMean
  | 56 => some l.alphabet
  | 57 => some l.widthBase
  | 58 => some l.ordinalBase
  | 62 => some l.powerBase
  | 72 => some l.hostDirectory
  | 74 => some l.header.d
  | 75 => some l.groupWeights
  | 76 => some l.teamTotals
  | 77 => some l.ownerBase
  | 78 => some l.vertexBase
  | 79 => some (l.stop+2)
  | 81 => some l.stop
  | 82 => some (l.stop+1)
  | 83 => some (argumentWidth l.n l.b l.h l.K l.s)
  | 84 => some (Fintype.card (Vertex (l.n+1)))
  | 85 => some l.pairBase
  | 86 => some l.pairStride
  | 88 => some l.singleBank
  | 91 => some l.pairDirectory
  | 93 => some (bankWidth l.n l.b l.h l.K l.s)
  | 94 => some (selectorWidth l.n l.K l.h)
  | _ => none

/-- Pack the address choices into the true 81-word literal extension. -/
noncomputable def Layout.extension {w : ℕ} (l : Layout) (old : Fin 81 → Word w) (j : Fin 81) : Word w :=
  (l.operand (31+j.val)).elim (old j) (TeamTapeInputEmit.word w)

/-- The actual memory left by the distributed literal copy and native unpacking
contains the intended operand, provided this particular scalar fits. -/
theorem Layout.read_operand {w : ℕ} (l : Layout) (old : Fin 81 → Word w)
    (m : ℕ → ℕ) (frame : ℕ) (resident : ∀ i : Fin 81, m (frame+31+i.val) = (l.extension old i).val)
    {k x : ℕ} (bounds : 31 ≤ k ∧ k ≤ 111) (operand : l.operand k=some x) (fit : x<2^w) :
    m (frame+k)=x := by
  let i : Fin 81 := ⟨k-31,by omega⟩
  have eq : 31+i.val=k := by dsimp [i]; omega
  have r := resident i
  rw [Nat.add_assoc,eq] at r
  simpa [extension,eq,operand,TeamTapeInputEmit.word,Nat.mod_eq_of_lt fit] using r

/-- Fields outside the joint cube allocation still come from their own
geometry, tally or host-task address vector. -/
theorem Layout.extension_other {w : ℕ} (l : Layout) (old : Fin 81 → Word w) (i : Fin 81)
    (h : l.operand (31+i.val)=none) : l.extension old i = old i := by
  simp [extension,h]

/-- Ordinary public operands controlling the actual contiguous routing table.
A native table starts at its true frame-12 pointer and computes its row count
before using these four address banks. -/
def Layout.bootOperand (l : Layout) (frame : ℕ) : ℕ → Option ℕ
  | 13 => some l.records
  | 14 => some 0
  | 17 => some (l.table frame 0).widths
  | 18 => some (l.table frame 0).offsets
  | 19 => some (l.table frame 0).used
  | 21 => some (l.table frame 0).ordinals
  | _ => none

/-- The six operand values are length-only, including when the emitted
descriptor count differs from the reserved row capacity. -/
theorem Layout.boot_table (l : Layout) (frame count : ℕ) :
    l.bootOperand frame 13=some (l.table frame count).records ∧
    l.bootOperand frame 14=some 0 ∧
    l.bootOperand frame 17=some (l.table frame count).widths ∧
    l.bootOperand frame 18=some (l.table frame count).offsets ∧
    l.bootOperand frame 19=some (l.table frame count).used ∧
    l.bootOperand frame 21=some (l.table frame count).ordinals := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAFragmentArena.lean
section

/-! # Address reservations for sparse external-input transport

The emitted quad rows comprise both ends of each geometric cable plus the
genuine surviving free-data intervals. The native bucket groups them by
receiving cell and preserves their order. The length-only compact output
windows may be larger than the streams actually written.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentArena

/-- Scalar input sizes, all fixed before decoding a geometry history. -/
structure Layout where
  /-- First free address after the immutable cube tables. -/
  start : ℕ
  /-- Number of geometric cable slots. -/
  cables : ℕ
  /-- Upper bound on raw literal delivery rows. -/
  deliveries : ℕ
  /-- Number of possible receiving cells. -/
  cells : ℕ
  /-- Address stride between two compressed external streams. -/
  stride : ℕ

/-- Capacity for both cable ends, all literal delivery spans and a terminal word. -/
def Layout.capacity (l : Layout) := 2*l.cables+l.deliveries+1

/-- Absolute address of each physical region, in allocation order. -/
def Layout.quads (l : Layout) := l.start

/-- Two grouping prefix words per cell, after the four-word emitted descriptors. -/
def Layout.pairs (l : Layout) := l.quads+4*l.capacity

/-- Compacted logical-start, actual-source and width triples. -/
def Layout.triples (l : Layout) := l.pairs+2*l.cells

/-- Grouped insertion cursors for the stable bucket pass. -/
def Layout.cursors (l : Layout) := l.triples+3*l.capacity

/-- One variable-length compressed output at each fixed-stride start. -/
def Layout.external (l : Layout) := l.cursors+l.cells

/-- Actual compressed bit count for each owned cell. -/
def Layout.counts (l : Layout) := l.external+l.cells*l.stride

/-- First subsequent memory reservation. -/
def Layout.limit (l : Layout) := l.counts+l.cells+1

/-- Actual scalar words reconstructed at frame-92 controls 28 through 36.
The emitter replaces the initial capacity by the populated row count. -/
def Layout.controls (l : Layout) (old : ℕ → ℕ) : ℕ → ℕ
  | 28 => l.quads | 29 => l.capacity | 30 => l.cells | 31 => l.pairs | 32 => l.triples
  | 33 => l.cursors | 34 => l.external | 35 => l.stride | 36 => l.counts | i => old i

/-- The complete numerical memory span. -/
theorem Layout.footprint (l : Layout) : l.limit = l.start+7*l.capacity+4*l.cells+l.cells*l.stride+1 := by
  simp only [limit,counts,external,cursors,triples,pairs,quads]
  ring

/-- The address allocation, including all unfilled per-cell windows, is
polynomial in the length-only scalar maxima. -/
theorem Layout.polynomial_room (l : Layout) {q : ℕ} (m : l.cables ≤ q) (d : l.deliveries ≤ q)
    (c : l.cells ≤ q) (s : l.stride ≤ q) : l.limit ≤ l.start+32*(q+1)^2 := by
  rw [l.footprint,capacity]
  have prod := Nat.mul_le_mul c s
  nlinarith

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAFragmentControlRoom.lean
section

/-! # Machine word bounds for the fragment writer's control table -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.FragmentArena

/-- Each fragment control fits the machine word when the complete allocation
does. A positive cell count provides a reserved window of at least one stride. -/
theorem Layout.controls_fit (l : Layout) {w : ℕ} (old : ℕ → ℕ) (room : l.limit < 2^w)
    (cells : 0 < l.cells) (oldFit : ∀ j < 37, old j < 2^w) (j : ℕ) (hj : j < 37) :
    l.controls old j < 2^w := by
  have stride := Nat.le_mul_of_pos_left l.stride cells
  simp only [limit, counts, external, cursors, triples, pairs, quads] at room
  unfold controls
  split <;> first
    | exact oldFit j hj
    | omega
    | simp only [counts, external, cursors, triples, pairs, quads]
      omega

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocatedInputsDirectory.lean
section

/-! # Recovering the scanner input from the actual grouped directory and owned-row producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA Packing.BundleDirectory DiagonalTallyAllocation
open TypedTaskBuilder

variable (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)

/-- The marker-free public directory physically produced by stable grouping. -/
def grouped (m : ℕ → ℕ) :=
  d.image (groups owner fun j => (source j).header) m d.cells

/-- True private-assignment and receiving-bank bases are the same operands consumed
by the six-word native row producer, with the original sites in stable source order. -/
def directoryCell (mem : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (c : ℕ) : ReportCell l :=
  ⟨c,mem (rows.banks+2*c+1),mem (rows.offsets+2*rows.cables+c),mem (rows.live+2*rows.ports+c),
    «prefix» (groups owner fun j => (source j).header) c,(sourceRows owner c).map source,counts c⟩

/-- Compact traversal in the exact owned ordinal order published to frame slot 90. -/
noncomputable def directoryCells (mem : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) :=
  List.ofFn fun i : Fin (rows.before mem rows.cells) =>
    directoryCell d rows l owner source mem counts (globalCell rows.toLayout mem i.val)

private theorem sixRows {α : Type*} (mem : ℕ → ℕ) (field : α → List ℕ) (fixed : ∀ a, (field a).length=6)
    (xs : List α) (base : ℕ) (atRow : ∀ i : Fin xs.length, CellPacket.WordsAt mem (base+6*i.val) (field xs[i.val])) :
    CellPacket.WordsAt mem base (xs.flatMap field) := by
  induction xs generalizing base with
  | nil => intro i; exact i.elim0
  | cons x xs ih =>
    have hx : CellPacket.WordsAt mem base (field x) := by simpa using atRow ⟨0,by simp⟩
    have tail := ih (base+6) (fun i => by
      have hh := atRow ⟨i.val+1,by simp⟩
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh)
    simp only [List.flatMap_cons]
    intro i
    by_cases before : i.val < (field x).length
    · rw [List.getElem_append_left before]
      exact hx ⟨i.val,before⟩
    · rw [List.getElem_append_right (Nat.le_of_not_gt before)]
      have hi := i.isLt
      simp only [List.length_append] at hi
      let j : Fin (xs.flatMap field).length := ⟨i.val-(field x).length,by omega⟩
      have addr : base+i.val=base+6+j.val := by dsimp [j]; have := fixed x; omega
      rw [addr]
      exact tail j

/-- The ABI and both independently produced tables use the allocated addresses. -/
structure Bindings (pre : BeforeTasks) (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (l : ReportLayout) : Prop where
  cells : rows.cells=d.cells
  cellLimit : d.cells ≤ pre.bound.cells
  bundleLimit : d.bundles ≤ pre.bound.bundles
  ranges : d.ranges=pre.ranges
  output : d.output=pre.bundleTable
  scannerRanges : rows.ranges=d.ranges
  frame : rows.frame=l.frame
  four : rows.four=pre.four
  six : rows.six=pre.six

private theorem published_read (r : CellControlRows.Layout) (m : ℕ → ℕ) (a : ℕ)
    (h : ¬r.outputs a) : r.published m a=m a := by
  have ne : a≠r.frame+90 := fun he => h (.inr (.inr he))
  rw [CellControlRows.Layout.published,Function.update_of_ne ne,CellControlRows.image_outside _ _ le_rfl h]

private theorem imageRows {pre : BeforeTasks} (bind : Bindings pre d rows l) {w : ℕ} (room : rows.Room w)
    (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (head : l.headers=pre.six) :
    let mem := grouped d owner source m
    CellPacket.WordsAt (rows.published mem) l.headers ((directoryCells d rows l owner source mem counts).flatMap
      ReportCell.headerWords) := by
  intro mem
  apply sixRows _ _ (fun _ => rfl)
  intro j
  have hj : j.val < rows.before mem rows.cells := by simpa [directoryCells] using j.isLt
  let n := globalCell rows.toLayout mem j.val
  have hn : n < d.cells := bind.cells ▸ (global_spec rows.toLayout mem hj).1
  let g := groups owner fun i => (source i).header
  have sep : apart d.ranges (2*d.cells) d.output (6*d.bundles) := Or.inl (by
    rw [bind.ranges,bind.output,BeforeTasks.bundleTable]; have := bind.cellLimit; omega)
  have ⟨range,_⟩ := d.image_cell g m (prefix_groups ..) sep d.cells le_rfl n hn
  have first : mem (d.ranges+2*n)=«prefix» g n := by simpa [mem,grouped,g] using range ⟨0,by simp⟩
  have past : mem (d.ranges+2*n+1)=«prefix» g (n+1) := by simpa [mem,grouped,g] using range ⟨1,by simp⟩
  have header := (CellControlRows.published_rows rows mem room hj).1
  change CellPacket.WordsAt (rows.published mem) (rows.six+6*j.val) (rows.rowSix mem n) at header
  rw [bind.six,←head] at header
  simp only [directoryCells,List.getElem_ofFn]
  change CellPacket.WordsAt (rows.published mem) (l.headers+6*j.val) (directoryCell d rows l owner source mem counts n).headerWords
  simpa only [CellControlRows.Layout.rowSix,bind.scannerRanges,first,past,prefix_succ,g,groups,
    List.length_map,ReportCell.headerWords,directoryCell] using header

private theorem data_banks {pre : BeforeTasks} (bind : Bindings pre d rows l) :
    rows.four+4*rows.cells ≤ d.output ∧ rows.six+6*rows.cells ≤ d.output ∧
      pre.start ≤ rows.four ∧ pre.start ≤ rows.six ∧ pre.start ≤ d.ranges ∧ pre.start ≤ d.output := by
  have n := bind.cellLimit
  simp only [bind.four,bind.six,bind.cells,bind.output,bind.ranges,BeforeTasks.bundleTable,BeforeTasks.ranges,
    BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
  omega

/-- The original physical input obtained by composing the two directory producers. -/
structure InputData {l : ReportLayout} (cs : List (ReportCell l)) (w description bundleLimit : ℕ)
    (m : ℕ → ℕ) : Prop where
  controls : l.ScannerControls m
  headers : CellPacket.WordsAt m l.headers (cs.flatMap ReportCell.headerWords)
  received : ∀ c ∈ cs, c.Received w description m
  ranges : ∀ c ∈ cs, c.first+c.bundles.length ≤ bundleLimit

/-- The chronological pre-task scanner inputs follow from the actual marker-free sort output,
independent owned-row publisher, and the one-copy private strings in the incoming banks.
The two producers can execute before the scanner without invalidating the opaque payload. -/
theorem physicalInput_owned {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (∃ c∈directoryCells d rows l owner source (grouped d owner source m) counts, (owner j).val=c.number) →
      (source j).delivered l description m ∧ (source j).SiteRoom l w description) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      InputData cs w description pre.bound.bundles (rows.published mem) := by
  intro mem cs alloc slots
  let g := groups owner fun j => (source j).header
  have cuts := data_banks d rows l bind
  have before := alloc.bankBefore
  have frame := alloc.frameBefore
  have unchanged (a : ℕ) (lo : a<pre.start) (ne : a≠l.frame+90) : rows.published mem a=m a := by
    rw [published_read _ _ _ (by simp only [CellControlRows.Layout.outputs,bind.frame]; omega)]
    exact d.image_outside g m d.cells a (.inl (by omega)) (.inl (by omega))
  have cword (j : ℕ) (hj : j<28) := unchanged (l.control+j) (by omega) (by omega)
  have controls : l.ScannerControls (rows.published mem) :=
    ⟨(cword 12 (by decide)).trans ctl.supplement,(cword 13 (by decide)).trans ctl.stride,
      (cword 14 (by decide)).trans ctl.counters,(cword 7 (by decide)).trans ctl.widths⟩
  have canonical (c : ReportCell l) (hc : c∈cs) :
      c=directoryCell d rows l owner source mem counts c.number ∧ c.number<d.cells := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨rfl,bind.cells ▸ (global_spec rows.toLayout mem i.isLt).1⟩
  refine ⟨controls,imageRows d rows l owner source bind rowRoom m counts alloc.headers,?_,?_⟩
  · intro c hc
    obtain ⟨real,hn⟩ := canonical c hc
    have first : c.first=«prefix» g c.number := congrArg ReportCell.first real
    have bundles : c.bundles=(sourceRows owner c.number).map source := congrArg ReportCell.bundles real
    have sep : apart d.ranges (2*d.cells) d.output (6*d.bundles) := Or.inl (by
      rw [bind.ranges,bind.output,BeforeTasks.bundleTable]; have := bind.cellLimit; omega)
    obtain ⟨_,row⟩ := d.image_cell g m (prefix_groups ..) sep d.cells le_rfl c.number hn
    constructor
    · rw [first,bundles,alloc.table,←bind.output]
      have same : ((sourceRows owner c.number).map source).flatMap (fun b => b.header.words)=cellWords g c.number := by
        simp [cellWords,g,groups,List.flatMap_map]
      rw [same]
      intro j
      rw [published_read _ _ _ (by
        have fr := rowRoom.outputApart.2.1
        simp only [CellControlRows.Layout.outputs]; omega)]
      exact row j
    · intro b hb
      have bounds := slots c hc b hb
      have cb := (alloc.receiving c hc).1
      have num : c.number < banks.cells := alloc.bankNumber c hc
      have stop := Nat.mul_le_mul_right banks.stride num
      rw [Nat.succ_mul] at stop
      rw [bundles,List.mem_map] at hb
      obtain ⟨i,hit,rfl⟩ := hb
      obtain ⟨raw,fit⟩ := receipt i ⟨c,hc,mem_sourceRows.mp hit⟩
      refine ⟨?_,fit⟩
      intro j
      rw [unchanged _ ?_ ?_]
      · exact raw j
      all_goals simp only [cb,CellBanks.Layout.bank] at bounds
      all_goals have := j.isLt
      all_goals omega
  · intro c hc
    obtain ⟨real,hn⟩ := canonical c hc
    have first : c.first=«prefix» g c.number := congrArg ReportCell.first real
    have bundles : c.bundles=(sourceRows owner c.number).map source := congrArg ReportCell.bundles real
    rw [first,bundles,List.length_map]
    have len : (sourceRows owner c.number).length=(g c.number).length := by simp [g,groups]
    rw [len,←prefix_succ]
    exact (prefix_mono g hn).trans ((prefix_groups ..).le.trans bind.bundleLimit)

/-- The same report inputs are available when all original bundle words are resident. -/
theorem physicalInput {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      InputData cs w description pre.bound.bundles (rows.published mem) :=
  physicalInput_owned d rows l owner source bind w description m counts rowRoom ctl controlBefore ctlFrame (fun j _ => receipt j)

/-- The chronological pre-task scanner inputs follow from the actual marker-free sort output,
independent owned-row publisher, and the one-copy private strings in the incoming banks.
The two producers can execute before the scanner without invalidating the opaque payload. -/
theorem cellInputs {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w) (space : post.fresh < 2^w) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth < 2^w) →
      DiagonalTallyCellReports.cellInputs w description cs q l.headers (rows.published mem) := by
  intro mem cs alloc slots privateEnd
  have data := physicalInput d rows l owner source bind w description m counts rowRoom ctl controlBefore
    ctlFrame receipt alloc slots
  exact alloc.cellInputs w description (rows.published mem) data.controls data.headers data.received
    slots controlBefore data.ranges privateEnd width coords space

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocatedInputsTape.lean
section

/-! # The original received and allocated inputs support every possible report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

private theorem tape_map {l : ReportLayout} {α : Type*} (a : ℕ → Bool) (f : ReportCell l → α)
    (same : ∀ c j, f (c.withTape a j)=f c) (cs : List (ReportCell l)) (j : ℕ) :
    (tapeCells a j cs).map f=cs.map f := by
  induction cs generalizing j <;> simp [tapeCells, *]

private theorem from_cells {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ)
    {d : ReportCell l} (h : d ∈ tapeCells a p cs) : ∃ c∈cs, ∃ j, d=c.withTape a j := by
  induction cs generalizing p with
  | nil => simp [tapeCells] at h
  | cons c cs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨c,List.mem_cons_self,p,rfl⟩
    · obtain ⟨b,hb,j,rfl⟩ := ih _ h
      exact ⟨b,.tail _ hb,j,rfl⟩

private theorem from_bundles (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) {s : ReportBundle}
    (h : s ∈ tapeBundles a p bs) : ∃ b∈bs, ∃ j, s=b.withTape a j := by
  induction bs generalizing p with
  | nil => simp [tapeBundles] at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨b,List.mem_cons_self,p,rfl⟩
    · obtain ⟨d,hd,j,rfl⟩ := ih _ h
      exact ⟨d,.tail _ hd,j,rfl⟩

private theorem tape_supplement (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    supplementWords (tapeBundles a p bs)=supplementWords bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,supplementWords,List.map_cons,List.sum_cons]
    exact congrArg (fun n => 9*b.positions.length+6+n) (ih _)

private theorem tape_headers (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    (tapeBundles a p bs).flatMap (fun b => b.header.words)=bs.flatMap (fun b => b.header.words) := by
  induction bs generalizing p <;> simp [tapeBundles,ReportBundle.withTape, *]

private theorem tape_Received {l : ReportLayout} {c : ReportCell l} {w description : ℕ} {m : ℕ → ℕ}
    (h : c.Received w description m) (a : ℕ → Bool) (p : ℕ) : (c.withTape a p).Received w description m := by
  refine ⟨?_,?_⟩
  · simpa only [ReportCell.withTape,tape_headers] using h.headers
  · intro b hb
    obtain ⟨d,hd,j,rfl⟩ := from_bundles a c.bundles _ hb
    obtain ⟨del,room⟩ := h.sites d hd
    exact ⟨del,⟨room.body,room.descriptionRoom,room.values,room.marked,room.padding,room.translated⟩⟩

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Replacing guessed bits changes none of the finite-index assignments, actual bank
volumes or original placement fields used by the physical allocation. -/
theorem ReportAllocation.tape (h : ReportAllocation pre post banks l cs q) (a : ℕ → Bool) (p : ℕ) :
    ReportAllocation pre post banks l (tapeCells a p cs) q := by
  refine ⟨h.bankCells,h.postCells,h.frameBefore,h.bankBefore,h.preBefore,h.headers,h.table,h.widths,
    h.supplement,h.stride,h.counters,h.gadgets,h.countWidth,h.initial,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨ix,number⟩ := h.owned
    let eqLen := tapeCells_length a p cs
    let ord := finCongr eqLen
    refine ⟨ord.toEmbedding.trans ix,?_⟩
    intro i
    have same := tape_map a ReportCell.number (fun _ _ => rfl) cs p
    have hn := congrArg (fun xs : List ℕ => xs[i.val]?) same
    have left : i.val < (tapeCells a p cs).length := i.isLt
    have right : i.val < cs.length := (ord i).isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,
      Option.map_some,Option.some.injEq] at hn
    exact hn.trans (number (ord i))
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    change c.external=banks.bank c.number ∧ c.supplied+(c.withTape a j).tailWidth ≤ banks.stride
    rw [ReportCell.withTape_tailWidth]
    exact h.receiving c hc
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    simpa only [ReportCell.withTape,tape_supplement] using h.supplements c hc
  · rw [tape_map a _ (by intro c j; simp [ReportCell.withTape])]
    exact h.bundleCount
  · intro d hd b hb
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    obtain ⟨s,hs,k,rfl⟩ := from_bundles a c.bundles _ hb
    exact h.marked c hc s hs
  · unfold teamWeighted
    rw [tape_map a _ (by intro c j; simp [ReportCell.withTape,weightedCopies])]
    exact h.uses

/-- The native traversal's original-memory precondition is valid for every report tape,
with precisely the same control words, private receipts and reserved capacities. -/
theorem ReportAllocation.cellInputs_tape (h : ReportAllocation pre post banks l cs q) (w description : ℕ)
    (m : ℕ → ℕ) (data : ReportDirectory.InputData cs w description pre.bound.bundles m)
    (site : SiteIntervals cs description banks.stride) (controlBefore : l.control+28 ≤ banks.bankStart)
    (privateEnd : ∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w) (room : post.fresh<2^w)
    (a : ℕ → Bool) (p : ℕ) : DiagonalTallyCellReports.cellInputs w description (tapeCells a p cs) q l.headers m := by
  refine (h.tape a p).cellInputs w description m data.controls ?_ ?_ ?_ controlBefore ?_ ?_ width coords room
  · have eqn := congrArg List.flatten (tape_map a ReportCell.headerWords (fun c j => c.withTape_headerWords a j) cs p)
    change (tapeCells a p cs).flatMap ReportCell.headerWords=cs.flatMap ReportCell.headerWords at eqn
    rw [eqn]
    exact data.headers
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    exact tape_Received (data.received c hc) a j
  · intro d hd b hb
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    obtain ⟨s,hs,k,rfl⟩ := from_bundles a c.bundles _ hb
    rw [ReportCell.withTape_tailWidth]
    exact site c hc s hs
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    simpa only [ReportCell.withTape,tapeBundles_length] using data.ranges c hc
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    rw [ReportCell.withTape_tailWidth]
    exact privateEnd c hc

namespace ReportDirectory

/-- Every choice tape is executable against the true published memory and the same
fixed allocation of the stable original bundle directory. -/
theorem cellInputs_tape (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w) (space : post.fresh < 2^w) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth < 2^w) →
      ∀ a : ℕ → Bool, DiagonalTallyCellReports.cellInputs w description (tapeCells a 0 cs) q l.headers
        (rows.published mem) := by
  intro mem cs alloc slots privateEnd a
  have data := physicalInput d rows l owner source bind w description m counts rowRoom ctl controlBefore
    ctlFrame receipt alloc slots
  exact alloc.cellInputs_tape w description (rows.published mem) data slots controlBefore privateEnd width coords space a 0

end ReportDirectory

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCanonicalReportDirectory.lean
section

/-! # Original report cells from the mathematical owner and width arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Packing.BundleDirectory RoutingISA TypedTaskBuilder

variable {J C : ℕ} (l : ReportLayout) (home : Fin J → Fin C) (payload : Fin J → ReportBundle)

/-- A cell's unfilled report holds its original sidecars, at the same offset
as in the native stable bundle grouping. -/
def sourceCell (bank supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (c : ℕ) : ReportCell l :=
  ⟨c,bank c,supply c,privateWidth c,«prefix» (groups home fun j => (payload j).header) c,
    (sourceRows home c).map payload,digits c⟩

/-- The source's per-team row list is determined even before a native
execution has been selected. It contains the actual owned cells in increasing
global order and uses the source bundle ordinal to break ties. -/
def sourceCells (team : ℕ) (who bank supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) : List (ReportCell l) :=
  ((List.range C).filter fun c => decide (who c=team)).map (sourceCell l home payload bank supply privateWidth digits)

variable (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (host : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)

/-- Reading the four physical columns suffices to identify every file of
actual native candidates with this independently indexed mathematical source. -/
theorem directoryCells_sourceCells (m : ℕ → ℕ) (size : rows.cells=d.cells)
    (who bank supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (read : ∀ c<d.cells, rows.owner m c=who c ∧ m (rows.banks+2*c+1)=bank c ∧
      m (rows.offsets+2*rows.cables+c)=supply c ∧ m (rows.live+2*rows.ports+c)=privateWidth c) :
    directoryCells d rows l host source m digits=sourceCells l host source rows.team who bank supply privateWidth digits := by
  let ids := List.ofFn fun i : Fin (rows.before m rows.cells) => globalCell rows.toLayout m i.val
  have enumerated : ids=(List.range d.cells).filter (fun c => decide (who c=rows.team)) := by
    refine (globalCell_prefix rows.toLayout m _ le_rfl).trans ?_
    rw [size]
    apply List.filter_congr
    intro c hc
    rw [(read c (List.mem_range.mp hc)).1]
  change (List.ofFn _) = _
  rw [show (List.ofFn fun i : Fin (rows.before m rows.cells) =>
        directoryCell d rows l host source m digits (globalCell rows.toLayout m i.val)) =
      ids.map (directoryCell d rows l host source m digits) by simp [ids, List.map_ofFn,Function.comp_def]]
  rw [enumerated]
  apply List.map_congr_left
  intro c hc
  obtain ⟨_,b,s,p⟩ := read c (List.mem_range.mp (List.mem_filter.mp hc).1)
  simp only [directoryCell,sourceCell,b,s,p]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end
