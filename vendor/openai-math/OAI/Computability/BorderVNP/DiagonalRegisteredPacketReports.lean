-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.DiagonalCompletedReader
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
import OAI.Computability.BorderVNP.DiagonalCanonicalIndividualReturns
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.DiagonalSignedCorePacketOwners
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalAssignedNativeCompletion.lean
section

/-! # Actual assigned rows in the signed native finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance completionBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype


open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator
open TeamContraction.JointHeader DiagonalTallyCellReports

variable {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{u} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    {U : ℕ} (scalar : Gadget ≃ Fin U)
    {reserve groups capacity : ℕ} {id : TableEntry cn cb ch cK cs → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen (k+1) (b.physical.word (k+1)) (R+1) (parameterCount (2*(k+1)) k s+U)
      (b.physical.tally (k+1)))
    (header : PositiveFields reserve cn groups capacity (R+1) (parameterCount (2*(k+1)) k s+U)
      (b.physical.tally (k+1)))

local_atom "sourceRows" => nativeRow p fit W position free count M bottom installed
  y hy pos hg packet cubePos bank ord scalar i u

variable
    (passing : ∀ t c, c ∈ X.assigned t → c.Passing (b.physical.word (k+1)) (k+1))
    (finish : ∀ raw t, let reports := canonicalReports X.assigned passing
      let S₀ := X.team reports raw t
      let a₀ := (X.candidate reports raw).1 t
      let mac := install gen (k+1) S₀.routines
      PositiveFields.FinishInput t (nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u) (b.physical.tally (k+1)) S₀.pub mac
        (cellBank S₀.pub mac a₀.2.val.2.1 a₀.2.val.2.2) a₀.2.val.2.2 (header.withSubtotals raw).tallyWords)

include room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time occupied_le packed passing finish

/-- Complete the physical report and subtotal tests on an actual term of (11.2).
The row at each team counts the occurrences it received on this term. Both the
row and its all-team sum fit the machine word on the selected schedule. -/
noncomputable def nativeCompletion :
    X.Completion header := by
  have bounds := native_reader_bounds p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
    scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u occupied occupied_le packed scalar 0
  have same : b.physical.tally (k+1) = b.physical.word (k+1) :=
    (b.sizes (Nat.succ_pos k)).2.2.2.1.trans (b.sizes (Nat.succ_pos k)).2.2.1.symm
  refine ⟨passing,sourceRows,finish,same.le,bounds.2.1,?_⟩
  exact same ▸ bounds.2.2.1

local_atom "completedPath" => nativeCompletion p fit W position free count M bottom installed
  y hy pos hg packet cubePos bank cube scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small
  seedCap time ord i u occupied occupied_le packed scalar X header passing finish

/-- The all-team input of the residue-reader ledger equals the selected
original term's column at every numbered parameter and scalar position. -/
theorem nativeCompletion_totals (c : Fin (parameterCount (2*(k+1)) k s+U)) :
    (∑ t,(completedPath).rows t c) =
      ∑ t,DiagonalTallyRAM.tallyRow ((assigned p fit W position free count M bottom installed
        y hy pos hg packet cubePos bank ord i u).numberScalars scalar) t c :=
  sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u c

open TeamContraction.ProcessorSlots

omit finish in
/-- Select each true native operand receipt once. The very same dependent
return completes the guarded source and certifies the low-memory protection
that the reader later needs. The selected rows are precisely those of the
original numbered history. -/
theorem exists_nativeProtectedCompletion
    (layout : Fin (R+1) → SignedTaskArena.Layout) (arena : Fin (R+1) → StartupArena)
    (physical : ∀ raw t, let rr := canonicalReports X.assigned passing
      let S₀ := X.team rr raw t
      let a₀ := (X.candidate rr raw).1 t
      let mac := install gen (k+1) S₀.routines
      ∃ receipt : PositiveFields.FinishInput t sourceRows (b.physical.tally (k+1)) S₀.pub mac
        (cellBank S₀.pub mac a₀.2.val.2.1 a₀.2.val.2.2) a₀.2.val.2.2 (header.withSubtotals raw).tallyWords,
      receipt.post=(layout t).after ∧ (∀ j<(layout t).after.start, j≠(S₀.pub 0).val+35 →
        receipt.selected j=a₀.2.val.2.2 j) ∧ (S₀.pub 0).val=(arena t).frame ∧ (arena t).next≤(layout t).cube.header.header) :
    ∃ H : X.Completion header, H.rows=sourceRows ∧
      (∀ raw t, H.Protected X raw t (layout t) (arena t)) ∧
      ∀ c, (∑ t,H.rows t c) = ∑ t,DiagonalTallyRAM.tallyRow ((assigned p fit W position free count M bottom installed
        y hy pos hg packet cubePos bank ord i u).numberScalars scalar) t c := by
  choose finish evidence using physical
  let H := nativeCompletion p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
    scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u
    occupied occupied_le packed scalar X header passing finish
  refine ⟨H,rfl,?_,?_⟩
  · intro raw t
    obtain ⟨base,kept,frame,place⟩ := evidence raw t
    exact ⟨base,kept,frame,place⟩
  · exact nativeCompletion_totals p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
      scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u occupied
      occupied_le packed scalar X header passing finish

variable (reports : NativeReports X.assigned) (raw : Fin ((R+1)*(parameterCount (2*(k+1)) k s+U)*b.physical.tally (k+1)) → Bool)

/-- Across all report guesses and all shared words the native checks recover
the current owner counts of this particular original assignment. -/
theorem nativeCompletion_fields :
    positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw) ↔
      reports = canonicalReports X.assigned passing ∧ raw = PositiveFields.canonicalSubtotals (b.physical.tally (k+1)) sourceRows :=
  (X.completed completedPath).pass_iff reports raw

/-- The actual chosen returning suffix on any passing proposal writes the
integer sum from the original numbered term at its physical output address. -/
theorem nativeCompletion_word (pass : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
    (t : Fin (R+1)) (c : Fin (parameterCount (2*(k+1)) k s+U)) (j : ℕ) (hj : j<b.physical.word (k+1)) :
    let a := (X.candidate reports raw).1 t
    let out := ((X.team reports raw t).finish a (pass.2 t)).val.2.2
    out ((finish raw t).outputBase (header.withSubtotals raw)+(c.val*b.physical.word (k+1)+j)) =
      DiagonalResidueRAM.word (b.physical.word (k+1))
        (((∑ v, DiagonalTallyRAM.tallyRow (nativeTally p fit W position free count M bottom installed y hy pos hg
          packet cubePos bank ord scalar i u) v c).testBit j).toNat) := by
  have read := RoutingISA.Evaluator.UncheckedCandidate.Completion.finish_output X completedPath reports raw pass t c j hj
  exact read.trans (congrArg (fun z : ℕ => DiagonalResidueRAM.word (b.physical.word (k+1)) ((z.testBit j).toNat))
    (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u c))

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalGuardedReportTransport.lean
section

/-! # Report passing and native finish receipts indexed by the received rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM CompactMachine CellMacro.Generator
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader DiagonalTallyCellReports
open BorderVNP.Cube
open scoped Classical BigOperators

/-- The common layout and typed cell lists identify every pre-call passing
proof with the corresponding proof for the assigned row. -/
theorem passing_of_same_rows {T n w : ℕ} {a b : Fin T → ReportLayout}
    {xs : ∀ t,List (AssignedCell (a t))} {ys : ∀ t,List (AssignedCell (b t))}
    (sameLayout : a=b) (sameRows : HEq xs ys)
    (pass : ∀ t c, c∈ys t → c.Passing w n) : ∀ t c, c∈xs t → c.Passing w n := by
  subst b
  obtain rfl := eq_of_heq sameRows
  exact pass

/-- The concrete prepared candidate installed these typed rows and their
report layout. Both identities are definitional on the genuine prepared
source, including the layout of each receiving team. -/
def UncheckedCandidate.UsesRows {axes box lanes selectors symbols n w teams dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) {chart : Fin teams → ReportLayout}
    (cells : ∀ u, List (AssignedCell (chart u))) : Prop :=
  X.layout=chart ∧ HEq X.assigned cells

/-- The actual selected-operand return for every subtotal proposal on one
given original assignment, including the preserved low memory and the
placement of the processor's startup arena. -/
def UncheckedCandidate.ReturnedFinish {axes box lanes selectors symbols n w teams dim width reserve groups cap : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) (p : PositiveFields reserve axes groups cap teams dim width)
    (rows : Fin teams → Fin dim → ℕ) (layout : Fin teams → SignedTaskArena.Layout) (arena : Fin teams → StartupArena) : Prop :=
  ∀ (pass : ∀ t c, c ∈ X.assigned t → c.Passing w n) raw t, let rr := canonicalReports X.assigned pass
    let team := X.team rr raw t
    let a := (X.candidate rr raw).1 t
    let mac := install gen n team.routines
    ∃ receipt : PositiveFields.FinishInput t rows width team.pub mac (cellBank team.pub mac a.2.val.2.1 a.2.val.2.2)
      a.2.val.2.2 (p.withSubtotals raw).tallyWords,
      receipt.post=(layout t).after ∧ (∀ j<(layout t).after.start, j≠(team.pub 0).val+35 →
        receipt.selected j=a.2.val.2.2 j) ∧ (team.pub 0).val=(arena t).frame ∧ (arena t).next≤(layout t).cube.header.header


/-- Choose each actual selected-operand return once and retain its protected
low words together with the checked numerical row it reported. -/
theorem UncheckedCandidate.completeReturned {axes box lanes selectors symbols n w teams dim width reserve groups cap : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) (p : PositiveFields reserve axes groups cap teams dim width)
    (rows : Fin teams → Fin dim → ℕ) (layout : Fin teams → SignedTaskArena.Layout) (arena : Fin teams → StartupArena)
    (pass : ∀ t c, c ∈ X.assigned t → c.Passing w n) (received : X.ReturnedFinish p rows layout arena)
    (room : width ≤ w) (rowBounds : ∀ t c, rows t c < 2^width) (sumBounds : ∀ c, ∑ t,rows t c < 2^w) :
    ∃ H : X.Completion p, H.rows=rows ∧ ∀ raw t,H.Protected X raw t (layout t) (arena t) := by
  choose start evidence using received pass
  let H : X.Completion p := ⟨pass,rows,start,room,rowBounds,sumBounds⟩
  refine ⟨H,rfl,?_⟩
  intro raw t
  obtain ⟨post,retained,frame,place⟩ := evidence raw t
  exact ⟨post,retained,frame,place⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCanonicalSameRows.lean
section

/-! # Reindexing the canonical reports of the addressed unchecked candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator
open DiagonalTallyCellReports

variable {T w n : ℕ} {l l' : Fin T → ReportLayout}
    {xs : ∀ u,List (AssignedCell (l u))} {ys : ∀ u,List (AssignedCell (l' u))}

/-- The actual roster equality identifies the unchecked candidate's finite
report vector with the physical vector of the received directory. -/
def reportsOfSameRows (layout : l=l') (cells : HEq xs ys) : NativeReports xs ≃ NativeReports ys := by
  subst l'
  obtain rfl := eq_of_heq cells
  exact Equiv.refl _

/-- In the original directory the dependent report transport acts as the
identity for any witnesses of its row and chart equalities. -/
theorem reportsOfSameRows_self (layout : l=l) (cells : HEq xs xs) (r : NativeReports xs) :
    reportsOfSameRows layout cells r=r := rfl

/-- Transporting the canonical report on a fixed roster gives the same
canonical report obtained from the corresponding per-cell passing guards. -/
theorem canonicalReports_sameRows (layout : l=l') (cells : HEq xs ys)
    (pass : ∀ u c,c ∈ xs u → c.Passing w n) :
    reportsOfSameRows layout cells (canonicalReports xs pass)=canonicalReports ys
      (passing_of_same_rows layout.symm cells.symm pass) := by
  subst l'
  obtain rfl := eq_of_heq cells
  rfl

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedCoreReportReadback.lean
section

/-! # Reading the original prepared inverse of a native subtotal proposal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch DiagonalTallyCellReports CellMacro.Generator
open scoped Classical

variable {D cn cd cb ch cK sym R : ℕ} {P X Raw Hist : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ} (B : ∀ q, CoreDirectory (N q) cn cd (blocks q) cb ch cK R)
    (pin : Raw → Ports bits) (reported : ∀ q,Fin (B q).siteRows → ℕ)
    (bundles : ∀ q, Fin (B q).cells → List Bundle)
    (shape : Raw → (q : Hist) → (B q).Route sym → Fin (R+1) → ReportLayout)
    (received : ∀ i q v, ReceivedRows (shape i q v) (B q).cells)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)

variable {dims digits k w : ℕ} {id : TableEntry cn cb ch cK sym → ℕ}
    (S : X → Fin (R+1) → PositiveTeam id SparseExterior.driver k w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))
    (team : (q : Hist) → (B q).Route sym → Fin (B q).cells → Fin (R+1))
    (owned : ∀ i q v u (j : Fin ((received i q v).cells u).length), team q v ((received i q v).order ⟨u,j⟩)=u)

local_atom "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
  (fun q => (B q).Route sym) (Proposals B shape received)

variable (base : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
    (fun q => (B q).Route sym) (Proposals B shape received) → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received)) u,
      let p := prep.symm f
      OwnerTable (S p.1 u).pub ((S p.1 u).postMemory (p.2 u))
        ⟨u.val,base f u,(B f.2.1).cells⟩ (PositiveTeam.ownerWord (team f.2.1 f.2.2.1)))

variable (issued : ∀ f, Issued B pin reported bundles shape received S prep f)


variable (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank)
local_atom "A" =>
  preparedRoutedRows B pin reported bundles shape received S prep team owned base table issued i q v
local notation3 (prettyPrint := false) "back" r =>
  (order(i,q,v.1,v.2)).symm r
local notation3 (prettyPrint := false) "field(" r "," c ")" => prep.symm ⟨i,q,v.1,c,back r⟩

/-- The inverse report rows used by the native candidate are the ones
decoded by the original received-directory equivalence. -/
theorem preparedRoutedRows_proposal (r : NativeReports (A).candidate.assigned) :
    (A).order.symm r = back r := rfl

/-- Rewriting the layout proof supplied by the issued-row theorem preserves
the exact inverse physical proposal on which the original preparation ran. -/
theorem preparedRoutedRows_castProposal (layout : (A).candidate.layout=shape i q v.1)
    (rows : HEq (A).candidate.assigned (src(i,q,v.1,v.2))) (r : NativeReports (A).candidate.assigned) :
    (order(i,q,v.1,v.2)).symm (reportsOfSameRows layout rows r)=(A).order.symm r := by
  exact congrArg (order(i,q,v.1,v.2)).symm (reportsOfSameRows_self layout rows r)

/-- Transport a source certificate to the actual candidate. The first
proposal specifies the native execution through the original prepared inverse.
The second supplies the retained tape. At the genuine source they coincide. -/
theorem preparedRoutedRows_runs (layout : (A).candidate.layout=shape i q v.1)
    (rows : HEq (A).candidate.assigned (src(i,q,v.1,v.2)))
    (work : Proposals B shape received i q v.1 → Proposals B shape received i q v.1 →
      (Fin ((R+1)*dims*digits) → Bool) → Fin (R+1) → Prop)
    (source : ∀ r c t,work r r c t) (r : NativeReports (A).candidate.assigned)
    (c : Fin ((R+1)*dims*digits) → Bool) (t : Fin (R+1)) :
    work ((A).order.symm r) ((order(i,q,v.1,v.2)).symm (reportsOfSameRows layout rows r)) c t :=
  Eq.mpr (congrArg (fun tape => work ((A).order.symm r) tape c t)
    (preparedRoutedRows_castProposal B pin reported bundles shape received S prep team owned base table
      issued i q v layout rows r)) (source ((A).order.symm r) c t)

/-- A returned physical run on each source prefix applies to the very
team and argument return selected by the candidate. Its tape is rewritten
by the same physical report inverse that determined that prefix. -/
theorem preparedRoutedRows_originalRuns (layout : (A).candidate.layout=shape i q v.1)
    (rows : HEq (A).candidate.assigned (src(i,q,v.1,v.2)))
    (work : Fin (R+1) → (u : PositiveTeam id SparseExterior.driver k w) →
      u.Prefix → Proposals B shape received i q v.1 → (Fin ((R+1)*dims*digits) → Bool) → Prop)
    (source : ∀ (r : Proposals B shape received i q v.1) (c : Fin ((R+1)*dims*digits) → Bool) t,
      let path := prep.symm ⟨i,q,v.1,c,r⟩
      work t (S path.1 t) (path.2 t) r c)
    (r : NativeReports (A).candidate.assigned) (c : Fin ((R+1)*dims*digits) → Bool) (t : Fin (R+1)) :
    work t ((A).candidate.team r c t) (((A).candidate.candidate r c).1 t)
      ((order(i,q,v.1,v.2)).symm (reportsOfSameRows layout rows r)) c :=
  preparedRoutedRows_runs B pin reported bundles shape received S prep team owned base table issued i q v layout rows
    (fun exec tape cc u => let path := prep.symm ⟨i,q,v.1,cc,exec⟩; work u (S path.1 u) (path.2 u) tape cc)
    source r c t

/-- A candidate reads its public operands at the original exterior and its
per-team private argument return at the same prepared inverse. -/
theorem preparedRoutedRows_prefix (r : NativeReports (A).candidate.assigned)
    (c : Fin ((R+1)*dims*digits) → Bool) :
    (A).candidate.team r c = S (field(r,c)).1 ∧
      HEq ((A).candidate.candidate r c).1 (field(r,c)).2 := ⟨rfl,HEq.rfl⟩

/-- The fixed public control frame is read from the same returned prefix for
every proposed report and every subtotal. -/
theorem preparedRoutedRows_frame (frame : ℕ) (original : ∀ x u,((S x u).pub 0).val=frame)
    (r : NativeReports (A).candidate.assigned) (c : Fin ((R+1)*dims*digits) → Bool) (u : Fin (R+1)) :
    frame=(((A).candidate.team r c u).pub 0).val := (original (field(r,c)).1 u).symm

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidatePrefixFinish.lean
section

/-! # All subtotal proposals on the same routed positive assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open CompactMachine CellMacro.Generator

set_option autoImplicit false
set_option quotPrecheck false

variable {D B w n : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {reserve groups cap width : ℕ}
    (X : UncheckedCandidate sa.id gen n w sa.cube.teams sa.dim width)
    (p : PositiveFields reserve sa.cube.n groups cap sa.cube.teams sa.dim width)
    {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d)
    (owner : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (control fieldWidth bodyCap : ℕ) (A : Fin sa.cube.teams → StartupArena)
local_atom "guards" => ∀ t c,c∈X.assigned t → c.Passing w n
local_atom "claim" => Fin (sa.cube.teams*sa.dim*width) → Bool
local notation3 (prettyPrint := false) "S(" ok "," raw "," t ")" => X.team (canonicalReports X.assigned ok) raw t
local notation3 (prettyPrint := false) "pr(" ok "," raw "," t ")" => (X.candidate (canonicalReports X.assigned ok) raw).1 t
local notation3 (prettyPrint := false) "layout(" ok "," raw "," t ")" =>
  reportLayout sa.before sa.after (Fin.val ((S(ok,raw,t)).pub 0)) control
    sa.p.parameters fieldWidth bodyCap sa.cube.stop
variable (rc : ∀ (ok : ∀ u c, c ∈ X.assigned u → c.Passing w n)
      (raw : Fin (sa.cube.teams * sa.dim * width) → Bool) (t : Fin sa.cube.teams),
    ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after ((X.team (canonicalReports X.assigned ok) raw t).pub 0).val
        control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ ok raw t (j : (u : Fin sa.cube.teams) × Fin ((rc ok raw t).cells u).length),
      pathCellOwner label owner a ((rc ok raw t).order j)=j.1)
    (tapes : ∀ ok raw t u, ReportTape ((rc ok raw t).cells u))
local notation3 (prettyPrint := false) "stream(" ok "," raw "," t ")" => fun (u : Fin sa.cube.teams) (j : ℕ) =>
  if h : j<(reportBits ((rc ok raw t).cells u)).length then tapes ok raw t u ⟨j,h⟩ else false
local notation3 (prettyPrint := false) "order(" ok "," raw "," t ")" =>
  (rc ok raw t).ledgerOrder tags words label owner a (hosts ok raw t) t

/-- On a fixed mathematical path, the canonical native report and every raw
subtotal proposal use the same row of exponents. Each run and each returned
reader refer to the genuine selected prefix and the same received directory. -/
theorem returnedFinish_of_prefixRuns
    (_runs : ∀ ok raw t, PrefixFinishRun sa (S(ok,raw,t)) (pr(ok,raw,t)) control fieldWidth bodyCap
      id owner a (rc ok raw t) t (tapes ok raw t) (A t) (p.withSubtotals raw))
    (_reads : ∀ ok raw t, ReportReaders slot tags x words label owner a t
      (Orders.withNativeVertices tags words label owner a t (order(ok,raw,t)))
      ((rc ok raw t).reportedWithTape (stream(ok,raw,t)) (fun _ => 0)))
    (counts : Fin sa.cube.teams → Fin sa.dim → ℕ)
    (_numbered : physicalRow slot tags x (fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id)
      words label owner a=counts)
    (_bounded : ∀ t c,counts t c<2^w) : X.ReturnedFinish p counts (fun _ => sa) A := by
  intro ok raw t
  obtain ⟨i,post,_,_,kept,_,frame,place⟩ := PrefixFinishRun.targetReceipt sa
    (X.team (canonicalReports X.assigned ok) raw t) ((X.candidate (canonicalReports X.assigned ok) raw).1 t)
    control fieldWidth bodyCap slot tags x id words label owner a (rc ok raw t) (hosts ok raw t) t
    (tapes ok raw t) (A t) (p.withSubtotals raw) (_runs ok raw t) (_reads ok raw t) counts _numbered (_bounded t)
  exact ⟨i,post,kept,frame,place⟩

section Canonical
variable (fr : ℕ)
local notation3 (prettyPrint := false) "chart" f =>
  reportLayout sa.before sa.after f control sa.p.parameters fieldWidth bodyCap sa.cube.stop
variable (R : ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after fr control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (proposal : NativeReports X.assigned → ∀ u,ReportAssignments (R.cells u))
    (host : ∀ j : (u : Fin sa.cube.teams) × Fin (R.cells u).length, pathCellOwner label owner a (R.order j)=j.1)
    (frame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) (raw : Fin (sa.cube.teams*sa.dim*width) → Bool)
      (t : Fin sa.cube.teams),fr=((X.team (canonicalReports X.assigned ok) raw t).pub 0).val)
local notation3 (prettyPrint := false) "E(" ok "," raw "," t ")" =>
  congrArg (fun f => chart f) (frame ok raw t)
local notation3 (prettyPrint := false) "actual(" ok "," raw "," t ")" => R.atLayout (E(ok,raw,t))
local notation3 (prettyPrint := false) "src(" ok ")" => proposal (canonicalReports X.assigned ok)
local notation3 (prettyPrint := false) "finiteTape(" ok "," u ")" =>
  (reportAssignmentEquiv (R.cells u)).symm (src(ok) u)
local notation3 (prettyPrint := false) "actualTape(" ok "," raw "," t ")" =>
  R.tapesAtLayout (E(ok,raw,t)) (fun u => finiteTape(ok,u))

/-- One canonical report reader per passing guard suffices for every subtotal
proposal, because the native prefix replays the same physical roster and its
finite report digits at its actual public frame. -/
theorem returnedFinish_of_canonicalReaders
    (runs : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) raw t, PrefixFinishRun sa (S(ok,raw,t)) (pr(ok,raw,t)) control fieldWidth bodyCap
      id owner a (actual(ok,raw,t)) t (actualTape(ok,raw,t)) (A t) (p.withSubtotals raw))
    (reads : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) t,
      R.pathReportReaders (N := N) (cell := cell) (B := B) slot tags x words label owner a host
        (R.sourceReportStream (src(ok))) (fun _ => 0) t)
    (counts : Fin sa.cube.teams → Fin sa.dim → ℕ)
    (numbered : physicalRow slot tags x (fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id)
      words label owner a=counts)
    (bounded : ∀ t c,counts t c<2^w) : X.ReturnedFinish p counts (fun _ => sa) A :=
  returnedFinish_of_prefixRuns sa X p slot tags x id words label owner a control fieldWidth bodyCap A
    (fun ok raw t => actual(ok,raw,t)) (fun ok raw t => R.ownersAtLayout (E(ok,raw,t)) _ host)
    (fun ok raw t => actualTape(ok,raw,t)) runs
    (fun ok raw t => R.readersAtFrame sa control fieldWidth bodyCap (frame ok raw t) slot tags x words label owner a
      host t (src(ok)) (reads ok t)) counts numbered bounded

end Canonical
end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalPrefixRuns.lean
section

/-! # Native prefix runs on the original source, with its actual report tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger
open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyAllocation DiagonalTallyCellReports RoutingISA
open TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator RoutingISA.SignedTaskArena
open CompactMachine CellMacro.Generator NativeAssignments

set_option autoImplicit false
set_option quotPrecheck false

variable {D n w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {reserve groups cap width : ℕ}
    (p : PositiveFields reserve sa.cube.n groups cap sa.cube.teams sa.dim width)
    {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (owner : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (frame control fieldWidth bodyCap : ℕ) (A : Fin sa.cube.teams → StartupArena)
    (R : ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after frame control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
local notation3 (prettyPrint := false) "chart" f =>
  reportLayout sa.before sa.after f control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation3 (prettyPrint := false) "native(" t "," u "," pr "," src "," cc "," h ")" =>
  PrefixFinishRun sa u pr control fieldWidth bodyCap id owner a (R.atLayout (congrArg (fun f => chart f) h)) t
    (R.tapesAtLayout (congrArg (fun f => chart f) h) (fun k => (reportAssignmentEquiv (R.cells k)).symm (src k)))
    (A t) (p.withSubtotals cc)

/-- A single real team and raw prefix admit the native finish setup on
their received tape at the true public frame. This is independent of which
proof identifies the allocated frame in the final candidate. -/
def OriginalPrefixRun (t : Fin sa.cube.teams) (u : PositiveTeam sa.id gen n w) (pr : u.Prefix)
    (src : ∀ k,ReportAssignments (R.cells k)) (cc : Fin (sa.cube.teams*sa.dim*width) → Bool) : Prop :=
  ∃ h : frame=(u.pub 0).val,Nonempty (native(t,u,pr,src,cc,h))

/-- Select the genuine run at the assigned frame equality. -/
theorem originalPrefixRun_at (t : Fin sa.cube.teams) (u : PositiveTeam sa.id gen n w) (pr : u.Prefix)
    (src : ∀ k,ReportAssignments (R.cells k)) (cc : Fin (sa.cube.teams*sa.dim*width) → Bool)
    (ok : OriginalPrefixRun sa p id owner a frame control fieldWidth bodyCap A R t u pr src cc)
    (h : frame=(u.pub 0).val) : Nonempty (native(t,u,pr,src,cc,h)) := by
  obtain ⟨_,run⟩ := ok
  exact run

/-- Every canonical subtotal candidate obtains its execution certificate from
the source run on that same returned report and the same prepared prefix. -/
noncomputable def prefixRunsOfOriginalReturns
    (X : UncheckedCandidate sa.id gen n w sa.cube.teams sa.dim width)
    (proposal : NativeReports X.assigned → ∀ k,ReportAssignments (R.cells k))
    (original : ∀ (r : NativeReports X.assigned) cc t,
      OriginalPrefixRun sa p id owner a frame control fieldWidth bodyCap A R t (X.team r cc t)
        ((X.candidate r cc).1 t) (proposal r) cc)
    (fr : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) cc t,
      frame=((X.team (canonicalReports X.assigned ok) cc t).pub 0).val)
    (ok : ∀ u c,c∈X.assigned u → c.Passing w n) (cc : Fin (sa.cube.teams*sa.dim*width) → Bool)
    (t : Fin sa.cube.teams) :
    let r := canonicalReports X.assigned ok
    native(t,X.team r cc t,(X.candidate r cc).1 t,proposal r,cc,fr ok cc t) := by
  let r := canonicalReports X.assigned ok
  exact Classical.choice (originalPrefixRun_at sa p id owner a frame control fieldWidth bodyCap A R
    t (X.team r cc t) ((X.candidate r cc).1 t) (proposal r) cc (original r cc t) (fr ok cc t))

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedDecodedPath.lean
section

/-! # The canonical assigned term and native row of the selected signed core -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "pins" => (pairedTableParameters (k+1) s+2)*pin
local_atom "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local_atom "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "M" => plan.compiled.machine
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "G₁" => SewnTape.wiring p fit free pins
local_atom "Y" => chart.gadgets ∘ Sum.inl
local_atom "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

attribute [local instance] selectedBatchFinite

local_atom "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local_atom "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local_atom "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local_atom "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local_atom "decode" => selectedSignedDecode plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap

/-- Retain the public history and decode precisely its guarded original
witness and routed cube term on the canonical substitution bank. -/
noncomputable def signedDecodedPath (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist) :
    let B := dir q cube α ξ calibrated lit hd number gap
    {v : B.Route cube.width × B.Bank // B.Guard (banks raw) v} → Σ h : Hist, Term raw h :=
  fun v => ⟨q,decode raw q v⟩

/-- Native per-receiver counts of one canonical signed term. These include
every binary parameter position and each numbered paid or cube scalar. -/
noncomputable def signedTermCounts (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ h : Hist, Term raw h) : Fin (R+1) → Fin (pairedTableParameters (k+1) s + Fintype.card (scalarIDs)) → ℕ :=
  EnrichedTape.nativeRow (Gadget := scalarIDs) p fit W position free count M leaf rfl Y chart.preserves_paid
    Sum.inl hp.block packets put banks ord (Fintype.equivFin (scalarIDs)) raw path

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedTermTotals.lean
section

/-! # Original polynomial columns of the canonical frozen term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "pins" => (pairedTableParameters (k+1) s+2)*pin
local_atom "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local_atom "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "M" => plan.compiled.machine
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "G₁" => SewnTape.wiring p fit free pins
local_atom "Y" => chart.gadgets ∘ Sum.inl
local_atom "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

attribute [local instance] selectedBatchFinite

local_atom "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local_atom "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local_atom "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local_atom "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local_atom "nativeAssigned" => selectedSignedAssigned plan cube φ ord chart p fit W position
  sites edges ports table words good free count hp α ξ calibrated lit hd number gap

/-- The original numbered polynomial exponent at one scalar or parameter
column, summed in original batch order. -/
noncomputable def signedTermTotals (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ h : Hist, Term raw h) :
    Fin (pairedTableParameters (k+1) s + Fintype.card (scalarIDs)) → ℕ :=
  let t : Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) scalarIDs (Nat.clog 2 (r*(2*k+1)+1)) := nativeAssigned raw path
  let t' := Tally.numberScalars t (Fintype.equivFin (scalarIDs))
  fun c => ∑ u : Fin (R+1),DiagonalTallyRAM.tallyRow (R:=R+1) (h:=pairedTableParameters (k+1) s)
    (u:=Fintype.card (scalarIDs)) (b:=Nat.clog 2 (r*(2*k+1)+1)) t' u c

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedTermCountBounds.lean
section

/-! # Native word bounds and exact original columns of a selected term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "pins" => (pairedTableParameters (k+1) s+2)*pin
local_atom "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local_atom "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "M" => plan.compiled.machine
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "G₁" => SewnTape.wiring p fit free pins
local_atom "Y" => chart.gadgets ∘ Sum.inl
local_atom "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

attribute [local instance] selectedBatchFinite

local_atom "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local_atom "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local_atom "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local_atom "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local_atom "decode" => selectedSignedDecode plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
local_atom "counts" => signedTermCounts plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap
local_atom "totals" => signedTermTotals plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

/-- Even when different processing teams receive a parameter's digits, their
sum is the exact original exponent on this same numbered polynomial term. -/
theorem signedTermCounts_total (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ h : Hist, Term raw h) (c : Fin (pairedTableParameters (k+1) s + Fintype.card (scalarIDs))) :
    (∑ t,counts raw path t c)=totals raw path c := by
  have eq := EnrichedTape.sum_nativeRow (D:=D) (m:=m) (k:=k) (s:=s) (r:=r) (R:=R)
    («axes»:=Fintype.card (Cube D)) (gridDepth:=d) (start:=d+1) (copies:=copies) (T:=T)
    (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (a:=a) (order:=order) («pins»:=(pairedTableParameters (k+1) s+2)*pin)
    (link:=link) (Gadget:=scalarIDs) (cn:=cube.pred) (cd:=BorderVNP.Cube.alphabet α (k+1))
    (cb:=cube.b) (ch:=cube.h) (cK:=cube.copies) (cs:=cube.width)
    p fit W position free count M leaf rfl Y chart.preserves_paid Sum.inl hp.block packets put banks ord
    (Fintype.equivFin (scalarIDs)) raw path c
  dsimp only [signedTermCounts,signedTermTotals,selectedSignedAssigned]
  exact eq

include room batchEq stateEq teamsEq alpha fraction fields cover small bound time in
/-- The actually received subtotal on each team and its full column sum both
fit the native selected tally word on the original signed scheduling length. -/
theorem signedTermCounts_word (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ h : Hist, Term raw h) :
    (∀ t c,counts raw path t c < 2^b.physical.tally (k+1)) ∧
      (∀ c,(∑ t,counts raw path t c) < 2^b.physical.tally (k+1)) := by
  have alph := congrArg (fun a => BorderVNP.Cube.alphabet a (k+1)) alpha
  have stop : (((R+1)*exterior ξ r (k+1):ℕ):ℝ) ≤ (((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ):ℝ) := by rw [fraction]
  have size := EnrichedTape.native_reader_bounds (D:=D) (m:=m) (k:=k) (s:=s) (r:=r) (R:=R)
    («axes»:=Fintype.card (Cube D)) (gridDepth:=d) (start:=d+1) (copies:=copies) (T:=T)
    (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (a:=a) (order:=order) («pins»:=(pairedTableParameters (k+1) s+2)*pin)
    (link:=link) (Gadget:=scalarIDs) (cn:=cube.pred) (cd:=BorderVNP.Cube.alphabet α (k+1))
    (cb:=cube.b) (ch:=cube.h) (cK:=cube.copies) (cs:=cube.width)
    p fit W position free count M leaf rfl Y chart.preserves_paid Sum.inl hp.block packets put banks
    cube scales b room batchEq stateEq teamsEq rfl alph fields cover small bound time ord raw path
    ((R+1)*exterior ξ r (k+1):ℕ) stop (plan.signedPackets_blocks count G₀ order position W code sites edges ports table
      words good cube α ξ calibrated lit hd hp number gap path.1) (Fintype.equivFin (scalarIDs)) 0
  dsimp only [signedTermCounts]
  exact ⟨size.2.1,size.2.2.1⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedTermCompletion.lean
section

/-! # The protected physical return of a canonical assigned term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "pins" => (pairedTableParameters (k+1) s+2)*pin
local_atom "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local_atom "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "M" => plan.compiled.machine
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "G₁" => SewnTape.wiring p fit free pins
local_atom "Y" => chart.gadgets ∘ Sum.inl
local_atom "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

attribute [local instance] selectedBatchFinite

local_atom "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local_atom "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local_atom "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local_atom "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local_atom "decode" => selectedSignedDecode plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (layout : Fin (R+1) → SignedTaskArena.Layout) (startup : Fin (R+1) → StartupArena)

local_atom "counts" => signedTermCounts plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap
local_atom "totals" => signedTermTotals plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

include room batchEq stateEq teamsEq alpha fraction fields cover small bound time in
/-- A real native report completion of the selected chart recovers its protected
RAM and every original polynomial exponent. Both the row and its sum use the
fixed auxiliary scalar numbers of the chart, including entries equal to zero. -/
theorem exists_signedTermCompletion (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ h : Hist, Term raw h)
    (passing : ∀ u c, c ∈ X.assigned u → c.Passing (b.physical.word (k+1)) (k+1))
    (returned : X.ReturnedFinish hdr (counts raw path) layout startup) :
    ∃ H : X.Completion hdr, H.rows=counts raw path ∧
      (∀ proposal t,H.Protected X proposal t (layout t) (startup t)) ∧
      ∀ c,(∑ t,H.rows t c) = totals raw path c := by
  have bounds := plan.signedTermCounts_word cube φ ord chart p fit W position sites edges ports table words good
    free count hp α ξ calibrated lit hd number gap scales b room batchEq stateEq teamsEq alpha fraction fields cover small
    bound time raw path
  have same : b.physical.tally (k+1)=b.physical.word (k+1) :=
    (b.sizes (Nat.succ_pos k)).2.2.2.1.trans (b.sizes (Nat.succ_pos k)).2.2.1.symm
  have sums := bounds.2
  rw [same] at sums
  obtain ⟨H,row,kept⟩ := X.completeReturned hdr (counts raw path) layout startup passing returned same.le bounds.1 sums
  refine ⟨H,row,kept,?_⟩
  intro c
  rw [row]
  exact plan.signedTermCounts_total cube φ ord chart p fit W position sites edges ports table words good free count
    hp α ξ calibrated lit hd number gap raw path c

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedReturnedCounts.lean
section

/-! # Physical and original tallies on the selected signed decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "pins" => (pairedTableParameters (k+1) s+2)*pin
local_atom "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local_atom "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "M" => plan.compiled.machine
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "G₁" => SewnTape.wiring p fit free pins
local_atom "Y" => chart.gadgets ∘ Sum.inl
local_atom "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

attribute [local instance] selectedBatchFinite
attribute [local irreducible] UniversalMachine.programPrefix Nat.clog TeamTapeInput.digits TeamTapeInput.parameters VPVNP.BurstRAM.wordBits

local_atom "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local_atom "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local_atom "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local_atom "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local_atom "decode" => selectedSignedDecode plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap


open Packing.CellAddresses Packing.BottomReports Packing.RoutingOutputs.NativeDemands

local notation3 (prettyPrint := false) "seedCall(" f ")" => f
  (D:=D) (m:=m) (K:=K) (Gadget:=scalarIDs) (e:=e) (S:=S) (R:=R) (r:=r) («pins»:=pins)
  (link:=link) (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s)
  (copies:=copies) (T:=T) (header:=header) (work:=work) (order:=order) (ns:=ns) (ne:=ne) (np:=np)
  (F:=F) (cells:=cells)
local notation3 (prettyPrint := false) "thisDir(" h ")" => seedCall(signedCoreDirectory) plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp h cube α ξ calibrated lit hd number gap
local_atom "chosen" => signedDecodedPath plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap
local_atom "counts" => signedTermCounts plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

include chart in
/-- The row read by the selected private calls, indexed by the chart's
actual grammar-parameter and scalar directories. -/
noncomputable def signedRecoveredCounts (q : Hist) (raw : rawWidth) (v : (thisDir(q)).Route cube.width × (thisDir(q)).Bank) :
    Fin (R+1) → Fin (pairedTableParameters (k+1) s + Fintype.card (scalarIDs)) → ℕ :=
  seedCall(signedRawPacketRow) plan p fit W position code sites edges ports table words good seeds free count
    (chart.gadgets ∘ Sum.inl) chart.preserves_paid Sum.inl num hp q cube α ξ calibrated lit hd number gap
    ord (Fintype.equivFin (scalarIDs)) put (banks raw) v

local notation3 (prettyPrint := false) "readCounts(" h ")" => signedRecoveredCounts plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap h

include chart in
/-- Each real reported row is the original row of this exact guarded
choice under the canonical substituted input. -/
theorem signedDecodedTerm_sameCounts (q : Hist) (raw : rawWidth)
    (v : {a : (thisDir(q)).Route cube.width × (thisDir(q)).Bank // (thisDir(q)).Guard (banks raw) a}) :
    readCounts(q) raw v.val = counts raw (chosen raw q v) :=
  seedCall(signedPinnedPaths_nativeRow) plan p fit W position code sites edges ports table words good seeds free count
    (chart.gadgets ∘ Sum.inl) chart.preserves_paid Sum.inl num hp q cube α ξ calibrated lit hd number gap ord (Fintype.equivFin (scalarIDs))
    put banks raw v

/-- Every original term at this public history is recovered, including
inside the numeric rows supplied to the return verifier. -/
theorem signedOriginalTerm_sameCounts (q : Hist) (raw : rawWidth) (z : Term raw q) :
    readCounts(q) raw ((decode raw q).symm z).val = counts raw ⟨q,z⟩ := by
  refine (plan.signedDecodedTerm_sameCounts cube φ ord chart p fit W position sites edges ports table words good seeds
    free count hp α ξ calibrated lit hd number gap q raw ((decode raw q).symm z)).trans ?_
  exact congrArg (fun t => counts raw ⟨q,t⟩) ((decode raw q).apply_symm_apply z)

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))

include room batchEq stateEq teamsEq alpha fraction fields cover small bound time in
/-- The true emitted row and the sum emitted by all teams fit the actual
machine word on every canonical selected route. -/
theorem signedRecoveredCounts_word (q : Hist) (raw : rawWidth)
    (v : {a : (thisDir(q)).Route cube.width × (thisDir(q)).Bank // (thisDir(q)).Guard (banks raw) a}) :
    (∀ t c, readCounts(q) raw v.val t c < 2^b.physical.word (k+1)) ∧
      (∀ c, (∑ t,readCounts(q) raw v.val t c) < 2^b.physical.word (k+1)) := by
  have checked := plan.signedTermCounts_word cube φ ord chart p fit W position sites edges ports table words good
    free count hp α ξ calibrated lit hd number gap scales b room batchEq stateEq teamsEq alpha fraction fields cover
    small bound time raw (chosen raw q v)
  have same := plan.signedDecodedTerm_sameCounts cube φ ord chart p fit W position sites edges ports table words good seeds
    free count hp α ξ calibrated lit hd number gap q raw v
  have wordEq := (b.sizes (Nat.succ_pos k)).2.2.2.1.trans (b.sizes (Nat.succ_pos k)).2.2.1.symm
  rw [same, ← wordEq]
  exact checked

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedOriginalAtRestored.lean
section

/-! # The original physical source run at its restored positive start -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frameBase outputBase : ℕ) (physicalFrames : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (physicalFrames u)
    (RoutingOutputs.controlsBase ((fun _ : Fin (R+1) => outputBase) u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Routing CellMacro.Generator RoutingISA.CompactMachine
local_atom "Hist" => (packHistory leaf plan.compiled.machine.epoch T).Index
local notation3 (prettyPrint := false) "core(" h ")" => plan.signedCoreDirectory (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "rsrc(" h ")" => plan.signedReportSources (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits physicalFrames (fun _ : Fin (R+1) => outputBase)
local notation3 (prettyPrint := false) "rowsAt(" fs "," h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits (fs) (fun _ : Fin (R+1) => outputBase) v
variable {clockWidth tallyWidth : ℕ} (pub : Fin (R+1) → Arg → Word clockWidth)
    (reg : Fin (R+1) → Bank clockWidth) (args : Fin (R+1) → UnitAddresses) (readerPin : Fin pins → Bool)
local_atom "claims" => Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool

variable (B₀ : (z : {ext // PositiveExterior (SewnTape.wiring p fit free pins) args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver (SewnTape.wiring p fit free pins) pub reg args readerPin z.val u)
open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger _root_.OAI.Computability.BorderVNP.Cube.Physical
open TeamContraction.ProcessorSlots.BootedPinStart

variable (limit burst : ℕ) (privateRoom : TeamScales.width (k+1) (1/2) ≤ burst)
    (next : ∀ (z : {ext // PositiveExterior (SewnTape.wiring p fit free pins) args readerPin clockWidth ext ∧
        PinStart.preCallSupport (fun x team => (B₀ x team).start) (cube.cubeID e) ext})
      (u : Fin (R+1)), let node := B₀ ⟨z.val,z.property.1⟩ u
      PositiveContinuation (cube.cubeID e) SparseExterior.driver (k+1) (pub u)
        (TeamSiteEvents.macros (w:=clockWidth) (siteLibrary SparseExterior.driver) (nativeClock (k+1)))
        node.start.bank node.memory node.pins node.used limit)
local_atom "teams" => BootedPinStart.supportedTeam (cube.cubeID e) B₀ limit burst privateRoom next
local_atom "control" =>
  RoutingOutputs.controlsBase outputBase (arena).cables cells (deliveries).entries ((R+1)*tiles)
variable (gid : _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width → Fin parameters.report.gadgets)
    {reserve groups cap : ℕ} (headerData : JointHeader.PositiveFields reserve cube.pred groups cap (R+1)
      (parameters.parameters+parameters.report.gadgets) tallyWidth) (startup : Fin (R+1) → StartupArena)
variable (alignment : physicalFrames = fun _ => frameBase)

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
/-- The genuine source run for a positive team start with its original
source reports at the constant selected layout. -/
noncomputable def originalAtRestoredFrames (h : Hist) (v : (core(h)).Route cube.width × (core(h)).Bank)
    (src : (rsrc(h)).actual v.1.val) (cc : claims) (start : JointBeforeCells teams) (u : Fin (R+1)) : Prop :=
  let nativeReports := plan.signedReportAssignments p fit W position code sites edges ports table words good seeds
    free count pos num hp h cube α ξ calibrated lit hd number parameters arenaBase profileBits physicalFrames
    (fun _ => outputBase) v.1.val
  let path := rawPath _ (core(h)).cell (core(h)).edgeID (core(h)).programs (core(h)).owners v.1.val v.2
  let tape := cast (congrArg (fun fs => (j : Fin (R+1)) →
    ReportAssignments ((rowsAt(fs,h,v.1.val)).cells j)) alignment) (nativeReports src)
  OriginalPrefixRun task headerData gid ((core(h)).owners v.1.val.1) path frameBase control
    parameters.siteWidth parameters.bodyCap startup (rowsAt((fun _ : Fin (R+1) => frameBase),h,v.1.val))
    u (teams start.1 u) (start.2 u) tape cc

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRegisteredPacketReports.lean
section

/-! # The original reported source at its registered owner type -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

variable {D R sites : ℕ} {P : Type} {bits : P → ℕ} {a : CubeArena.Layout}
    {N : Network D P bits} {cell : N.Site → Fin a.cells}
    {registered resident : (Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) → Fin a.header.d → Fin (R+1)}
    {slot : LiveBit N cell ↪ Slot a.n a.header.d a.header.blocks (a.h*a.b)}
    {label : Fin a.cells → Label (a.n+1) a.header.d}
    {charts : Fin (R+1) → ReportLayout} {home : Fin sites → Fin a.cells} {bundle : Fin sites → ReportBundle}
    {supply width : ℕ → ℕ} {q : NativeAssignments.Routed (b:=a.b) (s:=a.s) resident} {u : Fin (R+1)}
    {localChart : ReportLayout} {cells : List (ReportCell localChart)} {outcome : Fin sites → Prop}

local notation3 (prettyPrint := false) "source(" owner ")" =>
  routedSourceReports a N cell owner slot label charts home bundle supply width

/-- Reindex the same accepted physical route, the submitted and canonical
rows, and the original observations when the registered owner is identified
with the resident owner. The entire selector survives this change. -/
theorem SameReportCells.atRegisteredSource (same : SameReportCells cells ((source(resident)).cells q u))
    (accepted : (source(resident)).pins q)
    (original : ∀ j, (∃ c ∈ (source(resident)).cells q u, c.number=(home j).val) → outcome j)
    (names : registered=resident) :
    let packet := q.atRegisteredOwner names
    (source(registered)).pins packet ∧
      SameReportCells cells ((source(registered)).cells packet u) ∧
      (source(registered)).cells packet u=(source(resident)).cells q u ∧
      (∀ j, (∃ c ∈ (source(registered)).cells packet u, c.number=(home j).val) → outcome j) ∧
      packet.1=q.1 := by
  subst registered
  exact ⟨accepted,same,rfl,original,rfl⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
