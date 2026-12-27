-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalRegisteredHostScan
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalPositiveOwnedReports.lean
section

/-! # The real positive private weight on all physically received report assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.JoinedCells

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator DiagonalTallyCellReports CellSparse
open scoped Classical BigOperators

variable {T w n : ℕ} {gen : Fragment IO} {Prefix : Fin T → Type}
    {pub : Fin T → Arg → Word w} {mem : ∀ u, Prefix u → Memory w}
    {rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem rows pre) (z : J.Private)
    {layout : Fin T → ReportLayout} (ss : ∀ u, List (AssignedCell (layout u)))
    (r : ∀ u, ReportAssignments ((ss u).map AssignedCell.report))

/-- A physical bijection from all actual received owned rows to the joined
cell names, together with the contents supplied at each address. This is
only a comparison of typed directories and literal bits. -/
structure ReportImage where
  /-- Enumerate the cells in each physical report batch. -/
  number : (Σ u : Fin T, Fin (ss u).length) ≃ J.Cell
  directory : ∀ u i, (J.cells (number ⟨u,i⟩)).directory=((ss u).get i).augmented
  privateBits : ∀ u i, List.ofFn (z (number ⟨u,i⟩))=List.ofFn ((ss u).get i).assignment
  external : ∀ u i, (J.cells (number ⟨u,i⟩)).external=((ss u).get i).boundary++
    ((r u).val.get (Fin.cast (assignedRows_length (r u)).symm i)).bits

/-- Exact correspondence on an arbitrary received report, before the
shared subtotal check or the lead entry is evaluated. A malformed report
removes the term at its private native cell. -/
theorem privateWeight_reports (I : J.ReportImage z ss r) (ok : ∀ u s, s ∈ ss u → s.Passing w n) :
    J.privateWeight z ≠ 0 ↔ ∀ u, ∃ ts, BatchReturns w n (ss u) (r u).val ts := by
  have weight (u : Fin T) (i : Fin (ss u).length) :
      (J.cells (I.number ⟨u,i⟩)).directory.weight (lookup (List.ofFn (z (I.number ⟨u,i⟩))++
        (J.cells (I.number ⟨u,i⟩)).external))=
      ((ss u).get i).reportWeight ((r u).val.get (Fin.cast (assignedRows_length (r u)).symm i)) := by
    rw [I.directory,I.privateBits,I.external,← List.append_assoc]
    rfl
  unfold privateWeight
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_const]
  constructor
  · intro h u
    apply (assignedRows_iff (ss u) (ok u) (r u)).mp
    intro i
    rw [← weight u i]
    exact h (I.number ⟨u,i⟩)
  · intro h c
    obtain ⟨⟨u,i⟩,rfl⟩ := I.number.surjective c
    rw [weight]
    exact (assignedRows_iff (ss u) (ok u) (r u)).mpr (h u) i

end RoutingISA.Evaluator.JoinedCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPreparedOwnedJoin.lean
section

/-! # The actual shared dispatch on a decoded pre-call prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PreparedOwned

open TeamContraction TeamContraction.ProcessorSlots CellDispatch CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist Claim : Type} {Route : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist Claim Route Report)
    (cells : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (cells q) → Fin (R+1))
    (base : PreparedFields Raw Hist Claim Route Report → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist Claim Route Report) u,
      let z := prep.symm f
      OwnerTable (S z.1 u).pub ((S z.1 u).postMemory (z.2 u)) ⟨u.val,base f u,cells f.2.1⟩
        (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)))

local_atom "Fields" => PreparedFields Raw Hist Claim Route Report

/-- The dispatch indexed by its actual public prefix. Its row order and
private call memory are obtained from the teams' true returns. -/
abbrev At (z : JointBeforeCells S) :=
  JoinedCells (fun u => (S z.1 u).pub) (fun u => (S z.1 u).postMemory) (fun u => (S z.1 u).generated) z.2

/-- The same dispatch, first built on the real native prefix recovered by
the inverse decoder. Its cells and owners already have their bounds and
identities from the decoded public history and route. -/
noncomputable def observed (f : Fields) : At S (prep.symm f) :=
  PositiveTeam.joinOwnedRows (S (prep.symm f).1) (prep.symm f).2 (owner f.2.1 f.2.2.1) (base f) (table f)

/-- Join an arbitrary returning exterior and complete preparation tuple
before extending it with any private bank. The attained history supplies
the number of cells, and the route supplies the owner column. -/
noncomputable def join (x : X) (p : (u : Fin (R+1)) → (S x u).Prefix) : At S ⟨x,p⟩ :=
  (Equiv.piCongrLeft' (At S) prep).symm (observed S prep cells owner base table) ⟨x,p⟩

/-- Restoring any full set of prepared fields gives the very dispatch
originally built on that state's physical owner table. -/
theorem join_symm (f : Fields) :
    join S prep cells owner base table (prep.symm f).1 (prep.symm f).2 = observed S prep cells owner base table f :=
  congrFun ((Equiv.piCongrLeft' (At S) prep).apply_symm_apply (observed S prep cells owner base table)) f

local notation3 (prettyPrint := false) "restored(" f ")" =>
  join S prep cells owner base table (prep.symm f).1 (prep.symm f).2

/-- Restore the global ordinal of a cell on this particular decoded history. -/
noncomputable def cellIndex (f : Fields) : Fin (cells f.2.1) ≃ (restored(f)).Cell :=
  Equiv.cast (congrArg JoinedCells.Cell (join_symm S prep cells owner base table f)).symm

/-- Both the route owner and its true native generated cell are in the
original ordinal of this history. Different prefixes may have different
cell counts, owners and private wire widths. -/
theorem cellIndex_read (f : Fields) (c : Fin (cells f.2.1)) :
    let z := prep.symm f
    let j := cellIndex S prep cells owner base table f c
    let u := owner f.2.1 f.2.2.1 c
    (restored(f)).owner j = u ∧ (restored(f)).cells j = ((S z.1 u).generated (z.2 u)).cell c.val := by
  let keep (A B : At S (prep.symm f)) (eqn : A=B) (v : B.Cell) :
      let j := Equiv.cast (congrArg JoinedCells.Cell eqn).symm v
      A.owner j=B.owner v ∧ A.cells j=B.cells v := by
    subst B
    exact ⟨rfl,rfl⟩
  exact keep _ _ (join_symm S prep cells owner base table f) c

variable (size : ∀ q, Fin (cells q) → ℕ)
    (width : ∀ (f : PreparedFields Raw Hist Claim Route Report) (c : Fin (cells f.2.1)), let z := prep.symm f
      let u := owner f.2.1 f.2.2.1 c
      (((S z.1 u).generated (z.2 u)).cell c.val).privateWires=size f.2.1 c)

/-- The bank of the real dispatched owner vectors, at the independent private
size of each cell of the public history. The prefix has already been joined
when the later private bits are chosen. -/
noncomputable def bank (f : Fields) : (restored(f)).Private ≃ ((c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool) :=
  let eqn := join_symm S prep cells owner base table f
  (Equiv.cast (congrArg JoinedCells.Private eqn)).trans
    ((observed S prep cells owner base table f).bankEquiv (Equiv.refl _) (size f.2.1) (width f))

private theorem castPrivate_read {z : JointBeforeCells S} {A B : At S z}
    (same : A=B) (p : B.Private) (c : B.Cell) :
    List.ofFn (((Equiv.cast (congrArg JoinedCells.Private same)).symm p)
      (Equiv.cast (congrArg JoinedCells.Cell same).symm c)) = List.ofFn (p c) := by
  subst B
  rfl

/-- The inverse bank map places every digit of its source cell verbatim in
the actual private-call vector at the restored cell ordinal. -/
theorem bank_symm_bits (f : Fields) (raw : (c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool) (c : Fin (cells f.2.1)) :
    List.ofFn ((bank S prep cells owner base table size width f).symm raw
      (cellIndex S prep cells owner base table f c)) = List.ofFn (raw c) := by
  let J := observed S prep cells owner base table f
  let e := J.bankEquiv (Equiv.refl _) (size f.2.1) (width f)
  refine (castPrivate_read S (join_symm S prep cells owner base table f) (e.symm raw) c).trans ?_
  have digits : e.symm raw c = raw c ∘ Fin.cast (width f c) := by
    funext j
    have seen := J.bankEquiv_read (Equiv.refl _) (size f.2.1) (width f) (e.symm raw) c j
    change e (e.symm raw) c (Fin.cast (width f c) j)=e.symm raw c j at seen
    exact seen.symm.trans (congrFun (congrFun (e.apply_symm_apply raw) c) _)
  rw [digits]
  have ofCast {m n : ℕ} (h : m=n) (v : Fin n → Bool) : List.ofFn (v ∘ Fin.cast h)=List.ofFn v := by
    subst n
    rfl
  exact ofCast (width f c) (raw c)

/-- The signed product of the private checks is the product over the
decoded history's actual dispatch. This holds on every proposed bank,
even when a check rejects it. -/
theorem bank_symm_weight (f : Fields) (raw : (c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool) :
    let J := observed S prep cells owner base table f
    (restored(f)).privateWeight ((bank S prep cells owner base table size width f).symm raw) =
      J.privateWeight ((J.bankEquiv (Equiv.refl _) (size f.2.1) (width f)).symm raw) := by
  let keep (A B : At S (prep.symm f)) (eqn : A=B) (v : B.Private) :
      A.privateWeight ((Equiv.cast (congrArg JoinedCells.Private eqn)).symm v) = B.privateWeight v := by
    subst B
    rfl
  exact keep _ _ (join_symm S prep cells owner base table f) _

open DiagonalTallyCellReports

/-- Any actual comparison of the received owner reports on the source-indexed
dispatch supplies the report image on the unmodified native pre-call prefix.
Its private vector is the inverse image of the very same bank. -/
noncomputable def reportImage (f : Fields) (raw : (c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool)
    {layout : Fin (R+1) → ReportLayout} (ss : ∀ u, List (AssignedCell (layout u)))
    (rr : ∀ u, ReportAssignments ((ss u).map AssignedCell.report)) :
    let J := observed S prep cells owner base table f
    J.ReportImage ((J.bankEquiv (Equiv.refl _) (size f.2.1) (width f)).symm raw) ss rr →
    (restored(f)).ReportImage ((bank S prep cells owner base table size width f).symm raw) ss rr := by
  intro J image
  let keep (A B : At S (prep.symm f)) (eqn : A=B) (v : B.Private) (view : B.ReportImage v ss rr) :
      A.ReportImage ((Equiv.cast (congrArg JoinedCells.Private eqn)).symm v) ss rr := by
    subst B
    exact view
  exact keep _ J (join_symm S prep cells owner base table f) _ image

end RoutingISA.Evaluator.PreparedOwned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPreparedOwnerTableBase.lean
section

/-! # The owned report table at the common address of the actual prepared prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PreparedOwned

open TeamContraction TeamContraction.ProcessorSlots CellDispatch CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist Claim : Type} {Route : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist Claim Route Report)
    (cells : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (cells q) → Fin (R+1))

local_atom "Fields" => PreparedFields Raw Hist Claim Route Report

/-- Every field and team sees the routed owner table at its actual
post-call memory, beginning at the given physical directory address. -/
def OwnerTablesAt (base : Fields → Fin (R+1) → ℕ) : Prop :=
  ∀ (f : Fields) u, let z := prep.symm f
    OwnerTable (S z.1 u).pub ((S z.1 u).postMemory (z.2 u))
      ⟨u.val,base f u,cells f.2.1⟩ (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1))

/-- Package the common allocated address with the rows already read at
that address. Its proof is the table argument of the prepared column. -/
def certifiedTableBase (address : ℕ) (observed : OwnerTablesAt S prep cells owner (fun _ _ => address)) :
    {base : Fields → Fin (R+1) → ℕ // OwnerTablesAt S prep cells owner base} :=
  ⟨fun _ _ => address, observed⟩

/-- All actual fields and teams use exactly the supplied directory address. -/
theorem certifiedTableBase_address (address : ℕ)
    (observed : OwnerTablesAt S prep cells owner (fun _ _ => address)) (f : Fields) (u : Fin (R+1)) :
    (certifiedTableBase S prep cells owner address observed).val f u = address := rfl

end RoutingISA.Evaluator.PreparedOwned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentTaskReportWidths.lean
section

/-! # Typed task-source extents in the actual returned report memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation
open private partitions bank_past_le from OAI.Computability.BorderVNP.PackedGridPaddingBudget
open private from_cells tape_map from OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {w : ℕ}
    (alloc : ReportAllocation pre post banks l cs q)

private theorem tail_write (r : ReportCell l) (owned : r ∈ cs) (q : ReportCursor) :
    ⟨l.tailWidths+r.number,[r.tailWidth]⟩ ∈ cellWrites cs q := by
  induction cs generalizing q with
  | nil => simp at owned
  | cons d ds ih =>
    rcases List.mem_cons.mp owned with rfl | rest
    · simp [cellWrites,ReportCell.writes,ReportCell.finalWrites,r.external_end]
    · exact List.mem_append_right _ (ih rest _)

variable {old out : Memory w}
    (image : readings out=applyWrites (readings old) (prepareWrites cs q))

include alloc image in
/-- Read the genuine guessed width published for an owned cell. -/
theorem ReportAllocation.owned_tail_width (r : ReportCell l) (owned : r ∈ cs) :
    readings out (pre.tailWidths+r.number)=r.tailWidth := by
  rw [image,← alloc.widths]
  have rd := writes_readback (readings old) (prepareWrites cs q) alloc.prepareWrites_pairwise
    ⟨l.tailWidths+r.number,[r.tailWidth]⟩ (List.mem_append_left _ (tail_write r owned q))
  simpa only [Nat.add_zero,List.getElem_cons_zero] using rd ⟨0,by simp⟩

include alloc image in
/-- No guessed report from another cell changes an unowned cell's old width.
This includes the packed streams, supplemental rows, guessed bits and frame count. -/
theorem ReportAllocation.unowned_tail_width (c : Fin banks.cells)
    (unowned : ∀ r ∈ cs, r.number≠c.val) :
    readings out (pre.tailWidths+c.val)=readings old (pre.tailWidths+c.val) := by
  have parts := partitions alloc
  have lower := alloc.frameBefore
  have index := c.isLt.trans_le alloc.bankCells
  have address : pre.tailWidths+c.val < pre.supplement := Nat.add_lt_add_left index _
  have base : pre.start ≤ pre.tailWidths+c.val := Nat.le_add_right ..
  rw [image]
  apply writes_outside
  intro s hs
  rcases List.mem_append.mp hs with writes | finish
  · rcases cellWrites_range cs q s writes with stream | ⟨r,owned,inside⟩
    · simp only [cursorRange,ReportWrite.within,alloc.initial] at stream
      left; omega
    · have sep := unowned r owned
      have bankEnd := bank_past_le alloc owned
      have fits := (alloc.receiving r owned).2
      simp only [cellRange,ReportWrite.within,alloc.supplement,alloc.counters,alloc.widths] at inside
      omega
  · obtain rfl := List.mem_singleton.mp finish
    right; simp only [List.length_singleton]; omega

include alloc image in
/-- The report traversal never writes in the low public supplied-width directory. -/
theorem ReportAllocation.supply_count (a : ℕ) (frame : l.frame+35 < a) (bank : a < banks.bankStart) :
    readings out a=readings old a := by
  rw [image]
  apply writes_outside
  intro s hs
  rcases List.mem_append.mp hs with cell | finish
  · exact .inl (bank.trans_le (alloc.aboveBankStart s cell))
  · obtain rfl := List.mem_singleton.mp finish
    exact .inr frame

include alloc image in
/-- The returned task sources fit the physical receive stride at every global
cell. On owned cells the report writer supplies the new width. On unowned cells
the already initialized width and the public supplied count survive exactly. -/
theorem ReportAllocation.post_report_extents (supply : ℕ)
    (frame : l.frame+35 < supply) (below : supply+banks.cells ≤ banks.bankStart)
    (counts : ∀ r ∈ cs, readings old (supply+r.number)=r.supplied)
    (unowned : ∀ c : Fin banks.cells, (∀ r ∈ cs, r.number≠c.val) →
      readings old (supply+c.val)+readings old (pre.tailWidths+c.val) ≤ banks.stride) (c : Fin banks.cells) :
    readings out (supply+c.val)+readings out (pre.tailWidths+c.val) ≤ banks.stride := by
  have below' := Nat.add_lt_add_left c.isLt supply
  rw [alloc.supply_count image _ (by omega) (below'.trans_le below)]
  by_cases owner : ∃ r ∈ cs, r.number=c.val
  · obtain ⟨r,hr,num⟩ := owner
    rw [← num,alloc.owned_tail_width image r hr,counts r hr]
    exact (alloc.receiving r hr).2
  · have absent (r : ReportCell l) (hr : r ∈ cs) : r.number≠c.val := fun eq => owner ⟨r,hr,eq⟩
    rw [alloc.unowned_tail_width image c absent]
    exact unowned c absent

variable {arena : SignedTaskArena.Layout} {pub : Arg → Word w} {description : ℕ}

/-- For every genuinely returned tape, the task builder's source extents fit
the signed arena. Only the pre-report high bank needs to start at zero on cells
this team does not own. The original geometry supplies every public count. -/
theorem reportReturnEquiv_task_extents (assigned : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub old cs q description) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (tape : ReportTape cs) (offsets : ℕ)
    (cells : banks.cells=arena.cube.cells) (stride : banks.stride=arena.cube.cellStride)
    (frame : l.frame+35 < offsets+2*arena.cube.cables)
    (below : offsets+2*arena.cube.cables+arena.cube.cells ≤ banks.bankStart)
    (counts : ∀ r ∈ cs, readings old (offsets+2*arena.cube.cables+r.number)=r.supplied)
    (full : ∀ c : Fin banks.cells, readings old (offsets+2*arena.cube.cables+c.val)≤banks.stride)
    (blank : ∀ c : Fin banks.cells, readings old (arena.before.tailWidths+c.val)=0)
    (c : ℕ) (hc : c < arena.cube.cells) :
    let mem := readings (reportReturnEquiv seed mac reg tape).val.2.2
    mem (offsets+2*arena.cube.cables+c)+mem (arena.before.tailWidths+c) ≤ arena.cube.cellStride := by
  intro mem
  have image := (reportReturnEquiv_spec seed mac reg tape).2.2
  rw [prepareWrites_image] at image
  let actual : ReportAllocation arena.before arena.after banks l (cellsOfTape cs tape) q := assigned.tape _ _
  rw [← stride]
  apply actual.post_report_extents image _ frame (cells ▸ below) _ _ ⟨c,cells ▸ hc⟩
  · intro r hr
    obtain ⟨d,hd,j,rfl⟩ := from_cells _ cs 0 hr
    exact counts d hd
  · intro c _
    simpa only [blank,Nat.add_zero] using full c

/-- At the native report return, bound a cell precisely when the retained
physical owner word assigns that cell to this team. Every such cell has its
own report, whose supplied and tail widths fit the receiving bank. -/
theorem reportReturnEquiv_owned_extents (assigned : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub old cs q description) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (tape : ReportTape cs) (offsets team : ℕ)
    (stride : banks.stride=arena.cube.cellStride)
    (frame : l.frame+35 < offsets+2*arena.cube.cables)
    (below : offsets+2*arena.cube.cables+arena.cube.cells ≤ banks.bankStart)
    (hostLow : l.frame+35 < arena.cube.hostDirectory)
    (hostEnd : arena.cube.hostDirectory+2*arena.cube.cells ≤ banks.bankStart)
    (counts : ∀ r ∈ cs, readings old (offsets+2*arena.cube.cables+r.number)=r.supplied)
    (roster : ∀ c<arena.cube.cells, readings old (arena.cube.hostDirectory+2*c)=team →
      ∃ r∈cs,r.number=c) (c : ℕ) (hc : c<arena.cube.cells) :
    let mem := readings (reportReturnEquiv seed mac reg tape).val.2.2
    mem (arena.cube.hostDirectory+2*c)=team →
      mem (offsets+2*arena.cube.cables+c)+mem (arena.before.tailWidths+c) ≤ arena.cube.cellStride := by
  intro mem owns
  have image := (reportReturnEquiv_spec seed mac reg tape).2.2
  rw [prepareWrites_image] at image
  let actual : ReportAllocation arena.before arena.after banks l (cellsOfTape cs tape) q := assigned.tape _ _
  have oldOwner := (actual.supply_count image (arena.cube.hostDirectory+2*c) (by omega) (by omega)).symm.trans owns
  obtain ⟨s,hs,number⟩ := roster c hc oldOwner
  have same : (cellsOfTape cs tape).map ReportCell.number=cs.map ReportCell.number :=
    tape_map _ _ (fun _ _ => rfl) cs 0
  have numbered : c ∈ (cellsOfTape cs tape).map ReportCell.number := same ▸ List.mem_map.mpr ⟨s,hs,number⟩
  obtain ⟨r,hr,atCell⟩ := List.mem_map.mp numbered
  have supply : readings old (offsets+2*arena.cube.cables+r.number)=r.supplied := by
    obtain ⟨d,hd,j,rfl⟩ := from_cells _ cs 0 hr
    exact counts d hd
  dsimp only [mem]
  rw [←atCell,actual.supply_count image _ (by omega) (by omega),actual.owned_tail_width image r hr,supply,←stride]
  exact (actual.receiving r hr).2

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentTaskReportPublication.lean
section

/-! # Physical task-source geometry of every returned native report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.FragmentRows RoutingISA.SignedTaskArena
open Packing Packing.RoutingOutputs GeometryAdvice DiagonalTallyAllocation

variable {a : SignedTaskArena.Layout} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description fresh profile gates outputs bits J A descriptorColumn : ℕ}

local_atom "frame" => readings pub 0
local_atom "origin" => Allocation.dest fresh profile gates outputs bits
local_atom "offsets" => Bases.ends (bases origin a.cube.cables a.cube.cells J)
local_atom "ctl" => controlsBase origin a.cube.cables a.cube.cells J A
local_atom "dir" => GeometryDirectories.mk a.p.sorted a.p.padded a.p.stops a.p.bundlePayload a.p.bundleInverse

/-- At each tape's genuine native report return, the geometry columns,
descriptor inverse and report extent publication give the exact task source
certificate used by the subsequent fragment and task builder. -/
theorem reportReturn_task_geometry
    (alloc : ReportAllocation a.before a.after banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (tape : ReportTape cs)
    (start : frame+112 ≤ fresh) (cap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w)
    (sorted : a.p.sorted=ctl+37+descriptorColumn)
    (ranks : (dir).MarkerBounds a.cube.cells (readings m))
    (frameAt : l.frame=frame) (bank : banks.bankStart=a.cube.cellBank)
    (cells : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (counts : ∀ r∈cs, readings m (offsets+2*a.cube.cables+r.number)=r.supplied)
    (full : ∀ c : Fin banks.cells, readings m (offsets+2*a.cube.cables+c.val)≤banks.stride)
    (blank : ∀ c : Fin banks.cells, readings m (a.before.tailWidths+c.val)=0) :
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame offsets ctl (readings (reportReturnEquiv seed mac reg tape).val.2.2) := by
  have low : frame+112 ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have endGeom : origin+outputs ≤ a.cube.header.header := by
    rw [cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense]; omega
  have hBank := a.open_table_order.1
  have ends : frame+112 ≤ offsets ∧ offsets+2*a.cube.cables+a.cube.cells ≤ ctl ∧
      ctl+37+descriptorColumn+2*a.p.padded ≤ origin+outputs := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at total ⊢
    omega
  have r := alloc.reportReturn_markerBounds seed mac reg tape dir ranks le_rfl
    (by change l.frame+35 < a.p.sorted+a.p.padded; omega)
    (by change a.p.sorted+2*a.p.padded ≤ banks.bankStart; omega)
  have ext := reportReturnEquiv_task_extents alloc seed mac reg tape offsets cells stride
    (by omega) (by omega) counts full blank
  exact task_geometry_of_publication a _ start cap total cube sorted r.markers r.ranks ext

/-- At each tape's genuine native report return, the geometry columns,
descriptor inverse and report extent publication give the exact task source
certificate used by the subsequent fragment and task builder. -/
theorem reportReturn_task_geometry_owned
    (alloc : ReportAllocation a.before a.after banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (tape : ReportTape cs)
    (start : frame+112 ≤ fresh) (cap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w)
    (sorted : a.p.sorted=ctl+37+descriptorColumn)
    (ranks : (dir).MarkerBounds a.cube.cells (readings m))
    (frameAt : l.frame=frame) (bank : banks.bankStart=a.cube.cellBank)
    (stride : banks.stride=a.cube.cellStride)
    (counts : ∀ r∈cs, readings m (offsets+2*a.cube.cables+r.number)=r.supplied)
    (team : ℕ) (roster : ∀ c<a.cube.cells, readings m (a.cube.hostDirectory+2*c)=team → ∃ r∈cs,r.number=c) :
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame offsets ctl (readings (reportReturnEquiv seed mac reg tape).val.2.2) (some team) := by
  have low : frame+112 ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have endGeom : origin+outputs ≤ a.cube.header.header := by
    rw [cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense]; omega
  have hBank := a.open_table_order.1
  have ends : frame+112 ≤ offsets ∧ offsets+2*a.cube.cables+a.cube.cells ≤ ctl ∧
      ctl+37+descriptorColumn+2*a.p.padded ≤ origin+outputs := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at total ⊢
    omega
  have r := alloc.reportReturn_markerBounds seed mac reg tape dir ranks le_rfl
    (by change l.frame+35 < a.p.sorted+a.p.padded; omega)
    (by change a.p.sorted+2*a.p.padded ≤ banks.bankStart; omega)
  obtain ⟨_,_,_,_,_,_,power,powers,group,owner,pairs,hosts,_⟩ := a.cube.group_order
  have first := a.cube.group_order.1
  have hostEnd := a.open_table_order.2.1
  have ext := reportReturnEquiv_owned_extents alloc seed mac reg tape offsets team stride (by omega) (by omega)
    (by omega) (by omega) counts roster
  exact task_geometry_of_publication_at a _ (some team) start cap total cube sorted r.markers r.ranks ext

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveFinishReports.lean
section

/-! # The joint native fiber of report choices and the common subtotal field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse FiniteDiagonal.CellTrace

variable {l : ReportLayout} {w order : ℕ}

/-- A successful signed private call on the physically delivered report has
unit integer weight. The proof uses the actual count-and-use checker on the
original private/core wire assignment. -/
theorem AssignedCell.return_weight_one (s : AssignedCell l) (h : s.Passing w order)
    (stream : ℕ → Bool) (offset : ℕ) (t : List Bool × Bool)
    (ret : s.Returns w order (s.report.withTape stream offset) t) :
    s.augmented.weight (lookup (s.pre++(s.report.withTape stream offset).bits)) = 1 := by
  let r := s.report.withTape stream offset
  obtain ⟨_,outcome⟩ := s.native w order h
  have spell := ((outcome stream offset t).mp ret).1
  have len : s.pre.length=s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
  have weights := checked_report_weight r s.initial s.pre s.bundles s.observations h.unsigned (len ▸ h.layout)
    (h.seen r.bits) h.core (by simpa only [r,ReportCell.withTape,tapeBundles_useCount] using h.uses) h.range h.fit
  dsimp only at weights
  rw [len] at weights
  exact weights.trans (ite_eq_left spell)

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.PositiveClaimCandidate

open VPVNP.BurstRAM TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalTallyCellReports CellSparse
open scoped Classical

variable {axes box lanes selectors symbols w T n reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}
    (X : PositiveClaimCandidate id gen n w p)

/-- Source-level identification of one canonical prepared cell with its native
checker. The original private digits, delivered data and report bits are all
compared with the genuine positive prefix's bank. -/
structure CellSource (X : PositiveClaimCandidate id gen n w p)
    (c : (X.joined X.canonical (X.candidate X.canonical).1).Cell) where
  /-- Public dimensions and addresses of the original cell report. -/
  layout : ReportLayout
  /-- The directory and original core assignment before reports. -/
  assigned : AssignedCell layout
  /-- The native count-and-use choice stream. -/
  stream : ℕ → Bool
  /-- The cursor at this cell in its team’s report stream. -/
  offset : ℕ
  /-- The native auxiliary choice tape and terminal sign. -/
  residual : List Bool × Bool
  passing : assigned.Passing w n
  returned : assigned.Returns w n (assigned.report.withTape stream offset) residual
  directory : ((X.joined X.canonical (X.candidate X.canonical).1).cells c).directory=assigned.augmented
  privateBits : List.ofFn ((X.candidate X.canonical).2 c)=List.ofFn assigned.assignment
  external : ((X.joined X.canonical (X.candidate X.canonical).1).cells c).external=
    assigned.boundary++(assigned.report.withTape stream offset).bits

/-- The canonical private weight follows from the actual passing cell packets.
Neither a nonzero subtotal result nor any field value is assumed. -/
theorem canonicalCellWeight_one (sources : ∀ c, CellSource X c) : X.canonicalCellWeight = 1 := by
  apply Finset.prod_eq_one
  intro c _
  let H := sources c
  rw [H.directory,H.privateBits,H.external,← List.append_assoc]
  exact H.assigned.return_weight_one H.passing H.stream H.offset H.residual H.returned

variable {Source : Type*} (layout : Source → Fin T → ReportLayout)
    (ss : ∀ a u, List (AssignedCell (layout a u)))
    (pass : ∀ a u v, v ∈ ss a u → v.Passing w n)
    (candidate : ∀ a, ((u : Fin T) → ReportChoice w n (ss a u)) → PositiveClaimCandidate id gen n w p)
    (source : ∀ a z c, CellSource (candidate a z) c)

/-- At fixed routed, original private data, eliminate the actual report
assignments and residual choices of every team together with the shared claim.
The inverse reconstructs the one canonical family of true positive histories. -/
noncomputable def reportClaimEquiv :
    (Σ a : Source, Σ z : (u : Fin T) → ReportChoice w n (ss a u),
      {raw : Fin (T*dim*width) → Bool // let X := candidate a z
        positivePass (X.team raw) (X.joined raw) (X.candidate raw)}) ≃ Source := by
  let reports (a : Source) := fun u : Fin T => (reportChoice_unique (ss a u) (pass a u)).choose
  have ok (a : Source) (z : (u : Fin T) → ReportChoice w n (ss a u)) : (candidate a z).canonicalCellWeight ≠ 0 := by
    rw [(candidate a z).canonicalCellWeight_one (source a z)]
    decide
  refine { toFun := Sigma.fst
           invFun := fun a => ⟨a,reports a,(candidate a (reports a)).canonical,
             ((candidate a (reports a)).pass_iff (ok a _) _).mpr rfl⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  rintro ⟨a,z,raw,h⟩
  have same : z=reports a := funext fun u => (reportChoice_unique (ss a u) (pass a u)).choose_spec.2.2 (z u)
  subst z
  apply congrArg (Sigma.mk a)
  apply congrArg (Sigma.mk (reports a))
  exact Subtype.ext (((candidate a (reports a)).pass_iff (ok a _) _).mp h).symm

end RoutingISA.Evaluator.PositiveClaimCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveReportClaimFiber.lean
section

/-! # The simultaneous report and subtotal fiber on all unscreened native assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

variable {T w n : ℕ} {layout : Fin T → ReportLayout}

/-- Every count digit and use flag on the original frozen per-team rows,
with arbitrary proposed values. -/
abbrev NativeReports (ss : ∀ u, List (AssignedCell (layout u))) :=
  (u : Fin T) → ReportAssignments ((ss u).map AssignedCell.report)

/-- The one report family realized by the true fixed core's native returns. -/
noncomputable def canonicalReports (ss : ∀ u, List (AssignedCell (layout u)))
    (ok : ∀ u s, s ∈ ss u → s.Passing w n) : NativeReports ss :=
  fun u => (reportChoice_unique (ss u) (ok u)).choose.val.1

/-- This is an iff on arbitrary physical report data. It includes all cells,
including teams without any owned rows. -/
theorem nativeReports_iff (ss : ∀ u, List (AssignedCell (layout u)))
    (ok : ∀ u s, s ∈ ss u → s.Passing w n) (r : NativeReports ss) :
    (∀ u, ∃ ts, BatchReturns w n (ss u) (r u).val ts) ↔ r=canonicalReports ss ok := by
  constructor
  · intro returned
    funext u
    obtain ⟨ts,ret⟩ := returned u
    let z : ReportChoice w n (ss u) := ⟨(r u,ts),ret⟩
    exact congrArg (fun x : ReportChoice w n (ss u) => x.val.1)
      ((reportChoice_unique (ss u) (ok u)).choose_spec.2.2 z)
  · rintro rfl u
    let z := (reportChoice_unique (ss u) (ok u)).choose
    exact ⟨z.val.2,z.property⟩

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalTallyCellReports
open scoped BigOperators Classical

variable {axes box lanes selectors symbols T n w reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}

/-- Fixed public routing and one original private core, with all its physically
possible report and shared-claim bits. Native arithmetic receipts are required
only after the actual private checker accepts the reports. -/
structure NativeReportCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (p : PositiveFields reserve axes groups cap T dim width) where
  /-- The fixed native report layout at each team. -/
  layout : Fin T → ReportLayout
  /-- Original checked cells in native row order. -/
  assigned : ∀ u, List (AssignedCell (layout u))
  core : ∀ u s, s ∈ assigned u → s.Passing w n
  /-- Natural subtotals counted by the present physical owners. -/
  rows : Fin T → Fin dim → ℕ
  /-- The genuine positive machine at the proposed report and claim. -/
  team : NativeReports assigned → (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- The actual global cell enumeration at those native prefixes. -/
  joined : ∀ r raw (a : (u : Fin T) → (team r raw u).Prefix),
    JoinedCells (fun u => (team r raw u).pub) (fun u => (team r raw u).postMemory) (fun u => (team r raw u).generated) a
  /-- Each team’s native preparation and the physical private choices. -/
  candidate : ∀ r raw, PositiveAssignment (team r raw) (joined r raw)
  /-- The genuine input bits at all the addressed private cells. -/
  image : ∀ r raw, (joined r raw (candidate r raw).1).ReportImage (candidate r raw).2 assigned r
  /-- Native selected operands at the accepted report bytes and arbitrary claim. -/
  input : ∀ raw u, let r := canonicalReports assigned core
    let S := team r raw u
    let a := (candidate r raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

namespace NativeReportCandidate

variable (X : NativeReportCandidate id gen n w p)

/-- Specialize the native claim check to the actual passing report producer.
The private and public state are those from the same physical prefix. -/
noncomputable def atReports : PositiveClaimCandidate id gen n w p where
  rows := X.rows
  team := X.team (canonicalReports X.assigned X.core)
  joined := X.joined (canonicalReports X.assigned X.core)
  candidate := X.candidate (canonicalReports X.assigned X.core)
  input := X.input
  widthFit := X.widthFit
  rowFit := X.rowFit
  sumFit := X.sumFit

/-- The exact predicate used in the positive sum, on all raw report and
subtotal proposals, accepts precisely the two prescribed physical fields. -/
theorem pass_iff (r : NativeReports X.assigned) (raw : Fin (T*dim*width) → Bool) :
    positivePass (X.team r raw) (X.joined r raw) (X.candidate r raw) ↔
      r=canonicalReports X.assigned X.core ∧ raw=PositiveFields.canonicalSubtotals width X.rows := by
  have cells := ((X.joined r raw (X.candidate r raw).1).privateWeight_reports
    (X.candidate r raw).2 X.assigned r (X.image r raw) X.core).trans (nativeReports_iff X.assigned X.core r)
  constructor
  · rintro ⟨privateOK,tallies⟩
    have same := cells.mp privateOK
    subst r
    exact ⟨rfl,(X.atReports.tallyReturns_iff raw).mp tallies⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨cells.mpr rfl,(X.atReports.tallyReturns_iff _).mpr rfl⟩

/-- The true unscreened dependent sigma, filtered only by the original
native positive predicate, has exactly one element per routed passing
original private candidate. The inverse emits the actual native reports and
the physical owner rows' subtotal bits. -/
noncomputable def sourceEquiv {Source : Type*} (A : Source → NativeReportCandidate id gen n w p) :
    (Σ a : Source, Σ r : NativeReports (A a).assigned, {raw : Fin (T*dim*width) → Bool //
      positivePass ((A a).team r raw) ((A a).joined r raw) ((A a).candidate r raw)}) ≃ Source where
  toFun := Sigma.fst
  invFun a := ⟨a,canonicalReports (A a).assigned (A a).core,PositiveFields.canonicalSubtotals width (A a).rows,
    ((A a).pass_iff _ _).mpr ⟨rfl,rfl⟩⟩
  left_inv := by
    rintro ⟨a,r,raw,accepted⟩
    obtain ⟨rfl,rfl⟩ := ((A a).pass_iff r raw).mp accepted
    rfl
  right_inv _ := rfl

end NativeReportCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveCoreReports.lean
section

/-! # Report and subtotal choices before any original core is screened -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalTallyCellReports
open scoped BigOperators Classical

variable {axes box lanes selectors symbols T n w reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}

/-- Real preparation states and private input vectors of an arbitrary original
candidate, prior to checking the source's native guards. -/
structure UncheckedCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (T dim width : ℕ) where
  /-- Report layout at each current owner. -/
  layout : Fin T → ReportLayout
  /-- Physical cell directories and original raw input bits in report order. -/
  assigned : ∀ u, List (AssignedCell (layout u))
  /-- Native positive team at the proposed fields. -/
  team : NativeReports assigned → (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- Native directories grouped under their real owners. -/
  joined : ∀ r raw (a : (u : Fin T) → (team r raw u).Prefix),
    JoinedCells (fun u => (team r raw u).pub) (fun u => (team r raw u).postMemory) (fun u => (team r raw u).generated) a
  /-- Actual pre-dispatch register state, full RAM and all original private bits. -/
  candidate : ∀ r raw, PositiveAssignment (team r raw) (joined r raw)
  /-- Addressed native reports read by every owned cell at every proposed field. -/
  image : ∀ r raw, (joined r raw (candidate r raw).1).ReportImage (candidate r raw).2 assigned r

namespace UncheckedCandidate

variable (X : UncheckedCandidate id gen n w T dim width)

/-- Data obtained from a successful original guard. The arithmetic allocator
starts only on its native report image. Its receipt comes from the genuine
selected-ID program on that post-builder state. -/
structure Completion (X : UncheckedCandidate id gen n w T dim width) (p : PositiveFields reserve axes groups cap T dim width) where
  core : ∀ u s, s ∈ X.assigned u → s.Passing w n
  /-- The original physical owners' parameter and scalar counts. -/
  rows : Fin T → Fin dim → ℕ
  /-- Selected native operands of the same guarded original source. -/
  input : ∀ raw u, let r := canonicalReports X.assigned core
    let S := X.team r raw u
    let a := (X.candidate r raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

/-- Install the checked reports and physical row counts on the original
machine and the very same pre-dispatch bank. -/
def completed (h : X.Completion p) : NativeReportCandidate id gen n w p :=
  ⟨X.layout,X.assigned,h.core,h.rows,X.team,X.joined,X.candidate,X.image,h.input,h.widthFit,h.rowFit,h.sumFit⟩

/-- Eliminate the report and shared subtotal fields across *all* proposed
original source cores. Only the actual positive predicate occurs on the
physical side. The completed evaluator is used just on surviving cores. -/
noncomputable def guardedSourceEquiv {Source : Type*} (A : Source → UncheckedCandidate id gen n w T dim width)
    (fields : Source → PositiveFields reserve axes groups cap T dim width) (guard : Source → Prop)
    (read : ∀ a r raw, ((A a).joined r raw ((A a).candidate r raw).1).privateWeight ((A a).candidate r raw).2 ≠ 0 → guard a)
    (close : ∀ a,guard a → (A a).Completion (fields a)) :
    (Σ a : Source, Σ r : NativeReports (A a).assigned, {raw : Fin (T*dim*width) → Bool //
      positivePass ((A a).team r raw) ((A a).joined r raw) ((A a).candidate r raw)}) ≃ {a : Source // guard a} := by
  let checked (u : {a : Source // guard a}) := (A u.val).completed (close u.val u.property)
  let includeGuard : (Σ a : Source, Σ r : NativeReports (A a).assigned, {raw : Fin (T*dim*width) → Bool //
      positivePass ((A a).team r raw) ((A a).joined r raw) ((A a).candidate r raw)}) ≃
      (Σ u : {a : Source // guard a}, Σ r : NativeReports (checked u).assigned, {raw : Fin (T*dim*width) → Bool //
        positivePass ((checked u).team r raw) ((checked u).joined r raw) ((checked u).candidate r raw)}) :=
    { toFun := fun ⟨a,r,b,h⟩ => ⟨⟨a,read a r b h.1⟩,r,b,h⟩
      invFun := fun ⟨u,r,b,h⟩ => ⟨u.val,r,b,h⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine includeGuard.trans {
    toFun := Sigma.fst
    invFun := fun u => ⟨u,canonicalReports (checked u).assigned (checked u).core,
      PositiveFields.canonicalSubtotals width (checked u).rows,((checked u).pass_iff _ _).mpr ⟨rfl,rfl⟩⟩
    left_inv := ?_
    right_inv := fun _ => rfl }
  rintro ⟨u,r,raw,h⟩
  obtain ⟨rfl,rfl⟩ := ((checked u).pass_iff r raw).mp h
  rfl

end UncheckedCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPreparedCandidate.lean
section

/-! # Installing the original native prefix and private bits in the report and claim checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction ProcessorSlots CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical

variable {R n w dim width axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist : Type} {Route : Hist → Type} {Bank : Hist → Type} {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
local_atom "Claim" => (Fin ((R+1)*dim*width) → Bool)
variable (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report,
      (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)
    (i : Raw) (q : Hist) (v : Route q × Bank q) {layout : Fin (R+1) → ReportLayout}
    (assigned : ∀ u,List (AssignedCell (layout u))) (rmap : Report i q v.1 ≃ NativeReports assigned)

local notation3 (prettyPrint := false) "fields(" rr "," cc ")" =>
  (⟨i,q,v.1,cc,rmap.symm rr⟩ : PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report)
local notation3 (prettyPrint := false) "prefix(" rr "," cc ")" => prep.symm fields(rr,cc)

/-- At every report and shared subtotal proposal, the genuine call row reads
the corresponding registered bits from the restored native private bank. -/
abbrev PreparedReportImage :=
  ∀ (rr : NativeReports assigned) (cc : Fin ((R+1)*dim*width) → Bool),
    (J (prefix(rr,cc)).1 (prefix(rr,cc)).2).ReportImage ((banks fields(rr,cc)).symm v.2) assigned rr

/-- The unchecked candidate uses the actual shared exterior, each physical
team's original full return, and that prefix's addressed private core. -/
noncomputable def preparedUnchecked (image : PreparedReportImage S J prep banks i q v assigned rmap) :
    UncheckedCandidate id gen n w (R+1) dim width where
  layout := layout
  assigned := assigned
  team rr cc := S (prefix(rr,cc)).1
  joined rr cc := J (prefix(rr,cc)).1
  candidate rr cc := sourceCandidate S J prep banks i q v (rmap.symm rr) cc
  image := image

/-- The renaming of true owned report rows preserves the complete original
positive predicate on each proposal. No returning finish or report values
are assumed in this transport. -/
noncomputable def preparedReportsEquiv (image : PreparedReportImage S J prep banks i q v assigned rmap) :
    let A := preparedUnchecked S J prep banks i q v assigned rmap image
    (Σ r : Report i q v.1, {c : Claim // sourcePass S J prep banks i q v r c}) ≃
      Σ rr : NativeReports assigned, {c : Claim // positivePass (A.team rr c) (A.joined rr c) (A.candidate rr c)} :=
  Equiv.sigmaCongrLeft' (β:=fun r => {c : Claim // sourcePass S J prep banks i q v r c}) rmap

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveCoreReadback.lean
section

/-! # Exact readback on the genuine native memory of an initially unchecked assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.UncheckedCandidate

open VPVNP.BurstRAM TeamContraction.JointHeader DiagonalTallyCellReports CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalResidueRAM
open scoped BigOperators Classical

variable {axes box lanes selectors symbols T n w reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}
    (X : UncheckedCandidate id gen n w T dim width) (H : X.Completion p)
    (r : NativeReports X.assigned) (raw : Fin (T*dim*width) → Bool)
    (ok : positivePass (X.team r raw) (X.joined r raw) (X.candidate r raw))

include H ok in
/-- On a physically accepted term each true private validator has positive
sign. In particular the integer factor of the joint private sum is exactly
one even if the subsequent lead coefficient is zero. -/
theorem Completion.privateWeight_one :
    (X.joined r raw (X.candidate r raw).1).privateWeight (X.candidate r raw).2=1 := by
  apply JoinedCells.privateWeight_one _ _ _ ok.1
  intro c
  let image := X.image r raw
  obtain ⟨⟨u,i⟩,rfl⟩ := image.number.surjective c
  rw [image.directory u i]
  exact (H.core u ((X.assigned u).get i) (List.get_mem _ _)).unsigned

/-- The actual `PositiveTeam.finish` on an arbitrary returning original
assignment has written the true source sums at its selected output address. -/
theorem Completion.finish_output (u : Fin T) (c : Fin dim) (j : ℕ) (hj : j<w) :
    let input := H.input raw u
    ((X.team r raw u).finish ((X.candidate r raw).1 u) (ok.2 u)).val.2.2
      (input.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) = word w (((∑ t,H.rows t c).testBit j).toNat) := by
  have same := (((X.completed H).pass_iff r raw).mp ok).1
  subst r
  exact (X.completed H).atReports.finish_output raw ok u c j hj

/-- Read the same physical bank in the typed tally order used by the true
lead reader. Physical owner rows need only agree with the original tally
after summation over their owners. -/
theorem Completion.tally_readback {parameters scalars B : ℕ}
    (tally : Diagonal.Tally (Fin T) (Fin parameters) (Fin scalars) B)
    (index : Fin (parameters+scalars) ≃ Fin dim) (ordered : ∀ i,(index i).val=i.val)
    (totals : ℕ) (u : Fin T) (base : (H.input raw u).post.localBase+dim+T*dim+dim+dim+1=totals)
    (original : ∀ c, ∑ t,H.rows t (index c)=∑ t,DiagonalTallyRAM.tallyRow tally t c)
    (c : Fin (parameters+scalars)) (j : ℕ) (hj : j<w) :
    ((X.team r raw u).finish ((X.candidate r raw).1 u) (ok.2 u)).val.2.2 (totals+(c.val*w+j)) =
      word w (((∑ t,DiagonalTallyRAM.tallyRow tally t c).testBit j).toNat) := by
  have h := Completion.finish_output X H r raw ok u (index c) j hj
  simpa only [base,ordered,original] using h

end RoutingISA.Evaluator.UncheckedCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAcceptedGuardedCores.lean
section

/-! # Recovering the guarded original core from an entire positive execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction ProcessorSlots TeamContraction.JointHeader DiagonalTallyCellReports
open CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s dim width : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist : Type} {Route : Hist → Type} {Bank : Hist → Type} {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report,
      (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)

local_atom "Claim" => Fin ((R+1)*dim*width) → Bool

/-- The physical report-row numbering and observed cell bank for an arbitrary
proposed original core, before screening the reports or the subtotal word. -/
structure PreparedCellRows (i : Raw) (q : Hist) (v : Route q × Bank q) where
  /-- Layout at the team that actually receives the cell. -/
  layout : Fin (R+1) → ReportLayout
  /-- Ordered cell directory of each receiving team. -/
  cells : ∀ u, List (AssignedCell (layout u))
  /-- Physical report digits in the order of these cell rows. -/
  order : Report i q v.1 ≃ NativeReports cells
  /-- On every proposal the same pre-call RAM and private bits supply these rows. -/
  read : PreparedReportImage S J prep banks i q v cells order

section
variable {S J prep banks} {i : Raw} {q : Hist} {v : Route q × Bank q}

/-- The unchecked native execution built from this addressed report directory. -/
noncomputable abbrev PreparedCellRows.candidate (P : PreparedCellRows S J prep banks i q v) :=
  preparedUnchecked S J prep banks i q v P.cells P.order P.read

end

variable (rows : ∀ i q v, PreparedCellRows S J prep banks i q v)

variable {reserve groups cap : ℕ}
    (header : Raw → (q : Hist) → Route q × Bank q → PositiveFields reserve axes groups cap (R+1) dim width)
    (guard : Raw → (q : Hist) → Route q × Bank q → Prop)
    (sound : ∀ i q v r c, let A := (rows i q v).candidate
      (A.joined r c (A.candidate r c).1).privateWeight (A.candidate r c).2 ≠ 0 → guard i q v)
    (complete : ∀ i q v, guard i q v → ((rows i q v).candidate).Completion (header i q v))

/-- Decode the actual shared exterior and all native histories, transport the original
private banks, then check every proposed report and every subtotal. The resulting
fiber retains each guarded original core exactly once, including cores whose
later residue entry evaluates to zero. -/
noncomputable def acceptedGuardedEquiv :
    AcceptedExterior S J ≃ (Σ i : Raw, Σ q : Hist, {v : Route q × Bank q // guard i q v}) := by
  refine (acceptedPrefixBankEquiv S J prep banks).trans (Equiv.sigmaCongrRight fun i =>
    Equiv.sigmaCongrRight fun q => ?_)
  let proposals := Equiv.sigmaCongrRight fun v : Route q × Bank q =>
    preparedReportsEquiv S J prep banks i q v (rows i q v).cells (rows i q v).order (rows i q v).read
  exact proposals.trans (UncheckedCandidate.guardedSourceEquiv (fun v => (rows i q v).candidate)
    (header i q) (guard i q) (sound i q) (complete i q))

include sound complete in
/-- The raw pin, history, source route and original private bank are the ones obtained
before the guessed checks; eliminating reports changes none of these coordinates. -/
theorem acceptedGuardedEquiv_read (a : AcceptedExterior S J) :
    let old := acceptedPrefixBankEquiv S J prep banks a
    let decoded := acceptedGuardedEquiv S J prep banks rows header guard sound complete a
    (⟨decoded.1,decoded.2.1,decoded.2.2.val⟩ : Σ _ : Raw, Σ q : Hist, Route q × Bank q) =
      ⟨old.1,old.2.1,old.2.2.1⟩ := rfl


/-- Reconstruct the full physical positive assignment for a guarded source.
This emits the actual canonical report digits and the row subtotals checked
by each team at its own finishing addresses. -/
noncomputable def restoreGuarded (i : Raw) (q : Hist) (v : Route q × Bank q) (hv : guard i q v) :
    AcceptedExterior S J := by
  let A := (rows i q v).candidate
  let H := complete i q v hv
  let rr := canonicalReports A.assigned H.core
  let c := PositiveFields.canonicalSubtotals width H.rows
  let fields : PreparedFields Raw Hist Claim Route Report := ⟨i,q,v.1,c,(rows i q v).order.symm rr⟩
  exact ⟨(prep.symm fields).1,⟨A.candidate rr c,
    ((A.completed H).pass_iff rr c).mpr ⟨rfl,rfl⟩⟩⟩

/-- The inverse inserts the original private bank into the jointly prepared
prefix. In particular all later reads are from the very same execution that
appears in the integer sum. -/
theorem acceptedGuardedEquiv_symm (i : Raw) (q : Hist) (v : Route q × Bank q) (hv : guard i q v) :
    (acceptedGuardedEquiv S J prep banks rows header guard sound complete).symm ⟨i,q,v,hv⟩ =
      restoreGuarded S J prep banks rows header guard complete i q v hv := rfl

include sound complete in
/-- On a complete accepted execution the product of the signed private
validator returns is one, even when the lead residue computation vanishes. -/
theorem acceptedGuarded_privateWeight (a : AcceptedExterior S J) :
    (J a.1 a.2.val.1).privateWeight a.2.val.2 = 1 := by
  obtain ⟨⟨i,q,v,hv⟩,rfl⟩ := (acceptedGuardedEquiv S J prep banks rows header guard sound complete).symm.surjective a
  rw [acceptedGuardedEquiv_symm]
  let A := (rows i q v).candidate
  let H := complete i q v hv
  let rr := canonicalReports A.assigned H.core
  let c := PositiveFields.canonicalSubtotals width H.rows
  exact UncheckedCandidate.Completion.privateWeight_one A H rr c (((A.completed H).pass_iff rr c).mpr ⟨rfl,rfl⟩)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPreparedOwnedReportRows.lean
section

/-! # Report rows on the private bank of the decoded owned dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PreparedOwned

open TeamContraction TeamContraction.ProcessorSlots CellDispatch CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical

variable {R n w axes b h K s dim digits : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist : Type} {Route : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report)
    (cells : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (cells q) → Fin (R+1))
    (base : PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report) u,
      let z := prep.symm f
      OwnerTable (S z.1 u).pub ((S z.1 u).postMemory (z.2 u)) ⟨u.val,base f u,cells f.2.1⟩
        (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)))
    (size : ∀ q, Fin (cells q) → ℕ)
    (width : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report) (c : Fin (cells f.2.1)),
      let z := prep.symm f
      let u := owner f.2.1 f.2.2.1 c
      (((S z.1 u).generated (z.2 u)).cell c.val).privateWires=size f.2.1 c)

local_atom "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report
local_atom "J₀" => join S prep cells owner base table
local_atom "B₀" => bank S prep cells owner base table size width
local notation3 (prettyPrint := false) "J(" f ")" => observed S prep cells owner base table f

variable (i : Raw) (q : Hist) (v : Route q × ((c : Fin (cells q)) → Fin (size q c) → Bool))
    (layout : Fin (R+1) → ReportLayout) (ss : ∀ u,List (AssignedCell (layout u)))
    (order : Report i q v.1 ≃ NativeReports ss)

/-- Install a received source directory on the public join, using the actual
owner-dispatched sparse call at each report and subtotal proposal. -/
noncomputable def cellRows
    (observedRows : ∀ (rr : NativeReports ss) (cc : Fin ((R+1)*dim*digits) → Bool),
      let f : Fields := ⟨i,q,v.1,cc,order.symm rr⟩
      (J(f)).ReportImage (((J(f)).bankEquiv (Equiv.refl _) (size q) (width f)).symm v.2) ss rr) :
    PreparedCellRows (Bank := fun z => (c : Fin (cells z)) → Fin (size z c) → Bool) S J₀ prep B₀ i q v where
  layout := layout
  cells := ss
  order := order
  read rr cc := reportImage S prep cells owner base table size width ⟨i,q,v.1,cc,order.symm rr⟩ v.2 ss rr (observedRows rr cc)

end RoutingISA.Evaluator.PreparedOwned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPreparedColumnFiber.lean
section

/-! # The live column on the original exterior and the decoded guarded paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots TeamContraction.JointHeader
open RoutingISA RoutingISA.Evaluator CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {F : Type} [Field F] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity F D m}
    {aux : ι → F} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField G aux q k s ord} {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin exp : ℕ} (reader : ChosenReader chart (R+1) r mult tally w pin)

local_atom "pdim" => pairedTableParameters (k+1) s
local_atom "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin pdim) (chart.pinRadius (R+1) r)

variable {axes box lanes sel sym n dim width : ℕ} {id : TableEntry axes box lanes sel sym → ℕ} {gen : Fragment IO}
    {X Hist : Type} [Fintype X] [Fintype Hist] {Route : Hist → Type} {Bank : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
    (prep : JointBeforeCells S ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*dim*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*dim*width) → Bool) Route Report, (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)
    (rows : ∀ i z v, PreparedCellRows S J prep banks i z v)

variable {reserve groups cap : ℕ}
    (header : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → PositiveFields reserve axes groups cap (R+1) dim width)
    (guard : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → Prop)
    (sound : ∀ i z v rr c, let A := (rows i z v).candidate
      (A.joined rr c (A.candidate rr c).1).privateWeight (A.candidate rr c).2 ≠ 0 → guard i z v)
    (complete : ∀ i z v, guard i z v → ((rows i z v).candidate).Completion (header i z v))
    {Term : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Hist → Type}
    [∀ i z, Fintype (Term i z)]
    (decode : ∀ i z, {v : Route z × Bank z // guard i z v} ≃ Term i z)
    (assigned : ∀ i, (Σ z, Term i z) → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)

local notation3 (prettyPrint := false) "restored(" i "," z "," v "," hv ")" =>
  restoreGuarded S J prep banks rows header guard complete i z v hv

set_option maxHeartbeats 1200000 in
/-- Combine the actual supported execution, its physical report checks and
the original per-history path decoders. Readback is needed only on canonical
inverse paths. The result handles every complete execution, including every
zero-valued matrix entry, with the original team numbers and reader input. -/
noncomputable def NativeColumnFiber.ofPrepared (j : Idx)
    (teamAt : ∀ i z v (hv : guard i z v) u, let a := restored(i,z,v,hv)
      ((S a.1 u).finish (a.2.val.1 u) (a.2.property.2 u)).val.2.2 ((S a.1 u).pub 0).val = u.val)
    (imageAt : ∀ i z v (hv : guard i z v), let a := restored(i,z,v,hv)
      let term := assigned i ⟨z,decode i z ⟨v,hv⟩⟩
      ReaderImage reader (S a.1 0).pub ((S a.1 0).finish (a.2.val.1 0) (a.2.property.2 0)).val.2.2 i
        ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j) term.exponents (fun l => ∑ u,term.counts u l)) :
    NativeColumnFiber reader S J (fun i => Σ z, Term i z) assigned j := by
  let accepted := acceptedGuardedEquiv S J prep banks rows header guard sound complete
  let term := Equiv.sigmaCongrRight fun i => Equiv.sigmaCongrRight (decode i)
  refine ⟨accepted.trans term,acceptedGuarded_privateWeight S J prep banks rows header guard sound complete,?_,?_⟩
  · intro a u
    let z := accepted a
    have back : accepted.symm z=a := accepted.symm_apply_apply a
    rw [←back]
    exact teamAt z.1 z.2.1 z.2.2.val z.2.2.property u
  · intro a
    let z := accepted a
    let t := assigned z.1 ⟨z.2.1,decode z.1 z.2.1 z.2.2⟩
    let goal (a' : AcceptedExterior S J) := ReaderImage reader (S a'.1 0).pub
      ((S a'.1 0).finish (a'.2.val.1 0) (a'.2.property.2 0)).val.2.2 z.1
      ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u,t.counts u l)
    change goal a
    exact Eq.mp (congrArg goal (accepted.symm_apply_apply a)) (imageAt z.1 z.2.1 z.2.2.val z.2.2.property)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCompletedReader.lean
section

/-! # Native team and reader readback on the accepted report candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.UncheckedCandidate

open VPVNP.BurstRAM TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube DiagonalTallyCellReports

variable {axes box lanes selectors symbols teams n w reserve groups cap dim digits : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {fields : PositiveFields reserve axes groups cap teams dim digits}
    (X : UncheckedCandidate id gen n w teams dim digits) (H : X.Completion fields)
    (reports : NativeReports X.assigned) (raw : Fin (teams*dim*digits) → Bool)
    (ok : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
    (u : Fin teams)
local_atom "canonical" => canonicalReports X.assigned H.core
local_atom "S₀" => X.team canonical raw u
local_atom "p₀" => (X.candidate canonical raw).1 u

/-- The operand ledger and shared low-address placement for a guarded
source at one team. The projected ledger is the one constructed from its
real selected rows, including choices whose later matrix entry vanishes. -/
structure Completion.Protected (X : UncheckedCandidate id gen n w teams dim digits)
    (H : X.Completion fields) (raw : Fin (teams*dim*digits) → Bool) (u : Fin teams)
    (l : SignedTaskArena.Layout) (A : StartupArena) : Prop where
  post : (H.input raw u).post = l.after
  retained : ∀ j<l.after.start, j≠((X.team (canonicalReports X.assigned H.core) raw u).pub 0).val+35 →
    (H.input raw u).selected j=((X.candidate (canonicalReports X.assigned H.core) raw).1 u).2.val.2.2 j
  frame : ((X.team (canonicalReports X.assigned H.core) raw u).pub 0).val = A.frame
  placement : A.next ≤ l.cube.header.header

/-- The branch selector retained the actual numbered team on any passing
candidate. The local call directory is read on this very execution. -/
theorem Completion.teamAt (l : SignedTaskArena.Layout) (A : StartupArena)
    (kept : H.Protected X raw u l A) :
    (((X.team reports raw u).finish ((X.candidate reports raw).1 u) (ok.2 u)).val.2.2
      ((X.team reports raw u).pub 0).val).val=u.val := by
  have eq := (((X.completed H).pass_iff reports raw).mp ok).1
  subst reports
  exact (S₀).teamOfFinishReceipt p₀ (ok.2 u) l A (H.input raw u) kept.post kept.retained kept.frame
    kept.placement ((X.joined canonical raw (X.candidate canonical raw).1).teamAt u)

end RoutingISA.Evaluator.UncheckedCandidate

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)
local_atom "par" => pairedTableParameters (k+1) s
local_atom "J" => G.Entry ⊕ ι
local_atom "query" => Board.Physical par pin w J
local_atom "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local_atom "bits" => (par+2)*pin
local_atom "dim" => par+Fintype.card J

variable {axes box lanes selectors symbols n sites time link inner length : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena)
    (W : Wiring T sites time ((pairedTableParameters (k+1) s+2)*pin) link inner length Edge)

/-- Physical chart inputs on the single selected lead-team execution. These
are local address and memory observations before subtotal verification. -/
structure ChosenReader.LeadPacketAt
    (S : PositiveTeam id gen n w) (p : S.Prefix) (row col : Fin bits → Bool) where
  /-- The complete extension of the installed reference packet. -/
  extension : Fin 81 → Word w
  /-- Address of the reference pin array. -/
  star : ℕ
  /-- The shared exterior words of the positive branch. -/
  exterior : Exterior T sites link → Bool
  /-- The actual destination and sources of the shared-header copy. -/
  frame : BroadcastFrame
  /-- Offset of the copied entry stripe in each literal. -/
  offset : ℕ
  /-- Number of advice bits available to the public copy. -/
  copied : ℕ
  /-- The full chronological header carried by the boot. -/
  header : List Bool
  boot : let start := l.entry w (Fintype.card query) (Fintype.card guess) reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    BootHeaderState (W.processorFields 0 col exterior A.ibase A.hbase star) frame ⟨offset,copied,A.dense⟩
      packet S.pub header S.bank S.memory
  tape : (S.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row
  operand : S.pub 20=word w (l.entry w (Fintype.card query) (Fintype.card guess) reader.gates)
  stride : (W.pinLayout 0 A.ibase A.hbase star).stride<2^w
  extent : sites*(W.program.length+time)<2^w
  pins : bits ≤ sites*(W.program.length+time)
  loops : Pins.LoopFits w (W.pinLayout 0 A.ibase A.hbase star)
  separated : Pins.Separated (W.pinLayout 0 A.ibase A.hbase star)
  indexRoom : bits ≤ A.count
  packetRoom : (6+3*reader.gates+Fintype.card query)*w ≤ A.copied
  endRoom : l.endAddress w (Fintype.card query) (Fintype.card guess) reader.gates < 2^w
  kept : ReaderKept A (6+3*reader.gates+Fintype.card query) bits S.memory (S.pins p.1).val.2.2 p.2.val.2.2

variable {reserve groups cap digits B : ℕ}
  {fields : PositiveFields reserve axes groups cap (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits}
  (X : UncheckedCandidate id gen n w (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
  (H : X.Completion fields)
  (reports : NativeReports X.assigned)
  (raw : Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool)
  (ok : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
local_atom "canonical" => canonicalReports X.assigned H.core
local_atom "lead" => X.team canonical raw 0
local_atom "chosen" => (X.candidate canonical raw).1 0

/-- On a physically accepted candidate the guarded source uniquely fixes
the report bits and shared substotals. The native reader at its actual
finishing memory therefore sees the decoded path's original total powers
and scalar multiplicities. -/
noncomputable def readerAtCompletedCandidate
    (pdim : l.p.parameters=par) (gdim : Fintype.card J=l.p.report.gadgets) (teamCount : l.cube.teams=T+1)
    (row col : Fin bits → Bool) (tally : Tally (Fin (T+1)) (Fin par) J B)
    (protectedWords : H.Protected X raw 0 l A) (input : reader.LeadPacketAt l A W lead chosen row col)
    (columns : ∀ c, (∑ i,H.rows i c)=∑ i,DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) i c) :
    ReaderImage reader (X.team reports raw 0).pub
      ((X.team reports raw 0).finish ((X.candidate reports raw).1 0) (ok.2 0)).val.2.2 row col
      tally.exponents (fun x => ∑ a : Fin (T+1),tally.counts a x) := by
  obtain ⟨eq,claim⟩ := ((X.completed H).pass_iff reports raw).mp ok
  subst reports
  let start := l.entry w (Fintype.card query) (Fintype.card guess) reader.gates
  let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits input.extension
  have len : packet.entry.length=6+3*reader.gates+Fintype.card query := payload_length ..
  exact readerImageOfReceipt reader lead chosen (ok.2 0) l A pdim gdim teamCount (fields.withSubtotals raw)
    H.rows (H.input raw 0) protectedWords.post protectedWords.retained input.extension W input.star input.exterior row col
    input.frame input.offset input.copied input.header tally input.boot input.tape input.operand protectedWords.frame
    input.stride input.extent input.pins input.loops input.separated protectedWords.placement input.indexRoom
    (len ▸ input.packetRoom) input.endRoom (len ▸ input.kept) claim H.rowFit H.sumFit columns

/-- Physical inputs belonging to the exact canonical inverse of the report
check. Each local ledger retains the low fields of the same selected
processor; the lead packet carries its own true pin choice and advice. -/
structure ChosenReader.CompletedPacket (X : UncheckedCandidate id gen n w (T+1)
    (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
    (H : X.Completion fields) (row col : Fin bits → Bool) where
  /-- The local post-call task allocation used by each returning team. -/
  layout : Fin (T+1) → SignedTaskArena.Layout
  /-- The length allocation holding each team’s startup operands and pins. -/
  arena : Fin (T+1) → StartupArena
  protectedWords : ∀ t, H.Protected X (PositiveFields.canonicalSubtotals digits H.rows) t (layout t) (arena t)
  parameters : (layout 0).p.parameters=par
  gadgets : Fintype.card J=(layout 0).p.report.gadgets
  teams : (layout 0).cube.teams=T+1
  /-- The live pin and field-reader copy on the canonical lead execution. -/
  leadPacket : let reports := canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals digits H.rows
    reader.LeadPacketAt (layout 0) (arena 0) W (X.team reports claim 0)
      ((X.candidate reports claim).1 0) row col

end Diagonal

end BorderVNP
end Computability
end OAI

end
