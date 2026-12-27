-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeISALocalRowCleared
import OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan
import OAI.Computability.BorderVNP.CubeISARowAccumDecoder
import OAI.Computability.BorderVNP.CubeTeamRowCoverage
import OAI.Computability.BorderVNP.DiagonalTallyOperandRead
import OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm
import OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout
import OAI.Computability.BorderVNP.CubeScatterSharedStreams

-- OAI/Computability/BorderVNP/CubeISALocalRowRole.lean
section

/-! # Combining the genuine local initialization with the guarded role traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube OwnedRowSetup

/-- Words unaffected by a complete role tally. Its only mutable intervals
are the temporary subtotal and the consecutive descriptor and digit scratch. -/
def Protected (n h actual descriptor x : ℕ) : Prop :=
  (x < actual ∨ actual+(n+1) ≤ x) ∧ (x < descriptor ∨ descriptor+8+h ≤ x)

/-- A complete verified row restores all three caller cursors and the physically
recomputed row. All data outside its two temporary reservations survives. -/
structure Return {n : ℕ} (h actual descriptor : ℕ) (r : Reg → ℕ) (m : ℕ → ℕ)
    (values : Fin (n+1) → ℕ) (z : NatState) : Prop where
  vertex : z.reg 7 = r 7
  cursor : z.reg 22 = r 22
  bound : z.reg 23 = r 23
  row : ∀ j : Fin (n+1), z.mem (actual+j.val) = values j
  outside : ∀ x, Protected n h actual descriptor x → z.mem x = m x

private theorem keptTest {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {c : Code}
    {r : Bank w} {m : Memory w} {cost : ℕ} {ok : Prop} {P : NatState → Prop}
    (ret : TestRun pub mac c r m cost ok P) :
    TestRun pub mac c r m cost ok (fun z => P z ∧ ∀ k, c.keeps k = true → z.reg k = readings r k) :=
  ⟨fun good => withKeptRegs (ret.complete good), fun run => ⟨(ret.sound run).1,(ret.sound run).2,
    fun _ hk => congrArg Fin.val (run.keepsReg hk)⟩⟩

/-- A row-major stored public table supplies the exact addressed vector for a
sorted pair, including the diagonal case. -/
theorem atPair_stored {d n base : ℕ} {m : ℕ → ℕ} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (stored : CubeLengths.StoredRows m base rows) (lo hi : Fin d) (sort : lo ≤ hi)
    (j : Fin (n+1)) : m (atPair base d n lo.val hi.val+j.val) = rows (Sym2.mk lo hi) j := by
  simpa only [CubeLengths.entryOrder_val,ite_eq_left sort,atPair,Nat.add_assoc] using stored lo hi j

/-- Generic concrete sequence for a strict or diagonal role. The only dependent
callback below is the already-implemented native tally body, supplied at its
true cleared physical state. -/
theorem role_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claimed : ℕ) (body : Code) (bodyCost : ℕ) (ok : Prop) (values : Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (space : Space l w n b h K s (readings pub 0) actual claimed)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val)
    (keep : ∀ k : Reg, k = 22 ∨ k = 23 → (Code.seq (setup n b h K s) (.seq clear body)).keeps k = true)
    (pass : ∀ t mt, Cleared l b h K s actual (atPair claimed l.d n lo.val hi.val) (readings r 7)
      i lo hi (.ofWords t mt) →
      (∀ x, Protected n h actual (head l n b h K s) x → readings mt x = readings m x) →
      TestRun pub mac body t mt bodyCost ok (fun z => z.reg 7 = readings r 7 ∧
        (∀ j, z.mem (actual+j.val) = values j) ∧
        ∀ x, Protected n h actual (head l n b h K s) x → z.mem x = readings mt x)) :
    TestRun pub mac (.seq (setup n b h K s) (.seq clear body)) r m
      ((setup n b h K s).slots+(4*(n+1)+1+bodyCost)) ok
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  let hd := head l n b h K s
  let claim := atPair claimed l.d n lo.val hi.val
  have bound := bank_le_head l n b h K s
  have hA := space.beforeClaim
  have hB := space.beforeBank
  have endRoom := space.endRoom
  have setupDet : (setup n b h K s).deterministic = true := by
    have hc := strictChecked_deterministic n b h K s
    change ((setup n b h K s).deterministic && _) = true at hc
    exact (Bool.and_eq_true_iff.mp hc).1
  let P := fun z : NatState => z.reg 7 = readings r 7 ∧ (∀ j : Fin (n+1), z.mem (actual+j.val) = values j) ∧
    ∀ x, Protected n h actual hd x → z.mem x = readings m x
  have test : TestRun pub mac (.seq (setup n b h K s) (.seq clear body)) r m
      ((setup n b h K s).slots+(4*(n+1)+1+bodyCost)) (True ∧ True ∧ ok) P := by
    apply ((setup_run pub mac r m l i lo hi b h K s actual claimed loaded A D space h0 h1 axis left right).asTest setupDet).seq
    rintro u mu ⟨ready,keepM⟩
    apply ((clearReady_run pub mac u mu l i lo hi b h K s actual claim (readings r 7) ready
      (by omega) (by omega)).asTest (by decide)).seq
    rintro v mv ⟨clearState,unchanged⟩
    have same (x : ℕ) (hx : Protected n h actual hd x) : readings mv x = readings m x := by
      rcases hx with ⟨out,area⟩
      exact (unchanged x out).trans (keepM x (area.imp_right (fun _ => by omega)))
    apply (pass v mv clearState same).mono le_rfl Iff.rfl
    rintro z ⟨vertex,rows,rest⟩
    exact ⟨vertex,rows,fun x hx => (rest x hx).trans (same x hx)⟩
  apply (keptTest test).mono le_rfl (by simp)
  rintro z ⟨⟨vertex,rows,rest⟩,ret⟩
  exact ⟨vertex,ret 22 (keep 22 (.inl rfl)),ret 23 (keep 23 (.inr rfl)),rows,rest⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedSelectorRows.lean
section

/-! # Actual selector and declared words read after an owned scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Physical.Owned Tally Scatter VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ} {D : PacketRowData n d blocks b h K s} {A : SideData n d blocks b h}
variable {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}

/-- The selector bank seen by the per-role declaration verifier is the selector
tuple that the actual packet scatter consumed. All later singleton and vertex
writes have been accounted for. -/
theorem stored_after_strictSide (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt)
    (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings mt) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  have positive : 1 < 2^w := by have := ready.singleFit.frameFit; omega
  have hs := scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons p hp
  have before : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out := ready.packetsBeforeSingletons.trans
    ((Nat.le_add_right _ _).trans ready.singletonsBeforeDirectory)
  intro j
  let params := layout D A.power A.header
  have near := (LocalRow.packetWord_between (l := params) (b := b) (s := s) p j).2
  rw [LocalRow.head_eq] at near
  change D.base+packetIndex p*bankWidth n b h K s+j.val <
    D.base+(d*d)^(n+1)*2*blocks*bankWidth n b h K s at near
  rw [← ready.stride] at near
  have ha : OwnedVertex.bankAt D.base D.stride p+j.val < A.out := near.trans_le before
  have retained := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base
    D.stride (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2 _ ha
  exact ((congrFun result.image _).trans retained).trans (hs j)

/-- The actual header and every entry of the decoded declaration table are
resident in the physical input words retained by row scatters. -/
structure CheckImage {w : ℕ} (l : OwnedRowSetup.Layout) (src : Set ℕ) (n actual claimed : ℕ)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ) (m : Memory w) : Prop where
  actualAt : readings m l.header = actual
  claimedAt : readings m (l.header+1) = claimed
  table : CubeLengths.StoredRows (readings m) claimed rows
  headerWords : l.header ∈ src ∧ l.header+1 ∈ src
  rowWords : ∀ (u v : Fin l.d) (j : Fin (n+1)),
    claimed + (CubeLengths.entryOrder l.d (n+1) ((u,v),j)).val ∈ src

/-- The authentic header and physical declared row survive every stage that
keeps the designated source addresses. -/
theorem CheckImage.transfer {w n actual claimed : ℕ} {l : OwnedRowSetup.Layout} {src : Set ℕ}
    {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {m mt : Memory w}
    (im : CheckImage l src n actual claimed rows m) (keep : ∀ a ∈ src, mt a = m a) :
    CheckImage l src n actual claimed rows mt := by
  refine ⟨(congrArg Fin.val (keep _ im.headerWords.1)).trans im.actualAt,
    (congrArg Fin.val (keep _ im.headerWords.2)).trans im.claimedAt,?_,im.headerWords,im.rowWords⟩
  intro u v j
  exact (congrArg Fin.val (keep _ (im.rowWords u v j))).trans (im.table u v j)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowFinish.lean
section

/-! # Returning from the native local row tally

The post-tally fragment restores the vertex cursor before scanning the actual
and declared rows. The strict-row return also undoes the orientation swap
used to tally the second set of singletons.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM CubeLengths

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- The five fixed instructions restore the cursor and prepare the two-array comparison. -/
theorem finish_run (r : Bank w) (m : Memory w) (n actual claimed saved : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (dim : readings r 5 = n)
    (left : readings r 9 = actual) (right : readings r 59 = claimed) (cursor : readings r 61 = saved)
    (fit : n+1 < 2^w) :
    BoundedRun pub mac finish r m 5 (fun z =>
      z.reg 7 = saved ∧ z.reg 56 = 0 ∧ z.reg 57 = n+1 ∧ z.reg 58 = actual ∧
        z.reg 59 = claimed ∧ z.reg 60 = 1 ∧ z.mem = readings m) := by
  apply (finish.runFixed pub mac r m (by
    simp (config := {decide := true}) [finish,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,NatState.ofWords,dim,one,fit])).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [finish,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    NatState.ofWords,zero,one,dim,left,right,cursor]

/-- Return and compare every computed count. Successful runs restore the original vertex
cursor, preserve memory and characterize exactly equality with the advertised row. -/
theorem finishCompare_run (r : Bank w) (m : Memory w) (n actual claimed saved : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (dim : readings r 5 = n)
    (left : readings r 9 = actual) (right : readings r 59 = claimed) (cursor : readings r 61 = saved)
    (fit : n+1 < 2^w) (roomA : actual+(n+1) ≤ 2^w) (roomB : claimed+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq finish compare) r m (5+((n+1)*(rowBody.slots+1)+1))
      (∀ j : Fin (n+1), readings m (actual+j.val) = readings m (claimed+j.val))
      (fun z => z.mem = readings m ∧ z.reg 7 = saved) := by
  let first := (finish_run pub mac r m n actual claimed saved zero one dim left right cursor fit).asTest
    (by decide)
  apply (first.seq (b := compare) (cb := (n+1)*(rowBody.slots+1)+1) (ob := ∀ j : Fin (n+1),
    readings m (actual+j.val) = readings m (claimed+j.val))
    (Q := fun z => z.mem = readings m ∧ z.reg 7 = saved) ?_).mono le_rfl (by simp) (fun _ h => h)
  intro t mt h
  obtain ⟨h7,h56,h57,h58,h59,h60,hmem⟩ := h
  change readings mt = readings m at hmem
  apply (compare_run pub mac t mt actual claimed (n+1) h56 h57 h58 h59 h60 roomA roomB).mono le_rfl
  · rw [hmem]
  · intro z kept
    exact ⟨kept.1.trans hmem,(kept.2 7 (by decide)).trans h7⟩

/-- Restoring the strict row's ordered endpoint registers costs three copies before
the same exact comparison. The scan returns the caller's cursor and preserves memory. -/
theorem swapFinishCompare_run (r : Bank w) (m : Memory w) (n actual claimed saved : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (dim : readings r 5 = n)
    (left : readings r 9 = actual) (right : readings r 59 = claimed) (cursor : readings r 61 = saved)
    (fit : n+1 < 2^w) (roomA : actual+(n+1) ≤ 2^w) (roomB : claimed+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq SingleTally.swap (.seq finish compare)) r m (3+(5+((n+1)*(rowBody.slots+1)+1)))
      (∀ j : Fin (n+1), readings m (actual+j.val) = readings m (claimed+j.val))
      (fun z => z.mem = readings m ∧ z.reg 7 = saved) := by
  have prep : BoundedRun pub mac SingleTally.swap r m 3 (fun z => z.reg 0 = 0 ∧ z.reg 1 = 1 ∧
      z.reg 5 = n ∧ z.reg 9 = actual ∧ z.reg 59 = claimed ∧ z.reg 61 = saved ∧ z.mem = readings m) := by
    apply (SingleTally.swap.runFixed pub mac r m (by
      simp [SingleTally.swap,Code.block,Code.fixedSafe,Code.safeReadOnly])).mono le_rfl
    rintro _ rfl
    simp (config := {decide := true}) [SingleTally.swap,Code.block,Code.fixedEval,Code.evalNat,
      NatState.ofWords,zero,one,dim,left,right,cursor]
  apply ((prep.asTest (by decide)).seq (b := .seq finish compare) (cb := 5+((n+1)*(rowBody.slots+1)+1))
    (ob := ∀ j : Fin (n+1), readings m (actual+j.val) = readings m (claimed+j.val))
    (Q := fun z => z.mem = readings m ∧ z.reg 7 = saved) ?_).mono le_rfl (by simp) (fun _ h => h)
  intro t mt h
  obtain ⟨hz,ho,hd,ha,hb,hc,hmem⟩ := h
  change readings mt = readings m at hmem
  simpa only [hmem] using finishCompare_run pub mac t mt n actual claimed saved hz ho hd ha hb hc
    fit roomA roomB

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowStrict.lean
section

/-! # Exact verification of one strict local cube row

Starting with the cleared row and the packet bank's stored selectors, the
three native traversals count the selected packet edges and both orientations
of singleton endpoints. The final comparison reads the preserved declaration
and restores the vertex cursor on every returning path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM CubeLengths

/-- The native strict-row traversal and comparison return exactly for an accurate
declaration. Each returned path has the true subtotal in every coordinate and
preserves all memory outside the row and the decoded selector scratch. -/
theorem strictTail_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (B s base scratch bank stride claim saved : ℕ)
    (select : Packet n d blocks → Selector n K h) (declared : Fin (n+1) → ℕ)
    (ready : Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (cfg : SingleTally.Config i sym.val.1 sym.val.2 base (blocks*(h*B)) (.ofWords r m))
    (header : PacketTally.Header (readings m) (readings r 8) n K h base scratch s)
    (room : PacketTally.Rooms w n d blocks K h base scratch (readings r 8) bank stride)
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val))
    (fit : ∀ j : Fin (n+1), subtotals itemRow (crossCount B s select) i
      (Sym2.mk sym.val.1 sym.val.2) j < 2^w)
    (cleared : ∀ j : Fin (n+1), readings m (base+j.val) = 0)
    (h59 : readings r 59 = claim) (h61 : readings r 61 = saved)
    (claimWords : ∀ j : Fin (n+1), readings m (claim+j.val) = declared j)
    (outside : ∀ j : Fin (n+1), PacketTally.Outside n h base scratch (claim+j.val))
    (claimFit : claim+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq (DeclaredRow.strict n) (.seq SingleTally.swap (.seq finish compare))) r m
      (DeclaredRow.strictCost i sym blocks B K h + (3+(5+((n+1)*(rowBody.slots+1)+1))))
      (∀ j, subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j = declared j)
      (fun z => z.reg 7 = saved ∧
        (∀ j : Fin (n+1), z.mem (base+j.val) =
          subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j) ∧
        ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) := by
  let count := subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2)
  obtain ⟨es,t,mt,run,cost,rows,untouched⟩ := DeclaredRow.strict_run pub mac r m i sym B s
    base scratch bank stride select ready cfg header room ctr labelFit dim
    (fun j => by simpa only [cleared,Nat.zero_add] using packetFit)
    stored (fun j => by simpa only [cleared,Nat.zero_add] using fit j)
  have tallied : BoundedRun pub mac (DeclaredRow.strict n) r m (DeclaredRow.strictCost i sym blocks B K h)
      (fun z => (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
        (∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) ∧
        ∀ k : Reg, k ∈ ([0,1,5,9,22,23,59,61] : List Reg) → z.reg k = readings r k) :=
    ⟨es,t,mt,run,cost,fun j => by simpa only [cleared,Nat.zero_add,count] using rows j,untouched,
      fun k hk => congrArg Fin.val (run.keepsReg (strictTally_keeps n k hk))⟩
  apply ((tallied.asTest (strictTally_deterministic n)).seq
    (b := .seq SingleTally.swap (.seq finish compare)) (cb := 3+(5+((n+1)*(rowBody.slots+1)+1)))
    (ob := ∀ j, count j = declared j)
    (Q := fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
      ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) ?_).mono le_rfl
    (by simp only [true_and,count]) (fun _ hz => hz)
  intro t mt ht
  obtain ⟨trueRow,keepMem,regs⟩ := ht
  change ∀ j : Fin (n+1), readings mt (base+j.val) = count j at trueRow
  have claimed (j : Fin (n+1)) : readings mt (claim+j.val) = declared j :=
    (keepMem _ (outside j)).trans (claimWords j)
  apply (swapFinishCompare_run pub mac t mt n base claim saved
    ((regs 0 (by decide)).trans cfg.zero) ((regs 1 (by decide)).trans cfg.one)
    ((regs 5 (by decide)).trans cfg.dim) ((regs 9 (by decide)).trans cfg.row)
    ((regs 59 (by decide)).trans h59) ((regs 61 (by decide)).trans h61) dim room.rowWords claimFit).mono le_rfl
  · simp only [trueRow,claimed]
  · rintro z ⟨hm,cursor⟩
    exact ⟨cursor, fun j => (congrFun hm _).trans (trueRow j),
      fun x hx => (congrFun hm x).trans (keepMem x hx)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowDiagonal.lean
section

/-! # Verifying the subtotal of a diagonal symbol row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM CubeLengths

/-- The diagonal singleton orientation computes the full physical subtotal. Comparing it
against the preserved claim returns precisely when every coordinate agrees. Every return
restores the vertex cursor and preserves all memory outside the computed row. -/
theorem diagonalTail_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a : Fin d)
    (B s base claim saved : ℕ) (select : Packet n d blocks → Selector n K h)
    (declared : Fin (n+1) → ℕ) (cfg : SingleTally.Config i a a base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (baseFit : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j < 2^w)
    (clear : ∀ j : Fin (n+1), readings m (base+j.val) = 0)
    (h59 : readings r 59 = claim) (h61 : readings r 61 = saved)
    (claimWords : ∀ j : Fin (n+1), readings m (claim+j.val) = declared j)
    (outside : ∀ j : Fin (n+1), claim+j.val < base ∨ base+(n+1) ≤ claim+j.val)
    (claimFit : claim+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq (SingleTally.oriented n) (.seq finish compare)) r m
      ((4+SingleTally.rowCost i a a (blocks*(h*B)))+(5+((n+1)*(rowBody.slots+1)+1)))
      (∀ j, subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j = declared j)
      (fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) =
        subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j) ∧
        ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) := by
  let count := subtotals itemRow (crossCount B s select) i (Sym2.mk a a)
  obtain ⟨es,t,mt,run,cost,rows,untouched⟩ := DeclaredRow.diagonal_run pub mac r m i a B s base select
    cfg ctr labelFit dim baseFit (fun j => by simpa only [clear,Nat.zero_add] using fit j)
  have tallied : BoundedRun pub mac (SingleTally.oriented n) r m (4+SingleTally.rowCost i a a (blocks*(h*B)))
      (fun z => (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
        (∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) ∧
        ∀ k : Reg, k ∈ ([0,1,5,9,22,23,59,61] : List Reg) → z.reg k = readings r k) :=
    ⟨es,t,mt,run,cost,fun j => by simpa only [clear,Nat.zero_add,count] using rows j,untouched,
      fun k hk => congrArg Fin.val (run.keepsReg (diagonalTally_keeps n k hk))⟩
  apply ((tallied.asTest (diagonalTally_deterministic n)).seq
    (b := .seq finish compare) (cb := 5+((n+1)*(rowBody.slots+1)+1)) (ob := ∀ j, count j = declared j)
    (Q := fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) ?_).mono le_rfl
    (by simp only [true_and,count]) (fun _ hz => hz)
  rintro u mu ⟨actual,keepMem,regs⟩
  change ∀ j : Fin (n+1), readings mu (base+j.val) = count j at actual
  have claimed (j : Fin (n+1)) : readings mu (claim+j.val) = declared j :=
    (keepMem _ (outside j)).trans (claimWords j)
  apply (finishCompare_run pub mac u mu n base claim saved
    ((regs 0 (by decide)).trans cfg.zero) ((regs 1 (by decide)).trans cfg.one)
    ((regs 5 (by decide)).trans cfg.dim) ((regs 9 (by decide)).trans cfg.row)
    ((regs 59 (by decide)).trans h59) ((regs 61 (by decide)).trans h61) dim baseFit claimFit).mono le_rfl
  · simp only [actual,claimed]
  · rintro z ⟨mem,cursor⟩
    exact ⟨cursor,fun j => (congrFun mem _).trans (actual j),fun x hx => (congrFun mem x).trans (keepMem x hx)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowChecked.lean
section

/-! # Exact native verification of the physical declaration at every owned row

The declaration comes from the parsed common header. The packet selector
fields come from the preceding strict-side assembly. The native role reads
both, resets its subtotal on every incidence, checks each coordinate, and
preserves all shared inputs and outer cursors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally CubeLengths OwnedRowSetup

variable {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Actual per-strict-role allowance, including the coordinate-row zero fill and comparison. -/
def strictTicks {d : ℕ} (n b h K s blocks : ℕ) (i : Fin (n+1)) (pair : Symbols d) : ℕ :=
  (setup n b h K s).slots+(4*(n+1)+1+
    (DeclaredRow.strictCost i pair blocks b K h+(3+(5+((n+1)*(rowBody.slots+1)+1)))))

/-- Actual per-diagonal-role allowance, including its single scalar orientation. -/
def diagonalTicks {d : ℕ} (n b h K s blocks : ℕ) (i : Fin (n+1)) (a : Fin d) : ℕ :=
  (setup n b h K s).slots+(4*(n+1)+1+
    ((4+SingleTally.rowCost i a a (blocks*(h*b)))+(5+((n+1)*(rowBody.slots+1)+1))))

private theorem claimProtected {l : OwnedRowSetup.Layout} {b h K s frame actual claimed : ℕ}
    (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d) (j : Fin (n+1)) :
    Protected n h actual (head l n b h K s) (atPair claimed l.d n lo.val hi.val+j.val) := by
  have lim := row_before_bank space lo hi
  have bank := bank_le_head l n b h K s
  have hi := j.isLt
  exact ⟨(claimOutside space lo _ j).1,.inl (by omega)⟩

/-- A complete strict role accepts precisely its correct coordinate vector, for
the actual packet selector tuple and the decoded public table. No row totals are
assumed in the mutable scratch. -/
theorem strictChecked_run (r : Bank w) (m : Memory w) (l : OwnedRowSetup.Layout) (i : Fin (n+1)) (pair : Symbols l.d)
    (b h K s actual claimed : ℕ) (select : Packet n l.d l.blocks → Selector n K h)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (table : StoredRows (readings m) claimed rows)
    (space : Space l w n b h K s (readings pub 0) actual claimed) (bc : l.bc = h*b)
    (labelFit : l.d^(n+1) ≤ 2^w) (packetFit : packetTrials n l.d l.blocks*(h*s) < 2^w)
    (capFit : declarationCap n l.d l.blocks b h s < 2^w)
    (stored : ∀ p : {p : Packet n l.d l.blocks // p.1.1 i = pair},
      SelectorRead.Stored (readings m) (l.bank+packetIndex p.val*bankWidth n b h K s) (select p.val))
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = pair.val.1.val) (right : readings r 15 = pair.val.2.val) :
    let row := Sym2.mk pair.val.1 pair.val.2
    let values := subtotals itemRow (crossCount b s select) i row
    TestRun pub mac (strictChecked n b h K s) r m (strictTicks n b h K s l.blocks i pair)
      (∀ j, values j = rows row j)
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  intro row values
  let hd := head l n b h K s
  let claim := atPair claimed l.d n pair.val.1.val pair.val.2.val
  have lim := row_before_bank space pair.val.1 pair.val.2
  have bank := bank_le_head l n b h K s
  have ca := space.beforeClaim
  have cb := space.beforeBank
  have endRoom := space.endRoom
  apply role_run pub mac r m l i pair.val.1 pair.val.2 b h K s actual claimed _ _ _ values
    loaded A D space h0 h1 axis left right (strictChecked_keeps n b h K s)
  intro t mt clearState same
  have cfg := clearState.cfg
  rw [bc] at cfg
  have h8 : readings t 8 = hd := clearState.descriptor
  have packet : Owned.packetReady (blocks := l.blocks) i pair (bankWidth n b h K s) l.bank 0 (.ofWords t mt) :=
    clearState.packet pair.property
  have room : PacketTally.Rooms w n l.d l.blocks K h actual (hd+8) (readings t 8) l.bank (bankWidth n b h K s) :=
    by rw [h8]; exact packetRooms space
  have header : PacketTally.Header (readings mt) (readings t 8) n K h actual (hd+8) s := by rw [h8]; exact clearState.header
  have words (j : Fin (n+1)) : readings mt (claim+j.val) = rows row j :=
    (same _ (claimProtected space _ _ j)).trans (atPair_stored table _ _ pair.property.le j)
  have store (p : {p : Packet n l.d l.blocks // p.1.1 i = pair}) :
      SelectorRead.Stored (readings mt) (l.bank+packetIndex p.val*bankWidth n b h K s) (select p.val) := by
    intro j
    have inter := packetWord_between (b := b) (s := s) p.val j
    exact (same _ ⟨.inr (by omega),.inl inter.2⟩).trans (stored p j)
  apply (strictTail_run pub mac t mt i pair b s actual (hd+8) l.bank (bankWidth n b h K s) claim
    (readings r 7) select (rows row) packet cfg header room space.frameFit.endpoints labelFit space.dimension
    packetFit store (fun j => (subtotal_le_cap select i j row).trans_lt capFit) clearState.zeros
    clearState.declared clearState.saved words (claimOutside space _ _) (by dsimp only [claim]; omega)).mono le_rfl Iff.rfl
  rintro z ⟨v,rr,out⟩
  refine ⟨v,rr,fun x hx => out x ⟨hx.1,?_⟩⟩
  rcases hx.2 with a|a
  · exact .inl (by dsimp only [hd]; omega)
  · exact .inr a

/-- The diagonal role checks one scalar orientation against its actual public
row, with exactly the same per-incidence scratch reset and restored cursors. -/
theorem diagonalChecked_run (r : Bank w) (m : Memory w) (l : OwnedRowSetup.Layout) (i : Fin (n+1)) (a : Fin l.d)
    (b h K s actual claimed : ℕ) (select : Packet n l.d l.blocks → Selector n K h)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (table : StoredRows (readings m) claimed rows)
    (space : Space l w n b h K s (readings pub 0) actual claimed) (bc : l.bc = h*b)
    (labelFit : l.d^(n+1) ≤ 2^w) (capFit : declarationCap n l.d l.blocks b h s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = a.val) (right : readings r 15 = a.val) :
    let row := Sym2.mk a a
    let values := subtotals itemRow (crossCount b s select) i row
    TestRun pub mac (diagonalChecked n b h K s) r m (diagonalTicks n b h K s l.blocks i a)
      (∀ j, values j = rows row j)
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  intro row values
  let claim := atPair claimed l.d n a.val a.val
  have lim := row_before_bank space a a
  have bank := bank_le_head l n b h K s
  have ca := space.beforeClaim
  have cb := space.beforeBank
  have endRoom := space.endRoom
  apply role_run pub mac r m l i a a b h K s actual claimed _ _ _ values loaded A D space h0 h1 axis
    left right (diagonalChecked_keeps n b h K s)
  intro t mt clearState same
  have cfg := clearState.cfg
  rw [bc] at cfg
  have words (j : Fin (n+1)) : readings mt (claim+j.val) = rows row j :=
    (same _ (claimProtected space _ _ j)).trans (atPair_stored table _ _ le_rfl j)
  apply (diagonalTail_run pub mac t mt i a b s actual claim (readings r 7) select (rows row) cfg
    space.frameFit.endpoints labelFit space.dimension (by omega)
    (fun j => (subtotal_le_cap select i j row).trans_lt capFit) clearState.zeros clearState.declared
    clearState.saved words (fun j => (claimOutside space _ _ j).1) (by dsimp only [claim]; omega)).mono le_rfl Iff.rfl
  rintro z ⟨v,rr,out⟩
  exact ⟨v,rr,fun x hx => out x hx.1⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedRole.lean
section

/-! # Executing and verifying one actual strict endpoint role -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages Physical Physical.Owned Tally Scatter VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ}

/-- Data recovered after the real scatter, vertex directory append and coordinate checks.
The intermediate memory witnesses the packet-bank writes used by the verifier. -/
structure StrictReturn (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    (src : Set ℕ) (actual : ℕ) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  /-- Both reserved ordinal registers retain their incoming values. -/
  cursors : readings t 22 = readings r 22 ∧ readings t 23 = readings r 23
  /-- The physical append cursor records the complete half-cube directory. -/
  vertex : readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n)
  /-- Every read-only source for this or a later endpoint retains its actual word. -/
  source : ∀ a ∈ src, mt a = m a
  /-- Intermediate bank, terminal checker state and all protected memory words. -/
  stages : ∃ u mu, SideResult D A src r m u mu ∧
    LocalRow.Return h actual (LocalRow.head (layout D A.power A.header) n b h K s)
      (readings u) (readings mu)
      (subtotals itemRow (crossCount b s D.select) D.axis (Sym2.mk D.pair.val.1 D.pair.val.2))
      (.ofWords t mt)

/-- The actual strict endpoint stage consumes its genuine local choice stream and
passes the real row test for an authentic declaration. The selectors used in the
test come from the packet bank written by this very execution. -/
theorem strictRole_run {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {src : Set ℕ}
    (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h) (r : Bank w) (m : Memory w)
    (ready : SideReady D A pub src r m) (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (capFit : declarationCap n d blocks b h s < 2^w)
    (auth : passesLengths b s D.select (D.axis,rows))
    (directorySep : ∀ a ∈ src, a < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ a)
    (checkSep : ∀ a ∈ src, LocalRow.Protected n h actual
      (LocalRow.head (layout D A.power A.header) n b h K s) a) :
    TraceRun pub mac (strictRole n b h K s) r m (rowChoices packetTrialValid D.choices)
      (sideCost D A + LocalRow.strictTicks n b h K s blocks D.axis D.pair)
      (StrictReturn D A src actual r m) := by
  let L := layout D A.power A.header
  have tail (u : Bank w) (mu : Memory w) (side : SideResult D A src r m u mu) :
      TraceRun pub mac (LocalRow.strictChecked n b h K s) u mu [] (LocalRow.strictTicks n b h K s blocks D.axis D.pair)
        (StrictReturn D A src actual r m) := by
    have keep (a : ℕ) (ha : a ∈ src) : mu a = m a := by
      rcases directorySep a ha with below | above
      · exact side.source a ha below
      · exact side.above a ha above
    have im := input.transfer keep
    have loaded := ready.protect.loaded ready.loaded keep
    have old (j : Reg) (hj : Control j) (hne : j ≠ 7) : readings u j = readings r j :=
      congrArg Fin.val (side.keep j hj hne)
    have stored (p : {p : Packet n d blocks // p.1.1 D.axis = D.pair}) :
        SelectorRead.Stored (readings mu) (L.bank + packetIndex p.val*bankWidth n b h K s) (D.select p.val) := by
      simpa only [L,layout,OwnedVertex.bankAt,ready.stride] using
        stored_after_strictSide ready side p.val p.property
    have checked := LocalRow.strictChecked_run pub mac u mu L D.axis D.pair b h K s actual claimed
      D.select rows loaded im.actualAt im.claimedAt im.table space rfl labelsFit packetFit capFit stored
      ((old 0 (by decide) (by decide)).trans ready.entry.zero)
      ((old 1 (by decide) (by decide)).trans ready.entry.one)
      ((old 4 (by decide) (by decide)).trans ready.entry.axis)
      ((old 14 (by decide) (by decide)).trans ready.entry.left)
      ((old 15 (by decide) (by decide)).trans ready.entry.right)
    have valid := checked.complete (fun j => (auth.1 (Sym2.mk D.pair.val.1 D.pair.val.2) j).symm)
    apply (traceRun_unsigned valid (LocalRow.strictChecked_unsigned n b h K s)).mono le_rfl
    intro t mt verified
    refine ⟨⟨verified.cursor.trans (old 22 (by decide) (by decide)),
      verified.bound.trans (old 23 (by decide) (by decide))⟩,verified.vertex.trans side.output,?_,u,mu,side,verified⟩
    intro a ha
    exact (Fin.ext (verified.outside a (checkSep a ha))).trans (keep a ha)
  simpa only [strictRole,List.append_nil] using (strictSide_run D A pub mac src r m ready).seq tail

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeTriple.lean
section

/-! # The selected cube lookup triple produced by the actual strict-side emitter

Dense packet-trial rank and local half-cube rank are the two physical loop
indices. The selector ordinal comes from the packet's freshly scattered bits.
The vertex ordinal includes the orientation bit of the grouping coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Physical.VertexIndex
open BorderVNP.Cube.Tally BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open VPVNP.BurstRAM VPVNP.MotifBase RoutingISA RoutingISA.OwnedStages RoutingISA.OwnedVertex
open DiagonalTallyPacketEmit (Visit)
open scoped Classical

variable {n d blocks b h K s w : ℕ}

/-- A lookup visit with the packet's absolute bank address, genuine selected
term, vertex, attached demand words and incident supply words. -/
def visit (base stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (demand : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (pv : Packet n d blocks × Vertex (n+1)) : Visit n b h K s :=
  ⟨bankAt base stride pv.1,select pv.1,pv.2,demand pv.1,supply pv.1⟩

/-- Every three-word record in a chronological list of concrete visits. -/
def Stored (mem : ℕ → ℕ) (base : ℕ) (xs : List (Visit n b h K s)) : Prop :=
  ∀ i : Fin xs.length, (xs[i.val]).tripleAt mem (base+3*i.val)

/-- Protecting the addressed triple interval suffices for preserving every visit. -/
theorem Stored.preserve {x y : ℕ → ℕ} {base : ℕ} {xs : List (Visit n b h K s)} (records : Stored x base xs)
    (keep : ∀ a, base ≤ a → a < base+3*xs.length → y a=x a) : Stored y base xs := by
  intro i
  have idx := i.isLt
  obtain ⟨bank,sel,ver⟩ := records i
  exact ⟨(keep _ (by omega) (by omega)).trans bank,(keep _ (by omega) (by omega)).trans sel,
    (keep _ (by omega) (by omega)).trans ver⟩

/-- Adjacent directories concatenate in their native order. -/
theorem Stored.append {mem : ℕ → ℕ} {base : ℕ} {xs ys : List (Visit n b h K s)}
    (first : Stored mem base xs) (second : Stored mem (base+3*xs.length) ys) : Stored mem base (xs++ys) := by
  intro i
  by_cases left : i.val < xs.length
  · rw [List.getElem_append_left left]
    exact first ⟨_,left⟩
  · have bound : i.val < xs.length+ys.length := by simpa only [List.length_append] using i.isLt
    let j : Fin ys.length := ⟨i.val-xs.length,by omega⟩
    rw [List.getElem_append_right (by omega)]
    have addr : base+3*i.val=base+3*xs.length+3*j.val := by dsimp [j]; omega
    rw [addr]
    exact second j

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
variable {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}

local notation "reading" => visit D.base D.stride D.select D.demand D.supply

/-- The three words of the actual emitted record at a given dense rank match
all three fields requested by the vertex-table lookup. -/
theorem side_rank (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt)
    (i : Fin (CubeVisits.packets n d blocks*2^n)) :
    (reading (CubeVisits.atRank D.axis D.pair D.high blocks i)).tripleAt (readings mt) (A.out+3*i.val) := by
  obtain ⟨⟨pidx,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  let trial := (densePacketEquiv D.axis D.pair).symm pidx
  let p := (packetRowEquiv D.axis D.pair trial).val
  let bank := bankAt D.base D.stride p
  let v := (owned p D.axis D.high j).val
  have positive : 1 < 2^w := by have := ready.singleFit.frameFit; omega
  have sel := (scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons p
    (packetRowEquiv D.axis D.pair trial).property).rank
  have index : selectedPrefix (blocks := blocks) D.axis D.pair trial.val.val = pidx.val :=
    (densePacketEquiv_val D.axis D.pair trial).symm.trans (congrArg Fin.val ((densePacketEquiv D.axis D.pair).apply_symm_apply pidx))
  have rank : (finProdFinEquiv (pidx,j)).val = pidx.val*2^n+j.val := by
    change j.val+2^n*pidx.val = _; ring
  have actual := rowImage_at D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out
    (readings (scattered D A m)) trial.val trial.property j
  dsimp only at actual
  simp only [CubeVisits.atRank,Equiv.symm_apply_apply]
  change (reading (p,v)).tripleAt (readings mt) (A.out+3*(finProdFinEquiv (pidx,j)).val)
  rw [rank,result.image]
  rw [index] at actual
  exact ⟨actual.1,actual.2.1.trans sel,actual.2.2⟩

/-- The full half-cube directory written by one genuine strict-side native
return, including all real selectors, and including a possible empty packet row. -/
theorem side_stored (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt) :
    Stored (readings mt) A.out ((CubeVisits.row D.axis D.pair D.high blocks).map reading) := by
  intro i
  have hi : i.val < CubeVisits.packets n d blocks*2^n := by
    simpa only [List.length_map,CubeVisits.row,List.length_ofFn] using i.isLt
  simpa only [List.getElem_map,CubeVisits.row,List.getElem_ofFn] using side_rank D A ready result ⟨i.val,hi⟩

/-- The subsequent authentic declaration check preserves the directory. It
touches only its subtotal and temporary descriptor before the emitted records. -/
theorem strict_stored {actual : ℕ} (ready : SideReady D A pub src r m)
    (ret : StrictReturn D A src actual r m t mt)
    (subtotal : actual+(n+1) ≤ A.out) (scratch : LocalRow.head (layout D A.power A.header) n b h K s+8+h ≤ A.out) :
    Stored (readings mt) A.out ((CubeVisits.row D.axis D.pair D.high blocks).map reading) := by
  obtain ⟨u,mu,side,verified⟩ := ret.stages
  exact (side_stored D A ready side).preserve fun a lo _ =>
    verified.outside a ⟨.inr (subtotal.trans lo),.inr (scratch.trans lo)⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeTripleSound.lean
section

/-! # Inverting an arbitrary successful native triple-directory role

The actual private choices determine a scattered assignment with the same
routed exterior. The selector is read back from those scattered words and the
actual checker certifies its coordinate row. No passing global declaration is
required to invert a single role.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally
open BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows VPVNP.BurstRAM
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages
open scoped Classical

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}

/-- Any normal return of the complete strict role, including the declaration
verifier, determines an actual physical private assignment, its memory image
and the verified declaration row for its original packet selector. -/
theorem strict_return_sound (ready : SideReady D A pub src r m) (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (capFit : declarationCap n d blocks b h s < 2^w)
    (directorySep : ∀ a ∈ src, a < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ a)
    (checkSep : ∀ a ∈ src, LocalRow.Protected n h actual (LocalRow.head (layout D A.power A.header) n b h K s) a)
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    ∃ x z, D.KeepsExterior x z ∧ SideReady (D.withWords x z) A pub src r m ∧
      StrictReturn (D.withWords x z) A src actual r m t mt ∧
      ∀ j, subtotals itemRow (crossCount b s D.select) D.axis (Sym2.mk D.pair.val.1 D.pair.val.2) j =
        rows (Sym2.mk D.pair.val.1 D.pair.val.2) j := by
  obtain ⟨_,u,mu,_,_,scatter,checked⟩ := RoutingISA.CellDispatch.seq_split run
  obtain ⟨x,z,ext,_,_,_,side⟩ := strictSide_recover D A pub mac src r m ready scatter
  let E := D.withWords x z
  have prepared : SideReady E A pub src r m := {ready with crosses := crossing_exterior D A x z ext ▸ ready.crosses}
  let L := layout D A.power A.header
  have keep (a : ℕ) (ha : a ∈ src) : mu a=m a := by
    rcases directorySep a ha with lo | hi
    · exact side.source a ha lo
    · exact side.above a ha hi
  have im := input.transfer keep
  have loaded := ready.protect.loaded ready.loaded keep
  have kept (j : Reg) (hj : Control j) (hne : j ≠ 7) : readings u j=readings r j :=
    congrArg Fin.val (side.keep j hj hne)
  have stored (p : {p : Packet n d blocks // p.1.1 D.axis = D.pair}) :
      SelectorRead.Stored (readings mu) (L.bank+packetIndex p.val*bankWidth n b h K s) (D.select p.val) := by
    simpa only [L,layout,OwnedVertex.bankAt,E,PacketRowData.withWords,ready.stride] using stored_after_strictSide prepared side p.val p.property
  have result := ((LocalRow.strictChecked_run pub mac u mu L D.axis D.pair b h K s actual claimed D.select rows
    loaded im.actualAt im.claimedAt im.table space rfl labelsFit packetFit capFit stored
    ((kept 0 (by decide) (by decide)).trans ready.entry.zero) ((kept 1 (by decide) (by decide)).trans ready.entry.one)
    ((kept 4 (by decide) (by decide)).trans ready.entry.axis) ((kept 14 (by decide) (by decide)).trans ready.entry.left)
    ((kept 15 (by decide) (by decide)).trans ready.entry.right)).sound checked)
  refine ⟨x,z,ext,prepared,?_,result.1⟩
  exact ⟨⟨result.2.cursor.trans (kept 22 (by decide) (by decide)),result.2.bound.trans (kept 23 (by decide) (by decide))⟩,
    result.2.vertex.trans side.output,fun a ha => (Fin.ext (result.2.outside a (checkSep a ha))).trans (keep a ha),
    u,mu,side,result.2⟩

/-- At every compact rank the public triple of any normal return names the
actual routed selector and owned vertex, even when private packet values vary. -/
theorem strict_sound (ready : SideReady D A pub src r m) (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (capFit : declarationCap n d blocks b h s < 2^w)
    (directorySep : ∀ a ∈ src, a < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ a)
    (checkSep : ∀ a ∈ src, LocalRow.Protected n h actual (LocalRow.head (layout D A.power A.header) n b h K s) a)
    (subtotal : actual+(n+1) ≤ A.out) (scratch : LocalRow.head (layout D A.power A.header) n b h K s+8+h ≤ A.out)
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    Stored (readings mt) A.out ((CubeVisits.row D.axis D.pair D.high blocks).map (visit D.base D.stride D.select D.demand D.supply)) := by
  obtain ⟨x,z,_,pre,ret,_⟩ := strict_return_sound D A ready actual claimed rows input space labelsFit packetFit capFit
    directorySep checkSep run
  have done := strict_stored (D.withWords x z) A pre ret subtotal scratch
  intro i
  let xs := CubeVisits.row D.axis D.pair D.high blocks
  let j : Fin (xs.map (visit D.base D.stride D.select x z)).length := ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
  have hit := done j
  simp only [List.getElem_map] at hit ⊢
  exact hit

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamDeclarationChecks.lean
section

/-! # Declaration entries forced by actual returning owned-role visits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.LocalRow RoutingISA.CellDispatch Cube.Physical Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM

/-- Addresses of the table, subtotal workspace, and selector bank on the team that checks the row. -/
structure CheckAddresses where
  /-- Base of the powers of the alphabet size. -/
  powers : ℕ
  /-- Secondary header. -/
  header : ℕ
  /-- Physical selector and packet bank. -/
  bank : ℕ
  /-- Temporary row of recomputed subtotals. -/
  actual : ℕ
  /-- Dense table of advertised coordinate counts. -/
  claimed : ℕ

/-- The frame operands read by the strict and diagonal role programs. -/
def CheckAddresses.layout (v : CheckAddresses) (d blocks b h : ℕ) : OwnedRowSetup.Layout :=
  ⟨d,blocks,h*b,v.powers,v.header,v.bank⟩

/-- Concrete metadata and word values at the checker entry, after the scatter. The table
contains the received declaration. The subtotal area may initially contain arbitrary words. -/
structure CheckWords {n d w : ℕ} (blocks b h K s : ℕ) (v : CheckAddresses) (pub : Arg → Word w)
    (decl : LengthDeclaration n d) (x y : Fin d) (r : Bank w) (m : Memory w) : Prop where
  /-- Frame operands and addressable powers. -/
  loaded : (v.layout d blocks b h).Loaded n (readings pub) (readings m)
  /-- Actual-row pointer. -/
  actual : readings m v.header = v.actual
  /-- Claimed-row pointer. -/
  claimed : readings m (v.header+1) = v.claimed
  /-- All claimed table words came from the declaration. -/
  table : CubeLengths.StoredRows (readings m) v.claimed decl.2
  /-- The concrete scratch and table intervals fit and have the required order. -/
  space : Space (v.layout d blocks b h) w n b h K s (readings pub 0) v.actual v.claimed
  /-- Registers carry the decoded coordinate and the actual two grouping symbols. -/
  entry : OwnedStages.Entry decl.1 x y r

/-- The second program of a genuine strict-side return validates the declared counts of its
row against the actual selector fields surviving the scatter. -/
theorem strictRole_counts {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (select : Packet n d blocks → Selector n K h) (pair : Symbols d)
    {r m es t mt} (run : Runs pub mac (strictRole n b h K s) r m es t mt)
    (inputs : ∀ {gs u mu}, Runs pub mac (OwnedStages.strictSide n b h K s) r m gs u mu →
      ∃ v : CheckAddresses, CheckWords blocks b h K s v pub decl pair.val.1 pair.val.2 u mu ∧
        ∀ p : {p : Packet n d blocks // p.1.1 decl.1 = pair}, SelectorRead.Stored (readings mu)
          (v.bank+packetIndex p.val*bankWidth n b h K s) (select p.val))
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ j, decl.2 (Sym2.mk pair.val.1 pair.val.2) j = subtotals itemRow (crossCount b s select) decl.1
      (Sym2.mk pair.val.1 pair.val.2) j := by
  obtain ⟨_,u,mu,_,_,scatter,checked⟩ := seq_split run
  obtain ⟨v,z,stored⟩ := inputs scatter
  have ok := ((strictChecked_run pub mac u mu (v.layout d blocks b h) decl.1 pair b h K s
    v.actual v.claimed select decl.2 z.loaded z.actual z.claimed z.table z.space rfl labels packets cap
    stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checked).1
  exact fun j => (ok j).symm

/-- The repeated-symbol role validates its one complete singleton orientation. -/
theorem diagonalRole_counts {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (select : Packet n d blocks → Selector n K h) (x : Fin d)
    {r m es t mt} (run : Runs pub mac (diagonalRole n b h K s) r m es t mt)
    (inputs : ∀ {gs u mu}, Runs pub mac (OwnedStages.diagonalSide n) r m gs u mu →
      ∃ v : CheckAddresses, CheckWords blocks b h K s v pub decl x x u mu)
    (labels : d^(n+1) ≤ 2^w) (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ j, decl.2 (Sym2.mk x x) j = subtotals itemRow (crossCount b s select) decl.1 (Sym2.mk x x) j := by
  obtain ⟨_,u,mu,_,_,scatter,checked⟩ := seq_split run
  obtain ⟨v,z⟩ := inputs scatter
  have ok := ((diagonalChecked_run pub mac u mu (v.layout d blocks b h) decl.1 x b h K s
    v.actual v.claimed select decl.2 z.loaded z.actual z.claimed z.table z.space rfl labels cap
    z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checked).1
  exact fun j => (ok j).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamDeclarationReturn.lean
section

/-! # Recovering the unique declaration from the distributed native verifiers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA Cube.Physical Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM TeamRowPrepare

variable {Team : Type*} {w n d blocks b h K s : ℕ}

/-- Actual ordered-visit histories, their propagated memory state, and the owner cell read
by the dispatch instruction. These data are independent of the selector tuple. -/
structure DispatchScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (n b h K s : ℕ) where
  /-- The actual row dispatcher layout on each team. -/
  scanLayout : Team → Layout
  /-- All teams scan the same alphabet. -/
  dimension : ∀ team, (scanLayout team).d = d
  /-- Memory invariant at a real ordered-pair cursor. -/
  resident : Team → ℕ → Word w → Memory w → Prop
  /-- Native row-by-row history obtained from each team return. -/
  history : ∀ team, ∃ r m rows es t mt, resident team 0 (r 7) m ∧
    ReturnedRows (pub team) (mac team) (scanLayout team) (strictRole n b h K s) (diagonalRole n b h K s)
      0 r m rows es t mt
  /-- The memory invariant survives every reached native visit, including skipped rows. -/
  advance : ∀ team {q r m es t mt}, q < (scanLayout team).d*(scanLayout team).d → resident team q (r 7) m →
    ReadyRow (scanLayout team) (readings m) q (.ofWords r m) →
    Visit (pub team) (mac team) (scanLayout team) (strictRole n b h K s) (diagonalRole n b h K s) q r m es t mt →
    resident team (q+1) (t 7) mt
  /-- On the team assigned the first symbol, the actual owner probe identifies that team. -/
  owns : ∀ (x y : Fin d) {v : Word w} (m : Memory w), resident (owner x) (finProdFinEquiv (x,y)).val v m →
    readings m ((scanLayout (owner x)).ownerBase+x.val) = (scanLayout (owner x)).teamID

/-- The reached check states for a shared selector tuple in real team traversals. The
supplied facts concern only the addressed frame, table and selector words. -/
structure CheckedScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (decl : LengthDeclaration n d)
    (select : Packet n d blocks → Selector n K h) (b s : ℕ) extends DispatchScans owner pub mac n b h K s where
  /-- Addressed checker entry and stored selector words produced by an actual strict scatter.
  Only the lower owner's canonical orientation is used to recover a strict row. -/
  strict : ∀ (p : Symbols d) {r m gs u mu},
    resident (owner p.val.1) (finProdFinEquiv p.val).val (r 7) m →
    ReadyRow (scanLayout (owner p.val.1)) (readings m) (finProdFinEquiv p.val).val (.ofWords r m) →
    Runs (pub (owner p.val.1)) (mac (owner p.val.1)) (OwnedStages.strictSide n b h K s) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner p.val.1)) decl p.val.1 p.val.2 u mu ∧
      ∀ z : {z : Packet n d blocks // z.1.1 decl.1 = p}, SelectorRead.Stored (readings mu)
        (v.bank+packetIndex z.val*bankWidth n b h K s) (select z.val)
  /-- Addressed checker entry produced by an actual repeated-symbol scatter. -/
  diagonal : ∀ (x : Fin d) {r m gs u mu}, resident (owner x) (finProdFinEquiv (x,x)).val (r 7) m →
    ReadyRow (scanLayout (owner x)) (readings m) (finProdFinEquiv (x,x)).val (.ofWords r m) →
    Runs (pub (owner x)) (mac (owner x)) (OwnedStages.diagonalSide n) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner x)) decl x x u mu

variable {owner : Fin d → Team} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
    {decl : LengthDeclaration n d} {select : Packet n d blocks → Selector n K h}

/-- At the row's canonical owner, the diagonal and strict return paths both force the
advertised vector. This holds even when the strict pair has the same owner at both ends. -/
theorem CheckedScans.row_counts (runs : CheckedScans owner pub mac decl select b s)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ row j, decl.2 row j = subtotals itemRow (crossCount b s select) decl.1 row j := by
  have canonical (x y : Fin d) (order : x ≤ y) : ∀ j, decl.2 (Sym2.mk x y) j =
      subtotals itemRow (crossCount b s select) decl.1 (Sym2.mk x y) j := by
    let q := finProdFinEquiv (x,y)
    let team := owner x
    have shape := runs.dimension team
    obtain ⟨r,m,_,_,_,_,init,path⟩ := runs.history team
    obtain ⟨a,ma,ys,u,mu,resident,ready,visit⟩ := path.visit_at (runs.resident team) init
      (fun range hm ready visit => runs.advance team range hm ready visit) q.val (Nat.zero_le _) (by rw [shape]; exact q.isLt)
    have de : q.val / (runs.scanLayout team).d = x.val := by
      rw [shape]; exact congrArg (fun z : Fin d × Fin d => z.1.val) (finProdFinEquiv.symm_apply_apply (x,y))
    have re : q.val % (runs.scanLayout team).d = y.val := by
      rw [shape]; exact congrArg (fun z : Fin d × Fin d => z.2.val) (finProdFinEquiv.symm_apply_apply (x,y))
    have owns : readings ma ((runs.scanLayout team).ownerBase+q.val/(runs.scanLayout team).d) = (runs.scanLayout team).teamID :=
      de ▸ runs.owns x y ma resident
    cases visit with
    | skip miss => exact (miss owns).elim
    | offDiagonal _ different run =>
      have hxy : x < y := lt_of_le_of_ne order (fun eqn => different (de.trans ((congrArg Fin.val eqn).trans re.symm)))
      let pair : Symbols d := ⟨(x,y),hxy⟩
      exact strictRole_counts decl select pair run (fun scatter => runs.strict pair resident ready scatter) labels packets cap
    | onDiagonal _ same run =>
      have eqn : x = y := Fin.ext (de.symm.trans (same.trans re))
      subst y
      exact diagonalRole_counts decl select x run (fun scatter => runs.diagonal x resident ready scatter) labels cap
  intro row
  induction row using Sym2.inductionOn with
  | _ x y =>
    rcases le_total x y with hxy | hyx
    · exact canonical x y hxy
    · rw [Sym2.eq_swap (a := x) (b := y)]; exact canonical y x hyx

/-- All team checks and an actual public-minimum return force both the physical declaration
and every supplied total cell. The public scanner may be any team with the parsed table. -/
theorem CheckedScans.passes (runs : CheckedScans owner pub mac decl select b s)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w)
    {p : Arg → Word w} {mc : TeamOpcode.Macros w 8} {r : Bank w} {m : Memory w} {es t mt}
    (minRun : Runs p mc CubeLengths.publicMinimum r m es t mt) (fit : CubeLengths.Fits w (readings p) (readings m))
    (shape : (CubeLengths.layout (readings p) (readings m)).entries = d*d*(n+1))
    (dim : (CubeLengths.layout (readings p) (readings m)).coordinates = n+1)
    (index : (CubeLengths.layout (readings p) (readings m)).chosen = decl.1.val)
    (table : CubeLengths.StoredRows (readings m) (CubeLengths.layout (readings p) (readings m)).claimed decl.2) :
    passesLengths b s select decl ∧ ∀ j : Fin (n+1),
      readings m ((CubeLengths.layout (readings p) (readings m)).totals+j.val) = ∑ row, decl.2 row j := by
  obtain ⟨least,totals⟩ := publicMinimum_return decl minRun fit shape dim index table
  exact ⟨(rows_and_minimum_iff owner b s select decl).mp ⟨fun _ _ _ => runs.row_counts labels packets cap _,least⟩,totals⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamDeclarationEntries.lean
section

/-! # Constructing declaration-check evidence from the actual stage returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages RoutingISA.CellDispatch Physical Physical.Owned Cube.Tally Cube.Scatter VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The raw group program itself supplies its chronological history of ordered visits.
The initial vertex-pointer load and the outer cursor setup both preserve memory. -/
theorem ownedGroups_history {l : TeamRowPrepare.Layout} {resident : Memory w → Prop}
    (F : ScanFrame l (strictRole n b h K s) (diagonalRole n b h K s) resident pub mac)
    (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    {r : Bank w} {m : Memory w} {es t mt} (initial : resident m)
    (run : Runs pub mac (ownedGroups n b h K s) r m es t mt) :
    ∃ a rows gs u mu, ReturnedRows pub mac l (strictRole n b h K s) (diagonalRole n b h K s)
      0 a m rows gs u mu := by
  obtain ⟨_,v,mv,_,_,start,tail⟩ := seq_split run
  obtain ⟨_,u,mu,_,_,scanRun,_⟩ := seq_split tail
  have room : l.frame+78 < 2^w := by have h := fit.frameFit; omega
  obtain ⟨_,_,_,same⟩ := startVertices_return frame room rfl start
  subst mv
  obtain ⟨_,a,rows,gs,_,_,hist,_,_,_⟩ := scan_decode F fit frame initial scanRun
  exact ⟨a,rows,gs,u,mu,hist⟩

/-- Inverting a strict scatter supplies the checker's addressed metadata, sorted endpoint
registers and the very selector prefixes that it subsequently validates. This argument
uses the return on its actual private tape and accepts arbitrary values of the public claim. -/
theorem strict_check_words (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    {src : Set ℕ} {r m es u mu} (ready : SideReady D A pub src r m)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (directorySep : ∀ x ∈ src, x < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x)
    (scatter : Runs pub mac (strictSide n b h K s) r m es u mu) :
    ∃ v : CheckAddresses, CheckWords blocks b h K s v pub (D.axis,rows) D.pair.val.1 D.pair.val.2 u mu ∧
      ∀ p : {p : Packet n d blocks // p.1.1 D.axis = D.pair}, SelectorRead.Stored (readings mu)
        (v.bank+packetIndex p.val*bankWidth n b h K s) (D.select p.val) := by
  obtain ⟨x,z,exterior,_,_,_,result⟩ := strictSide_recover D A pub mac src r m ready scatter
  let E := D.withWords x z
  have streams := crossing_exterior D A x z exterior
  have entry : SideReady E A pub src r m := {ready with crosses := streams ▸ ready.crosses}
  have keep (a : ℕ) (ha : a ∈ src) : mu a = m a := by
    rcases directorySep a ha with low | high
    · exact result.source a ha low
    · exact result.above a ha high
  have im := input.transfer keep
  let v : CheckAddresses := ⟨A.power,A.header,D.base,actual,claimed⟩
  have retain (j : Reg) (hj : Control j) (h7 : j ≠ 7) : readings u j = readings r j :=
    congrArg Fin.val (result.keep j hj h7)
  refine ⟨v,⟨ready.protect.loaded ready.loaded keep,im.actualAt,im.claimedAt,im.table,space,?_⟩,?_⟩
  · exact ⟨(retain _ (by decide) (by decide)).trans ready.entry.zero,
      (retain _ (by decide) (by decide)).trans ready.entry.one,(retain _ (by decide) (by decide)).trans ready.entry.axis,
      (retain _ (by decide) (by decide)).trans ready.entry.left,(retain _ (by decide) (by decide)).trans ready.entry.right⟩
  · intro p
    simpa only [v,E,PacketRowData.withWords,OwnedVertex.bankAt,ready.stride] using
      stored_after_strictSide entry result p.val p.property

/-- Inverting the scalar scatter retains the advertised diagonal row independently of the
private singleton bits. The local declaration checker thus receives the actual table. -/
theorem diagonal_check_words (v : CheckAddresses) (decl : LengthDeclaration n d) (x : Fin d)
    (D : SingleRowData n d (blocks*(h*b))) (axis : D.axis = decl.1) (left : D.left = x) (right : D.right = x)
    {src : Set ℕ} {r m es u mu} (en : Entry D.axis D.left D.right r)
    (sel : r 36 = DiagonalResidueRAM.word w D.selector) (cross : r 37 = DiagonalResidueRAM.word w D.crossing)
    (loaded : (v.layout d blocks b h).Loaded n (readings pub) (readings m))
    (protection : Protected (v.layout d blocks b h) n (pub 0).val src)
    (space : LocalRow.Space (v.layout d blocks b h) w n b h K s (readings pub 0) v.actual v.claimed)
    (input : CheckImage (v.layout d blocks b h) src n v.actual v.claimed decl.2 m)
    (prepared : D.PreparedRow src m) (fZ : (pub 0).val+56 ∈ src) (fB : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (room : SingleRoom w n d (blocks*(h*b)) (pub 0).val D.bank)
    (scatter : Runs pub mac (diagonalSide n) r m es u mu) : CheckWords blocks b h K s v pub decl x x u mu := by
  let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
  obtain ⟨_,_,kept,_,_,out⟩ := singleStage_recover pub mac (v.layout d blocks b h) D src r m en sel cross
    loaded space.frameFit prepared fZ fB zAt bankAt room.frameFit room.keys room.allocation scatter
  have eprep : E.PreparedRow src m := D.prepared_withTape _ m prepared
  have keep (j : ℕ) (hj : j ∈ src) : mu j = m j := (congrFun out j).trans (E.before_source m eprep _ j hj)
  have im := input.transfer keep
  refine ⟨protection.loaded loaded keep,im.actualAt,im.claimedAt,im.table,space,?_⟩
  simpa only [axis,left,right] using en.keep kept

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamScheduledMinimum.lean
section

/-! # The minimum check on columns materialized by the signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA Cube.Physical VPVNP.BurstRAM

/-- Exact columns in the actual output of the declaration parser. Every summand is the
word at the matching dense-array offset, including padding zeros. -/
theorem columns_of_decoded (dyn : HeaderDecode.Layout) (l : CubeLengths.Layout) (initial : ℕ → ℕ)
    (dense : l.claimed = dyn.dense) (target : l.totals = dyn.totals) (dim : l.coordinates = dyn.a)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense) :
    CubeLengths.ColumnsAgree l (dyn.finalImage initial) (dyn.d*dyn.d) := by
  intro j hj
  have hj' : j < dyn.a := dim ▸ hj
  rw [target,dyn.finalTotal initial hj']
  unfold CubeLengths.columnPrefix
  rw [dim,dense]
  apply Finset.sum_congr rfl
  intro k hk
  apply (dyn.finalEntry initial ?_ separate).symm
  calc k*dyn.a+j < (k+1)*dyn.a := by rw [Nat.add_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right _ (Finset.mem_range.mp hk)

/-- Every schedule return of the header decoder and the following minimum check forces
all total words and the first minimum. The native decoder writes these sums itself. -/
theorem scheduledMinimum_return {w n d : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (dyn : HeaderDecode.Layout) {r : Bank w} {m : Memory w}
    {es u mu fs t mt} (decode : Runs pub mac HeaderDecode.program r m es u mu)
    (minimum : Runs pub mac CubeLengths.minimum u mu fs t mt)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings pub) (readings m))
    (primary : readings pub 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = d) (axes : dyn.a = n+1) :
    let l := CubeLengths.layout (readings pub) (readings mu)
    CubeLengths.Fits w (readings pub) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      decl.1 = firstMinimum (fun j => ∑ row, decl.2 row j) ∧
        ∀ j : Fin (n+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  intro l fit dense target dim index table
  have img : readings mu = dyn.finalImage (readings m) := ((HeaderDecode.program_run dyn r m fits atFrame
    primary header totalsRoom separate sumRoom).sound decode).2
  have columns : CubeLengths.ColumnsAgree l (readings mu) (d*d) := by
    rw [img,← radix]
    exact columns_of_decoded dyn l (readings m) dense target dim separate
  have least := ((CubeLengths.minimum_run (mac := mac) u mu fit).sound minimum).1
  exact ((CubeLengths.public_iff table (dim.trans axes) index).mp ⟨columns,least⟩).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterSelectorPrefix.lean
section

/-! # Unique recovery of the physical selectors from a complete common prefix

At any fixed advertised coordinate the accepted packet trials determine the
order of the fixed-width selector words. Each valid little-endian ordinal
chooses exactly one summand. A short prefix, a long prefix, or an unused
ordinal fails the decoding test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.BurstRAM VPVNP.RAMSerialization

variable {n K h : ℕ}

/-- Decode one complete selector field by the same little-endian ordinal used by the native reader. -/
def decodeSelector (n K h : ℕ) (bs : List Bool) : Option (Selector n K h) :=
  if hl : bs.length = selectorWidth n K h then
    let a := (VPVNP.RAMSerialization.wordBits (selectorWidth n K h)).symm (fun j => bs[j.val]'(by rw [hl]; exact j.isLt))
    if ha : a.val < Fintype.card (Selector n K h) then some ((selectorOrder n K h).symm ⟨a.val,ha⟩) else none
  else none

/-- Decoding a selected summand's physical prefix returns that summand. -/
theorem decodeSelector_encode (u : Selector n K h) : decodeSelector n K h (selectorStream u) = some u := by
  let a : Word (selectorWidth n K h) := ⟨(selectorOrder n K h u).val,
    (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩
  have eq : (VPVNP.RAMSerialization.wordBits _).symm (fun j : Fin (selectorWidth n K h) =>
      (selectorStream u)[j.val]'(by rw [selectorStream_length]; exact j.isLt)) = a := by
    apply (VPVNP.RAMSerialization.wordBits _).injective
    rw [Equiv.apply_symm_apply]
    funext j
    simp only [selectorStream,List.getElem_ofFn]
    rfl
  simp only [decodeSelector,dite_eq_left (selectorStream_length u),eq]
  have ha : a.val < Fintype.card (Selector n K h) := (selectorOrder n K h u).isLt
  rw [dite_eq_left ha]
  exact congrArg some ((selectorOrder n K h).symm_apply_apply u)

/-- A raw word decodes precisely when it is the unique correct physical selector encoding. -/
theorem decodeSelector_iff (bs : List Bool) (u : Selector n K h) :
    decodeSelector n K h bs = some u ↔ bs = selectorStream u := by
  constructor
  · unfold decodeSelector
    split
    · rename_i hl
      dsimp only
      split
      · rename_i ha
        intro hu
        obtain rfl := Option.some.inj hu
        apply List.ext_getElem (hl.trans (selectorStream_length _).symm)
        intro j hj _
        let k : Fin (selectorWidth n K h) := ⟨j,hl ▸ hj⟩
        have eq := congrFun ((VPVNP.RAMSerialization.wordBits (selectorWidth n K h)).apply_symm_apply
          (fun t => bs[t.val]'(by rw [hl]; exact t.isLt))) k
        simp only [selectorStream,List.getElem_ofFn,Equiv.apply_symm_apply]
        exact eq.symm
      · simp
    · simp
  · rintro rfl
    exact decodeSelector_encode _

/-- Decode the exact number of summands in the physical packet trial list. -/
def decodeSelectors (n K h : ℕ) : ℕ → List Bool → Option (List (Selector n K h))
  | 0,bs => if bs = [] then some [] else none
  | k+1,bs => do
      let u ← decodeSelector n K h (bs.take (selectorWidth n K h))
      let us ← decodeSelectors n K h k (bs.drop (selectorWidth n K h))
      return u::us

/-- A raw prefix is accepted exactly for the ordered list of actual selectors whose
native bit encodings concatenate to that prefix. This includes zero-width selector fields. -/
theorem decodeSelectors_iff (count : ℕ) (bs : List Bool) (us : List (Selector n K h)) :
    decodeSelectors n K h count bs = some us ↔ us.length = count ∧ bs = us.flatMap selectorStream := by
  induction count generalizing bs us with
  | zero =>
    cases bs <;> cases us <;> simp [decodeSelectors]
  | succ k ih =>
    simp only [decodeSelectors,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,decodeSelector_iff,ih]
    constructor
    · rintro ⟨u,head,tail,⟨len,rest⟩,rfl⟩
      exact ⟨by simp [len],by rw [List.flatMap_cons,← head,← rest,List.take_append_drop]⟩
    · cases us with
      | nil => simp
      | cons u us =>
        rintro ⟨len,rfl⟩
        refine ⟨u,?_,us,⟨by simpa using len,?_⟩,rfl⟩
        · rw [List.flatMap_cons,← selectorStream_length u,List.take_append_length]
        · rw [List.flatMap_cons,← selectorStream_length u,List.drop_append_length]

/-- Native fixed-width decoding of a valid symbol-pair prefix visits exactly the
summands at the true physical packets in their increasing trial order. -/
theorem commonSelectors_decode {d blocks : ℕ} (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (sym : Symbols d) :
    decodeSelectors n K h (packetVisits blocks i sym).length (commonSelectors select i sym) =
      some ((packetVisits blocks i sym).map select) := by
  apply (decodeSelectors_iff ..).mpr
  exact ⟨List.length_map _,by simp [commonSelectors,List.flatMap_map,Function.comp_def]⟩

/-- At a fixed grouping coordinate, equality of all shared selector prefixes
forces equality of the complete selector tuple, including packets on different rows. -/
theorem commonSelectors_injective {d blocks : ℕ} (i : Fin (n+1))
    {u v : Packet n d blocks → Selector n K h}
    (eq : ∀ sym : Symbols d, commonSelectors u i sym = commonSelectors v i sym) : u = v := by
  funext p
  let sym := p.1.1 i
  have decoded := (commonSelectors_decode u i sym).symm.trans
    ((congrArg (decodeSelectors n K h (packetVisits blocks i sym).length) (eq sym)).trans
      (commonSelectors_decode v i sym))
  exact List.map_inj_left.mp (Option.some.inj decoded) p ((mem_packetVisits ..).mpr rfl)

/-- For an advertised grouping coordinate, the collection of all raw shared selector
prefixes passes exactly when one complete tuple of physical selectors realizes them.
The grouping coordinate is fixed before this test, so its later minimality check can
use the reconstructed summands. -/
theorem validPrefixes_iff_existsUnique {d blocks : ℕ} (i : Fin (n+1)) (raw : Symbols d → List Bool) :
    (∀ sym, (decodeSelectors n K h (packetVisits blocks i sym).length (raw sym)).isSome) ↔
      ∃! u : Packet n d blocks → Selector n K h, ∀ sym, raw sym = commonSelectors u i sym := by
  classical
  constructor
  · intro valid
    choose us read using fun sym => Option.isSome_iff_exists.mp (valid sym)
    have decode (sym : Symbols d) := (decodeSelectors_iff ..).mp (read sym)
    have index (sym : Symbols d) (p : Packet n d blocks) (hp : p.1.1 i = sym) :
        (packetVisits blocks i sym).idxOf p < (us sym).length := by
      rw [(decode sym).1]
      exact List.idxOf_lt_length_iff.mpr ((mem_packetVisits ..).mpr hp)
    let u (p : Packet n d blocks) := (us (p.1.1 i))[(packetVisits blocks i (p.1.1 i)).idxOf p]'(index _ _ rfl)
    have atIndex (sym : Symbols d) (p : Packet n d blocks) (hp : p.1.1 i = sym) :
        u p = (us sym)[(packetVisits blocks i sym).idxOf p]'(index sym p hp) := by subst sym; rfl
    have hu (sym : Symbols d) : (packetVisits blocks i sym).map u = us sym := by
      apply List.ext_getElem ((List.length_map _).trans (decode sym).1.symm)
      intro k hk _
      have kl : k < (packetVisits blocks i sym).length := by simpa using hk
      let p := (packetVisits blocks i sym)[k]
      have mem : p ∈ packetVisits blocks i sym := List.getElem_mem kl
      have ord : (packetVisits blocks i sym).idxOf p = k := (packetVisits_nodup ..).idxOf_getElem k kl
      simpa only [List.getElem_map,ord] using atIndex sym p ((mem_packetVisits ..).mp mem)
    have field (sym : Symbols d) : raw sym = commonSelectors u i sym := by
      exact (decode sym).2.trans (by rw [← hu sym]; simp [commonSelectors,List.flatMap_map,Function.comp_def])
    exact ⟨u,field,fun v hv => commonSelectors_injective i fun sym => (hv sym).symm.trans (field sym)⟩
  · rintro ⟨u,fields,_⟩ sym
    rw [fields sym,commonSelectors_decode]
    rfl

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRawDeclaration.lean
section

/-! # Recovering one global selector tuple from real canonical-owner returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch Physical Physical.Owned Tally Scatter TeamRowPrepare VPVNP.BurstRAM

variable {Team : Type*} {w n d blocks b h K s : ℕ}

/-- On a strict row its public selector word identifies every physical selector at that row.
Assignments on other rows do not enter this equality. -/
theorem equal_selectors_at {i : Fin (n+1)} {sym : Symbols d} {u v : Packet n d blocks → Selector n K h}
    (eqn : commonSelectors u i sym = commonSelectors v i sym) (p : Packet n d blocks) (row : p.1.1 i = sym) :
    u p = v p := by
  have decoded := (commonSelectors_decode u i sym).symm.trans ((congrArg
    (decodeSelectors n K h (packetVisits blocks i sym).length) eqn).trans (commonSelectors_decode v i sym))
  exact List.map_inj_left.mp (Option.some.inj decoded) p ((mem_packetVisits ..).mpr row)

/-- Raw-prefix evidence on actual scatter returns. Each canonical owner supplies its own
selector witnesses and the corresponding physically stored words; no global tuple is given. -/
structure RawScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (decl : LengthDeclaration n d) (raw : Symbols d → List Bool)
    (blocks b h K s : ℕ) extends DispatchScans owner pub mac n b h K s where
  /-- The actual lower-owner strict scatter observed the received selector prefix and left
  its decoded fields in the final packet bank. -/
  strict : ∀ (p : Symbols d) {r m gs u mu},
    resident (owner p.val.1) (finProdFinEquiv p.val).val (r 7) m →
    ReadyRow (scanLayout (owner p.val.1)) (readings m) (finProdFinEquiv p.val).val (.ofWords r m) →
    Runs (pub (owner p.val.1)) (mac (owner p.val.1)) (OwnedStages.strictSide n b h K s) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner p.val.1)) decl p.val.1 p.val.2 u mu ∧
      ∃ localSelect : Packet n d blocks → Selector n K h, raw p = commonSelectors localSelect decl.1 p ∧
        ∀ z : {z : Packet n d blocks // z.1.1 decl.1 = p}, SelectorRead.Stored (readings mu)
          (v.bank+packetIndex z.val*bankWidth n b h K s) (localSelect z.val)
  /-- Repeated-symbol scatters restore the corresponding native checker inputs. -/
  diagonal : ∀ (x : Fin d) {r m gs u mu}, resident (owner x) (finProdFinEquiv (x,x)).val (r 7) m →
    ReadyRow (scanLayout (owner x)) (readings m) (finProdFinEquiv (x,x)).val (.ofWords r m) →
    Runs (pub (owner x)) (mac (owner x)) (OwnedStages.diagonalSide n) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner x)) decl x x u mu

variable {owner : Fin d → Team} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
    {decl : LengthDeclaration n d} {raw : Symbols d → List Bool}

/-- The square scan actually entered the lower owner's strict role for every increasing
symbol pair. Inverting the role sequence extracts the scatter's real chronological prefix. -/
theorem DispatchScans.strict_visit (scans : DispatchScans owner pub mac n b h K s) (p : Symbols d) :
    let team := owner p.val.1
    let q := (finProdFinEquiv p.val).val
    ∃ r m es u mu, scans.resident team q (r 7) m ∧ ReadyRow (scans.scanLayout team) (readings m) q (.ofWords r m) ∧
      Runs (pub team) (mac team) (OwnedStages.strictSide n b h K s) r m es u mu := by
  intro team q
  obtain ⟨r,m,_,_,_,_,start,returned⟩ := scans.history team
  have inRange : q < (scans.scanLayout team).d*(scans.scanLayout team).d := by
    rw [scans.dimension]; exact (finProdFinEquiv p.val).isLt
  obtain ⟨v,mv,_,y,my,reachable,ready,visit⟩ := returned.visit_at (scans.resident team) start
    (fun range hm h v => scans.advance team range hm h v) q (Nat.zero_le _) inRange
  have left : q/(scans.scanLayout team).d = p.val.1.val := by
    rw [scans.dimension]; exact congrArg (fun a : Fin d × Fin d => a.1.val) (finProdFinEquiv.symm_apply_apply p.val)
  have right : q%(scans.scanLayout team).d = p.val.2.val := by
    rw [scans.dimension]; exact congrArg (fun a : Fin d × Fin d => a.2.val) (finProdFinEquiv.symm_apply_apply p.val)
  have owns := scans.owns p.val.1 p.val.2 mv reachable
  cases visit with
  | skip miss => exact (miss (left ▸ owns)).elim
  | onDiagonal _ same => exact ((ne_of_lt p.property) (Fin.ext (left.symm.trans (same.trans right)))).elim
  | offDiagonal _ _ run =>
    obtain ⟨es,u,mu,_,_,scatter,_⟩ := seq_split run
    exact ⟨v,mv,es,u,mu,reachable,ready,scatter⟩

/-- Native lower-owner returns give one unique global selector function. Its row prefixes
agree with the delivered words, and its values inhabit all the reached physical checker
banks, including after both singleton orientations and the vertex-directory stage. -/
theorem RawScans.recover (scans : RawScans owner pub mac decl raw blocks b h K s) :
    ∃! u : Packet n d blocks → Selector n K h,
      (∀ p : Symbols d, raw p = commonSelectors u decl.1 p) ∧ Nonempty (CheckedScans owner pub mac decl u b s) := by
  have valid (p : Symbols d) : (decodeSelectors n K h (packetVisits blocks decl.1 p).length (raw p)).isSome := by
    obtain ⟨_,_,_,_,_,resident,ready,run⟩ := scans.toDispatchScans.strict_visit p
    obtain ⟨_,_,localSelect,he,_⟩ := scans.strict p resident ready run
    rw [he,commonSelectors_decode]
    rfl
  obtain ⟨u,words,unique⟩ := (validPrefixes_iff_existsUnique decl.1 raw).mp valid
  refine ⟨u,⟨words,⟨{ toDispatchScans := scans.toDispatchScans, strict := ?_, diagonal := scans.diagonal }⟩⟩,
    fun v hv => unique v hv.1⟩
  intro p r m gs y my resident ready run
  obtain ⟨v,data,localSelect,he,stored⟩ := scans.strict p resident ready run
  exact ⟨v,data,fun z => equal_selectors_at (he.symm.trans (words p)) z.val z.property ▸ stored z⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
