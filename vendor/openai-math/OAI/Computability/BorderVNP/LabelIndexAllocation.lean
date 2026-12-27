-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.CubeHostScatterCoupling
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.RoutingISANativeTags
import Mathlib.Tactic.IntervalCases
import OAI.Computability.BorderVNP.CubeLabelISASelect

-- OAI/Computability/BorderVNP/CubeHostScatterRows.lean
section

/-! # Native row and owner tests before entering the per-bit host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The public registers and the outer index survive the read-only address stages. -/
def KeepsDirectory (c : Code) : Prop := ∀ j : Reg,
  (j.val ≤ 13 ∨ 24 ≤ j.val ∧ j.val ≤ 29) → c.keeps j = true

set_option maxHeartbeats 1500000 in
instance (c : Code) : Decidable (KeepsDirectory c) := by
  unfold KeepsDirectory
  infer_instance

/-- Extend a bounded run with the configuration and index retained by its actual instruction sequence. -/
theorem keep_directory {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {l : Layout} {i cost : ℕ} {P : NatState → Prop} {s : Bank w} {m : Memory w}
    (run : BoundedRun pub macros c s m cost P) (hk : KeepsDirectory c)
    (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i) :
    BoundedRun pub macros c s m cost (fun z => l.Ready z ∧ z.reg 13 = i ∧ P z) := by
  obtain ⟨es,t,mt,hr,hc,hpost⟩ := run
  refine ⟨es,t,mt,hr,hc,?_,?_,hpost⟩
  · intro j hj
    have keep := hr.keepsReg (hk j (by omega))
    exact (congrArg Fin.val keep).trans (ready j hj)
  · exact (congrArg Fin.val (hr.keepsReg (hk 13 (by decide)))).trans idx

/-- Load both cells and the width from the actual three-word record. -/
def readRow : Code := .block [
  .binary .mul 30 3 13,.binary .add 30 4 30,.load 31 30,
  .binary .add 30 30 1,.load 32 30,.binary .add 30 30 1,.load 15 30]

/-- Actual input columns resident before a team decides whether it owns this endpoint. -/
structure Header (l : Layout) (before : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  /-- Stable configuration and row index. -/
  ready : l.Ready z
  /-- Current physical cable row. -/
  index : z.reg 13 = i
  /-- Actual width and both old cell numbers. -/
  fields : z.reg 15 = l.width before i ∧ z.reg 31 = l.cell before i false ∧ z.reg 32 = l.cell before i true

/-- Every address in this row's physical input list still contains its original word. -/
theorem Layout.Frozen.read {l : Layout} {before mem : ℕ → ℕ} (f : l.Frozen before mem) {i : ℕ}
    (hi : i < l.count) (side : Bool) (x : ℕ) (hx : x ∈ l.rowReads before i side) :
    mem x = before x := f x ⟨i,hi,side,Or.inl hx⟩

/-- The actual native descriptor read returns the untouched source, destination and width words. -/
theorem run_readRow {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (frozen : l.Frozen before (readings m)) :
    BoundedRun pub macros readRow s m readRow.slots (fun z => Header l before i z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have r1 : z.reg 1 = 1 := ready 1 (by decide)
  have r3 : z.reg 3 = 3 := ready 3 (by decide)
  have r4 : z.reg 4 = l.cables := ready 4 (by decide)
  have r13 : z.reg 13 = i := idx
  have rsrc : z.mem (l.cables+3*i) = l.cell before i false := frozen.read hi false _ (by simp [Layout.rowReads])
  have rdst : z.mem (l.cables+3*i+1) = l.cell before i true := frozen.read hi false _ (by simp [Layout.rowReads])
  have rwid : z.mem (l.cables+3*i+1+1) = l.width before i := frozen.read hi false (l.cables+3*i+2) (by simp [Layout.rowReads])
  have safe : readRow.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [readRow,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r1,r3,r4,r13]
    have := fit.directory
    omega
  have base := keep_directory (readRow.runFixed pub macros s m safe) (by decide) ready idx
  apply base.mono le_rfl
  rintro _ ⟨hready,hi',rfl⟩
  change Header l before i (readRow.fixedEval (readings pub) z) ∧ (readRow.fixedEval (readings pub) z).mem = z.mem
  refine ⟨⟨hready,hi',?_⟩,?_⟩ <;>
    simp (config := {decide := true}) [readRow,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      r1,r3,r4,r13,rsrc,rdst,rwid]

/-- The real cell-owner lookup uses the first word of the two-word per-cell directory. -/
def readOwner (side : Bool) : Code := .block [
  .copy 33 (if side then 32 else 31), .binary .mul 34 2 33,.binary .add 34 9 34,.load 35 34]

/-- Resident header and owner address, before the conditional branch. -/
structure Owner (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) (z : NatState) extends Header l before i z where
  /-- Pointer to this cell's two-word owner and bit-bank entry. -/
  pointer : z.reg 34 = l.cells+2*l.cell before i side
  /-- Actual team read from the pointed cell. -/
  owner : z.reg 35 = l.owner before i side

/-- Executing the live row's owner lookup does not visit any of its bits. -/
theorem run_readOwner {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (head : Header l before i (.ofWords s m)) (frozen : l.Frozen before (readings m))
    (nonzero : l.width before i ≠ 0) (cross : l.cell before i false ≠ l.cell before i true) :
    BoundedRun pub macros (readOwner side) s m (readOwner side).slots (fun z => Owner l before i side z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have r2 : z.reg 2 = 2 := head.ready 2 (by decide)
  have r9 : z.reg 9 = l.cells := head.ready 9 (by decide)
  have r15 : z.reg 15 = l.width before i := head.fields.1
  have r31 : z.reg 31 = l.cell before i false := head.fields.2.1
  have r32 : z.reg 32 = l.cell before i true := head.fields.2.2
  have ptr := fit.ownerFit i hi side nonzero cross
  have rmem : z.mem (l.cells+2*l.cell before i side) = l.owner before i side := frozen.read hi side _ (by simp [Layout.rowReads])
  have safe : (readOwner side).fixedSafe w (readings pub) z := by
    cases side <;> simp (config := {decide := true}) [readOwner,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r2,r9,r31,r32] <;> omega
  have base := keep_directory ((readOwner side).runFixed pub macros s m safe) (by cases side <;> decide) head.ready head.index
  apply base.mono le_rfl
  rintro _ ⟨hready,hidx,rfl⟩
  change Owner l before i side ((readOwner side).fixedEval (readings pub) z) ∧ ((readOwner side).fixedEval (readings pub) z).mem = z.mem
  refine ⟨⟨⟨hready,hidx,?_⟩,?_,?_⟩,?_⟩
  all_goals cases side <;> simp (config := {decide := true}) [readOwner,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,r2,r9,r15,r31,r32,rmem]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeHostScatterCache.lean
section

/-! # Resolving physical label, ordinal, metadata and endpoint pointers on an owned live row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Native cache fill after the owner check. Registers 15 through 22 are the exact
per-cable ABI for the inner bit copy. -/
def cache (side : Bool) : Code := .block [
  .constant 21 (if side then 1 else 0),
  .binary .add 36 6 31,.load 36 36,.binary .add 37 6 32,.load 37 37,
  .binary .mul 16 36 7,.binary .add 16 16 37,.binary .add 37 8 13,.load 17 37,
  .binary .mul 37 3 16,.binary .add 37 11 37,.load 18 37,.binary .add 37 37 1,.load 19 37,
  .binary .add 37 37 1,.load 20 37,.binary .add 34 34 1,.load 22 34,
  .binary .mul 37 2 13,.binary .add 37 10 37,.binary .add 37 37 21,.load 37 37,.binary .add 22 22 37]

set_option maxHeartbeats 2000000 in
/-- Execute all address calculations and reads of the native scatter ABI on the actual input rows. -/
theorem run_cache {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (h : Owner l before i side (.ofWords s m))
    (frozen : l.Frozen before (readings m)) (owned : l.Owned before i side) :
    BoundedRun pub macros (cache side) s m (cache side).slots (fun z => l.Ready z ∧ z.reg 13 = i ∧
      (l.cached before i side).Ready z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have r0 : z.reg 0 = 0 := h.ready 0 (by decide)
  have r1 : z.reg 1 = 1 := h.ready 1 (by decide)
  have r2 : z.reg 2 = 2 := h.ready 2 (by decide)
  have r3 : z.reg 3 = 3 := h.ready 3 (by decide)
  have r6 : z.reg 6 = l.labels := h.ready 6 (by decide)
  have r7 : z.reg 7 = l.alphabet := h.ready 7 (by decide)
  have r8 : z.reg 8 = l.ordinals := h.ready 8 (by decide)
  have r10 : z.reg 10 = l.relative := h.ready 10 (by decide)
  have r11 : z.reg 11 = l.pairs := h.ready 11 (by decide)
  have r12 : z.reg 12 = l.singles := h.ready 12 (by decide)
  have r13 : z.reg 13 = i := h.index
  have r15 : z.reg 15 = l.width before i := h.fields.1
  have r24 : z.reg 24 = l.packets := h.ready 24 (by decide)
  have r25 : z.reg 25 = l.blocks := h.ready 25 (by decide)
  have r26 : z.reg 26 = l.bc := h.ready 26 (by decide)
  have r27 : z.reg 27 = l.bankWidth := h.ready 27 (by decide)
  have r28 : z.reg 28 = l.selectorWidth := h.ready 28 (by decide)
  have r31 : z.reg 31 = l.cell before i false := h.fields.2.1
  have r32 : z.reg 32 = l.cell before i true := h.fields.2.2
  have r34 : z.reg 34 = l.cells+2*l.cell before i side := h.pointer
  have rd (a : ℕ) (ha : a ∈ l.rowReads before i side) : z.mem a = before a := frozen.read hi side a ha
  have ha := fit.rowFit i hi side owned
  let a := l.pairs + 3*l.key before i
  let s0 := l.labels+l.cell before i false
  let s1 := l.labels+l.cell before i true
  let e0 := l.cells+2*l.cell before i side+1
  let e1 := l.relative+2*i+side.toNat
  have rs0 := rd s0 (by simp [Layout.rowReads,s0])
  have rs1 := rd s1 (by simp [Layout.rowReads,s1])
  have rord := rd (l.ordinals+i) (by simp [Layout.rowReads])
  have ra := rd a (by simp [Layout.rowReads,a])
  have rb := rd (a+1) (by simp [Layout.rowReads,a])
  have rc := rd (a+1+1) (by simp [Layout.rowReads,a,Nat.add_assoc])
  have re0 := rd e0 (by simp [Layout.rowReads,e0])
  have re1 := rd e1 (by simp [Layout.rowReads,e1])
  have ka : before s0*l.alphabet+before s1 = l.key before i := rfl
  have a0 := ha s0 (by simp [Layout.rowReads,s0])
  have a1 := ha s1 (by simp [Layout.rowReads,s1])
  have ao := ha (l.ordinals+i) (by simp [Layout.rowReads])
  have ab := ha (a+2) (by simp [Layout.rowReads,a])
  have ae0 := ha e0 (by simp [Layout.rowReads,e0])
  have ae1 := ha e1 (by simp [Layout.rowReads,e1])
  have adest : before e0 + before e1 < 2^w := by
    have hh := fit.destFit i hi side owned
    change before e0 + before e1 + _ ≤ 2^w at hh
    have hpos := owned.1
    omega
  have sf : (if side then (1 : Word 8) else 0).val = side.toNat := by cases side <;> rfl
  have spos : side.toNat < 2^w := (Bool.toNat_le side).trans_lt (by have := (s 3).isLt; change (s 3).val = 3 at r3; omega)
  dsimp only [s0,s1,a,e0,e1] at rs0 rs1 re0 re1 ka ra rb rc adest
  have safe : (cache side).fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [cache,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r1,r2,r3,r6,r7,r8,r10,r11,r13,r31,r32,r34,sf,spos,
      rs0,rs1,ka,re0,re1,adest]
    dsimp only [s0,s1,a,e0,e1] at *
    omega
  have run := keep_directory ((cache side).runFixed pub macros s m safe) (by cases side <;> decide) h.ready h.index
  apply run.mono le_rfl
  rintro _ ⟨hr,hi',rfl⟩
  refine ⟨hr,hi',?_,?_⟩
  · change BitFields.Ready (l.cached before i side) ((cache side).fixedEval (readings pub) z)
    simp (config := {decide := true}) [cache,Code.block,Code.fixedEval,Code.evalNat,addressOp,BitFields.Ready,
      BitFields.read,Layout.cached,Layout.dest,r0,r1,r2,r3,r6,r7,r8,r10,r11,r12,r13,r15,r24,r25,r26,r27,r28,
      r31,r32,r34,sf,rs0,rs1,ka,rord,ra,rb,rc,re0,re1]
  · simp [cache,Code.block,Code.fixedEval,NatState.ofWords]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeHostScatterEnd.lean
section

/-! # Skipping empty, internal and nonowned cable intervals before the bit traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The two directory comparisons and the owner test precede the physical bit loop. -/
def visit (side : Bool) : Code := .seq readRow (.ifEq 15 0 .nop (.ifEq 31 32 .nop
  (.seq (readOwner side) (.ifEq 35 29 (.seq (cache side) scatterBits) .nop))))

/-- Constant upper bound for reading one endpoint, with no contribution from its bit span. -/
def visitOverhead (side : Bool) := readRow.slots+(readOwner side).slots+(cache side).slots+6

private theorem branch {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {ticks : ℕ} {P : NatState → Prop} (x y : Reg)
    (h : BoundedRun pub macros (if s x = s y then a else b) s m ticks P) :
    BoundedRun pub macros (.ifEq x y a b) s m (1+ticks) P := by
  obtain ⟨es,t,mt,r,hc,hp⟩ := h
  exact ⟨_,t,mt,Runs.ifEq r, (show 1+traceCost es ≤ 1+ticks from Nat.add_le_add_left hc 1),hp⟩

private def Restored (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 13 = i ∧ z.mem = l.copyEnd before mem i side

private theorem inactive {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i) (hm : readings m = mem)
    (hn : ¬l.Owned before i side) {ticks : ℕ} (room : 1 ≤ ticks) :
    BoundedRun pub macros .nop s m ticks (Restored l before mem i side) := by
  apply ((Code.nop).runFixed pub macros s m trivial).mono room
  rintro _ rfl
  refine ⟨ready,idx,?_⟩
  change readings m = _
  funext a
  simp [Layout.copyEnd,hn,hm]

private theorem owned_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before mem : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (owner : Owner l before i side (.ofWords s m))
    (hm : readings m = mem) (frozen : l.Frozen before mem) (yes : l.Owned before i side) :
    BoundedRun pub macros (.seq (cache side) scatterBits) s m
      ((cache side).slots+(2+l.bits before i side*(scatterStep.slots+1))) (Restored l before mem i side) := by
  have fr : l.Frozen before (readings m) := hm.symm ▸ frozen
  have c := run_cache pub macros l before fit hi side s m owner fr yes
  apply c.seq
  intro u mu hu
  let f := l.cached before i side
  have sep (j : ℕ) (hj : j < f.width) := fit.source_outside hi yes j hj
  have inner := run_scatterBits pub macros f (fit.cached hi yes) sep u mu hu.2.2.1
  apply inner.mono (by simp [Layout.bits,yes,f,Layout.cached])
  rintro z ⟨kept,_,hz⟩
  refine ⟨fun j hj => (kept j (by omega) (by intro e; subst j; norm_num at hj)).trans (hu.1 j hj),
    (kept 13 (by decide) (by decide)).trans hu.2.1,?_⟩
  have he : readings mu = mem := (show readings mu = readings m from hu.2.2.2).trans hm
  exact hz.trans ((congrArg (fun m' => f.image m' f.width) he).trans (frozen.image_eq hi yes))

/-- One physical endpoint requires bounded metadata time and one constant-cost bit copy per
owned bit. Internal cables, padding rows and foreign cells incur only metadata time. -/
theorem run_visit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (frozen : l.Frozen before (readings m)) :
    BoundedRun pub macros (visit side) s m (visitOverhead side+l.bits before i side*(scatterStep.slots+1))
      (fun z => l.Ready z ∧ z.reg 13 = i ∧ z.mem = l.copyEnd before (readings m) i side) := by
  let P := Restored l before (readings m) i side
  let ticks := (cache side).slots+(2+l.bits before i side*(scatterStep.slots+1))
  let go := Code.seq (readOwner side) (.ifEq 35 29 (.seq (cache side) scatterBits) .nop)
  let live := Code.ifEq 31 32 .nop go
  let tail := Code.ifEq 15 0 .nop live
  have run := (run_readRow pub macros l before fit hi s m ready idx frozen).seq
    (b := tail) (t := 1+(1+((readOwner side).slots+(1+ticks)))) (Q := P) (fun u mu hh => by
      have h0 : (u 0).val = 0 := hh.1.ready 0 (by decide)
      have hmem : readings mu = readings m := hh.2
      have fr : l.Frozen before (readings mu) := hmem.symm ▸ frozen
      have width : (u 15).val = l.width before i := hh.1.fields.1
      have src : (u 31).val = l.cell before i false := hh.1.fields.2.1
      have dst : (u 32).val = l.cell before i true := hh.1.fields.2.2
      apply branch 15 0
      by_cases empty : l.width before i = 0
      · rw [ite_eq_left (Fin.ext (width.trans (empty.trans h0.symm)))]
        exact inactive pub macros l before (readings m) i side u mu hh.1.ready hh.1.index hmem
          (fun ho => ho.1 empty) (by omega)
      · rw [ite_eq_right (fun e => empty (width.symm.trans ((congrArg Fin.val e).trans h0)))]
        apply branch 31 32
        by_cases coloc : l.cell before i false = l.cell before i true
        · rw [ite_eq_left (Fin.ext (src.trans (coloc.trans dst.symm)))]
          exact inactive pub macros l before (readings m) i side u mu hh.1.ready hh.1.index hmem
            (fun ho => ho.2.1 coloc) (by omega)
        · rw [ite_eq_right (fun e => coloc (src.symm.trans ((congrArg Fin.val e).trans dst)))]
          apply (run_readOwner pub macros l before fit hi side u mu hh.1 fr empty coloc).seq
          intro v mv hv
          have hmem' : readings mv = readings m := (show readings mv = readings mu from hv.2).trans hmem
          have howner : (v 35).val = l.owner before i side := hv.1.owner
          have hteam : (v 29).val = l.team := hv.1.ready 29 (by decide)
          apply branch 35 29
          by_cases owner : l.owner before i side = l.team
          · rw [ite_eq_left (Fin.ext (howner.trans (owner.trans hteam.symm)))]
            exact owned_run pub macros l before (readings m) fit hi side v mv hv.1 hmem' frozen ⟨empty,coloc,owner⟩
          · rw [ite_eq_right (fun e => owner (howner.symm.trans ((congrArg Fin.val e).trans hteam)))]
            exact inactive pub macros l before (readings m) i side v mv hv.1.ready hv.1.index hmem'
              (fun h => owner h.2.2) (by dsimp [ticks]; omega))
  apply run.mono _ fun _ => id
  dsimp [ticks,visitOverhead]
  omega

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeHostScatterVisit.lean
section

/-! # Visiting both physical endpoints of one crossing cable in public row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Both physical endpoint visits, followed by advancing the public cable cursor. -/
def rowStep : Code := .seq (visit false) (.seq (visit true) (.binary .add 13 13 1))

/-- Fixed metadata budget of a two-sided row visit. -/
def rowOverhead := visitOverhead false + visitOverhead true + 1

/-- Upper clock for a single cable, charging a bit copy only at its owned live endpoints. -/
def rowTicks (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  rowOverhead + (l.bits m i false + l.bits m i true)*(scatterStep.slots+1)

/-- Execute both ends of one real cable. All setup registers and future input words survive;
only the cable's actual external intervals on this team receive their decoded source bits. -/
theorem run_rowStep {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (frozen : l.Frozen before (readings m)) :
    BoundedRun pub macros rowStep s m (rowTicks l before i) (fun z => l.Ready z ∧ z.reg 13 = i+1 ∧
      z.mem = l.copyEnd before (l.copyEnd before (readings m) i false) i true) := by
  let result := l.copyEnd before (l.copyEnd before (readings m) i false) i true
  have end1 := run_visit pub macros l before fit hi false s m ready idx frozen
  have both := end1.seq (b := .seq (visit true) (.binary .add 13 13 1))
    (t := visitOverhead true+l.bits before i true*(scatterStep.slots+1)+1)
    (Q := fun z => l.Ready z ∧ z.reg 13 = i+1 ∧ z.mem = result) (fun u mu h1 => by
      have hm : readings mu = l.copyEnd before (readings m) i false := h1.2.2
      have fr := frozen.copyEnd fit hi false
      apply (run_visit pub macros l before fit hi true u mu h1.1 h1.2.1 (hm.symm ▸ fr)).seq
      intro v mv h2
      have r1 : (v 1).val = 1 := h2.1 1 (by decide)
      have r13 : (v 13).val = i := h2.2.1
      have inc : i+1 < 2^w := by have := fit.countFit; omega
      have c := (Code.binary .add 13 13 1).runFixed pub macros v mv (by
        simpa only [Code.fixedSafe,Code.safeReadOnly,NatState.ofWords,readings,r1,r13,addressOpFits] using inc)
      apply c.mono le_rfl
      rintro _ rfl
      refine ⟨?_,?_,?_⟩
      · intro j hj
        have hj' : j ≠ 13 := by intro he; subst j; norm_num at hj
        simpa only [Code.fixedEval,Code.evalNat,Function.update_of_ne hj'] using h2.1 j hj
      · simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,r13,r1]
      · exact h2.2.2.trans (congrArg (fun mem => l.copyEnd before mem i true) hm))
  apply both.mono _ fun _ => id
  dsimp [rowTicks,rowOverhead]
  rw [Nat.add_mul]
  omega

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeHostScatterSetup.lean
section

/-! # Loading the cell-cable scatter from the executing team's shared frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open private indirect_eval from OAI.Computability.BorderVNP.CubeSharedRowsEmission

/-- Input words read by the scatter. The last two fields are reached through the
pointer in frame word 63. Word zero identifies the team in the routing ABI. -/
structure Layout.Frame (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Team that executes the scatter. -/
  team : mem l.frame = l.team
  /-- Public cable directory and row count. -/
  cables : mem (l.frame+6) = l.cables ∧ mem (l.frame+7) = l.count
  /-- Cell labels, alphabet size and within-bin ordinals. -/
  labels : mem (l.frame+48) = l.labels ∧ mem (l.frame+56) = l.alphabet ∧ mem (l.frame+58) = l.ordinals
  /-- Owner and bank directory, and relative bit offsets. -/
  cells : mem (l.frame+72) = l.cells ∧ mem (l.frame+87) = l.relative
  /-- Pair metadata and singleton bank. -/
  pairs : mem (l.frame+91) = l.pairs ∧ mem (l.frame+88) = l.singles
  /-- Per-block width, packet-bank stride and selector prefix width. -/
  widths : mem (l.frame+61) = l.bc ∧ mem (l.frame+93) = l.bankWidth ∧ mem (l.frame+94) = l.selectorWidth
  /-- Packet bit-bank base and block count in the declaration header. -/
  declaration : mem (mem (l.frame+63)+8) = l.packets ∧ mem (mem (l.frame+63)+7) = l.blocks

/-- Decode the actual shared-memory frame used by the executing team. -/
def Layout.fromFrame (frame : ℕ) (mem : ℕ → ℕ) : Layout where
  frame := frame
  cables := mem (frame+6)
  count := mem (frame+7)
  labels := mem (frame+48)
  alphabet := mem (frame+56)
  ordinals := mem (frame+58)
  cells := mem (frame+72)
  relative := mem (frame+87)
  pairs := mem (frame+91)
  singles := mem (frame+88)
  packets := mem (mem (frame+63)+8)
  blocks := mem (mem (frame+63)+7)
  bc := mem (frame+61)
  bankWidth := mem (frame+93)
  selectorWidth := mem (frame+94)
  team := mem frame

/-- The decoded layout satisfies the scatter's frame specification for any memory image. -/
theorem Layout.fromFrame_frame (frame : ℕ) (mem : ℕ → ℕ) :
    (Layout.fromFrame frame mem).Frame mem :=
  ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩

/-- Set the four arithmetic constants, load the thirteen direct frame fields and
read the two declaration fields before reusing register 27 for the bank stride. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 3 3,
  readFrame 4 62 63 6, readFrame 5 62 63 7, readFrame 6 62 63 48,
  readFrame 7 62 63 56, readFrame 8 62 63 58, readFrame 9 62 63 72,
  readFrame 10 62 63 87, readFrame 11 62 63 91, readFrame 12 62 63 88,
  readFrame 27 62 63 63, SharedRows.indirect 24 8, SharedRows.indirect 25 7,
  readFrame 26 62 63 61, readFrame 27 62 63 93, readFrame 28 62 63 94, readFrame 29 62 63 0]

/-- The native scatter setup has constant cost. -/
theorem setup_slots : setup.slots = 66 := by decide

set_option maxHeartbeats 2000000 in
/-- From any initial register bank, obtain every persistent scatter register and
leave the entire memory image intact. Only the two header extents must fit. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Frame (readings m)) (frameFit : l.frame+94 < 2^w)
    (headerFit : readings m (l.frame+63)+8 < 2^w) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  obtain ⟨ht,⟨hc,hn⟩,⟨hl,ha,ho⟩,⟨hb,hr⟩,⟨hp,hs⟩,⟨hbc,hbw,hsw⟩,⟨hpk,hbl⟩⟩ := fields
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 94) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hf]; omega)
  have hw : w ≠ 0 := by rintro rfl; norm_num at frameFit
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly,
      Code.evalNat, readFrame_fixedEval, SharedRows.indirect, NatState.ofWords, hf, addressOpFits, addressOp,
      hw, fs]
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 12 ∨ 24 ≤ j ∧ j ≤ 29 at hj
    rcases hj with h | ⟨h,h'⟩ <;> interval_cases j <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval,
        indirect_eval,NatState.ofWords,hf,ht,hc,hn,hl,ha,ho,hb,hr,hp,hs,hbc,hbw,hsw,hpk,hbl,Layout.regValue]
  · simp [setup, Code.block, Code.fixedEval, readFrame_fixedEval, indirect_eval, NatState.ofWords]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/LabelIndex.lean
section

/-! # Sparse incidence directories for the public label chooser (§8.1)

The input consists of three-word oriented cables and seven-word deliveries. Two
four-word incidence nodes are reserved per cable. A node stores the previous head,
orientation, opposite endpoint and full width. Zero is the empty list and node
ordinal `j` is referenced by `j+1`. Per-cell data demand is aggregated in one
word. Both mean tables use denominator `Z²`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Addressed input and output arrays of the chooser. -/
structure Layout where
  /-- Oriented cable triples. -/
  cables : ℕ
  /-- Cable count. -/
  cableCount : ℕ
  /-- Seven-word delivery rows. -/
  deliveries : ℕ
  /-- Delivery count. -/
  deliveryCount : ℕ
  /-- Number of cells in public order. -/
  cells : ℕ
  /-- Per-cell incidence heads. -/
  heads : ℕ
  /-- Four-word incidence nodes. -/
  nodes : ℕ
  /-- Per-cell total delivery width. -/
  data : ℕ
  /-- Ordered-pair cable mean numerators. -/
  cableMean : ℕ
  /-- Per-label data mean numerators. -/
  dataMean : ℕ
  /-- Number of labels. -/
  labels : ℕ

/-- Decode the words used by the reconstruction and chooser. -/
def layout (frame : ℕ) (m : ℕ → ℕ) : Layout :=
  let f j := m (frame+j)
  ⟨f 6,f 7,f 8,f 9,f 11,f 49,f 50,f 51,f 52,f 53,f 56⟩

/-- A persistent sparse-list insertion in the natural memory model. -/
def push (m : ℕ → ℕ) (heads nodes ordinal cell dir other width : ℕ) : ℕ → ℕ :=
  let b := nodes+ordinal*4
  let h := heads+cell
  Function.update (Function.update (Function.update (Function.update
    (Function.update m b (m h)) (b+1) dir) (b+2) other) (b+3) width) h (ordinal+1)

/-- Working memory and the two original total volumes. -/
structure Acc where
  /-- Sparse directory in ordinary addressed memory. -/
  mem : ℕ → ℕ
  /-- Cumulative cable volume. -/
  cableTotal : ℕ
  /-- Cumulative data volume. -/
  dataTotal : ℕ

/-- The five passes of the directory builder. -/
inductive Phase where
  | clear | cable | delivery | cableBins | dataBins
  deriving DecidableEq

/-- Number of rows scanned in each pass. -/
def Phase.count (l : Layout) : Phase → ℕ
  | .clear => l.cells
  | .cable => l.cableCount
  | .delivery => l.deliveryCount
  | .cableBins => l.labels*l.labels
  | .dataBins => l.labels

/-- One reference row, reading its actual input columns and writing only its
heads, nodes, demand, or initial means. -/
def Phase.step (p : Phase) (l : Layout) (i : ℕ) (a : Acc) : Acc :=
  let m := a.mem
  match p with
  | .clear => { a with mem := Function.update (Function.update m (l.heads+i) 0) (l.data+i) 0 }
  | .cable =>
    let b := l.cables+i*3
    let x := m b
    let y := m (b+1)
    let d := m (b+2)
    let m' := push m l.heads l.nodes (i*2) x 0 y d
    if x = y then a else { a with mem := push m' l.heads l.nodes (i*2+1) y 1 x d, cableTotal := a.cableTotal+d }
  | .delivery =>
    let b := l.deliveries+i*7
    let dest := l.data+m (b+4)
    let d := m (b+6)
    { a with mem := Function.update m dest (m dest+d), dataTotal := a.dataTotal+d }
  | .cableBins => { a with mem := Function.update m (l.cableMean+i) a.cableTotal }
  | .dataBins => { a with mem := Function.update m (l.dataMean+i) (a.dataTotal*l.labels) }

/-- Memory and volumes after a prefix of a pass. -/
def Phase.prefix (p : Phase) (l : Layout) (a : Acc) : ℕ → Acc
  | 0 => a
  | i+1 => p.step l i (p.prefix l a i)

/-- Full addressed result including preservation outside the written locations. -/
def image (l : Layout) (m : ℕ → ℕ) : Acc :=
  ([.clear,.cable,.delivery,.cableBins,.dataBins] : List Phase).foldl
    (fun a p => p.prefix l a (p.count l)) ⟨m,0,0⟩

/-- Registers 0–17 hold the constants, addresses and dimensions during all passes. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7
  | 6 => l.cables | 7 => l.cableCount | 8 => l.deliveries | 9 => l.deliveryCount
  | 10 => l.cells | 11 => l.heads | 12 => l.nodes | 13 => l.data
  | 14 => l.cableMean | 15 => l.dataMean | 16 => l.labels | 17 => l.labels*l.labels | _ => 0

/-- The physical registers and memory agree with the sparse directory and its totals. -/
def Ready (l : Layout) (a : Acc) (z : NatState) : Prop :=
  (∀ j : Reg, j.val < 18 → z.reg j = l.param j.val) ∧
    z.reg 18 = a.cableTotal ∧ z.reg 19 = a.dataTotal ∧ z.mem = a.mem

/-- Load the actual public frame and initialize both volumes. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 4,.constant 5 7,
  readFrame 6 62 63 6,readFrame 7 62 63 7,readFrame 8 62 63 8,readFrame 9 62 63 9,
  readFrame 10 62 63 11,readFrame 11 62 63 49,readFrame 12 62 63 50,readFrame 13 62 63 51,
  readFrame 14 62 63 52,readFrame 15 62 63 53,readFrame 16 62 63 56,.binary .mul 17 16 16,
  .copy 18 0,.copy 19 0]

/-- Prepend the node with ordinal in register 25 to the incidence list of `cell`. -/
def insertNode (cell other dir : Reg) : Code := .block [
  .binary .add 26 11 cell,.load 27 26,.binary .mul 28 25 4,.binary .add 28 12 28,
  .store 28 27,.binary .add 28 28 1,.store 28 dir,.binary .add 28 28 1,.store 28 other,
  .binary .add 28 28 1,.store 28 24,.binary .add 29 25 1,.store 26 29]

/-- Native calculation for one compressed descriptor or initial bin. -/
def Phase.row : Phase → Code
  | .clear => .block [.binary .add 21 11 20,.store 21 0,.binary .add 21 13 20,.store 21 0]
  | .cable => .block [
    .binary .mul 21 20 3,.binary .add 21 6 21,.load 22 21,.binary .add 21 21 1,
    .load 23 21,.binary .add 21 21 1,.load 24 21,.ifEq 22 23 .nop (.block [.binary .mul 25 20 2,
      insertNode 22 23 0,.binary .add 25 25 1,insertNode 23 22 1,.binary .add 18 18 24])]
  | .delivery => .block [
    .binary .mul 21 20 5,.binary .add 21 8 21,.binary .add 21 21 4,.load 22 21,
    .binary .add 21 21 2,.load 24 21,.binary .add 26 13 22,.load 27 26,
    .binary .add 27 27 24,.store 26 27,.binary .add 19 19 24]
  | .cableBins => .block [.binary .add 21 14 20,.store 21 18]
  | .dataBins => .block [.binary .add 21 15 20,.binary .mul 24 19 16,.store 21 24]

/-- Register that holds a pass's length. -/
def Phase.boundReg : Phase → Reg
  | .clear => 10 | .cable => 7 | .delivery => 9 | .cableBins => 17 | .dataBins => 16

/-- One pass is a zero-initialized counted loop with a single cursor advance per row. -/
def Phase.scan (p : Phase) : Code := .seq (.constant 20 0)
  (.whileLt 20 p.boundReg (.seq p.row (.binary .add 20 20 1)))

/-- Fixed program that initializes the adjacency, per-cell loads and means. -/
def program : Code := .block [setup,Phase.clear.scan,Phase.cable.scan,Phase.delivery.scan,
  Phase.cableBins.scan,Phase.dataBins.scan]

/-- Initialization never branches nondeterministically or calls a private macro. -/
theorem program_deterministic : program.deterministic = true := by decide

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/LabelIndexRow.lean
section

/-! # Physical word calculations for each row of the sparse chooser directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- All addresses and cumulative values actually used by a row fit the physical word. -/
def Phase.room (p : Phase) (l : Layout) (w i : ℕ) (a : Acc) : Prop :=
  let B := 2^w
  match p with
  | .clear => l.heads+i < B ∧ l.data+i < B
  | .cable =>
    let b := l.cables+i*3
    b+2 < B ∧ l.heads+a.mem b < B ∧ l.heads+a.mem (b+1) < B ∧
      l.nodes+(i*2+1)*4+3 < B ∧ i*2+2 < B ∧ a.cableTotal+a.mem (b+2) < B
  | .delivery =>
    let b := l.deliveries+i*7
    let dest := l.data+a.mem (b+4)
    b+6 < B ∧ dest < B ∧ a.mem dest+a.mem (b+6) < B ∧ a.dataTotal+a.mem (b+6) < B
  | .cableBins => l.cableMean+i < B
  | .dataBins => l.dataMean+i < B ∧ a.dataTotal*l.labels < B

set_option maxHeartbeats 4000000 in
/-- The native row preserves the cursor and configuration, and implements the
linked insertion, width aggregation or bin write exactly. -/
theorem Phase.row_eval (p : Phase) (l : Layout) (a : Acc) (z : NatState) (pub : Arg → ℕ)
    (i : ℕ) (h : Ready l a z) (hc : z.reg 20 = i) :
    let t := p.row.fixedEval pub z
    Ready l (p.step l i a) t ∧ t.reg 20 = i := by
  obtain ⟨params,ct,dt,mem⟩ := h
  constructor
  · constructor
    · intro j hj
      exact (Code.fixedEval_protected _ _ _ (lo := 18) (by cases p <;> decide) _ hj).trans (params j hj)
    · cases p <;>
        simp (config := { decide := true }) [Phase.step, Phase.row, insertNode, push, Code.block,
          Code.fixedEval,Code.evalNat,addressOp,params,Layout.param,ct,dt,mem,hc,Nat.add_assoc]; split <;> simp_all
  · cases p <;> simp (config := { decide := true }) [Phase.row, insertNode, Code.block,Code.fixedEval,Code.evalNat,hc]; split <;> simp_all

set_option maxHeartbeats 4000000 in
/-- The natural address and volume bounds imply every primitive operation of the row
is valid on the actual finite word bank. -/
theorem Phase.row_safe (p : Phase) (l : Layout) (w i : ℕ) (a : Acc) (z : NatState)
    (pub : Arg → ℕ) (h : Ready l a z) (hc : z.reg 20 = i) (bounds : p.room l w i a) :
    p.row.fixedSafe w pub z := by
  obtain ⟨params,ct,dt,mem⟩ := h
  cases p <;>
    simp (config := { decide := true }) [Phase.row,insertNode,Code.block, Code.fixedSafe,
      Code.fixedEval, Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      params,Layout.param,ct,dt,mem,hc,Nat.add_assoc] <;>
    simp [Phase.room,Nat.add_assoc] at bounds <;> omega

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/LabelIndexRuns.lean
section

/-! # Exact memory image and time of the compressed label-index initialization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

private theorem frame_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (readFrame d 62 63 f).fixedEval pub z = ⟨Function.update (Function.update
      (Function.update z.reg 63 f.val) 62 (pub 0+f.val)) d (z.mem (pub 0+f.val)),z.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

private theorem frame_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) (w : ℕ)
    (h : pub 0+f.val < 2^w) : (readFrame d 62 63 f).fixedSafe w pub z := by
  simp (config := { decide := true }) [readFrame, Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

set_option maxHeartbeats 4000000 in
/-- Configuration is obtained from the public words without altering memory. -/
theorem setup_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hf : (pub 0).val+56 < 2^w)
    (hz : let l := layout (pub 0).val (readings m); l.labels*l.labels < 2^w) :
    BoundedRun pub macros setup s m setup.slots
      (Ready (layout (pub 0).val (readings m)) ⟨readings m,0,0⟩) := by
  let z := NatState.ofWords s m
  have safe (d : Reg) (f : Word 8) (z' : NatState) (h : f.val ≤ 56) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z' := frame_safe d f _ z' w (by
    change (pub 0).val+f.val < 2^w; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · rintro ⟨j,hj⟩ hj'
      change j < 18 at hj'
      interval_cases j <;>
        simp (config := { decide := true }) [setup,Code.block,Code.fixedEval,frame_eval,Code.evalNat,
          addressOp,layout,Layout.param,NatState.ofWords,readings]
    · simp (config := { decide := true }) [setup,Code.block,Code.fixedEval,frame_eval,Code.evalNat,
          NatState.ofWords]
  · change setup.fixedSafe w (readings pub) z
    change readings m ((pub 0).val+56)*readings m ((pub 0).val+56) < 2^w at hz
    simp (config := { decide := true }) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,frame_eval,safe,z,NatState.ofWords,readings]
    exact ⟨fun he => by subst w; simp at hf, by omega, by omega, by omega, by omega, hz⟩

/-- Bound register of the physical pass holds precisely its number of rows. -/
theorem Phase.bound_eq (p : Phase) {l : Layout} {a : Acc} {z : NatState}
    (h : Ready l a z) : z.reg p.boundReg = p.count l := by
  cases p <;> exact h.1 _ (by decide)

/-- One tick for each guard and advance, the row slots, and two ticks at the ends. -/
def Phase.ticks (p : Phase) (l : Layout) := p.count l*(p.row.slots+2)+2

/-- Under natural address and volume bounds, the physical counted pass has exactly
the specified memory and volumes at its last iteration. -/
theorem Phase.scan_runs {w : ℕ} (p : Phase) (l : Layout) (a : Acc) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (h : Ready l a (.ofWords s m)) (fit : ∀ i < p.count l, p.room l w i (p.prefix l a i)) :
    BoundedRun pub macros p.scan s m (p.ticks l) (Ready l (p.prefix l a (p.count l))) := by
  let P (i : ℕ) (z : NatState) := Ready l (p.prefix l a i) z ∧ z.reg 20 = i
  let body := Code.seq p.row (.binary .add 20 20 1)
  have hr (i : ℕ) (z : NatState) (hp : P i z) :
      z.reg 20 = i ∧ z.reg p.boundReg = p.count l := ⟨hp.2,p.bound_eq hp.1⟩
  have bound : p.count l < 2^w := (p.bound_eq h) ▸ (s p.boundReg).isLt
  have step (i : ℕ) (hi : i < p.count l) (u : Bank w) (mu : Memory w)
      (hu : P i (.ofWords u mu)) : BoundedRun pub macros body u mu (p.row.slots+1) (P (i+1)) := by
    have row := p.row_eval l _ _ (readings pub) i hu.1 hu.2
    let t := p.row.fixedEval (readings pub) (.ofWords u mu)
    change Ready l _ t ∧ t.reg 20 = i at row
    have one : t.reg 1 = 1 := row.1.1 1 (by decide)
    have safe : body.fixedSafe w (readings pub) (.ofWords u mu) :=
      ⟨p.row_safe l w i _ _ _ hu.1 hu.2 (fit i hi), show t.reg 20+t.reg 1 < 2^w by rw [row.2,one]; omega⟩
    apply (body.runFixed pub macros u mu safe).mono le_rfl
    rintro y rfl
    refine ⟨⟨?_,?_,?_,row.1.2.2.2⟩,?_⟩
    · intro j hj
      exact (Function.update_of_ne (show j ≠ (20:Reg) by intro eq; subst j; exact (by decide : ¬ (20 : Reg).val < 18) hj) ..).trans (row.1.1 j hj)
    · exact row.1.2.1
    · exact row.1.2.2.1
    · change (Function.update t.reg 20 (t.reg 20+t.reg 1)) 20 = _
      simp [row.2,one]
  have init := (Code.constant 20 0).runFixed pub macros s m (by
    change (0 : Word 8).val < 2^w; simp)
  have run := init.seq (b := .whileLt 20 p.boundReg body)
    (t := (p.count l-0)*((p.row.slots+1)+1)+1) (Q := P (p.count l)) (fun u mu hu =>
      run_counted_loop pub macros 20 p.boundReg body _ _ P hr step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨⟨?_,?_,?_,h.2.2.2⟩,?_⟩
        · intro j hj
          exact (Function.update_of_ne (show j ≠ (20:Reg) by intro eq; subst j; exact (by decide : ¬ (20 : Reg).val < 18) hj) ..).trans (h.1 j hj)
        · exact h.2.1
        · exact h.2.2.1
        · rfl))
  exact run.mono (by unfold Phase.ticks; change 1+_ ≤ _; simp only [Nat.sub_zero, Nat.add_assoc, show 1 + 1 = (2 : ℕ) by decide]; omega) fun _ hp => hp.1

/-- Concrete address and cumulative width conditions in all five passes. -/
def room (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop :=
  let a : Acc := ⟨m,0,0⟩
  let b := Phase.clear.prefix l a l.cells
  let c := Phase.cable.prefix l b l.cableCount
  let d := Phase.delivery.prefix l c l.deliveryCount
  let e := Phase.cableBins.prefix l d (l.labels*l.labels)
  (∀ i < l.cells, Phase.clear.room l w i (Phase.prefix .clear l a i)) ∧
    (∀ i < l.cableCount, Phase.cable.room l w i (Phase.prefix .cable l b i)) ∧
    (∀ i < l.deliveryCount, Phase.delivery.room l w i (Phase.prefix .delivery l c i)) ∧
    (∀ i < l.labels*l.labels, Phase.cableBins.room l w i (Phase.prefix .cableBins l d i)) ∧
    (∀ i < l.labels, Phase.dataBins.room l w i (Phase.prefix .dataBins l e i))

/-- The complete native initialization takes linear time in the descriptors, cells
and mean bins, regardless of the bit width represented by any one descriptor. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let l := layout (pub 0).val (readings m)
    (pub 0).val+56 < 2^w → l.labels*l.labels < 2^w → room l w (readings m) →
    BoundedRun pub macros program s m
      (setup.slots + (Phase.clear.ticks l + (Phase.cable.ticks l + (Phase.delivery.ticks l +
        (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))))
      (Ready l (image l (readings m))) := by
  intro l hf hz fit
  obtain ⟨h0,h1,h2,h3,h4⟩ := fit
  exact (setup_runs pub macros s m hf hz).seq fun u mu hu =>
    (Phase.clear.scan_runs l _ pub macros u mu hu h0).seq fun v mv hv =>
    (Phase.cable.scan_runs l _ pub macros v mv hv h1).seq fun t mt ht =>
    (Phase.delivery.scan_runs l _ pub macros t mt ht h2).seq fun z mz hh =>
    (Phase.cableBins.scan_runs l _ pub macros z mz hh h3).seq fun k mk hk =>
    Phase.dataBins.scan_runs l _ pub macros k mk hk h4

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/LabelIndexChains.lean
section

/-! # Exact incident lists in the compressed chooser directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Contents of a linked list with all its nodes in the allocated prefix. -/
def Linked (m : ℕ → ℕ) (base bound ptr : ℕ) : List Incident → Prop
  | [] => ptr = 0
  | e :: es =>
    0 < ptr ∧ ptr ≤ bound ∧ m (nodeAddr base ptr+1) = e.dir ∧
      m (nodeAddr base ptr+2) = e.other ∧ m (nodeAddr base ptr+3) = e.width ∧
      Linked m base bound (m (nodeAddr base ptr)) es

/-- A prefix-bounded list is a valid input to the chooser's physical traversal. -/
theorem Linked.chain {m base bound ptr es} (h : Linked m base bound ptr es) :
    Chain m base ptr es := by
  induction es generalizing ptr with
  | nil => exact h ▸ Chain.nil
  | cons e es ih => exact .cons h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 (ih h.2.2.2.2.2)

/-- Agreement on all previously allocated node words preserves a list when the
allocated prefix grows. -/
theorem Linked.copy {m m' base bound bound' ptr es} (h : Linked m base bound ptr es)
    (grow : bound ≤ bound') (same : ∀ x, base ≤ x → x < base+4*bound → m' x = m x) :
    Linked m' base bound' ptr es := by
  induction es generalizing ptr with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨live,room,dir,other,width,tail⟩ := h
    have he : ∀ j ≤ 3, m' (nodeAddr base ptr+j) = m (nodeAddr base ptr+j) := by
      intro j hj; apply same <;> unfold nodeAddr <;> omega
    exact ⟨live,room.trans grow,(he 1 (by decide)).trans dir,(he 2 (by decide)).trans other,
      (he 3 (by decide)).trans width,by rw [show m' (nodeAddr base ptr) = _ from he 0 (by decide)]; exact ih tail⟩

/-- A node insertion touches only its four words and its cell's head. -/
theorem push_outside (m : ℕ → ℕ) (h b n c dir o w x : ℕ)
    (off : x ≠ h+c) (skip : x < b+n*4 ∨ b+n*4+3 < x) :
    push m h b n c dir o w x = m x := by
  simp only [push,Function.update_of_ne off,Function.update_of_ne (show x ≠ b+n*4+3 by omega),
    Function.update_of_ne (show x ≠ b+n*4+2 by omega),Function.update_of_ne (show x ≠ b+n*4+1 by omega),
    Function.update_of_ne (show x ≠ b+n*4 by omega)]

/-- Prepending one row extends exactly the appropriate cell list and leaves all
other lists intact. This accounts for the orientation and the one-based links. -/
theorem push_lists {m : ℕ → ℕ} {heads base n cells c : ℕ} (e : Incident)
    {lists : ℕ → List Incident} (old : ∀ k < cells, Linked m base n (m (heads+k)) (lists k))
    (sep : heads+cells ≤ base) (hc : c < cells) (k : ℕ) (hk : k < cells) :
    let m' := push m heads base n c e.dir e.other e.width
    Linked m' base (n+1) (m' (heads+k)) (if k = c then e :: lists k else lists k) := by
  intro m'
  have same : ∀ x, base ≤ x → x < base+4*n → m' x = m x := by
    intro x hx hy; apply push_outside <;> omega
  have prev := (old k hk).copy (Nat.le_succ n) same
  by_cases eq : k = c
  · subst k
    have hb : nodeAddr base (n+1) = base+n*4 := by simp [nodeAddr,Nat.mul_comm]
    have head : m' (heads+c) = n+1 := by simp [m',push]
    rw [ite_eq_left rfl,head]
    change 0 < n+1 ∧ n+1 ≤ n+1 ∧ _
    simp only [hb]
    refine ⟨Nat.zero_lt_succ _,le_rfl,?_,?_,?_,?_⟩
    all_goals simp [m',push,Function.update,
      show base+n*4 ≠ heads+c by omega,show base+n*4+1 ≠ heads+c by omega,
      show base+n*4+2 ≠ heads+c by omega,show base+n*4+3 ≠ heads+c by omega] at *
    exact prev
  · have off : m' (heads+k) = m (heads+k) := by apply push_outside <;> omega
    simpa only [ite_eq_right eq,off] using prev

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/LabelIndexImage.lean
section

/-! # Contents of the incidence and data directories reconstructed from public rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- The chooser's input table describes one oriented cable per public row. -/
structure Cable where
  /-- Source cell in the public order. -/
  src : ℕ
  /-- Destination cell in the public order. -/
  dst : ℕ
  /-- Bit width of the compressed cable. -/
  width : ℕ

/-- The three words of a processed cable. -/
def cableAt (l : Layout) (m : ℕ → ℕ) (i : ℕ) : Cable :=
  let b := l.cables+i*3
  ⟨m b,m (b+1),m (b+2)⟩

/-- Destination cell and interval width in the original seven-word delivery. -/
def deliveryAt (l : Layout) (m : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  let b := l.deliveries+i*7
  (m (b+4),m (b+6))

/-- A live row contributes one node per endpoint; absorbed cables are skipped. -/
def Cable.prepend (e : Cable) (c : ℕ) (xs : List Incident) : List Incident :=
  if e.src = e.dst then xs else
    let ys := if c = e.src then ⟨0,e.dst,e.width⟩ :: xs else xs
    if c = e.dst then ⟨1,e.src,e.width⟩ :: ys else ys

/-- Reverse cable order at each cell, as obtained by linked prepend. -/
def incidents (rows : ℕ → Cable) (c : ℕ) : ℕ → List Incident
  | 0 => []
  | i+1 => (rows i).prepend c (incidents rows c i)

/-- Summed width of a descriptor prefix, before any division into bits. -/
def sumWidth (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumWidth f i + f i

/-- Live cable volume, excluding same-cell rows already absorbed. -/
def liveWidth (r : Cable) := if r.src = r.dst then 0 else r.width

/-- Allocation of disjoint output intervals after both public input tables. -/
structure Allocated (l : Layout) : Prop where
  /-- Cable input finishes before chooser scratch. -/
  cables : l.cables+l.cableCount*3 ≤ l.heads
  /-- Data input finishes before chooser scratch. -/
  deliveries : l.deliveries+l.deliveryCount*7 ≤ l.heads
  /-- End of the per-cell heads. -/
  heads : l.heads+l.cells ≤ l.nodes
  /-- End of the paired four-word incidence nodes. -/
  nodes : l.nodes+l.cableCount*8 ≤ l.data
  /-- End of the per-cell demand words. -/
  data : l.data+l.cells ≤ l.cableMean
  /-- End of the directed-pair mean table. -/
  cableMean : l.cableMean+l.labels*l.labels ≤ l.dataMean

/-- Valid cell ordinals in the actual descriptors. -/
structure Endpoints (l : Layout) (m : ℕ → ℕ) : Prop where
  /-- Both endpoints of every cable row belong to the layout. -/
  cables : ∀ i < l.cableCount, (cableAt l m i).src < l.cells ∧ (cableAt l m i).dst < l.cells
  /-- Each delivery addresses one of the cells. -/
  deliveries : ∀ i < l.deliveryCount, (deliveryAt l m i).1 < l.cells

/-- The two source tables agree with the unmodified input. -/
def Inputs (l : Layout) (before mem : ℕ → ℕ) : Prop :=
  ∀ k < l.heads, mem k = before k

/-- The three decoded cable columns survive all scratch writes. -/
theorem Inputs.cable {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t) (al : Allocated l)
    {i : ℕ} (hi : i < l.cableCount) : cableAt l t i = cableAt l m i := by
  dsimp only [cableAt]
  have b := al.cables
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]

/-- The two delivery columns used for aggregation survive all scratch writes. -/
theorem Inputs.delivery {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t) (al : Allocated l)
    {i : ℕ} (hi : i < l.deliveryCount) : deliveryAt l t i = deliveryAt l m i := by
  dsimp only [deliveryAt]
  have b := al.deliveries
  rw [h _ (by omega),h _ (by omega)]

/-- State of the directory after clearing a prefix of cells, processing cable and
delivery prefixes, and filling prefixes of the two mean arrays. -/
structure View (l : Layout) (m : ℕ → ℕ) (a : Acc) (cells cables deliveries pairs bins : ℕ) : Prop where
  /-- Unmodified source region. -/
  input : Inputs l m a.mem
  /-- The list at each initialized head has the specified incident rows. -/
  lists : ∀ c < cells, Linked a.mem l.nodes (2*cables) (a.mem (l.heads+c))
    (incidents (cableAt l m) c cables)
  /-- Total deliveries to each initialized cell. -/
  data : ∀ c < cells, a.mem (l.data+c) = sumWidth
    (fun i => if (deliveryAt l m i).1 = c then (deliveryAt l m i).2 else 0) deliveries
  /-- Original total of live cable widths. -/
  cableTotal : a.cableTotal = sumWidth (liveWidth ∘ cableAt l m) cables
  /-- Original total of delivery widths. -/
  dataTotal : a.dataTotal = sumWidth (Prod.snd ∘ deliveryAt l m) deliveries
  /-- Initialized cable bins scaled by the common denominator. -/
  pairs : ∀ k < pairs, a.mem (l.cableMean+k) = a.cableTotal
  /-- Initialized data bins scaled by the common denominator. -/
  bins : ∀ k < bins, a.mem (l.dataMean+k) = a.dataTotal*l.labels

/-- Empty directories satisfy all prefix claims before initialization. -/
theorem View.empty (l : Layout) (m : ℕ → ℕ) : View l m ⟨m,0,0⟩ 0 0 0 0 0 :=
  ⟨fun _ _ => rfl,by simp,by simp,rfl,rfl,by simp,by simp⟩

/-- Zeroing both words of the next cell initializes its head and its data demand. -/
theorem View.clear {l m a i} (v : View l m a i 0 0 0 0) (al : Allocated l) (hi : i < l.cells) :
    View l m (Phase.clear.step l i a) (i+1) 0 0 0 0 := by
  have sep := al.heads
  have nn := al.nodes
  constructor
  · intro k hk
    simpa only [Phase.step,Function.update_of_ne (show k ≠ l.data+i by omega),
      Function.update_of_ne (show k ≠ l.heads+i by omega)] using v.input k hk
  · intro k hk
    change Function.update (Function.update a.mem (l.heads+i) 0) (l.data+i) 0 (l.heads+k) = 0
    rw [Function.update_of_ne (by omega)]
    by_cases eq : k = i
    · simp [eq]
    · rw [Function.update_of_ne (by omega)]
      exact v.lists k (by omega)
  · intro k hk
    change Function.update (Function.update a.mem (l.heads+i) 0) (l.data+i) 0 (l.data+k) = 0
    by_cases eq : k = i
    · simp [eq]
    · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact v.data k (by omega)
  · exact v.cableTotal
  · exact v.dataTotal
  · simp
  · simp

private theorem view_push_input {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t)
    (al : Allocated l) (c n : ℕ) (e : Incident) :
    Inputs l m (push t l.heads l.nodes n c e.dir e.other e.width) := by
  intro k hk
  have sep := al.heads
  exact (push_outside _ _ _ _ _ _ _ _ _ (by omega) (Or.inl (by omega))).trans (h k hk)

/-- One live cable is added to exactly its two cells in the correct orientations.
An absorbed cable leaves the lists and volumes intact. -/
theorem View.cable {l m a i} (v : View l m a l.cells i 0 0 0)
    (al : Allocated l) (ep : Endpoints l m) (hi : i < l.cableCount) :
    View l m (Phase.cable.step l i a) l.cells (i+1) 0 0 0 := by
  let e := cableAt l m i
  have same := v.input.cable al hi
  have s : a.mem (l.cables+i*3) = e.src := congrArg Cable.src same
  have d : a.mem (l.cables+i*3+1) = e.dst := congrArg Cable.dst same
  have w : a.mem (l.cables+i*3+2) = e.width := congrArg Cable.width same
  have endpoints := ep.cables i hi
  change e.src < l.cells ∧ e.dst < l.cells at endpoints
  by_cases eq : e.src = e.dst
  · simp only [Phase.step,s,d,ite_eq_left eq]
    refine ⟨v.input,?_,v.data,?_,v.dataTotal,by simp,by simp⟩
    · intro c hc
      simp only [incidents,Cable.prepend,show cableAt l m i = e from rfl,ite_eq_left eq]
      exact (v.lists c hc).copy (by omega) (fun _ _ _ => rfl)
    · simpa only [sumWidth,Function.comp_apply,show cableAt l m i = e from rfl,liveWidth,ite_eq_left eq,Nat.add_zero] using v.cableTotal
  · let m1 := push a.mem l.heads l.nodes (i*2) e.src 0 e.dst e.width
    let m2 := push m1 l.heads l.nodes (i*2+1) e.dst 1 e.src e.width
    simp only [Phase.step,s,d,w,ite_eq_right eq]
    refine ⟨view_push_input (view_push_input v.input al e.src (i*2) ⟨0,e.dst,e.width⟩)
      al e.dst (i*2+1) ⟨1,e.src,e.width⟩,?_,?_,?_,v.dataTotal,by simp,by simp⟩
    · let ls c := incidents (cableAt l m) c i
      have old : ∀ k < l.cells, Linked a.mem l.nodes (i*2) (a.mem (l.heads+k)) (ls k) := by
        simpa only [Nat.mul_comm i 2] using v.lists
      let e1 : Incident := ⟨0,e.dst,e.width⟩
      let e2 : Incident := ⟨1,e.src,e.width⟩
      have added := push_lists e1 old al.heads endpoints.1
      intro c hc
      have twice := push_lists e2 added al.heads endpoints.2 c hc
      simpa only [incidents,Cable.prepend,show cableAt l m i = e from rfl,ite_eq_right eq,
        show 2*(i+1) = i*2+1+1 by omega] using twice
    · intro c hc
      have hh := al.heads
      have nn := al.nodes
      have outside1 : m1 (l.data+c) = a.mem (l.data+c) := by apply push_outside <;> omega
      have outside2 : m2 (l.data+c) = m1 (l.data+c) := by apply push_outside <;> omega
      exact outside2.trans (outside1.trans (v.data c hc))
    · simp only [sumWidth,Function.comp_apply,show cableAt l m i = e from rfl,liveWidth,
        ite_eq_right eq,v.cableTotal]

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/LabelIndexVolumes.lean
section

/-! # The per-cell demands and the initial scaled means of the native chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Writing beyond all heads and allocated nodes preserves their lists. -/
private theorem lists_above {l m a i d j k} (v : View l m a l.cells i d j k)
    (al : Allocated l) (hi : i ≤ l.cableCount) {addr : ℕ} (ha : l.data ≤ addr) (value c : ℕ)
    (hc : c < l.cells) :
    let mem := Function.update a.mem addr value
    Linked mem l.nodes (2*i) (mem (l.heads+c)) (incidents (cableAt l m) c i) := by
  have nn := al.nodes
  have hh := al.heads
  dsimp only
  rw [Function.update_of_ne (by omega)]
  apply (v.lists c hc).copy le_rfl
  intro x _ hx
  apply Function.update_of_ne
  omega

/-- Each delivery's width is added exactly once to its cell and the total. -/
theorem View.delivery {l m a i} (v : View l m a l.cells l.cableCount i 0 0)
    (al : Allocated l) (ep : Endpoints l m) (hi : i < l.deliveryCount) :
    View l m (Phase.delivery.step l i a) l.cells l.cableCount (i+1) 0 0 := by
  let d := deliveryAt l m i
  have he := v.input.delivery al hi
  have dest : a.mem (l.deliveries+i*7+4) = d.1 := congrArg Prod.fst he
  have width : a.mem (l.deliveries+i*7+6) = d.2 := congrArg Prod.snd he
  have hc : d.1 < l.cells := ep.deliveries i hi
  have hh := al.heads
  have hn := al.nodes
  simp only [Phase.step,dest,width]
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.data+d.1 by omega) ..).trans (v.input x hx)
  · exact fun c hc' => lists_above v al le_rfl (Nat.le_add_right ..) _ c hc'
  · intro c hc'
    simp only [sumWidth,show deliveryAt l m i = d from rfl]
    by_cases eq : d.1 = c
    · simp [eq,v.data c hc']
    · rw [ite_eq_right eq,Nat.add_zero,Function.update_of_ne (by omega)]
      exact v.data c hc'
  · exact v.cableTotal
  · simp only [sumWidth,Function.comp_apply,v.dataTotal]
    rfl
  · simp
  · simp

/-- Filling the next cable mean bin writes the original total as its numerator.
All cell demands and previously filled bins survive. -/
theorem View.cableBin {l m a i} (v : View l m a l.cells l.cableCount l.deliveryCount i 0)
    (al : Allocated l) : View l m (Phase.cableBins.step l i a)
      l.cells l.cableCount l.deliveryCount (i+1) 0 := by
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.cableMean+i by omega) ..).trans (v.input x hx)
  · exact fun c hc => lists_above v al le_rfl (by omega) _ c hc
  · intro c hc
    exact (Function.update_of_ne (show l.data+c ≠ l.cableMean+i by omega) ..).trans (v.data c hc)
  · exact v.cableTotal
  · exact v.dataTotal
  · intro k hk
    by_cases eq : k = i
    · simp [eq,Phase.step]
    · exact (Function.update_of_ne (show l.cableMean+k ≠ l.cableMean+i by omega) ..).trans (v.pairs k (by omega))
  · simp

/-- Every data mean initially has numerator `Z * total` when scaled by `Z²`. -/
theorem View.dataBin {l m a i} (v : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) i)
    (al : Allocated l) : View l m (Phase.dataBins.step l i a)
      l.cells l.cableCount l.deliveryCount (l.labels*l.labels) (i+1) := by
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  have hb := al.cableMean
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.dataMean+i by omega) ..).trans (v.input x hx)
  · exact fun c hc => lists_above v al le_rfl (by omega) _ c hc
  · intro c hc
    exact (Function.update_of_ne (show l.data+c ≠ l.dataMean+i by omega) ..).trans (v.data c hc)
  · exact v.cableTotal
  · exact v.dataTotal
  · intro k hk
    exact (Function.update_of_ne (show l.cableMean+k ≠ l.dataMean+i by omega) ..).trans (v.pairs k hk)
  · intro k hk
    by_cases eq : k = i
    · simp [eq,Phase.step]
    · exact (Function.update_of_ne (show l.dataMean+k ≠ l.dataMean+i by omega) ..).trans (v.bins k (by omega))

/-- Propagate an indexed invariant through an arbitrary prefix of a directory pass. -/
theorem Phase.prefix_view (p : Phase) (l : Layout) (a : Acc) (V : ℕ → Acc → Prop)
    (init : V 0 a) (step : ∀ i < p.count l, ∀ b, V i b → V (i+1) (p.step l i b))
    {j : ℕ} (hj : j ≤ p.count l) : V j (p.prefix l a j) := by
  induction j with
  | zero => exact init
  | succ j ih => exact step j hj _ (ih (Nat.le_of_succ_le hj))

/-- All list, width and scaled mean words in the final natural image match the
original cable and data rows, including tables with no cells or rows. -/
theorem image_view (l : Layout) (m : ℕ → ℕ) (al : Allocated l) (ep : Endpoints l m) :
    View l m (image l m) l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels := by
  let a : Acc := ⟨m,0,0⟩
  have v0 := Phase.clear.prefix_view l a (fun i b => View l m b i 0 0 0 0) (View.empty l m)
    (fun _ hi _ v => v.clear al hi) le_rfl
  have v1 := Phase.cable.prefix_view l _ (fun i b => View l m b l.cells i 0 0 0) v0
    (fun _ hi _ v => v.cable al ep hi) le_rfl
  have v2 := Phase.delivery.prefix_view l _ (fun i b => View l m b l.cells l.cableCount i 0 0) v1
    (fun _ hi _ v => v.delivery al ep hi) le_rfl
  have v3 := Phase.cableBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount i 0)
    v2 (fun _ _ _ v => v.cableBin al) le_rfl
  exact Phase.dataBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount (l.labels*l.labels) i)
    v3 (fun _ _ _ v => v.dataBin al) le_rfl

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/LabelIndexAllocation.lean
section

/-! # Physical label-index initialization from disjoint arrays and total width bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Widening a prefix and its nonnegative weights can only increase its volume. -/
theorem sumWidth_le {f g : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) (h : ∀ k < j, f k ≤ g k) :
    sumWidth f i ≤ sumWidth g j := by
  induction j generalizing i with
  | zero =>
    have eq : i = 0 := by omega
    simp [eq,sumWidth]
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Nat.add_le_add (ih le_rfl (fun k hk => h k (by omega))) (h j (by omega))
    · exact (ih (by omega) (fun k hk => h k (by omega))).trans (Nat.le_add_right ..)

/-- Physical word bounds on the allocated directory and the two aggregate input volumes. -/
structure Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Address of the end of the final allocated array. -/
  addresses : l.dataMean+l.labels ≤ 2^w
  /-- Sum of cable widths including any absorbed row. -/
  cableWidth : sumWidth (Cable.width ∘ cableAt l m) l.cableCount < 2^w
  /-- Sum of all delivery widths. -/
  dataWidth : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount < 2^w
  /-- Largest scaled initial demand. -/
  dataScaled : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels < 2^w

/-- The declared array allocations and input volumes bound every intermediate
address, subtotal and scaled mean, without any execution-dependent assumption. -/
theorem room_of_fits (l : Layout) (m : ℕ → ℕ) (w : ℕ) (al : Allocated l)
    (ep : Endpoints l m) (fit : Fits l w m) : room l w m := by
  let a : Acc := ⟨m,0,0⟩
  have v0 (i : ℕ) (hi : i ≤ l.cells) := Phase.clear.prefix_view l a (fun j b => View l m b j 0 0 0 0)
    (View.empty l m) (fun _ hj _ v => v.clear al hj) hi
  have v1 (i : ℕ) (hi : i ≤ l.cableCount) := Phase.cable.prefix_view l _
    (fun j b => View l m b l.cells j 0 0 0) (v0 _ le_rfl) (fun _ hj _ v => v.cable al ep hj) hi
  have v2 (i : ℕ) (hi : i ≤ l.deliveryCount) := Phase.delivery.prefix_view l _
    (fun j b => View l m b l.cells l.cableCount j 0 0) (v1 _ le_rfl)
    (fun _ hj _ v => v.delivery al ep hj) hi
  have v3 := Phase.cableBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount i 0)
    (v2 _ le_rfl) (fun _ _ _ v => v.cableBin al) le_rfl
  have v4 (i : ℕ) (hi : i ≤ l.labels) := Phase.dataBins.prefix_view l _
    (fun j b => View l m b l.cells l.cableCount l.deliveryCount (l.labels*l.labels) j)
    v3 (fun _ _ _ v => v.dataBin al) hi
  obtain ⟨ac,ad,ah,an,aData,ab⟩ := al
  have endBound := fit.addresses
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨by omega,by omega⟩
  · intro i hi
    let e := cableAt l m i
    have v := v1 i hi.le
    have same := v.input.cable ⟨ac,ad,ah,an,aData,ab⟩ hi
    have hs := congrArg Cable.src same
    have hd := congrArg Cable.dst same
    have hw := congrArg Cable.width same
    have ends := ep.cables i hi
    change e.src < l.cells ∧ e.dst < l.cells at ends
    let b := Phase.cable.prefix l (Phase.clear.prefix l a l.cells) i
    change b.mem (l.cables+i*3) = e.src at hs
    change b.mem (l.cables+i*3+1) = e.dst at hd
    change b.mem (l.cables+i*3+2) = e.width at hw
    have low := sumWidth_le (f := liveWidth ∘ cableAt l m) (g := Cable.width ∘ cableAt l m)
      (i := i) le_rfl (fun _ _ => by simp only [Function.comp_apply,liveWidth]; split <;> omega)
    have high := (sumWidth_le (f := Cable.width ∘ cableAt l m) hi (fun _ _ => le_rfl)).trans_lt fit.cableWidth
    change sumWidth (Cable.width ∘ cableAt l m) i+e.width < 2^w at high
    refine ⟨by omega,?_,?_,by omega,by omega,?_⟩
    · rw [hs]; omega
    · rw [hd]; omega
    · rw [v.cableTotal,hw]; omega
  · intro i hi
    let d := deliveryAt l m i
    have v := v2 i hi.le
    have same := v.input.delivery ⟨ac,ad,ah,an,aData,ab⟩ hi
    have hd := congrArg Prod.fst same
    have hw := congrArg Prod.snd same
    let b := Phase.delivery.prefix l (Phase.cable.prefix l (Phase.clear.prefix l a l.cells) l.cableCount) i
    change b.mem (l.deliveries+i*7+4) = d.1 at hd
    change b.mem (l.deliveries+i*7+6) = d.2 at hw
    have hc : d.1 < l.cells := ep.deliveries i hi
    have low := sumWidth_le (f := fun j => if (deliveryAt l m j).1 = d.1 then (deliveryAt l m j).2 else 0)
      (g := Prod.snd ∘ deliveryAt l m) (i := i) le_rfl (fun _ _ => by simp only [Function.comp_apply]; split <;> omega)
    have high := (sumWidth_le (f := Prod.snd ∘ deliveryAt l m) hi (fun _ _ => le_rfl)).trans_lt fit.dataWidth
    change sumWidth (Prod.snd ∘ deliveryAt l m) i+d.2 < 2^w at high
    refine ⟨by omega,?_,?_,?_⟩
    · rw [hd]; omega
    · rw [hd,hw,v.data _ hc]; omega
    · rw [hw,v.dataTotal]; exact high
  · intro i hi
    change l.cableMean+i < 2^w
    omega
  · intro i hi
    have v := v4 i hi.le
    exact ⟨by omega,v.dataTotal ▸ fit.dataScaled⟩

/-- From the actual frame and input rows, the physical program produces both
oriented linked lists, aggregate cell demands, and scaled initial moments with
a linear native tick bound. -/
theorem initializeDirectory {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let l := layout (pub 0).val (readings m)
    (pub 0).val+56 < 2^w → l.labels*l.labels < 2^w → Allocated l → Endpoints l (readings m) →
    Fits l w (readings m) →
    BoundedRun pub macros program s m
      (setup.slots + (Phase.clear.ticks l + (Phase.cable.ticks l + (Phase.delivery.ticks l +
        (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))))
      (fun z => let a : Acc := ⟨z.mem,z.reg 18,z.reg 19⟩
        View l (readings m) a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels) := by
  intro l hf hz al ep fit
  apply (program_runs pub macros s m hf hz (room_of_fits l _ w al ep fit)).mono le_rfl
  intro z h
  have eq : Acc.mk z.mem (z.reg 18) (z.reg 19) = image l (readings m) := by
    rw [h.2.2.2,h.2.1,h.2.2.1]
  rw [eq]
  exact image_view l _ al ep

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end
