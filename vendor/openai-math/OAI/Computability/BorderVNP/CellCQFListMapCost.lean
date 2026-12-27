-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.CellPrivateTranslateScale
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.CellScanCost
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
import OAI.Computability.BorderVNP.CellCQFPolynomialDegree
import OAI.Computability.QuantumFactoring.BitStackIncrement
import OAI.Computability.QuantumFactoring.NativeAIGModel
import OAI.Computability.QuantumFactoring.BitStackListMapWith
import OAI.Computability.BorderVNP.CellProfileEmitRows
import OAI.Computability.BorderVNP.PackedBankBoxOrdinal

-- OAI/Computability/BorderVNP/RoutingISATypedNativeValue.lean
section

/-! # The native cell procedure on the sparse typed source packet

Routine zero now contains the actual finite decoder and compiler, followed by the
bounded-depth generator and signed evaluator. Its clock is measured on the original
sparse directory. The argument table, native choice histories, and signed value
refer to the same shared-memory computation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellMacro CellMacro.Generator CellSparse CellDispatch CompactMachine

/-- The fixed private driver on every raw typed cell input. -/
noncomputable def cellDriver : Fragment IO := CompactPacket.driver CellPrivate.translate 8 3

/-- The cost of the actual typed translator, physical packet read, generator and bytecode. -/
noncomputable def cellClock (w : ℕ) (c : CellInput) : ℕ :=
  2*CompactPacket.allowance w 8 c (CellPrivate.translateClock c.directory c.privateWires)

private theorem translation {w n : ℕ} (c : CellInput) (widths : c.directory.ProfileWidths)
    (clock : cellClock w c ≤ n^25) :
    ∃ t, CellPrivate.translate.Runs t (io (Packet.bits c.directory c.privateWires) c.external [])
        (io [] c.external (serialized 8 (c.directory.program c.privateWires))) ∧
      2*CompactPacket.allowance w 8 c t ≤ n^25 := by
  obtain ⟨t,ht,run⟩ := CellPrivate.translate_run c.directory c.privateWires c.external widths
  refine ⟨t,run,?_⟩
  unfold cellClock at clock
  simp only [CompactPacket.allowance_eq] at clock ⊢
  omega

/-- The real sparse packet machine contracts all internal signed choices, including
zero-weight halts, for the actual supplied external wire assignment. -/
theorem cell_value {w n : ℕ} (c : CellInput) (hw : 0 < w) (widths : c.directory.ProfileWidths)
    (clock : cellClock w c ≤ n^25) :
    ∑ o ∈ choices cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
      o.2.value = c.weight := by
  obtain ⟨t,run,ht⟩ := translation c widths clock
  exact CompactPacket.typed_cell_sum CellPrivate.translate c.directory c.privateWires c.external hw
    (c.directory.program_fitsDepth _) run ht

/-- Concrete packed-row witness for use by the subsequent weighted continuation
on the live, prepared memory. No abstract translator is supplied to this result. -/
theorem concretePackedRows {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (hw : 0 < w)
    (placed : PlacedRows pub m tasks count n cells) (layout : Allocated w table count tasks)
    (room : ∀ j < count, (tasks j).cell.Room w) (control : ControlLayout pub m tasks count)
    (privateData : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (cells i).directory.ProfileWidths ∧ cellClock w (cells i) ≤ n^25) :
    CompactMachine.PackedRows (Frame.ofMemory pub m) (written m tasks count) cellDriver n
      (fun i => Packet.input (cells i).directory (cells i).privateWires (cells i).external)
      (fun i => (cells i).stmt.expand []) :=
  packedRows CellPrivate.translate hw placed layout room control
    (fun i _ _ => (cells i).directory.program_fitsDepth _)
    (fun i hi own => translation (cells i) (privateData i hi own).1 (privateData i hi own).2)

/-- Native path sum and resource bounds for the team's batch of physically prepared
cell packets, with the real fixed private translator installed in the table. -/
theorem native_team_value {w table count n : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (tasks : ℕ → Task) (cells : ℕ → CellInput) (routines : TeamOpcode.Macros w 8)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count)
    (space : table+7*count ≤ 2^w) (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) (placed : PlacedRows pub m tasks count n cells)
    (directory : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (privateData : ∀ i < (Frame.ofMemory pub m).count,
      (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (cells i).directory.ProfileWidths ∧ cellClock w (cells i) ≤ n^25) :
    let mac := install cellDriver n routines
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∃ pre t, Runs pub mac entry s m pre t mt ∧
      traceCost pre ≤ loadDirectory.slots+setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      let paths := CompactBatch.preparedHistories pre f pub mt (choices cellDriver n)
      (∀ bits es, TeamRAM.execute (runCells.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ paths ∧ es.map TeamRAM.Event.choices = bits) ∧
      (∀ es ∈ paths, TeamContraction.Within (traceCost pre + (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length)) (TeamScales.width n (1/2)) (n^25) es) ∧
      ∑ es ∈ paths, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  obtain ⟨pre,t,prep,cost,accept,val⟩ := team_sum (d:=8) (h:=3) pub s m tasks cells CellPrivate.translate routines
    frame width base len space layout source room control placed directory
    (fun i _ _ => (cells i).directory.program_fitsDepth _)
    (fun i hi own => translation (cells i) (privateData i hi own).1 (privateData i hi own).2)
  exact ⟨pre,t,prep,cost,accept,prepared_within cellDriver routines placed layout (fun i hi => (room i hi).2) control prep,val⟩

open Filter TeamScales

/-- At one uniform small exponent in the batch scale, the cap and clock hypotheses
for the concrete native routine follow from the stated cell sizes and the measured
running time of its deterministic typed translator. -/
theorem eventually_cell_resources (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ c : CellInput, c.external.length ≤ E →
      c.directory.StaticBounds A M → c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
      c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass c.directory ≤ A*(M+1)^2 →
      (∀ v ∈ Packet.words c.directory c.privateWires, v.size ≤ B*(logWidth r n+1)^j) →
      CellPrivate.translateClock c.directory c.privateWires ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ width n (1/2) ∧
      cellClock w c ≤ n^25 := by
  obtain ⟨ω,hω,h⟩ := CompactPacket.eventually_global_clock A B j
  refine ⟨ω,hω,?_⟩
  filter_upwards [h] with n hn
  intro r M E w hr hrω hM hE hw hwn c hExt hStatic hFields hRows hReports hMass hRaw hCost
  exact hn r M E w c.privateWires (CellPrivate.translateClock c.directory c.privateWires) hr hrω hM hE hw hwn
    c.directory c.external hExt hStatic hFields hRows hReports hMass hRaw hCost

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeTypedRows.lean
section

/-! # Live typed source rows for the positive private cell calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube

variable {w n : ℕ}

/-- Actual source at a typed task entry. The physical packet bits and logical cell inputs
are separate, so a private routine can restore the omitted zero exterior lanes. -/
structure TypedRowsAt (gen : Fragment IO) (n : ℕ) (pub : Arg → Word w) (m : Memory w) where
  /-- First word of the seven-word compact owned-task table. -/
  table : ℕ
  /-- Number of occupied rows written for this team. -/
  count : ℕ
  /-- Native source descriptor, destination and call pointer of each owned task. -/
  tasks : ℕ → TypedBatch.Task
  /-- Logical sparse cell statement addressed by each global directory row. -/
  cells : ℕ → CellInput
  /-- Physical argument bits staged for each global directory row. -/
  payload : ℕ → List Bool
  /-- Representable live frame and exact seven-word directory fields. -/
  frame : (pub 0).val+90 < 2^w
  width : (m ((pub 0).val+30)).val=w
  base : (m ((pub 0).val+89)).val=table
  len : (m ((pub 0).val+90)).val=count
  space : table+7*count ≤ 2^w
  /-- Disjoint task and payload regions, with all live words present on the true memory. -/
  allocated : TypedBatch.Allocated w table count tasks
  stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m
  taskRoom : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w
  control : TypedBatch.ControlLayout pub m tasks count
  directory : let f := Frame.ofMemory pub m
    f.base+3*f.count ≤ 2^w
  /-- The actual compact words and their verified private execution after publication. -/
  packed : PackedRows (Frame.ofMemory pub m) (TypedBatch.written m tasks count) gen n payload
    (fun i => (cells i).stmt.expand [])

variable {gen : Fragment IO} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- Replay the final real entry to identify its exact output, and transfer the packed rows,
owners, frame, and directory extent to that output. -/
theorem TypedRowsAt.returned (rows : TypedRowsAt gen n pub m) (r : Returns TypedBatch.entry pub mac s m) :
    ∃ C : GeneratedCells gen n pub r.val.2.2, C.cell = rows.cells ∧ C.payload = rows.payload ∧
      let f := Frame.ofMemory pub r.val.2.2
      f.base+3*f.count ≤ 2^w := by
  obtain ⟨es,t,run,_,_⟩ := TypedBatch.entry_run pub mac s m rows.tasks rows.frame rows.width rows.base rows.len
    rows.space rows.allocated rows.stored rows.taskRoom
  have output := (r.property.unique_of_deterministic (by decide) run).2.2
  rw [output]
  refine ⟨⟨rows.cells,rows.payload,?_⟩,rfl,rfl,?_⟩
  · rw [rows.control.survives.1]
    exact rows.packed
  · rw [rows.control.survives.1]
    exact rows.directory

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellReportFieldWidth.lean
section

/-! # Local subtotal word widths in the actual supplied bit layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Finish

open CellMacro.Generator DiagonalTallyCellReports

/-- The binary field for counts up to and including the cap uses exactly its bit length. -/
theorem countWidth_eq (cap : ℕ) : Nat.clog 2 (cap+1) = cap.size := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.size_le,Nat.clog_le_iff_le_pow (by decide)]
  omega

/-- If the common count cap is polynomially bounded, each canonical source
report has logarithmic width, independently of how many sites and reports exist. -/
theorem reportWidth_le {base gadgets cap n B j r : ℕ} {bits : List ℕ}
    (hr : 1 ≤ r) (hcap : cap ≤ B*(n+2)^j)
    (h : bits ∈ countFields base gadgets (Nat.clog 2 (cap+1))) :
    bits.length ≤ (B.size+j)*(TeamScales.logWidth r n+1) := by
  rw [countField_length _ _ _ h,countWidth_eq]
  have hc := size_of_polynomial_field hcap
  have hw := size_le_logWidth n r hr
  have hm := Nat.mul_le_mul_left j (Nat.add_le_add_right hw 1)
  have hb : B.size ≤ B.size*(TeamScales.logWidth r n+1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.add_mul]
  omega

/-- For a complete cell whose report bank is the canonical sequence of count
fields, the field bound applies to every actual report passed to the printer. -/
theorem directoryReportWidth_le (D : Directory) {base gadgets cap n B j r : ℕ} (hr : 1 ≤ r)
    (hcap : cap ≤ B*(n+2)^j)
    (layout : D.reportedCounts = countFields base gadgets (Nat.clog 2 (cap+1))) :
    ∀ bits ∈ D.reportedCounts, bits.length ≤ (B.size+j)*(TeamScales.logWidth r n+1) := by
  rw [layout]
  exact fun _ h => reportWidth_le hr hcap h

end CellSparse.Packet.Emit.Finish

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellCQFPrimitiveCosts.lean
section

/-! # Certified clock degrees of scalar and list primitives for the cell printer

These exponents are upper bounds obtained from the installed stack programs. The coefficient
is the sum of the coefficients of the corresponding certified polynomial clock. Input lengths
are those of the actual words supplied to each primitive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α : Type}

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

/-- Actual clean-run time for `binaryAdd` at degree 8 of its input encoding length. -/
theorem cost_binaryAdd (x : ℕ × ℕ) :
    binaryAdd.cost x ≤ binaryAdd.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^8 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binarySub` at degree 8 of its input encoding length. -/
theorem cost_binarySub (x : ℕ × ℕ) :
    binarySub.cost x ≤ binarySub.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^8 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryMul` at degree 9 of its input encoding length. -/
theorem cost_binaryMul (x : ℕ × ℕ) :
    binaryMul.cost x ≤ binaryMul.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryEq` at degree 16 of its input encoding length. -/
theorem cost_binaryEq (x : ℕ × ℕ) :
    binaryEq.cost x ≤ binaryEq.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^16 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryLe` at degree 4 of its input encoding length. -/
theorem cost_binaryLe (x : ℕ × ℕ) :
    binaryLe.cost x ≤ binaryLe.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^4 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryLt` at degree 4 of its input encoding length. -/
theorem cost_binaryLt (x : ℕ × ℕ) :
    binaryLt.cost x ≤ binaryLt.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^4 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `unaryToBits` at degree 2 of its input encoding length. -/
theorem cost_unaryToBits (x : ℕ) :
    unaryToBits.cost x ≤ unaryToBits.bound.eval 1*((unaryCode x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `clippedUnary` at degree 9 of its input encoding length. -/
theorem cost_clippedUnary (x : ℕ × ℕ) :
    clippedUnary.cost x ≤ clippedUnary.bound.eval 1*((prodCode unaryCode Nat.bits x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listHead` at degree 1 of its input encoding length. -/
theorem cost_listHead (ea : α → List Bool) (d : α) (x : List α) :
    (listHead ea d).cost x ≤ (listHead ea d).bound.eval 1*((listCode ea x).length+1)^1 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listTail` at degree 1 of its input encoding length. -/
theorem cost_listTail (ea : α → List Bool) (x : List α) :
    (listTail ea).cost x ≤ (listTail ea).bound.eval 1*((listCode ea x).length+1)^1 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listGet` at degree 9 of its input encoding length. -/
theorem cost_listGet (ea : α → List Bool) (d : α) (x : ℕ × List α) :
    (listGet ea d).cost x ≤ (listGet ea d).bound.eval 1*((prodCode Nat.bits (listCode ea) x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listDrop` at degree 9 of its input encoding length. -/
theorem cost_listDrop (ea : α → List Bool) (x : ℕ × List α) :
    (listDrop ea).cost x ≤ (listDrop ea).bound.eval 1*((prodCode Nat.bits (listCode ea) x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listLength` at degree 4 of its input encoding length. -/
theorem cost_listLength (ea : α → List Bool) (d : α) (x : List α) :
    (listLength ea d).cost x ≤ (listLength ea d).bound.eval 1*((listCode ea x).length+1)^4 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listReverse` at degree 2 of its input encoding length. -/
theorem cost_listReverse (ea : α → List Bool) (d : α) (x : List α) :
    (listReverse ea d).cost x ≤ (listReverse ea d).bound.eval 1*((listCode ea x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listRevAppend` at degree 2 of its input encoding length. -/
theorem cost_listRevAppend (ea : α → List Bool) (d : α) (x : List α × List α) :
    (listRevAppend ea d).cost x ≤ (listRevAppend ea d).bound.eval 1*((prodCode (listCode ea) (listCode ea) x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listUnaryLength` at degree 2 of its input encoding length. -/
theorem cost_listUnaryLength (ea : α → List Bool) (d : α) (x : List α) :
    (ExactQuantumFactoring.NativeAIG.Emission.listUnaryLength ea d).cost x ≤ (ExactQuantumFactoring.NativeAIG.Emission.listUnaryLength ea d).bound.eval 1*((listCode ea x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_binaryAdd
  cost_binarySub
  cost_binaryMul
  cost_binaryEq
  cost_binaryLe
  cost_binaryLt
  cost_unaryToBits
  cost_clippedUnary
  cost_listHead
  cost_listTail
  cost_listGet
  cost_listDrop
  cost_listLength
  cost_listReverse
  cost_listRevAppend
  cost_listUnaryLength)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI/Computability/BorderVNP/CellCQFTabStepCost.lean
section

/-! # Cost of the concrete native tabulation body at one actual list prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}

private theorem meter_listCons (e : β → List Bool) (b : β) (bs : List β) :
    (listCons e).meter (b,bs) ≤ 3*((prodCode e (listCode e) (b,bs)).length+1) := by
  have ht := (listCons e).cost_le_bound (b,bs)
  change _ ≤ (Polynomial.C (2:ℕ)).eval _ at ht
  rw [Polynomial.eval_C] at ht
  simp only [meter,prodCode,pairBits_length,listCode_length_cons]
  omega

private theorem meter_unarySuccessor (i : ℕ) : unarySuccessor.meter i ≤ 3*(i+1) := by
  have ht := unarySuccessor.cost_le_bound i
  change _ ≤ (1 : Polynomial ℕ).eval _ at ht
  rw [Polynomial.eval_one] at ht
  simp only [meter,unaryCode,List.length_replicate]; omega

/-- Only the actual user-supplied body is invoked. Its input is the original
environment and current unary index; prefix construction and projection cost
linearly in the sizes of that prefix, environment, and new row. -/
theorem meter_tabStepP (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1)) (i : ℕ) (a : α) (ys : List β) :
    (tabStepP p).meter (i,a,ys) ≤ 10^46*(p.meter (i,a) + (listCode eb ys).length + 1) := by
  let lc := listCode eb
  let ctx := prodCode ea lc
  let idx := first unaryCode ctx
  let rest := second unaryCode ctx
  let env := (first ea lc).comp rest
  let prev := (second ea lc).comp rest
  let inp := idx.pair env
  let child := p.comp inp
  let pairList := child.pair prev
  let cons := (listCons eb).comp pairList
  let inner := env.pair cons
  let succ := unarySuccessor.comp idx
  let z := (i,a,ys)
  have hidx := meter_first unaryCode ctx z
  have hrest := meter_second unaryCode ctx z
  have hen := meter_comp (first ea lc) rest z
  have hen' := meter_first ea lc (a,ys)
  have hprev := meter_comp (second ea lc) rest z
  have hprev' := meter_second ea lc (a,ys)
  have hi := meter_pair idx env z
  have hp := meter_comp p inp z
  have hpl := meter_pair child prev z
  have hl := meter_comp (listCons eb) pairList z
  have hl' := meter_listCons eb (f a i) ys
  have hinner := meter_pair env cons z
  have hsucc := meter_comp unarySuccessor idx z
  have hsucc' := meter_unarySuccessor i
  have htop := meter_pair succ inner z
  have hw := p.words_le_meter (i,a)
  change (succ.pair inner).meter z ≤ _
  change idx.meter z ≤ _ at hidx
  change rest.meter z ≤ _ at hrest
  change env.meter z ≤ 6*(rest.meter z+(first ea lc).meter (a,ys)) at hen
  change prev.meter z ≤ 6*(rest.meter z+(second ea lc).meter (a,ys)) at hprev
  change inp.meter z ≤ _ at hi
  change child.meter z ≤ 6*(inp.meter z+p.meter (i,a)) at hp
  change pairList.meter z ≤ _ at hpl
  change cons.meter z ≤ 6*(pairList.meter z+(listCons eb).meter (f a i,ys)) at hl
  change inner.meter z ≤ _ at hinner
  change succ.meter z ≤ 6*(idx.meter z+unarySuccessor.meter i) at hsucc
  simp only [z,ctx,lc,prodCode,pairBits_length,unaryCode,List.length_replicate] at *
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter_tabStepP)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI/Computability/BorderVNP/CellCQFListFlattenCost.lean
section

/-! # Clocks of the physical word and list concatenation procedures

The measured clocks of the installed bit-stack programs depend on the actual encoded
input size. Their fixed clock coefficients are evaluated at one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

/-- The installed word join has a quadratic clock in its list-coded input. -/
theorem listJoinWords_degree : listJoinWords.bound.natDegree ≤ 2 := by cqf_degree

/-- The physical transitions to flatten the supplied list of bit strings. -/
theorem cost_listJoinWords (xs : List (List Bool)) :
    listJoinWords.cost xs ≤ listJoinWords.bound.eval 1 * ((listCode id xs).length+1)^2 :=
  listJoinWords.cost_pow xs listJoinWords_degree

/-- The nested list-code concatenator has clock degree at most five, for any element
encoding and its designated default. -/
theorem listFlatten_degree {α : Type} (ea : α → List Bool) (d : α) :
    (listFlatten ea d).bound.natDegree ≤ 5 := by cqf_degree

/-- The actual transitions on a given nested list are bounded in its own encoded length. -/
theorem cost_listFlatten {α : Type} (ea : α → List Bool) (d : α) (xss : List (List α)) :
    (listFlatten ea d).cost xss ≤ (listFlatten ea d).bound.eval 1 * ((listCode (listCode ea) xss).length+1)^5 :=
  (listFlatten ea d).cost_pow xss (listFlatten_degree ea d)

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  listJoinWords_degree
  cost_listJoinWords
  listFlatten_degree
  cost_listFlatten)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI/Computability/BorderVNP/CellCQFMeasured.lean
section

/-! # Uniform constants for actual cell-printer calls

The parameter `s` measures the particular input and intermediate words of a family of
calls. Keeping it fixed across a composition adds their costs without multiplying degrees.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {I A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f : A → B} {g : B → C}

/-- A single fixed coefficient bounds every actual call in this family. -/
def Measured (s : I → ℕ) (d : ℕ) (p : Procedure ea eb f) (arg : I → A) : Prop :=
  ∃ K : ℕ, ∀ x, p.meter (arg x) ≤ K*(s x+1)^d

/-- The output word grows by at most one bit per transition in the actual clean run. -/
theorem output_le_cost (p : Procedure ea eb f) (a : A) : (eb (f a)).length ≤ (ea a).length+p.cost a := by
  have h := (p.ticks_cost a).length_le p.output
  simp only [singletonStore,Function.update_self] at h
  by_cases he : p.output = p.input
  · simpa only [he,Function.update_self] using h
  · simp only [Function.update_of_ne he,List.length_nil,Nat.zero_add] at h
    omega

/-- Bound the full call charge, including input and output lengths, at the degree of the
concrete primitive applied to its actual input encoding. -/
theorem Measured.of_degree (s : I → ℕ) (d : ℕ) (hd : 0 < d) (p : Procedure ea eb f) (arg : I → A)
    (hg : p.bound.natDegree ≤ d) {H : ℕ} (hlen : ∀ x, (ea (arg x)).length+1 ≤ H*(s x+1)) :
    Measured s d p arg := by
  refine ⟨(2*p.bound.eval 1+2)*H^d,fun x => ?_⟩
  have h := p.cost_pow (arg x) hg
  have ho := output_le_cost p (arg x)
  let n := (ea (arg x)).length
  have hbase : n+1 ≤ (n+1)^d := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.zero_lt_succ n) (show 1 ≤ d from hd))
  have hsize := Nat.pow_le_pow_left (hlen x) d
  rw [Nat.mul_pow] at hsize
  have hscaled := Nat.mul_le_mul_left (2*p.bound.eval 1+2) hsize
  rw [Nat.add_mul,Nat.mul_assoc] at hscaled
  unfold meter
  dsimp only [n] at hbase
  rw [Nat.mul_assoc]
  have hh : 2*(p.bound.eval 1*((ea (arg x)).length+1)^d) + 2*((ea (arg x)).length+1)^d ≤
      (2*p.bound.eval 1+2)*(H^d*(s x+1)^d) := by
    simpa only [Nat.add_mul, Nat.mul_assoc] using hscaled
  omega

/-- Two installed calls with the same physical size parameter preserve their clock degree. -/
theorem Measured.comp {s : I → ℕ} {d : ℕ} (p : Procedure ea eb f) (q : Procedure eb ec g)
    (arg : I → A) (hp : Measured s d p arg) (hq : Measured s d q (fun x => f (arg x))) :
    Measured s d (q.comp p) arg := by
  obtain ⟨P,hp⟩ := hp
  obtain ⟨Q,hq⟩ := hq
  refine ⟨6*(P+Q),fun x => (meter_comp q p (arg x)).trans ?_⟩
  rw [Nat.mul_assoc,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (hp x) (hq x))

/-- Capturing two computed fields shares the clock degree of the two subcalls. -/
theorem Measured.pair {s : I → ℕ} {d : ℕ} {h : A → C} (p : Procedure ea eb f) (q : Procedure ea ec h)
    (arg : I → A) (hp : Measured s d p arg) (hq : Measured s d q arg) :
    Measured s d (p.pair q) arg := by
  obtain ⟨P,hp⟩ := hp
  obtain ⟨Q,hq⟩ := hq
  refine ⟨(2*10^9)*(P+Q),fun x => (meter_pair p q (arg x)).trans ?_⟩
  rw [Nat.mul_assoc (2*10^9) (P+Q),Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (hp x) (hq x))

/-- Semantic rewriting of a fixed program is transparent to the measured charge. -/
@[simp] theorem Measured.congrFun {s : I → ℕ} {d : ℕ} {h : A → B}
    (p : Procedure ea eb f) (eqn : ∀ a, f a = h a) (arg : I → A) :
    Measured s d (p.congrFun eqn) arg ↔ Measured s d p arg := by
  simp only [Measured,meter_congrFun]

/-- Apply a measured routine to a family of actual arguments whose physical sizes
are bounded linearly by the caller's size parameter. -/
theorem Measured.reparam {J : Type} {s : I → ℕ} {t : J → ℕ} {d : ℕ}
    {p : Procedure ea eb f} {arg : I → A} (hp : Measured s d p arg) (u : J → I)
    {H : ℕ} (hu : ∀ j, s (u j)+1 ≤ H*(t j+1)) :
    Measured t d p (fun j => arg (u j)) := by
  obtain ⟨K,hK⟩ := hp
  refine ⟨K*H^d,fun j => (hK (u j)).trans ?_⟩
  have h := Nat.mul_le_mul_left K (Nat.pow_le_pow_left (hu j) d)
  simpa only [Nat.mul_pow,Nat.mul_assoc] using h

/-- A clock bound is monotone in its natural exponent. -/
theorem Measured.enlarge {s : I → ℕ} {d e : ℕ} {p : Procedure ea eb f} {arg : I → A}
    (hp : Measured s d p arg) (h : d ≤ e) : Measured s e p arg := by
  obtain ⟨K,hK⟩ := hp
  exact ⟨K,fun x => (hK x).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) h))⟩

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  Measured
  output_le_cost
  Measured.of_degree
  Measured.comp
  Measured.pair
  Measured.congrFun
  Measured.reparam
  Measured.enlarge)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI/Computability/BorderVNP/CellLocalPrepareCost.lean
section

/-! # Actual cost of preparing a block and extracting its short per-factor packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- Computing the factor-list length is the only counting operation in block preparation.
The concrete projection, pairing, and length programs have a fourth-degree clock here. -/
theorem prepareBlock_measured : Procedure.Measured (fun x => (blockArgCode x).length) 4 prepareBlock id :=
  Procedure.Measured.of_degree _ 4 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)

/-- Projecting a single precomputed header and a single table is a linear cost, independent
of the subsequent local table-printing time. -/
theorem itemPacket_measured :
    Procedure.Measured (fun x => (prodCode blockDataCode (prodCode Nat.bits Typed.factor) x).length) 1 itemPacket id :=
  Procedure.Measured.of_degree _ 1 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)

/-- Materializing the block header retains one copy of the factor list. The binary factor
count consumes at most the length of that list's encoding. -/
theorem prepare_length (b : BlockArg) :
    (blockDataCode (prepare b)).length+1 ≤ 8*((blockArgCode b).length+1) := by
  have h : b.2.2.factors.length.bits.length ≤ b.2.2.factors.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have count := h.trans (list_length_le_code Typed.factor b.2.2.factors)
  simp only [blockDataCode,blockArgCode,prepare,fieldsCode,blockCode,prodCode,pairBits_length]
  omega

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellBoxPrimitiveMeter.lean
section

/-! # Actual charges for binary arithmetic on resolved block sizes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open private takeWeights sumBinary from OAI.Computability.BorderVNP.CellProfileEmitRows

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem sizeBits_le (i : ℕ) : i.bits.length ≤ i := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- The product routine reads the multiplicity and the length of the one-copy table.
Every intermediate binary field has size linear in that compact block. -/
theorem measured_blockMultiplicity :
    Procedure.Measured (fun b => (blockCode b).length) 9 blockMultiplicity id := by
  unfold blockMultiplicity
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)
    · apply Procedure.Measured.comp
      · exact Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)
      · apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
        intro b
        simp only [blockCode,id_eq,prodCode,pairBits_length,Nat.one_mul]
        omega
  · apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    intro b
    have h := (sizeBits_le b.factors.length).trans (list_length_le_code Typed.factor b.factors)
    simp only [blockCode,id_eq,prodCode,pairBits_length,Nat.one_mul,Function.comp_apply]
    omega

/-- The prefix routine reverses a list, drops the suffix, and reverses the result.
Its physical intermediate words are bounded by the original list and binary index. -/
theorem measured_takeWeights :
    Procedure.Measured (fun x => (prodCode Typed.naturals Nat.bits x).length) 9 takeWeights id := by
  let e := prodCode Typed.naturals Nat.bits
  let xs := Procedure.first Typed.naturals Nat.bits
  let i := Procedure.second Typed.naturals Nat.bits
  let n := (Procedure.listLength Nat.bits 0).comp xs
  let left := Procedure.binarySub.comp (n.pair i)
  let rev := Procedure.listReverse Nat.bits 0
  let keep := (Procedure.listDrop Nat.bits).comp (left.pair (rev.comp xs))
  have hx : Procedure.Measured (fun x => (e x).length) 9 xs id :=
    Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp [e])
  have hi : Procedure.Measured (fun x => (e x).length) 9 i id :=
    Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp [e])
  have hn : Procedure.Measured (fun x => (e x).length) 9 n id := by
    apply Procedure.Measured.comp _ _ _ hx
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    rintro ⟨l,j⟩
    simp [e,prodCode,pairBits_length,Typed.naturals]
    omega
  have hl : Procedure.Measured (fun x => (e x).length) 9 left id := by
    apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hn hi)
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    rintro ⟨l,j⟩
    have := (sizeBits_le l.length).trans (list_length_le_code Nat.bits l)
    simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Function.comp_apply,Nat.one_mul]
    omega
  have hr : Procedure.Measured (fun x => (e x).length) 9 (rev.comp xs) id := by
    apply Procedure.Measured.comp _ _ _ hx
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    rintro ⟨l,j⟩
    simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Nat.one_mul]
    omega
  have hk : Procedure.Measured (fun x => (e x).length) 9 keep id := by
    apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hl hr)
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 2)
    rintro ⟨l,j⟩
    have := (sizeBits_le (l.length-j)).trans ((Nat.sub_le _ _).trans (list_length_le_code Nat.bits l))
    simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Function.comp_apply,listCode_length_rev]
    omega
  unfold takeWeights
  rw [Procedure.Measured.congrFun]
  apply Procedure.Measured.comp _ _ _ hk
  apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
  rintro ⟨l,j⟩
  have h := listCode_length_drop_le Nat.bits (l.length-j) l.reverse
  rw [listCode_length_rev] at h
  simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Function.comp_apply,Nat.one_mul]
  omega

/-- The binary subtotal fold already has a ninth-degree clock in the physical input list. -/
theorem measured_sumBinary :
    Procedure.Measured (fun l => (Typed.naturals l).length) 9 sumBinary id :=
  Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellCQFIterationCost.lean
section

/-! # Actual cost of bounded iteration in the private packet compiler

One unary loop token pays one dispatch and one invocation of the body. The
two moves into and out of the fixed in-place register are charged at the
lengths of the *actual* intermediate values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α : Type} {ea : α → List Bool} {f : α → α}

/-- Reusing a designated argument register incurs two linear word moves in addition to the native call. -/
theorem cost_inplace (p : Procedure ea ea f) (a : α) :
    p.inplace.cost a ≤ p.cost a + 4*(ea a).length + 4*(ea (f a)).length + 4 := by
  have h₁ := moveWord_runs (Sum.inr 0 : p.K ⊕ Fin 2) (Sum.inl p.input) (Sum.inr 1) (by simp) (by simp) (by simp) (ea a)
  have h₂ := (p.ticks_cost a).relabel (leftEmbed p.K (Fin 2)) (fun _ => [])
  simp only [overlay_singleton] at h₂
  have h₃ := moveWord_runs (Sum.inl p.output : p.K ⊕ Fin 2) (Sum.inr 0) (Sum.inr 1) (by simp) (by simp) (by simp) (ea (f a))
  exact (p.inplace.cost_le_of_ticks (Runs.seq h₁ (Runs.seq h₂ h₃))).trans (by omega)

private theorem loop_clock {L : Type} [DecidableEq L] (p : Procedure ea ea f)
    (he : p.output=p.input) (k : L) (n : ℕ) (a : α) (C : ℕ)
    (hC : ∀ i<n, p.cost ((f^[i]) a) ≤ C) (s : Store L) (hs : s k=List.replicate n true) :
    ∃ c ≤ n*(C+1)+1, Runs (.loop (Sum.inr k) (p.program.relabel Sum.inl) (p.program.relabel Sum.inl))
        (sumStore (singletonStore p.input (ea a)) s)
        (sumStore (singletonStore p.input (ea ((f^[n]) a))) (Function.update s k [])) c := by
  induction n generalizing a s with
  | zero =>
    have hu : Function.update s k [] = s := by
      change s k = [] at hs
      rw [← hs,Function.update_eq_self]
    rw [Function.iterate_zero_apply,hu]
    exact ⟨1,by simp,Runs.loop_nil hs⟩
  | succ n ih =>
    let t := Function.update s k (List.replicate n true)
    obtain ⟨ct,hct,rest⟩ := ih (f a) (fun i hi => by simpa only [Function.iterate_succ_apply] using hC (i+1) (by omega))
      t (Function.update_self ..)
    have one := p.ticks_cost a
    change Runs p.program _ (singletonStore p.output _) _ at one
    rw [he] at one
    have body := one.left t
    have head : sumStore (singletonStore p.input (ea a)) s (Sum.inr k)=true::List.replicate n true := by
      simpa only [sumStore_right,List.replicate_succ] using hs
    have run := Runs.loop_true head (by simpa only [sumStore_update_right] using body) rest
    refine ⟨ct+p.cost a+1,?_,?_⟩
    · have h := hC 0 (by omega)
      rw [Function.iterate_zero_apply] at h
      rw [Nat.succ_mul]
      omega
    · simpa only [t,Function.update_idem,Function.iterate_succ_apply] using run

private theorem move_on_bank {K : Type} [DecidableEq K] (a b z : K) (hab : a≠b) (haz : a≠z) (hbz : b≠z)
    (s : Store K) (hz : s z = []) (hb : s b = []) :
    Runs (moveWord a b z) s (Function.update (Function.update s a []) b (s a)) (4*(s a).length+2) := by
  let t := Function.update (Function.update s a []) z (s a).reverse
  have h₁ : Runs (reverseMove a z) s t (2*(s a).length+1) := by simpa [t,hz] using reverseMove_runs a z haz s
  have h₂ := reverseMove_runs z b hbz.symm t
  have htz : t z = (s a).reverse := Function.update_self ..
  have htb : t b = [] := by simp [t,hbz,Ne.symm hab,hb]
  rw [htz,htb,List.reverse_reverse,List.append_nil,List.length_reverse] at h₂
  have he : Function.update t z [] = Function.update s a [] := by
    dsimp [t]
    rw [Function.update_idem]
    apply Function.update_eq_self_iff.mpr
    rw [Function.update_of_ne haz.symm,hz]
  rw [he] at h₂
  have hh := Runs.seq h₁ h₂
  unfold moveWord
  rw [← show 2*(s a).length+1+(2*(s a).length+1) = 4*(s a).length+2 by omega]
  exact hh

/-- Charge the actual body on the orbit visited by the installed iterator. The
size invariant in its type can use any growth polynomial. Only visited lengths
and costs enter the displayed estimate. -/
theorem cost_iterate (p : Procedure ea ea f) (q : Polynomial ℕ)
    (growth : ∀ n a i, i ≤ n → (ea ((f^[i]) a)).length ≤ q.eval (n+(ea a).length))
    (n : ℕ) (a : α) {L C : ℕ} (hL : ∀ i ≤ n, (ea ((f^[i]) a)).length ≤ L)
    (hC : ∀ i < n, p.cost ((f^[i]) a) ≤ C) :
    (p.iterate q growth).cost (n,a) ≤ n*(C+8*L+5)+7*n+4*(ea a).length+9 := by
  let r := p.inplace
  let s : Store (r.K ⊕ Fin 4) := singletonStore (.inr 0) (prodCode unaryCode ea (n,a))
  let u : Store (r.K ⊕ Fin 4) := Function.update (singletonStore (.inr 0) (ea a)) (.inr 1) (List.replicate n true)
  let v := sumStore (singletonStore r.input (ea a)) (singletonStore (1 : Fin 4) (List.replicate n true))
  have parse : Runs (unquoteMove (.inr 0) (.inr 1) (.inr 2) (.inr 3)) s u (7*n+6) := by
    have run := unquoteMove_runs (Sum.inr 0 : r.K ⊕ Fin 4) (.inr 1) (.inr 2) (.inr 3)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (List.replicate n true) (ea a) s
      (by simp [s,singletonStore,prodCode,pairBits,unaryCode]) (by simp [s,singletonStore]) (by simp [s,singletonStore])
    have h₁ : s (.inr 1) = [] := by simp [s,singletonStore]
    rw [h₁,List.append_nil,List.length_replicate] at run
    simpa only [s,u,singletonStore,Function.update_idem] using run
  have move : Runs (moveWord (.inr 0) (.inl r.input) (.inr 2)) u v (4*(ea a).length+2) := by
    have h := move_on_bank (Sum.inr 0 : r.K ⊕ Fin 4) (.inl r.input) (.inr 2) (by simp) (by simp) (by simp)
      u (by simp [u,singletonStore]) (by simp [u,singletonStore])
    have h₀ : u (.inr 0) = ea a := by simp [u,singletonStore]
    rw [h₀] at h
    convert h using 1
    funext j
    cases j with
    | inl k => by_cases hk : k=r.input <;> simp [v,u,singletonStore,Function.update,hk]
    | inr i => fin_cases i <;> simp [v,u,singletonStore,Function.update]
  have hb (i : ℕ) (hi : i < n) : r.cost ((f^[i]) a) ≤ C+8*L+4 := by
    apply (cost_inplace p _).trans
    have h₀ := hL i hi.le
    have h₁ := hL (i+1) hi
    rw [Function.iterate_succ_apply'] at h₁
    have := hC i hi
    omega
  obtain ⟨cl,hcl,loop⟩ := loop_clock r rfl (1 : Fin 4) n a _ hb (singletonStore 1 (List.replicate n true)) (by simp [singletonStore])
  have final : sumStore (singletonStore r.input (ea ((f^[n]) a)))
      (Function.update (singletonStore (1 : Fin 4) (List.replicate n true)) 1 []) =
      singletonStore (Sum.inl r.input) (ea ((f^[n]) a)) := by
    rw [sumStore_singleton_left]
    congr 1
    funext k
    fin_cases k <;> simp [singletonStore,Function.update]
  rw [final] at loop
  apply ((p.iterate q growth).cost_le_of_ticks (a := (n,a)) (Runs.seq parse (Runs.seq move loop))).trans
  rw [show C+8*L+4+1 = C+8*L+5 by omega] at hcl
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_inplace
  cost_iterate)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI/Computability/BorderVNP/CellCQFTabulateCost.lean
section

/-! # Pointwise cost of the native indexed table generator

The state contains the actual environment, unary loop index and accumulated
output list. We bound the lengths of those reached prefixes and charge the body
at each of the indices actually requested by the caller.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}

/-- An upper bound on the environment, index and stored-prefix sizes. -/
def tabSpan (ea : α → List Bool) (n : ℕ) (a : α) (L : ℕ) :=
  (ea a).length+n+(n+1)*(L+1)+1

private theorem list_prefix {n L : ℕ} (a : α) (h : ∀ i < n, (eb (f a i)).length ≤ L) {i : ℕ} (hi : i ≤ n) :
    (listCode eb (((List.range i).map (f a)).reverse)).length ≤ 2*tabSpan ea n a L := by
  rw [listCode_length_rev]
  have hh := listCode_length_map_bound eb (f a) (List.range i) L
    (fun k hk => h k ((List.mem_range.mp hk).trans_le hi))
  rw [List.length_range] at hh
  have h' := Nat.mul_le_mul_right (L+1) hi
  dsimp [tabSpan]
  rw [Nat.succ_mul n (L+1)]
  rw [show 2*L+2=2*(L+1) by omega,Nat.mul_left_comm i 2] at hh
  omega

private theorem iterated (i : ℕ) (a : α) :
    (tabStep f)^[i] (0,a,[]) = (i,a,((List.range i).map (f a)).reverse) := by
  simp only [tabStep_iterate,Nat.zero_add,List.append_nil,List.range_eq_range']

private theorem iterate_tab_bound (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (q : Polynomial ℕ) (growth) (n : ℕ) (a : α) {L C : ℕ}
    (hL : ∀ i < n, (eb (f a i)).length ≤ L) (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    ((tabStepP p).iterate q growth).cost (n,0,a,[]) ≤ 10^50*(n+1)*(C+tabSpan ea n a L) := by
  let S := tabSpan ea n a L
  have hs : (ea a).length+n+L+1 ≤ S := by
    dsimp [S,tabSpan]; rw [Nat.succ_mul]; omega
  have span (i : ℕ) (hi : i ≤ n) : (tabCode ea eb ((tabStep f)^[i] (0,a,[]))).length ≤ 5*S := by
    rw [iterated]
    have := list_prefix (ea := ea) a hL hi
    simp only [tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
    change _ ≤ 2*S at this
    omega
  have step (i : ℕ) (hi : i < n) : (tabStepP p).cost ((tabStep f)^[i] (0,a,[])) ≤ 10^47*(C+S) := by
    rw [iterated]
    apply ((cost_le_meter ..).trans (meter_tabStepP ..)).trans
    have hlist := list_prefix (ea := ea) a hL hi.le
    change _ ≤ 2*S at hlist
    have hc := hC i hi
    have hl := hL i hi
    simp only [meter,prodCode,pairBits_length,unaryCode,List.length_replicate]
    omega
  have hh := cost_iterate (tabStepP p) q growth n (0,a,[]) span step
  have h₀ := span 0 (Nat.zero_le _)
  rw [Function.iterate_zero_apply] at h₀
  apply hh.trans
  have hs' : n+1 ≤ S := by omega
  have hu : 10^47*(C+S)+8*(5*S)+5 ≤ 10^49*(C+S) := by omega
  have hu' := Nat.mul_le_mul_left n hu
  change _ ≤ 10^50*(n+1)*(C+S)
  rw [Nat.mul_right_comm (10^50) (n+1) (C+S),Nat.mul_succ (10^50*(C+S)) n]
  rw [Nat.mul_comm n (10^49*(C+S)), Nat.mul_assoc (10^49) (C+S) n] at hu'
  rw [Nat.mul_assoc (10^50) (C+S) n]
  omega

private noncomputable def tabOuter {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}
    (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1)) (q : Polynomial ℕ) (growth) (d : β) :=
  let inputN := first unaryCode ea
  let inputA := second unaryCode ea
  let start := (constant (prodCode unaryCode ea) unaryCode 0).pair
    (inputA.pair (constant (prodCode unaryCode ea) (listCode eb) []))
  let rep := (tabStepP p).iterate q growth
  let result := ((second ea (listCode eb)).comp (second unaryCode (prodCode ea (listCode eb)))).comp
    (rep.comp (inputN.pair start))
  (listReverse eb d).comp result

set_option maxHeartbeats 2000000 in
private theorem outer_bound (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (q : Polynomial ℕ) (growth) (d : β) (n : ℕ) (a : α) {L C : ℕ}
    (hL : ∀ i < n, (eb (f a i)).length ≤ L) (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    (tabOuter p q growth d).meter (n,a) ≤
      10^75*((listReverse eb d).bound.eval 1+1)*(n+1)*(C+(tabSpan ea n a L)^2+1) := by
  let S := tabSpan ea n a L
  let R := (listReverse eb d).bound.eval 1
  let V := C+S^2+1
  let lc := listCode eb
  let enc := prodCode unaryCode ea
  let inpN := first unaryCode ea
  let inpA := second unaryCode ea
  let z := constant enc unaryCode 0
  let nil := constant enc lc []
  let pairA := inpA.pair nil
  let start := z.pair pairA
  let init := inpN.pair start
  let rep := (tabStepP p).iterate q growth
  let go := rep.comp init
  let get1 := second unaryCode (prodCode ea lc)
  let get2 := second ea lc
  let get := get2.comp get1
  let result := get.comp go
  let rev := listReverse eb d
  let out := ((List.range n).map (f a)).reverse
  have hspan : (ea a).length+n+1 ≤ S := by dsimp [S,tabSpan]; omega
  have hl := list_prefix (ea := ea) a hL (le_rfl : n ≤ n)
  change (lc out).length ≤ 2*S at hl
  have h₁ := meter_first unaryCode ea (n,a)
  have h₂ := meter_second unaryCode ea (n,a)
  have hz := meter_constant enc unaryCode 0 (n,a)
  have hn := meter_constant enc lc [] (n,a)
  have hp := meter_pair inpA nil (n,a)
  have hst := meter_pair z pairA (n,a)
  have hinit := meter_pair inpN start (n,a)
  have hiter := iterate_tab_bound p q growth n a hL hC
  have hgo := meter_comp rep init (n,a)
  have hfirst := meter_second unaryCode (prodCode ea lc) (n,a,out)
  have hsecond := meter_second ea lc (a,out)
  have hget := meter_comp get2 get1 (n,a,out)
  have hresult := meter_comp get go (n,a)
  have hrev := cost_listReverse eb d out
  have htop := meter_comp rev result (n,a)
  have his : rep.meter (n,0,a,[]) ≤ 10^50*(n+1)*(C+S)+12*S := by
    let e := prodCode unaryCode (tabCode ea eb)
    have he : (e (n,0,a,[])).length ≤ 5*S := by
      simp only [e,tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
      change 2*n+(2*0+(2*(ea a).length+1+1)+1)+1 ≤ 5*S
      omega
    have hv : (tabCode ea eb ((tabStep f)^[n] (0,a,[]))).length ≤ 6*S := by
      rw [iterated]
      simp only [tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
      change (listCode eb (((List.range n).map (f a)).reverse)).length ≤ 2*S at hl
      omega
    unfold meter
    apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hiter he) hv) 1).trans
    change 10^50*(n+1)*(C+S)+5*S+6*S+1 ≤ 10^50*(n+1)*(C+S)+12*S
    omega
  change inpN.meter (n,a) ≤ _ at h₁
  change inpA.meter (n,a) ≤ _ at h₂
  change z.meter (n,a) ≤ _ at hz
  change nil.meter (n,a) ≤ _ at hn
  change pairA.meter (n,a) ≤ _ at hp
  change start.meter (n,a) ≤ _ at hst
  change init.meter (n,a) ≤ _ at hinit
  change go.meter (n,a) ≤ 6*(init.meter (n,a)+rep.meter (n,0,a,[])) at hgo
  change get1.meter (n,a,out) ≤ _ at hfirst
  change get2.meter (a,out) ≤ _ at hsecond
  change get.meter (n,a,out) ≤ 6*(get1.meter (n,a,out)+get2.meter (a,out)) at hget
  have he : (tabStep f)^[n] (0,a,[]) = (n,a,out) := iterated ..
  change result.meter (n,a) ≤ 6*(go.meter (n,a)+get.meter ((tabStep f)^[n] (0,a,[]))) at hresult
  rw [he] at hresult
  change (rev.comp result).meter (n,a) ≤ 6*(result.meter (n,a)+rev.meter (((tabStep f)^[n] (0,a,[])).2.2)) at htop
  rw [he] at htop
  change (rev.comp result).meter (n,a) ≤ 6*(result.meter (n,a)+rev.meter out) at htop
  have hsmall : S ≤ V := by have h : S ≤ S^2 := Nat.le_self_pow (by decide) S; dsimp [V]; omega
  have hV : C+S ≤ V := by have h : S ≤ S^2 := Nat.le_self_pow (by decide) S; dsimp [V]; omega
  have hRV : rev.meter out ≤ 10*(R+1)*V := by
    have hsq : ((lc out).length+1)^2 ≤ (2*S+1)^2 := Nat.pow_le_pow_left (by omega) 2
    have : (2*S+1)^2 ≤ 9*V := by dsimp [V]; nlinarith only [Nat.zero_le C, Nat.zero_le (S^2), (Nat.le_self_pow (by decide : 2 ≠ 0) S)]
    have hh := hrev.trans (Nat.mul_le_mul_left R (hsq.trans this))
    unfold meter
    change rev.cost out + (lc out).length + (listCode eb out.reverse).length + 1 ≤ _
    rw [listCode_length_rev eb out]
    dsimp [lc] at hl
    change rev.cost out ≤ R*(9*V) at hh
    change (listCode eb out).length ≤ 2*S at hl
    change rev.cost out + (listCode eb out).length + (listCode eb out).length + 1 ≤ _
    have hp : 1 ≤ V := by dsimp [V]; omega
    nlinarith only [hh,hl,hsmall,Nat.zero_le (R*V),hp]
  have hgeom : (n+1)*(C+S) ≤ (R+1)*(n+1)*V := by
    calc _ ≤ (n+1)*V := Nat.mul_le_mul_left _ hV
         _ ≤ _ := Nat.mul_le_mul_right V (Nat.le_mul_of_pos_left _ (by omega))
  have hscale : V ≤ (R+1)*(n+1)*V := Nat.le_mul_of_pos_left _ (by positivity)
  have hscaleR : (R+1)*V ≤ (R+1)*(n+1)*V := Nat.mul_le_mul_right V (Nat.le_mul_of_pos_right _ (by omega))
  change (rev.comp result).meter (n,a) ≤ 10^75*(R+1)*(n+1)*V
  rw [Nat.mul_assoc (10^75) (R+1) (n+1), Nat.mul_assoc]
  simp only [enc,lc,prodCode,pairBits_length,unaryCode,List.length_replicate, show (listCode eb []).length = 1 by rfl] at h₁ h₂ hz hn hfirst hsecond
  change (listCode eb out).length ≤ 2*S at hl
  rw [Nat.mul_assoc] at his hRV
  clear hrev hiter
  omega

/-- Actual native tabulation time is polynomial in the table dimensions and
output widths, and linear in the actual bound on a single visited subroutine. -/
theorem cost_tabulate (d : β) (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (n : ℕ) (a : α) {L C : ℕ} (hL : ∀ i < n, (eb (f a i)).length ≤ L)
    (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    (tabulate d p).cost (n,a) ≤ 10^75*((listReverse eb d).bound.eval 1+1)*(n+1)*(C+(tabSpan ea n a L)^2+1) := by
  apply (cost_le_meter ..).trans
  unfold tabulate
  rw [meter_congrFun]
  exact outer_bound p _ _ d n a hL hC

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  tabSpan
  cost_tabulate)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI/Computability/BorderVNP/CellCQFListMapCost.lean
section

/-! # Actual cost of the private cell compiler's environment-indexed list maps

The program builds a quoted argument from the common environment, the current index, and
the selected list entry. Its child cost is charged only on that particular argument.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B T : Type} (ea : A → List Bool) (eb : B → List Bool)

private abbrev mapEnvCode := prodCode ea (listCode eb)

private noncomputable abbrev mapIndex :=
  unaryToBits.comp (first unaryCode (mapEnvCode ea eb))

private noncomputable abbrev mapEnv := second unaryCode (mapEnvCode ea eb)

private noncomputable abbrev mapParam :=
  (first ea (listCode eb)).comp (mapEnv ea eb)

private noncomputable abbrev mapList :=
  (second ea (listCode eb)).comp (mapEnv ea eb)

private noncomputable abbrev mapGet (d : B) :=
  (listGet eb d).comp ((mapIndex ea eb).pair (mapList ea eb))

private noncomputable abbrev mapArg (d : B) :=
  (mapParam ea eb).pair (mapGet ea eb d)

private noncomputable abbrev mapIdxArg (d : B) :=
  (mapParam ea eb).pair ((mapIndex ea eb).pair (mapGet ea eb d))

private noncomputable abbrev mapInput (d : B) :=
  ((NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb))).pair
    (identity (mapEnvCode ea eb))

private theorem map_arg_bounds (d : B) : ∃ K : ℕ, ∀ x : A × List B, ∀ i < x.2.length,
    (mapArg ea eb d).cost (i,x) ≤ K*((mapEnvCode ea eb x).length+1)^9 ∧
    (mapIdxArg ea eb d).cost (i,x) ≤ K*((mapEnvCode ea eb x).length+1)^9 := by
  let U := unaryToBits.bound.eval 1
  let G := (listGet eb d).bound.eval 1
  let K := 10^32 * (U + 4^9 * G + 1)
  refine ⟨K,fun x i hi => ?_⟩
  let s := (mapEnvCode ea eb x).length+1
  let r := s^9
  have hs : 0 < s := Nat.zero_lt_succ _
  have sr : s ≤ r := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))
  have s2 : s^2 ≤ r := Nat.pow_le_pow_right hs (by decide)
  have hbits : i.bits.length ≤ i := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hn := list_length_le_code eb x.2
  have henv : (mapEnvCode ea eb x).length = 2*(ea x.1).length + (listCode eb x.2).length + 1 := by
    simp only [mapEnvCode,prodCode,pairBits_length]
  have hi1 : i+1 ≤ s := by dsimp [s]; omega
  have hl : (listCode eb x.2).length+1 ≤ s := by dsimp [s]; omega
  have ha : (ea x.1).length+1 ≤ s := by dsimp [s]; omega
  have ht : (prodCode unaryCode (mapEnvCode ea eb) (i,x)).length+1 ≤ 4*s := by
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate]
    dsimp only [s] at hi1 ⊢
    omega
  have hb : (prodCode Nat.bits (listCode eb) (i,x.2)).length+1 ≤ 4*s := by
    simp only [prodCode,pairBits_length]; omega
  have hu := cost_unaryToBits i
  simp only [unaryCode,List.length_replicate] at hu
  have ui := hu.trans (Nat.mul_le_mul_left U ((Nat.pow_le_pow_left hi1 2).trans s2))
  have gi := (cost_listGet eb d (i,x.2)).trans
    (Nat.mul_le_mul_left G (Nat.pow_le_pow_left hb 9))
  rw [Nat.mul_pow] at gi
  have fi := cost_first unaryCode (mapEnvCode ea eb) (i,x)
  have ei := cost_second unaryCode (mapEnvCode ea eb) (i,x)
  have ax := cost_first ea (listCode eb) x
  have lx := cost_second ea (listCode eb) x
  have ci := cost_comp unaryToBits (first unaryCode (mapEnvCode ea eb)) (i,x)
  have ca := cost_comp (first ea (listCode eb)) (mapEnv ea eb) (i,x)
  have cl := cost_comp (second ea (listCode eb)) (mapEnv ea eb) (i,x)
  have cp := cost_pair (mapIndex ea eb) (mapList ea eb) (i,x)
  have cg := cost_comp (listGet eb d) ((mapIndex ea eb).pair (mapList ea eb)) (i,x)
  have cp' := cost_pair (mapIndex ea eb) (mapGet ea eb d) (i,x)
  have b := cost_pair (mapParam ea eb) (mapGet ea eb d) (i,x)
  have bi := cost_pair (mapParam ea eb) ((mapIndex ea eb).pair (mapGet ea eb d)) (i,x)
  change unaryToBits.cost i ≤ U*r at ui
  change (listGet eb d).cost (i,x.2) ≤ G*(4^9*r) at gi
  change (mapEnv ea eb).cost (i,x) ≤ _ at ei
  rw [Nat.mul_left_comm G (4^9) r] at gi
  change (mapIndex ea eb).cost (i,x) ≤ unaryToBits.cost i+(4*(unaryCode i).length+2)+_ at ci
  change (mapParam ea eb).cost (i,x) ≤ (first ea (listCode eb)).cost x+
    (4*(mapEnvCode ea eb x).length+2)+_ at ca
  change (mapList ea eb).cost (i,x) ≤ (second ea (listCode eb)).cost x+
    (4*(mapEnvCode ea eb x).length+2)+_ at cl
  change (mapGet ea eb d).cost (i,x) ≤ (listGet eb d).cost (i,x.2)+
    (4*(prodCode Nat.bits (listCode eb) (i,x.2)).length+2)+_ at cg
  change (first ea (listCode eb)).cost x ≤ 16*s at ax
  change (second ea (listCode eb)).cost x ≤ 64*s at lx
  change (mapArg ea eb d).cost (i,x) ≤ _ at b
  change (mapIdxArg ea eb d).cost (i,x) ≤ _ at bi
  change (mapArg ea eb d).cost (i,x) ≤ K*r ∧ (mapIdxArg ea eb d).cost (i,x) ≤ K*r
  have hr : 1 ≤ r := hs.trans_le sr
  have henv' : (mapEnvCode ea eb x).length+1 = s := rfl
  simp only [unaryCode,List.length_replicate] at ci
  simp only [K,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at *
  norm_num at gi ⊢
  omega

private theorem map_input_bounds (d : B) : ∃ K : ℕ, ∀ x : A × List B,
    (mapInput ea eb d).cost x ≤ K*((mapEnvCode ea eb x).length+1)^2 := by
  let U := (NativeAIG.Emission.listUnaryLength eb d).bound.eval 1
  refine ⟨10^12*(U+1),fun x => ?_⟩
  let s := (mapEnvCode ea eb x).length+1
  have hl : (listCode eb x.2).length+1 ≤ s := by simp only [s,mapEnvCode,prodCode,pairBits_length]; omega
  have su : s ≤ s^2 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (show 1 ≤ 2 by decide))
  have hu := (cost_listUnaryLength eb d x.2).trans
    (Nat.mul_le_mul_left U (Nat.pow_le_pow_left hl 2))
  have hp := cost_second ea (listCode eb) x
  have hc := cost_comp (NativeAIG.Emission.listUnaryLength eb d) (second ea (listCode eb)) x
  have hi := cost_identity (mapEnvCode ea eb) x
  have h := cost_pair ((NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb)))
    (identity (mapEnvCode ea eb)) x
  change (mapInput ea eb d).cost x ≤ 10^9*(_+_+(mapEnvCode ea eb x).length+1) at h
  change (second ea (listCode eb)).cost x ≤ 64*s at hp
  change _ ≤ (NativeAIG.Emission.listUnaryLength eb d).cost x.2+(4*(listCode eb x.2).length+2)+_ at hc
  change (mapInput ea eb d).cost x ≤ 10^12*(U+1)*s^2
  have hs : 0 < s := Nat.zero_lt_succ _
  have hs' : (mapEnvCode ea eb x).length+1=s := rfl
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul]
  norm_num
  omega

/-- The tabulation wrapper charges the current argument preparation, the selected
child and the encoded table prefix. The constant depends only on the fixed
preparation code, result encoder and fallback value. -/
private theorem map_finish {D : Type} {ed : D → List Bool} {et : T → List Bool}
    {select : ℕ × (A × List B) → D} (arg : Procedure (prodCode unaryCode (mapEnvCode ea eb)) ed select)
    (d : B) (e : T) (H : ℕ)
    (hw : ∀ x : A × List B, ∀ i < x.2.length, (ed (select (i,x))).length ≤ 8*((mapEnvCode ea eb x).length+1))
    (hc : ∀ x : A × List B, ∀ i < x.2.length, arg.cost (i,x) ≤ H*((mapEnvCode ea eb x).length+1)^9) :
    ∃ K : ℕ, ∀ {f : D → T} (p : Procedure ed et f) (x : A × List B) {L C : ℕ},
    (∀ i < x.2.length, (et (f (select (i,x)))).length ≤ L) →
    (∀ i < x.2.length, p.cost (select (i,x)) ≤ C) →
    ((tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg)).comp (mapInput ea eb d)).cost x ≤
      K*(x.2.length+1)*(C+((mapEnvCode ea eb x).length+1)^9+
        (tabSpan (mapEnvCode ea eb) x.2.length x L)^2+1) := by
  obtain ⟨I,hI⟩ := map_input_bounds ea eb d
  let M := 10^75*((listReverse et e).bound.eval 1+1)
  refine ⟨M*(H+35)+I+20,?_⟩
  intro f p x L C hL hC
  let s := (mapEnvCode ea eb x).length+1
  let n := x.2.length
  let span := tabSpan (mapEnvCode ea eb) n x L
  let V := C+s^9+span^2+1
  have hs : 0 < s := Nat.zero_lt_succ _
  have hsr : s ≤ s^9 := by simpa only [pow_one] using (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))
  have hs2 : s^2 ≤ s^9 := Nat.pow_le_pow_right hs (by decide)
  have hn : n ≤ s := by
    have := list_length_le_code eb x.2
    simp only [n,s,mapEnvCode,prodCode,pairBits_length]; omega
  have hword : (prodCode unaryCode (mapEnvCode ea eb) (n,x)).length ≤ 4*s := by
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate]
    simp only [s,mapEnvCode,prodCode,pairBits_length] at hn ⊢; omega
  have hstep (i : ℕ) (hi : i < n) : (p.comp arg).cost (i,x) ≤ (H+34)*s^9+C := by
    have hp := cost_comp p arg (i,x)
    have hw' := hw x i hi
    have hc' := hc x i hi
    have hv := hC i hi
    change (ed (select (i,x))).length ≤ 8*s at hw'
    change arg.cost (i,x) ≤ H*s^9 at hc'
    rw [Nat.add_mul]
    omega
  have htab := cost_tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg) n x hL hstep
  have hspan : (H+34)*s^9+C+span^2+1 ≤ (H+35)*V := by
    have hmono := Nat.mul_le_mul_left (H+34) (show s^9 ≤ V by dsimp [V]; omega)
    have hrest : C+span^2+1 ≤ V := by dsimp [V]; omega
    rw [show (H+35)*V=(H+34)*V+V by ring]
    omega
  have hb := htab.trans (Nat.mul_le_mul_left (M*(n+1)) hspan)
  let tab := tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg)
  change tab.cost (n,x) ≤ M*(n+1)*((H+35)*V) at hb
  rw [show M*(n+1)*((H+35)*V)=(M*(H+35))*((n+1)*V) by ring] at hb
  have horig := cost_comp tab (mapInput ea eb d) x
  change (tab.comp (mapInput ea eb d)).cost x ≤ tab.cost (n,x)+
    (4*(prodCode unaryCode (mapEnvCode ea eb) (n,x)).length+2)+(mapInput ea eb d).cost x at horig
  have hVi : V ≤ (n+1)*V := by simpa using (Nat.mul_le_mul_right V (show 1 ≤ n+1 by omega))
  have hrV : s^9 ≤ V := by dsimp [V]; omega
  have him := (hI x).trans (Nat.mul_le_mul_left I ((hs2.trans hrV).trans hVi))
  change (tab.comp (mapInput ea eb d)).cost x ≤ (M*(H+35)+I+20)*(n+1)*V
  let Z := (n+1)*V
  rw [Nat.mul_assoc]
  change _ ≤ (M*(H+35)+I+20)*Z
  rw [Nat.add_mul (M*(H+35)+I) 20 Z, Nat.add_mul (M*(H+35)) I Z]
  change tab.cost (n,x) ≤ (M*(H+35))*Z at hb
  change (mapInput ea eb d).cost x ≤ I*Z at him
  change V ≤ Z at hVi
  omega

/-- Mapping a list with a common environment invokes the child once on each
actual list entry. A ninth power bounds indexed argument preparation, and a
quadratic term bounds manipulation of the partially constructed output table. -/
theorem cost_listMapWith (et : T → List Bool) (d : B) (e : T) :
    ∃ K : ℕ, ∀ {f : A → B → T} (p : Procedure (prodCode ea eb) et (fun y => f y.1 y.2))
      (x : A × List B) {L C : ℕ},
      (∀ b ∈ x.2, (et (f x.1 b)).length ≤ L) → (∀ b ∈ x.2, p.cost (x.1,b) ≤ C) →
      (listMapWith d e p).cost x ≤ K*(x.2.length+1)*
        (C+((prodCode ea (listCode eb) x).length+1)^9+
          (tabSpan (prodCode ea (listCode eb)) x.2.length x L)^2+1) := by
  obtain ⟨H,hH⟩ := map_arg_bounds ea eb d
  have hmem (x : A × List B) (i : ℕ) (hi : i < x.2.length) : (x.2.drop i).headD d ∈ x.2 := by
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  obtain ⟨K,hK⟩ := map_finish ea eb (et:=et) (mapArg ea eb d) d e H (by
    intro x i hi
    have := code_le_of_mem eb (hmem x i hi)
    change (prodCode ea eb (x.1,(x.2.drop i).headD d)).length ≤ _
    simp only [mapEnvCode,prodCode,pairBits_length]
    omega) (fun x i hi => (hH x i hi).1)
  refine ⟨K,?_⟩
  intro f p x L C hL hC
  unfold listMapWith
  rw [cost_congrFun]
  exact hK p x (fun i hi => hL _ (hmem x i hi)) (fun i hi => hC _ (hmem x i hi))

/-- The indexed list-map compiler passes the true binary position and the
corresponding encoded element to its child on each visited position. -/
theorem cost_listMapIdxWith (et : T → List Bool) (d : B) (e : T) :
    ∃ K : ℕ, ∀ {f : A → ℕ → B → T}
      (p : Procedure (prodCode ea (prodCode Nat.bits eb)) et (fun y => f y.1 y.2.1 y.2.2))
      (x : A × List B) {L C : ℕ},
      (∀ i : Fin x.2.length, (et (f x.1 i x.2[i])).length ≤ L) →
      (∀ i : Fin x.2.length, p.cost (x.1,i.val,x.2[i]) ≤ C) →
      (listMapIdxWith d e p).cost x ≤ K*(x.2.length+1)*
        (C+((prodCode ea (listCode eb) x).length+1)^9+
          (tabSpan (prodCode ea (listCode eb)) x.2.length x L)^2+1) := by
  obtain ⟨H,hH⟩ := map_arg_bounds ea eb d
  have hentry (x : A × List B) (i : ℕ) (hi : i < x.2.length) : (x.2.drop i).headD d = x.2[i] := by
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
  obtain ⟨K,hK⟩ := map_finish ea eb (et:=et) (mapIdxArg ea eb d) d e H (by
    intro x i hi
    have h := code_le_of_mem eb (List.getElem_mem hi)
    have hb : i.bits.length ≤ i := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hn := list_length_le_code eb x.2
    change (prodCode ea (prodCode Nat.bits eb) (x.1,i,(x.2.drop i).headD d)).length ≤ _
    rw [hentry x i hi]
    simp only [mapEnvCode,prodCode,pairBits_length]
    omega) (fun x i hi => (hH x i hi).2)
  refine ⟨K,?_⟩
  intro f p x L C hL hC
  unfold listMapIdxWith
  rw [cost_congrFun]
  apply hK p x
  · intro i hi
    change (et (f x.1 i ((x.2.drop i).headD d))).length ≤ L
    rw [hentry x i hi]
    exact hL ⟨i,hi⟩
  · intro i hi
    change p.cost (x.1,i,(x.2.drop i).headD d) ≤ _
    rw [hentry x i hi]
    exact hC ⟨i,hi⟩

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_listMapWith
  cost_listMapIdxWith)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end
