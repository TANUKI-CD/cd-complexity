-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.DiagonalNativeBroadcastUnit
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import OAI.Computability.BorderVNP.CrossingProfileValue
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.PackedDirectoryLoop
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.FiniteCellEvaluation
import OAI.Computability.BorderVNP.CrossingCellBoxRecords

-- OAI/Computability/BorderVNP/DiagonalNativeValue.lean
section

/-! # The signed native evaluator on the true processor initialization

Returning traces can be counted using either structured execution or the fetched opcode
table whenever the code has no early accepting halt. The input to the charged machine
is the actual concatenation of literal, exterior and secondary-pin segments of the
processors, followed in memory by zeros. The bijections retain every instruction event.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction
open scoped BigOperators

variable {w : ℕ} (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w)

/-- Structured returns and native acceptances indexed by their actual per-instruction
choice tapes are in bijection when success occurs at the fall-through halt. -/
noncomputable def returnAcceptEquiv (hc : c.withoutAccept = true) :
    Returns c pub mac s m ≃ NativeAccepts c pub mac s m := by
  let f (x : Returns c pub mac s m) : NativeAccepts c pub mac s m :=
    ⟨(x.val.1.map TeamRAM.Event.choices,x.val.1),x.property.execute⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y eq
    have he : x.val.1 = y.val.1 := congrArg (fun z => z.val.2) eq
    obtain ⟨_,ht,hm⟩ := x.property.eq_of_shared_events y.property
      (tail := []) (tail' := []) (by simp only [List.append_nil,he])
    exact Subtype.ext (Prod.ext he (Prod.ext ht hm))
  · intro y
    obtain ⟨⟨z,mz,run⟩,ht⟩ := (Code.execute_iff_runs hc).mp y.property
    exact ⟨⟨(y.val.2,z,mz),run⟩,Subtype.ext (Prod.ext ht rfl)⟩

/-- The accepting history and its private choice tapes are exactly the recorded
history and its event-by-event choice projection. -/
theorem returnAcceptEquiv_val (hc : c.withoutAccept = true) (x : Returns c pub mac s m) :
    (returnAcceptEquiv c pub mac s m hc x).val = (x.val.1.map TeamRAM.Event.choices,x.val.1) := rfl

/-- Passing from returning traces with a final state to accepting traces preserves
the exact integer sum. -/
theorem nativeAccepts_eq_return_sum (hc : c.withoutAccept = true)
    [Fintype (Returns c pub mac s m)] [Fintype (NativeAccepts c pub mac s m)] :
    (∑ z : NativeAccepts c pub mac s m, pathWeight z.val.2) =
      ∑ x : Returns c pub mac s m, pathWeight x.val.1 := by
  rw [← (returnAcceptEquiv c pub mac s m hc).sum_comp (fun z => pathWeight z.val.2)]
  rfl

variable {L : Pins.Layout} (fields : Pins.ProcessorFields L)

/-- Initial shared memory on the literal, exterior and pin input of the processors. -/
def processorMemory (w : ℕ) : Memory w :=
  RAMMemory.initialMemory fields.header.length (TeamTapeInputEmit.headerWord w fields.header)

/-- The paper's charged machine input with the actual finite opcode table, entry PC
zero, live registers and full physical processor header. -/
def processorMachine : MachineInput w (TeamOpcode.State w (c.slots+1) 64) where
  program := c.program.fetch pub mac
  start := ⟨0,s⟩
  inputSize := fields.header.length
  header := TeamTapeInputEmit.headerWord w fields.header

variable (ticks burst clock : ℕ)

/-- The native paths at any cutoff are exactly the accepting traces that obey all
three physical budgets, even for a code with an early accepting instruction. -/
def boundedAcceptEquiv :
    {z : NativeAccepts c pub mac s (processorMemory fields w) // Within ticks burst clock z.val.2} ≃
      NativePath (processorMachine c pub mac s fields) ticks burst clock where
  toFun z := ⟨z.val.val.2,(TeamRAM.execute_spec z.val.property).2.2.symm ▸ z.val.property,z.property⟩
  invFun p := ⟨⟨(p.val.map TeamRAM.Event.choices,p.val),p.property.1⟩,p.property.2⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext (TeamRAM.execute_spec z.val.property).2.2 rfl))
  right_inv _ := rfl

variable (hc : c.withoutAccept = true)
    (budget : ∀ x : Returns c pub mac s (processorMemory fields w), Within ticks burst clock x.val.1)

/-- When each returning trace fits the charged budgets, dropping the redundant
tape and inserting its budget proof is an equivalence to the genuine RAM paths. -/
noncomputable def acceptNativePathEquiv :
    NativeAccepts c pub mac s (processorMemory fields w) ≃
      NativePath (processorMachine c pub mac s fields) ticks burst clock := by
  let e : NativeAccepts c pub mac s (processorMemory fields w) ≃
      {z : NativeAccepts c pub mac s (processorMemory fields w) // Within ticks burst clock z.val.2} :=
    { toFun z := ⟨z,by
        obtain ⟨⟨t,mt,run⟩,_⟩ := (Code.execute_iff_runs hc).mp z.property
        exact budget ⟨(z.val.2,t,mt),run⟩⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (boundedAcceptEquiv c pub mac s fields ticks burst clock)

/-- The signed history itself is unchanged by passing to the native bounded path. -/
theorem acceptNativePathEquiv_events (z : NativeAccepts c pub mac s (processorMemory fields w)) :
    (acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget z).val = z.val.2 := rfl

include hc budget

/-- The charged finite-path theorem also makes the unrestricted returning family
finite on this input once all of its traces satisfy the cutoff. -/
theorem processorReturns_finite : Finite (Returns c pub mac s (processorMemory fields w)) :=
  Finite.of_equiv _ ((returnAcceptEquiv c pub mac s (processorMemory fields w) hc).trans
    (acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget)).symm

/-- The actual charged native value equals the unrestricted signed sum over accepting
traces on the very same physical processor input. -/
theorem nativeValue_eq_accept_sum [Fintype (NativeAccepts c pub mac s (processorMemory fields w))] :
    nativeValue (processorMachine c pub mac s fields) ticks burst clock =
      ∑ z : NativeAccepts c pub mac s (processorMemory fields w), pathWeight z.val.2 := by
  classical
  unfold nativeValue
  let := Fintype.ofFinite (NativePath (processorMachine c pub mac s fields) ticks burst clock)
  exact ((acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget).sum_comp
    (fun z => pathWeight z.val)).symm

/-- The charged machine value is the signed sum of structured returns with their
true chronological trace, post-registers and post-memory. -/
theorem nativeValue_eq_return_sum [Fintype (Returns c pub mac s (processorMemory fields w))] :
    nativeValue (processorMachine c pub mac s fields) ticks burst clock =
      ∑ x : Returns c pub mac s (processorMemory fields w), pathWeight x.val.1 := by
  let := Fintype.ofEquiv _ (returnAcceptEquiv c pub mac s (processorMemory fields w) hc)
  exact (nativeValue_eq_accept_sum c pub mac s fields ticks burst clock hc budget).trans
    (nativeAccepts_eq_return_sum c pub mac s _ hc)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDataWriter.lean
section

/-! # Lowering a packed literal or pin demand to a physical transmission record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word)
open Packing.Directory.ISA (pushWords)

/-- Values loaded from the common public frame. -/
structure Layout where
  /-- Width and locations of the physical processor inputs. -/
  pins : Pins.Layout
  /-- Base of the seven-column delivery demands. -/
  input : ℕ
  /-- Number of populated demand rows. -/
  count : ℕ
  /-- First transmission descriptor address. -/
  output : ℕ
  /-- Two words per cell giving its owner and absolute input bank base. -/
  owners : ℕ

/-- Read the actual public dimensions and both table bases. -/
def layout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let f := frameField pub mem
  ⟨⟨f 0,f 1,f 2,f 3,f 4,f 23,f 21,f 22,f 24⟩,f 8,f 9,f 12,f 72⟩

/-- Read one populated raw delivery row from the demand writer. -/
def demandAt (mem : ℕ → ℕ) (a : ℕ) : Row :=
  ⟨mem a,mem (a+1),mem (a+2),mem (a+3),mem (a+4),mem (a+5),mem (a+6)⟩

/-- Resolve both cell directory words, preserving the natural source and within-cell
slot. In particular an extra-field source points to the prepared substitution array. -/
def record (d : Layout) (mem : ℕ → ℕ) (r : Row) : List ℕ :=
  let a := d.owners+r.cell*2
  [1,r.team,mem a,r.width,r.sourceBase d.pins,0,mem (a+1)+r.slot]

/-- Decode the frame and establish the immutable constants, source stride and cursors.
Register 10 counts rows; register 20 points to the next seven output words. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 7,
  readFrame 4 62 63 8, readFrame 5 62 63 9, readFrame 6 62 63 72, readFrame 7 62 63 3,
  readFrame 8 62 63 21, readFrame 9 62 63 1, readFrame 11 62 63 4,
  .binary .sub 9 9 1, .binary .mul 9 9 11, .binary .add 9 7 9, .binary .add 9 9 7,
  .copy 10 0, readFrame 20 62 63 12]

/-- Select the actual source address, then look up the receiver's team and bank. -/
def compute : Code := .block [
  .binary .mul 30 10 3, .binary .add 30 4 30,
  popWord 22 30, popWord 23 30, popWord 24 30, popWord 25 30, popWord 26 30,
  popWord 27 30, .load 28 30,
  .binary .mul 30 26 2, .binary .add 30 6 30, .load 29 30, .binary .add 30 30 1,
  .load 31 30, .binary .add 31 31 27,
  .ifEq 24 0 (.binary .mul 32 23 9)
    (.seq (.binary .mul 32 23 7) (.binary .add 32 8 32)),
  .binary .add 32 32 25]

/-- Emitted columns, in the physical scheduler's order. -/
def columns : List Reg := [1,22,29,28,32,0,31]

/-- Lower one descriptor and advance to the next raw row. -/
def step : Code := .block [compute,pushWords columns,.binary .add 10 10 1]

/-- Fill the initial data rows and publish their count before shared rows append. -/
def program : Code := .block [setup, .whileLt 10 5 step, writeFrame 5 62 63 13]

/-- The low registers of the data writer at the beginning of row `i`. -/
structure Prepared (d : Layout) (i : ℕ) (s : Reg → ℕ) : Prop where
  /-- The four physical literal constants. -/
  constants : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2 ∧ s 3 = 7
  /-- Input records, count and cell-owner directory. -/
  input : s 4 = d.input ∧ s 5 = d.count ∧ s 6 = d.owners
  /-- Literal, substitution base and complete processor stride. -/
  source : s 7 = d.pins.literal ∧ s 8 = d.pins.ibase ∧ s 9 = d.pins.stride
  /-- The current demand index. -/
  index : s 10 = i
  /-- The next emitted record begins at this word address. -/
  cursor : s 20 = d.output+i*7

/-- Unbounded arithmetic evaluation of initialization. -/
theorem setup_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    Prepared (layout pub mem) 0 (setup.evalNat pub mem s) := by
  constructor <;> simp (config := {decide := true}) [setup,layout,Code.block,Code.evalNat,readFrameFixed,
    Pins.Layout.stride,Pins.Layout.offset,addressOp]

/-- Numeric word room for the setup's reached address and stride instructions. -/
theorem setup_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (fitted : pub 0+72 < 2^w) (teams : 0 < (layout pub mem).pins.teams)
    (stride : (layout pub mem).pins.stride < 2^w) :
    setup.safeReadOnly w pub mem s := by
  simp (config := {decide := true}) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrame,
    addressOp,addressOpFits]
  simp only [layout, Pins.Layout.stride, Pins.Layout.offset, frameField] at stride teams
  have hw : w ≠ 0 := by rintro rfl; simp at fitted
  repeat' apply And.intro
  all_goals first | exact hw | omega

/-- The concrete registers contain exactly the seven mathematical transmission columns. -/
theorem compute_eval {d : Layout} {i : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d i s) : columns.map (compute.evalNat pub mem s) =
      record d mem (demandAt mem (d.input+i*7)) := by
  obtain ⟨⟨z,u,two,seven⟩,⟨input,_,owners⟩,⟨lit,sub,stride⟩,idx,_⟩ := h
  by_cases literal : mem (d.input+i*7+2) = 0 <;>
    simp only [Nat.add_assoc] at literal <;>
    simp (config := {decide := true}) [columns,compute,popWord,Code.block,Code.evalNat,addressOp,
      z,u,two,seven,input,owners,lit,sub,stride,idx,demandAt,record,Row.sourceBase,
      Nat.add_assoc, literal]

/-- The four genuine scalar bounds for decoding one row. The input table and the
two owner words, the source sum and the destination sum all fit their words. -/
structure RowFits (w : ℕ) (d : Layout) (mem : ℕ → ℕ) (i : ℕ) : Prop where
  /-- The last of the seven input words is addressable. -/
  input : d.input+i*7+6 < 2^w
  /-- Both words of the owner directory entry fit. -/
  owner : d.owners+(demandAt mem (d.input+i*7)).cell*2+1 < 2^w
  /-- Adding the within-cell slot to the absolute bank base fits. -/
  destination : let r := demandAt mem (d.input+i*7)
                mem (d.owners+r.cell*2+1)+r.slot < 2^w
  /-- The literal or substituted-pin address fits. -/
  source : (demandAt mem (d.input+i*7)).sourceBase d.pins < 2^w

/-- The native read-only computation has no wrapped arithmetic on a fitted row. -/
theorem compute_safe {w : ℕ} {d : Layout} {i : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d i s) (fit : RowFits w d mem i) : compute.safeReadOnly w pub mem s := by
  obtain ⟨⟨z,u,two,seven⟩,⟨input,_,owners⟩,⟨lit,sub,stride⟩,idx,_⟩ := h
  obtain ⟨raw,own,dst,src⟩ := fit
  by_cases literal : mem (d.input+i*7+2) = 0 <;>
    simp only [Nat.add_assoc] at literal <;>
    simp [demandAt, Row.sourceBase, Nat.add_assoc, literal] at own dst src <;>
    simp (config := {decide := true}) [compute,popWord,Code.block,Code.evalNat,Code.safeReadOnly,
      addressOp,addressOpFits,z,u,two,seven,input,owners,lit,sub,stride,idx,Nat.add_assoc,literal] <;> omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDataStep.lean
section

/-! # A native delivery-record write -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.Directory.ISA (pushWords putWords pushWords_runs)
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- The body performs the actual owner-directory lookup and seven stores. Only
the output region is changed. Its runtime is independent of the bit width of the row. -/
theorem step_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {d : Layout} {i : ℕ} (h : Prepared d i (readings s)) (fit : RowFits w d (readings m) i)
    (room : d.output+(i+1)*7 < 2^w) :
    let r := demandAt (readings m) (d.input+i*7)
    let mt := putWords m (d.output+i*7) ((record d (readings m) r).map (word w))
    ∃ es t, Runs pub macros step s m es t mt ∧ Prepared d (i+1) (readings t) ∧
      traceCost es ≤ step.slots := by
  intro r mt
  obtain ⟨es,a,calcRun,costA,ha⟩ := compute.runReadOnly pub macros m s (compute_safe _ _ _ h fit)
  have eq (j : Reg) (hj : j.val < 22) : a j = s j :=
    Fin.ext ((congrFun ha j).trans (compute.evalNat_protected _ _ _ (lo := 22) (by decide) j hj))
  have out : a 20 = word w (d.output+i*7) := by
    apply Fin.ext
    rw [eq 20 (by decide),word_val _ _ (by omega)]
    exact h.cursor
  have one : a 1 = 1 := by
    apply Fin.ext
    rw [eq 1 (by decide),Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w)]
    exact h.constants.2.1
  have regVals : columns.map a = (record d (readings m) r).map (word w) := by
    have hn : columns.map (readings a) = record d (readings m) r := ha ▸ compute_eval _ _ _ h
    rw [← hn,List.map_map]
    exact List.map_congr_left (fun i _ => (Fin.ofNat_val_eq_self (a i)).symm)
  let addr := d.output+i*7
  obtain ⟨fs,storeRun,costB⟩ := pushWords_runs pub macros columns a m addr out one
    (by change d.output+i*7+7 < 2^w; omega) (by decide)
  rw [regVals] at storeRun
  let b := Function.update a 20 (word w (addr+7))
  let t := Function.update b 10 (b 10 + b 1)
  have inc : Runs pub macros (.binary .add 10 10 1) b mt [tick w] t mt := Runs.localStep _ rfl rfl
  refine ⟨_,t,calcRun.seq (storeRun.seq inc),?_,?_⟩
  · have same (j : Reg) (hj : j.val < 10) : readings t j = readings s j := by
      simp only [readings,t,b,Function.update_of_ne (by intro e; subst j; omega : j ≠ 10),
        Function.update_of_ne (by intro e; subst j; omega : j ≠ 20), eq j (by omega)]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide)] using h.constants
    · simpa only [same 4 (by decide),same 5 (by decide),same 6 (by decide)] using h.input
    · simpa only [same 7 (by decide),same 8 (by decide),same 9 (by decide)] using h.source
    · have iv : (s 10).val = i := h.index
      have hw : 1 < 2^w := by omega
      simp [readings,t,b,eq 10 (by decide),one,Fin.val_add,iv,
        Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]
    · change (Function.update b 10 (b 10+b 1) (20 : Reg)).val = _
      rw [Function.update_of_ne (by decide : (20 : Reg) ≠ 10)]
      change (word w (addr+7)).val = _
      rw [word_val _ _ (by dsimp [addr]; omega)]
      dsimp [addr]; omega
  · rw [cost_append,cost_append,costB]
    change traceCost es + (15+1) ≤ compute.slots+(15+1)
    omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDataProgram.lean
section

/-! # Native construction of the initial transmission table from all data demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.Directory.ISA (putWords putWords_append putWords_outside putWords_read)
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- Wire-format words of one lowered data row in the initial memory. -/
def encoded (d : Layout) (m : Memory w) (i : ℕ) : List (Word w) :=
  (record d (readings m) (demandAt (readings m) (d.input+i*7))).map (word w)

/-- The stream emitted through the first `i` demand rows. -/
def emittedPrefix (d : Layout) (m : Memory w) : ℕ → List (Word w)
  | 0 => []
  | i+1 => emittedPrefix d m i ++ encoded d m i

private theorem prefix_length (d : Layout) (m : Memory w) (i : ℕ) : (emittedPrefix d m i).length = i*7 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [emittedPrefix,List.length_append,ih]; change i*7+7 = (i+1)*7; omega

/-- All output words and the published physical count. -/
def publish (d : Layout) (pub : Arg → Word w) (m : Memory w) : Memory w :=
  Function.update (putWords m d.output (emittedPrefix d m d.count)) ((pub 0).val+13) (word w d.count)

/-- The complete output directory is separate from the raw demands and the two owner
words used by each demand. Either ordering of the allocated intervals is supported. -/
structure Separate (d : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Disjoint raw input and emitted record spans. -/
  raw : d.input+d.count*7 ≤ d.output ∨ d.output+d.count*7 ≤ d.input
  /-- Disjoint two-word owner entry for each active input record. -/
  owner : ∀ i < d.count, let atOwner := d.owners+(demandAt mem (d.input+i*7)).cell*2
    atOwner+2 ≤ d.output ∨ d.output+d.count*7 ≤ atOwner

private theorem prefix_input {d : Layout} {m : Memory w} {i : ℕ} (hi : i < d.count)
    (sep : Separate d (readings m)) :
    let m' := putWords m d.output (emittedPrefix d m i)
    demandAt (readings m') (d.input+i*7) = demandAt (readings m) (d.input+i*7) ∧
    let addr := d.owners+(demandAt (readings m) (d.input+i*7)).cell*2
    readings m' addr = readings m addr ∧ readings m' (addr+1) = readings m (addr+1) := by
  let m' := putWords m d.output (emittedPrefix d m i)
  have same (x : ℕ) (hx : x < d.output ∨ d.output+i*7 ≤ x) : readings m' x = readings m x :=
    congrArg Fin.val (putWords_outside m d.output x (emittedPrefix d m i) (by rwa [prefix_length]))
  have field (j : ℕ) (hj : j < 7) := same (d.input+i*7+j) (by rcases sep.raw with h | h <;> omega)
  have own := sep.owner i hi
  refine ⟨?_,same _ (by dsimp only at own; omega),same _ (by dsimp only at own; omega)⟩
  unfold demandAt
  congr 1
  all_goals first | exact field 0 (by decide) | exact field 1 (by decide) | exact field 2 (by decide) | exact field 3 (by decide) | exact field 4 (by decide) | exact field 5 (by decide) | exact field 6 (by decide)

private theorem finish_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (count : ℕ) (hc : (s 5).val = count) (frame : (pub 0).val+13 < 2^w) :
    ∃ es t, Runs pub macros (writeFrame 5 62 63 13) s m es t
      (Function.update m ((pub 0).val+13) (word w count)) ∧ traceCost es ≤ 4 := by
  let a := Function.update s 62 (pub 0)
  let b := Function.update a 63 (13 : Word w)
  let c := Function.update b 62 (pub 0 + 13)
  have ra : Runs pub macros (.publicWord 62 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  have rb : Runs pub macros (.constant 63 13) a m [tick w] b m := Runs.localStep _ rfl rfl
  have rc : Runs pub macros (.binary .add 62 62 63) b m [tick w] c m :=
    Runs.localStep _ rfl (by simp [Code.atom,BinaryOp.eval,c,b,a])
  have st := Runs.store pub macros 62 5 c m
  have addr : (c 62).val = (pub 0).val+13 := by
    change (pub 0 + Fin.ofNat _ 13).val = _
    rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : 13 < 2^w),Nat.mod_eq_of_lt frame]
  have val : c 5 = word w count := by
    have bound := (s 5).isLt
    apply Fin.ext
    rw [word_val _ _ (by omega)]
    simpa [c,b,a] using hc
  rw [addr, val] at st
  have run : Runs pub macros (writeFrame 5 62 63 13) s m _ _ _ := ra.seq (rb.seq (rc.seq st))
  exact ⟨_,_,run,run.cost_le_slots (by decide)⟩

/-- The fixed native compiler lowers every actual data demand, places its seven
addressed words at the start of the output directory, and publishes the number to
frame field 13. Its charge is linear in the number of demands. -/
theorem program_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let d := layout (readings pub) (readings m)
    (pub 0).val+72 < 2^w → 0 < d.pins.teams → d.pins.stride < 2^w →
    d.output+d.count*7 < 2^w → Separate d (readings m) →
    (∀ i < d.count, RowFits w d (readings m) i) →
    ∃ es t, Runs pub macros program s m es t (publish d pub m) ∧
      traceCost es ≤ setup.slots + d.count*(step.slots+1) + 5 := by
  intro d frame teams stride room sep fits
  obtain ⟨es,a,ra,ca,ha⟩ := setup.runReadOnly pub macros m s (setup_safe _ _ _ frame teams stride)
  let M (i : ℕ) := putWords m d.output (emittedPrefix d m i)
  let Inv (i : ℕ) (s : Bank w) (mt : Memory w) := Prepared d i (readings s) ∧ mt = M i
  have init : Inv 0 a m := ⟨ha ▸ setup_eval _ _ _, rfl⟩
  have next (i : ℕ) (hi : i < d.count) (v : Bank w) (mt : Memory w) (iv : Inv i v mt) :
      ∃ fs z mz, Runs pub macros step v mt fs z mz ∧ Inv (i+1) z mz ∧ traceCost fs ≤ step.slots := by
    obtain ⟨hv,rfl⟩ := iv
    obtain ⟨row,howner,hbank⟩ := prefix_input hi sep
    let r := demandAt (readings m) (d.input+i*7)
    have ok := fits i hi
    have fit' : RowFits w d (readings (M i)) i :=
      ⟨ok.input,by simpa only [M,row] using ok.owner,by simpa only [M,row,hbank] using ok.destination,
        by simpa only [M,row] using ok.source⟩
    have words : (record d (readings (M i)) (demandAt (readings (M i)) (d.input+i*7))).map (word w) = encoded d m i := by
      simp only [M, row, record, howner, hbank, encoded]
    obtain ⟨fs,z,rz,hz,cost⟩ := step_runs pub macros v (M i) hv fit' (by omega)
    rw [words] at rz
    refine ⟨fs,z,_,rz,⟨hz,?_⟩,cost⟩
    simp only [M,emittedPrefix,putWords_append,prefix_length]
  obtain ⟨fs,z,mz,loop,ih,cl⟩ := loop_runs 10 5 step d.count (fun _ => step.slots) Inv
    (fun _ _ _ iv => ⟨iv.1.index,iv.1.input.2.1⟩) next 0 (Nat.zero_le _) a m init
  obtain ⟨gs,t,finish,cf⟩ := finish_runs pub macros z mz d.count ih.1.input.2.1 (by omega)
  rw [ih.2] at loop finish
  refine ⟨_,t,ra.seq (loop.seq finish),?_⟩
  rw [cost_append,cost_append]
  simp only [Nat.Ico_zero_eq_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at cl
  omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderInstallWriter.lean
section

/-! # Writing the thirteen static fields into physical memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Registers in the order used by the decoder of the secondary header. -/
def columns : List Reg := [21,22,23,24,25,26,27,28,29,30,31,32,33]

/-- All thirteen stores give exactly the specified secondary memory image. -/
theorem write_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (fit : l.Fits w n bits (readings pub 0))
    (st : Static l (readings s)) (vol : readings s 27 = l.volume n bits)
    (cw : readings s 31 = Nat.clog 2 l.a) (rw : readings s 32 = Nat.clog 2 (l.cap+1)) :
    BoundedRun pub mac (pushWords columns) s m 27 (fun z => z.mem = l.image n bits (readings m)) := by
  have room : l.header+13 < 2^w := by have h := fit.bank; unfold Inputs.packetBase at h; omega
  have h20 : s 20 = DiagonalResidueRAM.word w l.header := Fin.ext <| st.header.trans
    (DiagonalResidueRAM.word_val _ _ (by omega)).symm
  have hw : 1 < 2^w := by omega
  have h1 : s 1 = 1 := Fin.ext <| st.one.trans (by simp [Nat.mod_eq_of_lt hw])
  obtain ⟨es,run,cost⟩ := pushWords_runs pub mac columns s m l.header h20 h1 room (by decide)
  refine ⟨es,_,_,run,cost.le,?_⟩
  change readings (putWords m l.header (columns.map s)) = _
  funext addr
  by_cases h : l.header ≤ addr ∧ addr < l.header+13
  · simp only [Inputs.image, h]
    let i : Fin (columns.map s).length := ⟨addr-l.header,by change _ < 13; omega⟩
    have hi : l.header+i.val = addr := by dsimp [i]; omega
    have read := putWords_read m l.header (columns.map s) i
    rw [hi] at read
    change (putWords m l.header (columns.map s) addr).val = _
    rw [read]
    change ((columns.map s)[i.val]).val = l.value n bits i.val
    generalize i = k
    obtain ⟨k,hk⟩ := k
    change k < 13 at hk
    rcases st with ⟨_,_,h21,h22,h23,h24,h25,h26,h28,h29,h30,h33⟩
    change (s _).val = _ at h21 h22 h23 h24 h25 h26 h28 h29 h30 h33 vol cw rw
    interval_cases k <;> simp [columns,Inputs.value, *]
  · simp only [Inputs.image, h, ite_false,readings]
    rw [putWords_outside _ _ _ _ (by change addr < l.header ∨ l.header+13 ≤ addr; omega)]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryFrame.lean
section

/-! # Frame setup and output-count publication for the public delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val)

private theorem readFrame_fit {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,addressOpFits]
  omega

/-- It suffices to fit the frame, the total candidate count and the full processor
stride. This ensures all intermediate loop-counter products fit as well. -/
theorem setup_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let d := frameLayout pub mem
    0 < d.teams → 0 < d.processors → 0 < d.block →
    pub 0 + 70 < 2^w → d.candidates < 2^w → d.stride < 2^w →
    setup.safeReadOnly w pub mem s := by
  intro d ht hr hg hframe hc hs
  have hf : 0 < d.fields := Nat.zero_lt_succ _
  let count := d.teams*d.processors*d.fields
  let pieces := d.literal/d.block+2
  have hcount : 0 < count := by dsimp [count]; positivity
  have hpieces : 0 < pieces := Nat.zero_lt_succ _
  have one := Nat.le_mul_of_pos_right count hpieces
  have two := Nat.le_mul_of_pos_left pieces hcount
  have three := Nat.le_mul_of_pos_right (d.teams*d.processors) hf
  have four := Nat.le_mul_of_pos_left d.fields (Nat.mul_pos ht hr)
  have five := Nat.le_mul_of_pos_left d.literal hf
  dsimp only [count,pieces,d,frameLayout,Layout.candidates,Layout.stride] at *
  simp (config := { decide := true }) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrameFixed,
    readFrame_fit,addressOpFits,addressOp]
  repeat' apply And.intro
  all_goals first | omega | (intro hw; subst w; simp at hframe)

/-- Publish the final count into the real frame word 9. The preceding loop advanced its
cursor by exactly seven words for each populated row. -/
theorem finish_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base rows : ℕ) (hstart : (s 21).val = base)
    (hend : (s 20).val = base+7*rows) (hframe : (pub 0).val+9 < 2^w) :
    ∃ es t, Runs pub macros finish s m es t
      (Function.update m ((pub 0).val+9) (word w rows)) ∧ traceCost es ≤ 7 := by
  have safe : finishCalc.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [finishCalc,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOp,addressOpFits,readings,hstart,hend]
    omega
  obtain ⟨es,t,run,ct,values⟩ := finishCalc.runReadOnly pub macros m s safe
  have addr : (t 62).val = (pub 0).val+9 := by
    simpa (config := { decide := true }) [finishCalc,Code.block,Code.evalNat,readings,addressOp] using congrFun values 62
  have value : (t 40).val = rows := by
    simpa (config := { decide := true }) [finishCalc,Code.block,Code.evalNat,readings,addressOp,
      hstart,hend] using congrFun values 40
  have wordValue : t 40 = word w rows := Fin.ext (value.trans (word_val w rows (value ▸ (t 40).isLt)).symm)
  have store := Runs.store pub macros 62 40 t m
  rw [addr,wordValue] at store
  refine ⟨_,_,run.seq store,?_⟩
  rw [show traceCost (es++_) = traceCost es+1 from VPVNP.RAMBuckets.cost_append ..]
  change traceCost es ≤ 6 at ct
  omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryScan.lean
section

/-! # Sparse native traversal of all Section 7.3 delivery records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Consecutive emitted words for a range of candidate indices. -/
def stream (row : ℕ → Row) (w i n : ℕ) : List (Word w) :=
  (List.range' i n).flatMap fun j => output w (row j)

private theorem placement_putWords {w : ℕ} (m : Memory w) (a base : ℕ) (xs : List (Word w))
    (h : a+xs.length ≤ base) :
    placement (readings (putWords m a xs)) base = placement (readings m) base := by
  funext j
  simp only [placement,readings]
  rw [putWords_outside _ _ _ _ (Or.inr (by omega : a+xs.length ≤ base+j*2)),
    putWords_outside _ _ _ _ (Or.inr (by omega : a+xs.length ≤ base+j*2+1))]

/-- Scanning a suffix from a populated prefix emits its live rows exactly in order. Its
cost is linear in the number of public candidates even when the rows carry many bits. -/
theorem scan_runs (d : Layout) (pb lb : ℕ) (pp lp : ℕ → ℕ × ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (i n : ℕ) (hindex : i+n = d.candidates)
    (positive : 0 < d.processors ∧ 0 < d.fields)
    (fits : ∀ j < d.candidates, if j < 2*d.entries then LayoutFitsPrivate d w pb pp j
      else LayoutFitsLive d w lb lp j)
    (s : Bank w) (m : Memory w) (a : ℕ) (h : Prepared d pb lb (readings s))
    (hi : (s 19).val = i) (ha : (s 20).val = a)
    (hp : placement (readings m) pb = pp) (hl : placement (readings m) lb = lp)
    (bounds : a+7*n < 2^w ∧ a+7*n ≤ pb ∧ a+7*n ≤ lb) :
    let words := stream (d.row pp lp) w i n
    ∃ es t, Runs pub macros (.whileLt 19 18 rowStep) s m es t (putWords m a words) ∧
      traceCost es ≤ (candidate.slots+19)*n+1 ∧ (t 20).val = a+words.length ∧ t 21 = s 21 := by
  induction n generalizing i a s m with
  | zero =>
    have endLoop : ¬ s 19 < s 18 := by
      change ¬ (s 19).val < (s 18).val
      have last : (s 18).val = d.candidates := h.derived.2.2.2.2.2
      omega
    exact ⟨_,s,.whileDone endLoop,le_rfl,by simpa [stream] using ha,rfl⟩
  | succ n ih =>
    let row := d.row pp lp i
    let first := output w row
    have size : first.length ≤ 7 := by rw [show first = output w row by rfl,output_length]; split <;> decide
    have lt : i < d.candidates := by omega
    have hn : d.candidates < 2^w := (h.derived.2.2.2.2.2 ▸ (s 18).isLt)
    have go : s 19 < s 18 := by
      change (s 19).val < (s 18).val
      rw [hi,show (s 18).val = d.candidates from h.derived.2.2.2.2.2]
      exact lt
    have valid := candidate_safe (readings pub) (readings m) (readings s) h positive.1 positive.2
      (by simpa only [readings,hi,hp,hl] using fits i lt)
    obtain ⟨es,t,run,ct,stable,next,ptr,h21⟩ :=
      rowStep_runs pub macros s m a h ha (by omega) (by omega) valid
    simp only [hp,hl,hi] at run next ptr
    let m' := putWords m a first
    have hp' : placement (readings m') pb = pp := (placement_putWords m a pb first (by omega)).trans hp
    have hl' : placement (readings m') lb = lp := (placement_putWords m a lb first (by omega)).trans hl
    obtain ⟨fs,z,loop,ft,addr,end21⟩ := ih (i+1) (by omega) t m' (a+first.length) stable
      next ptr hp' hl' (by omega)
    let words := stream (d.row pp lp) w (i+1) n
    have join : stream (d.row pp lp) w i (n+1) = first ++ words := by
      simp only [stream,List.range'_succ,List.flatMap_cons,first,row,words]
    refine ⟨tick w :: (es++fs),z,?_,?_,?_,end21.trans h21⟩
    · rw [join,putWords_append]
      exact .whileStep go run loop
    · change 1+traceCost (es++fs) ≤ (candidate.slots+19)*(n+1)+1
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Nat.mul_succ]
      omega
    · rw [join,List.length_append]
      simpa [words,Nat.add_assoc] using addr

/-- Expanding the completed compact directory gives exactly the native word stream. -/
theorem stream_directory (d : Layout) (pp lp : ℕ → ℕ × ℕ) (w : ℕ) :
    stream (d.row pp lp) w 0 d.candidates =
      (d.directory pp lp).flatMap fun r => r.words.map (DiagonalResidueRAM.word w) := by
  simp only [stream,← List.range_eq_range',Layout.directory]
  generalize List.range d.candidates = xs
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    by_cases h : (d.row pp lp j).width = 0 <;>
      simpa [List.flatMap_cons,List.map_cons,output,h,Nat.pos_iff_ne_zero] using ih

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryProgram.lean
section

/-! # The executable public placement directory in Proposition 7.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word)

/-- Wire encoding of the populated seven-word demand rows. -/
def encodeRows (w : ℕ) (rows : List Row) : List (Word w) :=
  rows.flatMap fun r => r.words.map (word w)

/-- No hidden padding or record separator intervenes between the seven-word rows. -/
theorem encodeRows_length (w : ℕ) (rows : List Row) :
    (encodeRows w rows).length = 7*rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change ((r.words.map (word w)) ++ encodeRows w rs).length = 7*(rs.length+1)
    rw [List.length_append,List.length_map,ih]
    change 7+7*rs.length = _
    omega

/-- The final word memory is the compact row directory together with its true populated
count. The output base remains in frame word 8. -/
def publish {w : ℕ} (m : Memory w) (frame base : ℕ) (rows : List Row) : Memory w :=
  Function.update (putWords m base (encodeRows w rows)) (frame+9) (word w rows.length)

/-- Given the reconstructed placements and word room, the actual fixed RAM table returns
the complete seven-word directory and its count. There is one constant number of native
ticks per candidate, including the empty candidates and terminal loop test. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let d := frameLayout (readings pub) (readings m)
    let f := frameField (readings pub) (readings m)
    let pp := placement (readings m) (f 64)
    let lp := placement (readings m) (f 65)
    let rows := d.directory pp lp
    0 < d.teams → 0 < d.processors → 0 < d.block →
    (pub 0).val+70 < f 8 → d.stride < 2^w → f 8+7*d.candidates < 2^w →
    f 8+7*d.candidates ≤ f 64 → f 8+7*d.candidates ≤ f 65 →
    (∀ i < d.candidates, if i < 2*d.entries then LayoutFitsPrivate d w (f 64) pp i
      else LayoutFitsLive d w (f 65) lp i) →
    ∃ es t, Runs pub macros program s m es t (publish m (pub 0).val (f 8) rows) ∧
      traceCost es ≤ setup.slots + (candidate.slots+19)*d.candidates + 8 := by
  intro d f pp lp rows ht hr hb before stride room hpb hlb fits
  have safe := setup_safe (w := w) (readings pub) (readings m) (readings s) ht hr hb (by
    change (pub 0).val+70 < 2^w
    omega) (by change d.candidates < 2^w; omega) stride
  obtain ⟨es,u,hsetup,ct,values⟩ := setup.runReadOnly pub macros m s safe
  have ready := setup_eval (readings pub) (readings m) (readings s)
  rw [← values] at ready
  obtain ⟨prepared,hi,ha,base⟩ := ready
  have hf : 0 < d.fields := Nat.zero_lt_succ _
  obtain ⟨fs,v,loop,ft,ptr,end21⟩ := scan_runs d (f 64) (f 65) pp lp pub macros 0
    d.candidates (Nat.zero_add _) ⟨hr,hf⟩ fits u m (f 8) prepared hi ha rfl rfl ⟨room,hpb,hlb⟩
  have eq : stream (d.row pp lp) w 0 d.candidates = encodeRows w rows :=
    stream_directory d pp lp w
  rw [eq] at loop ptr
  rw [encodeRows_length] at ptr
  have vbase : (v 21).val = f 8 := (congrArg Fin.val end21).trans base
  obtain ⟨gs,t,finishRun,gt⟩ := finish_runs pub macros v (putWords m (f 8) (encodeRows w rows))
    (f 8) rows.length vbase ptr (by omega)
  refine ⟨_,_,.seq hsetup (.seq loop finishRun),?_⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at *
  omega

/-- The populated count and every occupied output address can be read by the next stage. -/
theorem publish_read {w : ℕ} (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) :
    publish m frame base rows (frame+9) = word w rows.length ∧
      ∀ i : Fin (encodeRows w rows).length, publish m frame base rows (base+i) = (encodeRows w rows)[i] := by
  refine ⟨Function.update_self ..,fun i => ?_⟩
  rw [publish,Function.update_of_ne (by omega : base+i.val ≠ frame+9)]
  exact putWords_read ..

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryRoom.lean
section

/-! # A polynomial word range suffices for every placement-directory operation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

/-- A common bound for public parameters, array indices and the stored cell offsets.
Only the second word of a descriptor is subsequently used in address arithmetic. -/
structure Sizes (d : Layout) (pb lb : ℕ) (pp lp : ℕ → ℕ × ℕ) (B : ℕ) : Prop where
  /-- All enumerated candidate indices. -/
  candidates : d.candidates ≤ B
  /-- Processor literal width. -/
  literal : d.literal ≤ B
  /-- Padded private-description width. -/
  description : d.description ≤ B
  /-- Width of an initial site block. -/
  block : d.block ≤ B
  /-- Number of sites. -/
  sites : d.sites ≤ B
  /-- Consecutive slot distance between processors. -/
  stride : d.stride ≤ B
  /-- Offset of the extra field after literal and exterior inputs. -/
  extraStart : d.literal+(d.teams-1)*d.link ≤ B
  /-- The two placement-table base addresses. -/
  bases : pb ≤ B ∧ lb ≤ B
  /-- The offsets actually fetched in the private and live placement arrays, including
  the unused terminal candidates. -/
  offsets : (∀ j ≤ B, (pp j).2 ≤ B) ∧ (∀ j ≤ B^2+(2*B^2+B), (lp j).2 ≤ B)

/-- A common polynomial in the public scalar bounds for all intermediate words. -/
def wordBound (B : ℕ) : ℕ := 32*(B+1)^4

private theorem poly_bound (B : ℕ) :
    2*B^2+B ≤ wordBound B ∧ (2*B^2+B)*B + 2*B ≤ wordBound B ∧
    B+(B^2+(2*B^2+B))*2+1 ≤ wordBound B ∧ 2*B^2+B+B ≤ wordBound B := by
  unfold wordBound
  repeat' apply And.intro
  all_goals nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]

private theorem geometry_bound {w B start len block step : ℕ} (hstart : start ≤ 2*B^2)
    (hlen : len ≤ B) (hb : 0 < block) (hblock : block ≤ B) (hstep : step ≤ B)
    (room : wordBound B < 2^w) :
    EndpointsFit w start len block step ∧
      B + max start ((start/block+step)*block) < 2^w ∧ start/block+step ≤ 2*B^2+B := by
  have hi := Nat.add_le_add ((Nat.div_le_self start block).trans hstart) hstep
  have hl := Nat.mul_le_mul hi hblock
  obtain ⟨hp,hq,_,_⟩ := poly_bound B
  refine ⟨⟨hb,hi.trans_lt (hp.trans_lt room),?_,?_⟩,?_,hi⟩ <;> omega

/-- The test used by the native traversal follows for every candidate from one
quartic address bound. There is no hypothesis about an execution or a trace. -/
theorem candidates_fit {d : Layout} {w B pb lb : ℕ} {pp lp : ℕ → ℕ × ℕ}
    (size : Sizes d pb lb pp lp B) (tailPos : 0 < d.literal/2) (blockPos : 0 < d.block)
    (room : wordBound B < 2^w) (i : ℕ) (hi : i < d.candidates) :
    if i < 2*d.entries then LayoutFitsPrivate d w pb pp i else LayoutFitsLive d w lb lp i := by
  have hI := hi.le.trans size.candidates
  obtain ⟨_,_,address,_⟩ := poly_bound B
  by_cases h : i < 2*d.entries
  · rw [ite_eq_left h]
    let j := i/2
    let start := j*d.description
    have hj : j ≤ B := (Nat.div_le_self ..).trans hI
    have hs : start ≤ 2*B^2 := by
      have := Nat.mul_le_mul hj size.description
      dsimp only [start]; rw [sq]; omega
    have ht : d.literal/2 ≤ B := (Nat.div_le_self ..).trans size.literal
    obtain ⟨ends,off,_⟩ := geometry_bound hs size.description tailPos ht ((Nat.mod_le i 2).trans hI) room
    have a : pb+j*2+1 < 2^w := by
      have hp := size.bases.1
      omega
    have hd := size.offsets.1 j hj
    have hl := size.literal
    exact ⟨ends,a,(Nat.add_le_add_right hl _).trans_lt off,(Nat.add_le_add_right hd _).trans_lt off⟩
  · rw [ite_eq_right h]
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let u := j/k
    let a := u/d.fields
    let t := a/d.processors
    let p := a%d.processors
    let f := u%d.fields
    let start := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
    let site := start/d.block+j%k
    let entry := t*d.sites+site
    have hj : j ≤ B := (Nat.sub_le ..).trans hI
    have hu : u ≤ B := (Nat.div_le_self ..).trans hj
    have ha : a ≤ B := (Nat.div_le_self ..).trans hu
    have ht : t ≤ B := (Nat.div_le_self ..).trans ha
    have hproc : p ≤ B := (Nat.mod_le ..).trans ha
    have hf : f ≤ B := (Nat.mod_le ..).trans hu
    have hstart : start ≤ 2*B^2 := by
      have hl := Nat.mul_le_mul hproc size.stride
      have hr := Nat.mul_le_mul hf size.extraStart
      dsimp only [start]; rw [sq]; omega
    obtain ⟨ends,off,hsite⟩ := geometry_bound hstart size.literal blockPos size.block ((Nat.mod_le ..).trans hj) room
    have he : entry ≤ B^2+(2*B^2+B) := by
      dsimp only [entry,site]
      rw [sq]
      simpa only [sq] using Nat.add_le_add (Nat.mul_le_mul ht size.sites) hsite
    have hd := size.offsets.2 entry he
    have hl := size.bases.2
    refine ⟨ends,by change lb+entry*2+1 < 2^w; omega,?_⟩
    exact (Nat.add_le_add hd (Nat.sub_le ..)).trans_lt off

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryNative.lean
section

/-! # Native execution and uniqueness of the populated delivery table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- For a sufficiently large word and disjoint placement tables, the actual signed native
machine accepts the directory construction uniquely. It publishes the required ordered
intervals, makes no guesses, and adds only positive signs. The tick cost is at most a
constant per team/site in the sparse grid. -/
theorem native_directory {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (B : ℕ) :
    let d := frameLayout (readings pub) (readings m)
    let f := frameField (readings pub) (readings m)
    let pp := placement (readings m) (f 64)
    let lp := placement (readings m) (f 65)
    let rows := d.directory pp lp
    0 < d.teams → 0 < d.processors → 0 < d.block → 0 < d.literal/2 →
    d.fields ≤ 2 → d.processors*d.literal ≤ d.sites*d.block → d.processors ≤ d.sites →
    d.entries ≤ d.teams*d.sites → Sizes d (f 64) (f 65) pp lp B →
    wordBound B < 2^w → (pub 0).val+70 < f 8 → f 8+7*d.candidates ≤ f 64 →
    f 8+7*d.candidates ≤ f 65 →
    ∃ es t, Runs pub macros program s m es t (publish m (pub 0).val (f 8) rows) ∧
      traceCost es ≤ setup.slots + (candidate.slots+19)*(8*(d.teams*d.sites)) + 8 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub macros) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices) := by
  intro d f pp lp rows ht hr hb htail hfields capacity sites entries sz wordRoom before privateRoom liveRoom
  have small : B ≤ wordBound B := by
    unfold wordBound
    nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have bound : d.stride < 2^w := sz.stride.trans_lt (small.trans_lt wordRoom)
  have room : f 8 + 7*d.candidates < 2^w :=
    privateRoom.trans_lt (sz.bases.1.trans_lt (small.trans_lt wordRoom))
  obtain ⟨es,t,run,ct⟩ := program_runs pub macros s m ht hr hb before bound room privateRoom liveRoom
    (candidates_fit sz htail hb wordRoom)
  have cost := d.candidates_le hb hfields capacity sites entries
  refine ⟨es,t,run,?_,run.unsigned_events (by decide),fun bits fs => ?_⟩
  · exact ct.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _) _)
  · rw [Code.execute_iff_runs (by decide : program.withoutAccept = true)]
    constructor
    · rintro ⟨⟨u,mu,r⟩,hbits⟩
      obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic deterministic run
      exact ⟨rfl,hbits.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨t,_,run⟩,rfl⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryOccupiedRoom.lean
section

/-! # Native directory safety on its real private and live entries

A terminal candidate may fetch two words beyond a team's site interval. Its start is then
at the candidate block boundary, its destination displacement is zero, and its width is
zero. The machine consequently handles arbitrary words at unused addresses. Only the
actual private and live placement offsets require a polynomial size bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM
open scoped Classical

/-- A common bound formed from public scalar dimensions, the true placement bases, and the
maximum occupied receiving offset. -/
def placementBound (d : Layout) (pb lb extent : ℕ) :=
  d.candidates+d.literal+d.description+d.block+d.sites+d.stride+
    (d.literal+(d.teams-1)*d.link)+pb+lb+extent

private def limited (p : ℕ → ℕ × ℕ) (count i : ℕ) := if i < count then p i else (0,0)

private theorem limitedSizes (d : Layout) (pb lb extent : ℕ) (pp lp : ℕ → ℕ × ℕ)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent) :
    Sizes d pb lb (limited pp d.entries) (limited lp (d.teams*d.sites)) (placementBound d pb lb extent) := by
  unfold placementBound
  constructor
  case offsets =>
    constructor
    · intro j _
      by_cases h : j<d.entries
      · simp only [limited,h,ite_true]
        have := privateRoom j h
        omega
      · simp [limited,h]
    · intro a _
      by_cases h : a<d.teams*d.sites
      · simp only [limited,h,ite_true]
        have := liveRoom a h
        omega
      · simp [limited,h]
  all_goals omega

private theorem fieldStart_le (d : Layout) (bounds : d.DestinationBounds) (p f : ℕ)
    (hp : p < d.processors) (hf : f < d.fields) :
    p*d.stride + f*(d.literal+(d.teams-1)*d.link) ≤ d.sites*d.block := by
  have last : f*(d.literal+(d.teams-1)*d.link) ≤ d.stride := by
    have cases : f=0 ∨ (f=1 ∧ d.fields=2) := by have := bounds.fields; omega
    rcases cases with h|⟨h,hf⟩
    · simp [h]
    · simp [h,hf,Layout.stride,Nat.two_mul]
  have limit := Nat.mul_le_mul_right d.stride hp
  rw [Nat.succ_mul] at limit
  exact ((Nat.add_le_add_left last _).trans limit).trans bounds.room

private theorem fieldTeam_lt (d : Layout) {i : ℕ} (hi : i < d.candidates) (live : 2*d.entries ≤ i)
    (hp : 0 < d.processors) (hf : 0 < d.fields) :
    ((i-2*d.entries)/(d.literal/d.block+2)/d.fields)/d.processors < d.teams := by
  have step : 0 < d.literal/d.block+2 := Nat.zero_lt_succ _
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  apply (Nat.div_lt_iff_lt_mul hf).mpr
  apply (Nat.div_lt_iff_lt_mul step).mpr
  change i < 2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2) at hi
  omega

/-- The complete candidate loop is safe in actual word memory. The hypotheses on fetched
offsets apply to just the occupied placement table entries, even for the final empty slices. -/
theorem occupied_candidates_fit {d : Layout} {w pb lb extent : ℕ} (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent)
    (word : ∀ a, (lp a).2 < 2^w) (room : wordBound (placementBound d pb lb extent) < 2^w)
    (i : ℕ) (hi : i < d.candidates) :
    if i < 2*d.entries then LayoutFitsPrivate d w pb pp i else LayoutFitsLive d w lb lp i := by
  have clipped := candidates_fit (limitedSizes d pb lb extent pp lp privateRoom liveRoom)
    bounds.tail bounds.block room i hi
  by_cases priv : i < 2*d.entries
  · have hj : i/2 < d.entries := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
    simpa only [priv,ite_true,LayoutFitsPrivate,limited,hj] using clipped
  · simp only [priv,ite_false,LayoutFitsLive] at clipped ⊢
    let j := i-2*d.entries
    let pieces := d.literal/d.block+2
    let u := j/pieces
    let a := u/d.fields
    let team := a/d.processors
    let start := (a%d.processors)*d.stride+(u%d.fields)*(d.literal+(d.teams-1)*d.link)
    let site := start/d.block+j%pieces
    let entry := team*d.sites+site
    change EndpointsFit w start d.literal d.block (j%pieces) ∧ lb+entry*2+1 < 2^w ∧
      (limited lp (d.teams*d.sites) entry).2+(max start (site*d.block)-site*d.block) < 2^w at clipped
    refine ⟨clipped.1,clipped.2.1,?_⟩
    change (lp entry).2+(max start (site*d.block)-site*d.block) < 2^w
    by_cases inside : entry < d.teams*d.sites
    · simpa only [limited,inside,ite_true] using clipped.2.2
    · have ht : team < d.teams := fieldTeam_lt d hi (by omega) bounds.processors fields
      have hs : d.sites ≤ site := by
        have h := Nat.mul_le_mul_right d.sites ht
        rw [Nat.succ_mul] at h
        dsimp only [entry] at inside
        omega
      have startRoom : start ≤ site*d.block :=
        (fieldStart_le d bounds _ _ (Nat.mod_lt _ bounds.processors) (Nat.mod_lt _ fields)).trans
          (Nat.mul_le_mul_right _ hs)
      simpa only [max_eq_right startRoom,Nat.sub_self,Nat.add_zero] using word entry

/-- Four operand-width multiples and ten extra bits suffice for the quartic intermediate
bound, including the entire private and live address space. -/
theorem placement_word_room {B b W : ℕ} (bound : B < 2^b) (wide : 4*b+6 ≤ W) :
    wordBound B < 2^W := by
  have h := Nat.pow_le_pow_left (show B+1 ≤ 2^b by omega) 4
  have eq : (2^b)^4 = 2^(4*b) := by rw [←pow_mul,Nat.mul_comm]
  have half : 32*(2^(4*b)) < 2^(4*b+6) := by rw [pow_add]; have := Nat.two_pow_pos (4*b); norm_num; omega
  exact ((Nat.mul_le_mul_left 32 (h.trans_eq eq)).trans_lt half).trans_le (Nat.pow_le_pow_right (by decide) wide)

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryOccupiedRun.lean
section

/-! # Native publication using the occupied private and live placement words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM


/-- Publish the compact seven-word directory starting from the actual native frame and
occupied placements. Word fit is needed only for meaningful entries. The unused terminal
live slices can read any word at all. -/
theorem occupied_program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (d : Layout) (base pb lb extent : ℕ) (bound : d.DestinationBounds)
    (teams : 0 < d.teams) (fields : 0 < d.fields) (sites : d.processors ≤ d.sites)
    (originals : d.entries ≤ d.teams*d.sites)
    (shape : frameLayout (readings pub) (readings m) = d)
    (starts : frameField (readings pub) (readings m) 8 = base ∧
      frameField (readings pub) (readings m) 64 = pb ∧ frameField (readings pub) (readings m) 65 = lb)
    (privateRoom : ∀ j < d.entries, (placement (readings m) pb j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (placement (readings m) lb a).2 ≤ extent)
    (room : wordBound (placementBound d pb lb extent) < 2^w)
    (before : (pub 0).val+70 < base) (arrays : base+7*d.candidates ≤ pb ∧ base+7*d.candidates ≤ lb) :
    let pp := placement (readings m) pb
    let lp := placement (readings m) lb
    let rows := d.directory pp lp
    ∃ es t, Runs pub mac program s m es t (publish m (pub 0).val base rows) ∧
      traceCost es ≤ setup.slots+(candidate.slots+19)*(8*(d.teams*d.sites))+8 := by
  intro pp lp rows
  let B := placementBound d pb lb extent
  have ss := limitedSizes d pb lb extent pp lp privateRoom liveRoom
  have scale : B ≤ wordBound B := by unfold wordBound; nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have fits := occupied_candidates_fit pp lp bound fields privateRoom liveRoom
    (fun a => (m (lb+a*2+1)).isLt) room
  have begin := program_runs pub mac s m
  dsimp only at begin
  rw [shape,starts.1,starts.2.1,starts.2.2] at begin
  have slots : d.processors*d.literal ≤ d.sites*d.block :=
    (Nat.mul_le_mul_left _ (by
      change d.literal ≤ d.fields*d.literal+(d.teams-1)*d.link
      exact (Nat.le_mul_of_pos_left _ fields).trans (Nat.le_add_right ..))).trans bound.room
  obtain ⟨es,t,run,ticks⟩ := begin teams bound.processors bound.block before (ss.stride.trans_lt (scale.trans_lt room))
    (arrays.1.trans_lt (ss.bases.1.trans_lt (scale.trans_lt room))) arrays.1 arrays.2 fits
  have nc := d.candidates_le bound.block bound.fields slots sites originals
  exact ⟨es,t,run,ticks.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ nc) _) _)⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteCellCopies.lean
section

/-! # Sharing one finite-field cell directory across a bottom bundle

The public box record visits every copy at a stride equal to the number of
original lanes. Only one private list of literal site tables is stored.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing CellSparse
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- The first bank region contains the independent original lanes for every copy. -/
noncomputable def width (copies : ℕ) : ℕ := copies * Fintype.card (Wire N)

/-- Subtotal bits follow the last copy, in bit and then scalar order. -/
noncomputable def claimAddress (copies w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) : ℕ :=
  width N copies + (finProdFinEquiv (i,v)).val

/-- One box directory and one public repeat instruction, independent of the
number of site visits. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) : Directory where
  boxes := [sites.map (factor N table)]
  records := [.box 0 0 copies (Fintype.card (Wire N))]
  reportedCounts := List.ofFn fun j : Fin (Fintype.card F) => List.ofFn (claimAddress N copies w j)

/-- The physical bank containing every copy and an arbitrary suffix. -/
noncomputable def bank {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (j : ℕ) : Bool :=
  if h : j < width N copies then
    let ix := finProdFinEquiv.symm (⟨j,h⟩ : Fin (copies*Fintype.card (Wire N)))
    FieldDirectory.bank N (a ix.1) (x ix.1) (fun _ => false) ix.2.val
  else extra (j - width N copies)

omit [Fintype F] in
private theorem bank_read {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (c : Fin copies) (lane : Fin (Fintype.card (Wire N))) :
    bank N a x extra (c.val * Fintype.card (Wire N) + lane.val) =
      FieldDirectory.bank N (a c) (x c) (fun _ => false) lane.val := by
  have he : c.val * Fintype.card (Wire N) + lane.val = (finProdFinEquiv (c,lane)).val := by simp [Nat.add_comm,Nat.mul_comm]
  rw [he]
  simp only [bank,width,(finProdFinEquiv (c,lane)).isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

omit [Fintype F] in
private theorem read_word {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (c : Fin copies) (lanes : List ℕ) (fit : ∀ j ∈ lanes, j < Fintype.card (Wire N)) :
    word (bank N a x extra) (lanes.map (c.val * Fintype.card (Wire N) + ·)) =
    word (FieldDirectory.bank N (a c) (x c) (fun _ => false)) lanes := by
  induction lanes with
  | nil => rfl
  | cons j js ih =>
    have h := bank_read N a x extra c ⟨j,fit j (by simp)⟩
    simp only [List.map_cons,word,h,ih (fun k hk => fit k (by simp [hk]))]

/-- A visit at its physical offset observes the original entry of that copy. -/
theorem observe_site {copies : ℕ} (table : N.Tables F) (s : N.Site) (a : Fin copies → N.Assignment)
    (x : Fin copies → Ports bits) (extra : ℕ → Bool) (c : Fin copies) :
    (factor N table s).observe (bank N a x extra) (c.val*Fintype.card (Wire N)) c.val =
      some (false,some (Fintype.equivFin F (N.read table (a c) (x c) s)).val) := by
  have fit : ∀ j ∈ addresses N s, j < Fintype.card (Wire N) := by
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact Fin.isLt _
  have eq := FieldDirectory.observe_factor N table s (a c) (x c) (fun _ => false) c.val
  simp only [factor,Factor.observe,Nat.zero_add] at eq ⊢
  rw [read_word N a x extra c _ fit]
  simpa only [show (fun z : ℕ => z) = id from rfl,List.map_id] using eq

/-- Ordered visits made by the repeat instruction. This is its expanded execution,
with one stored row directory for all its visits. -/
def visits {S : Type} (copies : ℕ) (sites : List S) : List (Fin copies × S) :=
  (List.finRange copies).flatMap fun c => sites.map (Prod.mk c)

private theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

/-- Occurrences of the real sparse directory have the exact copy number and stride. -/
theorem occurrences (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    (directory N sites table copies w).occurrences = (visits copies sites).map
      fun cs => (⟨factor N table cs.2,cs.1.val * Fintype.card (Wire N),cs.1.val⟩ : Occurrence) := by
  simp only [Directory.occurrences,directory,visits,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.getD_cons_zero,Nat.zero_add,List.map_flatMap,List.map_map,Function.comp_def]
  rw [range_eq,List.flatMap_map]

/-- All actual scalars, in copy, site order. -/
def entries {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) : List F :=
  (visits copies sites).map fun cs => N.read table (a cs.1) (x cs.1) cs.2

/-- Literal positions of the entries visited by all copies of a box. -/
noncomputable def ids {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) : List ℕ :=
  (entries N sites table a x).map fun v => (Fintype.equivFin F v).val

/-- The sparse box observations are exactly the positions selected by all copies,
including repeats and zero scalar values. -/
theorem observations {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (extra : ℕ → Bool) :
    (directory N sites table copies w).observations (bank N a x extra) =
      some ((ids N sites table a x).map fun j => (false,some j)) := by
  rw [Directory.observations,occurrences,ids,entries,List.map_map,List.map_map]
  induction visits copies sites with
  | nil => rfl
  | cons cs rest ih =>
    simp only [List.map_cons,List.mapM_cons,observe_site,ih,Option.pure_def,Option.bind_eq_bind,Option.bind_some,Function.comp_apply]

omit [Fintype P] in
/-- The total number of reported factors is the number of copies times the number of sites. -/
theorem ids_length {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    (ids N sites table a x).length = copies * sites.length := by
  simp [ids,entries,visits,List.length_flatMap,Function.comp_def]

omit [Fintype P] [Fintype F] in
/-- Multiplying the observed scalar entries recovers all independent copies' site products. -/
theorem entries_prod [CommMonoid F] {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    (entries N sites table a x).prod = ∏ c : Fin copies, (sites.map (N.read table (a c) (x c))).prod := by
  simp only [entries,visits,List.map_flatMap,List.map_map,Function.comp_def]
  rw [List.flatMap_def,List.prod_flatten,← List.ofFn_id,List.map_ofFn,List.map_ofFn,List.prod_ofFn]
  rfl

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteCellCopiesScan.lean
section

/-! # A unique joint field subtotal for every repeated site box

The prefix of the physical bank contains the original wires of every copy.
The suffix contains one binary word per scalar for the entire bottom bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing CellSparse VPVNP.RAMSerialization
open scoped BigOperators Classical
open private idFacts from OAI.Computability.BorderVNP.FiniteCellEvaluation

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- Decode the suffix of the physical bit bank at its subtotal addresses. -/
def claimBits (w : ℕ) (c : Fin (Fintype.card F) → Fin w → Bool) (j : ℕ) : Bool :=
  if hj : j < w*Fintype.card F then
    let vi := finProdFinEquiv.symm (⟨j,hj⟩ : Fin (w*Fintype.card F))
    c vi.2 vi.1
  else false

private theorem bank_claim {copies w : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    bank N a x (claimBits w c) (claimAddress N copies w v i) = c v i := by
  simp only [bank,claimAddress,Nat.not_lt_of_ge (Nat.le_add_right ..),dite_false,Nat.add_sub_cancel_left,
    claimBits,(finProdFinEquiv (i,v)).isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

private theorem word_claim {copies w : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) :
    word (bank N a x (claimBits w c)) (List.ofFn (claimAddress N copies w v)) = ((wordBits w).symm (c v)).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [word_digit _ _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn,bank_claim]
    exact (congrFun ((wordBits w).apply_symm_apply (c v)) ⟨i,hi⟩).symm.trans (VPVNP.LiveHeader.testBit_wordBits _ _).symm
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ i)
    have hleft := word_bound (bank N a x (claimBits w c)) (List.ofFn (claimAddress N copies w v))
    rw [List.length_ofFn] at hleft
    rw [Nat.testBit_lt_two_pow (hleft.trans_le hpow),Nat.testBit_lt_two_pow (((wordBits w).symm (c v)).isLt.trans_le hpow)]

/-- A valid report contains the actual total across all copies, for every field element. -/
theorem counts_iff {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    countsValid (bank N a x (claimBits w c)) (directory N sites table copies w).reportedCounts
      ((ids N sites table a x).map fun z => (false,some z)) ↔
      ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val := by
  simp only [countsValid,(idFacts _).1,directory,List.length_ofFn]
  constructor
  · rintro ⟨_,h⟩ j
    have hj := h (Fin.cast (List.length_ofFn ..).symm j)
    simpa only [Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast,word_claim] using hj
  · intro h
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
      exact Fin.isLt _
    · rintro ⟨v,hv⟩
      let j : Fin (List.ofFn fun i : Fin (Fintype.card F) => List.ofFn (claimAddress N copies w i)).length := ⟨v,hv⟩
      have hj := h (Fin.cast (List.length_ofFn ..) j)
      simpa only [j,Fin.cast_mk,Fin.getElem_fin,List.getElem_ofFn,word_claim] using hj

/-- The single joint report is uniquely forced, even when the visits select zero
entries or when the bundle is empty. -/
theorem unique_claims {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (fits : copies * sites.length < 2^w) (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    ∃! c : Fin (Fintype.card F) → Fin w → Bool,
      countsValid (bank N a x (claimBits w c)) (directory N sites table copies w).reportedCounts
        ((ids N sites table a x).map fun z => (false,some z)) := by
  let num (j : Fin (Fintype.card F)) : Fin (2^w) := ⟨(ids N sites table a x).count j.val,
    (List.count_le_length ..).trans_lt (by rwa [ids_length])⟩
  refine ⟨fun j => wordBits w (num j), (counts_iff ..).mpr (fun j => by simp [num]), ?_⟩
  intro c hc
  funext j
  apply (wordBits w).symm.injective
  apply Fin.ext
  simpa [num] using ((counts_iff ..).mp hc j).symm

/-- The field elements used by the physical subtotal scanner, indexed by their literal positions. -/
noncomputable def scalar (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    Fin (directory N sites table copies w).reportedCounts.length → F :=
  fun j => (Fintype.equivFin F).symm (Fin.cast (by simp [directory]) j)

variable [Field F]

/-- Apply the sparse directory validator and the concrete stack power scanner once
to the joint report for the whole bundle. -/
noncomputable def scan {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : F :=
  let B := directory N sites table copies w
  let b := bank N a x (claimBits w c)
  let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map b
  (B.weight b : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table copies w))
    FieldPowers.factor (fun _ => 1) (1+∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- At an arbitrary tuple, the scanner returns the full product precisely at the
passing report, and zero elsewhere. -/
theorem scan_claims {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    scan N sites table w a x c =
      if (∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val) then
        ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod else 0 := by
  unfold scan
  rw [FieldPowers.cell_weight,observations]
  let B := directory N sites table copies w
  let b := bank N a x (claimBits w c)
  have hbox : ∀ r ∈ B.records, r.Valid B.boxes b := by simp [B,directory,Record.Valid]
  change (if (∀ r ∈ B.records, r.Valid B.boxes b) ∧ countsValid b B.reportedCounts _ then _ else 0) = _
  by_cases hc : ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  · rw [ite_eq_left ⟨hbox,(counts_iff ..).mpr hc⟩,ite_eq_left hc,(idFacts _).1,(idFacts _).2,← entries_prod]
    simp only [Bool.false_eq_true,ite_false,one_mul,ids,List.map_map]
    have he (z : F) : FieldPowers.entry (scalar N sites table copies w) (Fintype.equivFin F z).val = z := by
      have hz : (Fintype.equivFin F z).val < (directory N sites table copies w).reportedCounts.length := by
        simpa only [directory,List.length_ofFn] using (Fintype.equivFin F z).isLt
      rw [FieldPowers.entry,dite_eq_left hz,scalar]
      apply (Fintype.equivFin F).injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext rfl
    simp [Function.comp_def,he]
  · rw [ite_eq_right (fun h => ((counts_iff ..).mp h.2 |> hc)),ite_eq_right hc]

/-- Logarithmically many bits per scalar suffice for the unique joint report.
The bank uses one stride per copy and a single collection of count words. -/
theorem sum_scan {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    let w := Nat.clog 2 (copies*sites.length+1)
    (∑ c, scan N sites table w a x c) = ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod := by
  intro w
  obtain ⟨c₀,h₀,unique⟩ := unique_claims N sites table w (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) a x
  let good (c : Fin (Fintype.card F) → Fin w → Bool) := ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  have eqc c : good c ↔ c = c₀ := ⟨fun h => unique c ((counts_iff ..).mpr h),fun h => h ▸ (counts_iff ..).mp h₀⟩
  have eqv c : scan N sites table w a x c = if c = c₀ then ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod else 0 := by
    simpa only [← eqc] using scan_claims N sites table w a x c
  simp [eqv]

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI

end
