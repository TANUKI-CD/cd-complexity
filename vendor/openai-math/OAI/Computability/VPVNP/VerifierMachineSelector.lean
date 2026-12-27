-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BinPacking.CookLevin.ConfigIndex
import OAI.Computability.VPVNP.LinearNormalizationDimension
import OAI.Computability.BinPacking.CookLevin.OutputOrder
import Mathlib.Algebra.BigOperators.Fin
import OAI.Computability.VPVNP.PerronSimplex
import OAI.Computability.VPVNP.QueryProgram
import OAI.Computability.VPVNP.ParseEvents
import Mathlib.Tactic.Ring
import OAI.Computability.VPVNP.MonicGraphRelation

-- OAI/Computability/VPVNP/VerifierMachineCook.lean
section

/-!
# Boolean circuits for the gate-transcript verifier

The Cook–Levin compiler uses numbered wires and the AND/OR/NOT basis.
Translate its output to the AND/NOT basis of the VNP transcript construction,
with a bound of four gates per original gate and arbitrary input pinning.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CookCircuit

open BinPackingGames.Foundations.Complexity

variable {σ : Type*}

/-- The translated program and the current translation of each source wire. -/
private structure Builder (σ : Type*) where
  size : ℕ
  program : BooleanTranscript.Program σ size
  wire : ℕ → Ref Bool σ size

private def Builder.read (b : Builder σ) (x : σ → Bool) (i : ℕ) : Bool :=
  (b.wire i).read id x (b.program.run x)

private theorem read_ref (b : Builder σ) (x : σ → Bool) (i : ℕ) :
    (b.wire i).read id x (b.program.run x) = b.read x i := rfl

private def weaken {n : ℕ} : Ref Bool σ n → Ref Bool σ (n + 1)
  | .const v => .const v
  | .var i => .var i
  | .gate i => .gate i.castSucc

private theorem read_weaken {n : ℕ} (r : Ref Bool σ n) (x : σ → Bool)
    (v : Fin n → Bool) (w : Bool) :
    (weaken r).read id x (Fin.snoc v w) = r.read id x v := by
  cases r <;> simp [weaken, Ref.read]

/-- Write one translated gate at the specified source-wire address. -/
private def emit (b : Builder σ) (i : ℕ) (g : BooleanTranscript.Gate σ b.size) :
    Builder σ where
  size := b.size + 1
  program := b.program.snoc g
  wire := Function.update (fun j => weaken (b.wire j)) i (.gate (Fin.last b.size))

private theorem emit_read_self (b : Builder σ) (i : ℕ) (g : BooleanTranscript.Gate σ b.size)
    (x : σ → Bool) : (emit b i g).read x i = g.eval x (b.program.run x) := by
  simp [emit, Builder.read, Ref.read, BooleanTranscript.Program.run]

private theorem emit_read_other (b : Builder σ) (i j : ℕ) (h : j ≠ i)
    (g : BooleanTranscript.Gate σ b.size) (x : σ → Bool) :
    (emit b i g).read x j = b.read x j := by
  simp [emit, Builder.read, Function.update_of_ne h, BooleanTranscript.Program.run, read_weaken]

/-- Temporary wires of the De Morgan expansion lie above every live source wire. -/
private def next (b : Builder σ) (i : ℕ) : CookLevin.Gate → Builder σ
  | .const v => { b with wire := Function.update b.wire i (.const v) }
  | .not a => emit b i (.not (b.wire a))
  | .and a c => emit b i (.and (b.wire a) (b.wire c))
  | .or a c =>
    let p := emit b (i + 1) (.not (b.wire a))
    let q := emit p (i + 2) (.not (p.wire c))
    let r := emit q (i + 3) (.and (q.wire (i + 1)) (q.wire (i + 2)))
    emit r i (.not (r.wire (i + 3)))

private theorem next_read_other (b : Builder σ) (g : CookLevin.Gate) (x : σ → Bool)
    {i j : ℕ} (hj : j < i) : (next b i g).read x j = b.read x j := by
  have h0 : j ≠ i := Nat.ne_of_lt hj
  have h1 : j ≠ i + 1 := by omega
  have h2 : j ≠ i + 2 := by omega
  have h3 : j ≠ i + 3 := by omega
  cases g with
  | const v => simp [next, Builder.read, Function.update_of_ne h0]
  | not a | and a c | or a c =>
    simp only [next, emit_read_other _ _ _ h0, emit_read_other _ _ _ h1,
      emit_read_other _ _ _ h2, emit_read_other _ _ _ h3]

private theorem next_read_self (b : Builder σ) (g : CookLevin.Gate) (x : σ → Bool)
    (i : ℕ) (hg : g.Bounded i) : (next b i g).read x i = g.eval (b.read x) := by
  cases g with
  | const v => simp [next, Builder.read, Ref.read, CookLevin.Gate.eval]
  | not a | and a c =>
    rw [next, emit_read_self]
    rfl
  | or a c =>
    have hc : c < i := hg.2
    have h1 : c ≠ i + 1 := by omega
    have h2 : i + 1 ≠ i + 2 := by omega
    simp only [next, emit_read_self, BooleanTranscript.Gate.eval, CookLevin.Gate.eval,
      read_ref, emit_read_other _ _ _ h2, emit_read_other _ _ _ h1]
    cases b.read x a <;> cases b.read x c <;> rfl

private theorem next_size_le (b : Builder σ) (i : ℕ) (g : CookLevin.Gate) :
    (next b i g).size ≤ b.size + 4 := by
  cases g <;> simp only [next, emit] <;> omega

private def compile (start : ℕ) (b : Builder σ) : List CookLevin.Gate → Builder σ
  | [] => b
  | g :: gs => compile (start + 1) (next b start g) gs

private theorem compile_size_le (gs : List CookLevin.Gate) (start : ℕ) (b : Builder σ) :
    (compile start b gs).size ≤ b.size + 4 * gs.length := by
  induction gs generalizing start b with
  | nil => simp [compile]
  | cons g gs ih =>
    have h := ih (start + 1) (next b start g)
    have h' := next_size_le b start g
    simp only [compile, List.length_cons]
    omega

private theorem compile_correct (gs : List CookLevin.Gate) (start : ℕ) (b : Builder σ)
    (h : CookLevin.Ordered start gs) (x : σ → Bool) (A : ℕ → Bool)
    (ha : ∀ j < start, b.read x j = A j) :
    ∀ j < start + gs.length, (compile start b gs).read x j = CookLevin.run start gs A j := by
  induction gs generalizing start b A with
  | nil => simpa [compile, CookLevin.run] using ha
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := (CookLevin.ordered_cons _ _ _).mp h
    apply fun j hj => ih (start + 1) (next b start g) hgs
      (Function.update A start (g.eval A)) ?_ j (by simp only [List.length_cons] at hj; omega)
    intro j hj
    by_cases he : j = start
    · subst j
      rw [Function.update_self, next_read_self _ _ _ _ hg]
      exact CookLevin.Gate.eval_congr _ hg _ _ ha
    · rw [Function.update_of_ne he, next_read_other _ _ _ (by omega)]
      exact ha _ (by omega)

/-- Each primary source input can be either an input variable or a Boolean constant. -/
private def initial {n : ℕ} (pins : Fin n → σ ⊕ Bool) : Builder σ where
  size := 0
  program := .nil
  wire j := if hj : j < n then (pins ⟨j, hj⟩).elim .var .const else .const false

/-- Size of the compiled AND/NOT verifier circuit. -/
def transcriptSize (C : CookLevin.Circuit) : ℕ :=
  (compile C.inputs (initial (fun i : Fin C.inputs => Sum.inl i)) C.gates).size

private theorem compile_size_eq {τ : Type*} (gs : List CookLevin.Gate) (start : ℕ)
    (b : Builder σ) (c : Builder τ) (h : b.size = c.size) :
    (compile start b gs).size = (compile start c gs).size := by
  induction gs generalizing start b c with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    cases g <;> simp only [next, emit, h]

/-- Compile an ordered Boolean circuit while substituting inputs or constants. -/
def toTranscriptWith (C : CookLevin.Circuit) (pins : Fin C.inputs → σ ⊕ Bool) :
    BooleanTranscript.Circuit σ (transcriptSize C) :=
  let b := compile C.inputs (initial pins) C.gates
  let he : b.size = transcriptSize C := compile_size_eq C.gates _ _ _ rfl
  he ▸ (⟨b.program, b.wire C.output⟩ : BooleanTranscript.Circuit σ b.size)

private theorem eval_cast {n m : ℕ} (h : n = m) (c : BooleanTranscript.Circuit σ n)
    (x : σ → Bool) : ((h ▸ c : BooleanTranscript.Circuit σ m).eval x) = c.eval x := by
  cases h
  rfl

/-- Input pinning and gate translation agree with ordinary Boolean evaluation on every input. -/
theorem toTranscriptWith_eval (C : CookLevin.Circuit) (pins : Fin C.inputs → σ ⊕ Bool)
    (x : σ → Bool) :
    (toTranscriptWith C pins).eval x = C.eval (fun i => (pins i).elim x id) := by
  have hc := compile_correct C.gates C.inputs (initial pins) C.ordered x
    (CookLevin.inputEnv (fun i => (pins i).elim x id)) (by
      intro j hj
      cases hh : pins ⟨j, hj⟩ <;> simp [initial, Builder.read, CookLevin.inputEnv, hj, hh, Ref.read])
    C.output C.output.isLt
  exact (eval_cast _ _ x).trans hc

/-- Translate with all primary inputs free. -/
def toTranscript (C : CookLevin.Circuit) : BooleanTranscript.Circuit (Fin C.inputs) (transcriptSize C) :=
  toTranscriptWith C Sum.inl

theorem toTranscript_eval (C : CookLevin.Circuit) (x : Fin C.inputs → Bool) :
    (toTranscript C).eval x = C.eval x := toTranscriptWith_eval C Sum.inl x

theorem toTranscript_size_le (C : CookLevin.Circuit) : transcriptSize C ≤ 4 * C.gates.length := by
  simpa [transcriptSize, initial] using
    compile_size_le C.gates C.inputs (initial (fun i : Fin C.inputs => Sum.inl i))

end CookCircuit

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineNetwork.lean
section

/-!
# Compiling finite arrays of local Boolean formulas

The coefficient verifier in §1.1 parses a table and then simulates one chosen transition
per clock tick. This interface indexes the existing Cook–Levin circuit compiler by named
finite types, so that table fields, tape cells, and input bits can be used directly as wire
indices. A layer preserves sharing between all previous gates.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

/-- Boolean expressions over the live wires of a verifier circuit. -/
abbrev Expr := StatementCircuit.Expr

/-- An array of live wire references in a circuit whose free inputs are indexed by `σ`. -/
structure Frame (σ τ : Type*) [Fintype σ] [Fintype τ] where
  /-- The gate fragment and its live wire references, with the input and output index types
  enumerated by finite ordinals. -/
  core : CircuitBatch.Frame (Fintype.card σ) (Fintype.card τ)

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Read the value of a chosen live wire under an assignment to the free inputs. -/
noncomputable def eval (f : Frame σ τ) (x : σ → Bool) (i : τ) : Bool :=
  f.core.eval (x ∘ (Fintype.equivFin σ).symm) (Fintype.equivFin τ i)

/-- Number of gates already emitted into the frame's circuit fragment. -/
def size (f : Frame σ τ) : ℕ := f.core.fragment.gates.length

/-- The gate-free frame that selects its live wires directly from the inputs. -/
noncomputable def initial (wire : τ → σ) : Frame σ τ :=
  ⟨CircuitBatch.Frame.initial (Fintype.equivFin σ ∘ wire ∘ (Fintype.equivFin τ).symm)⟩

@[simp] theorem initial_eval (wire : τ → σ) (x : σ → Bool) (i : τ) :
    (initial wire).eval x i = x (wire i) := by simp [initial, eval]

@[simp] theorem initial_size (wire : τ → σ) : (initial wire).size = 0 := rfl

/-- Append a batch of Boolean expressions over the current live wires and expose their outputs
as the next frame. -/
noncomputable def step (f : Frame σ τ) (es : ρ → Expr τ) : Frame σ ρ :=
  ⟨f.core.step (fun i => (es ((Fintype.equivFin ρ).symm i)).rename (Fintype.equivFin τ))⟩

@[simp] theorem step_eval (f : Frame σ τ) (es : ρ → Expr τ) (x : σ → Bool) (i : ρ) :
    (f.step es).eval x i = (es i).eval (f.eval x) := by
  simp [step, eval, CircuitBatch.Frame.step_eval]
  rfl

theorem step_size_le (f : Frame σ τ) (es : ρ → Expr τ) (D : ℕ)
    (h : ∀ i, (es i).size ≤ D) :
    (f.step es).size ≤ f.size + Fintype.card ρ * D := by
  apply f.core.step_gate_count_le
  intro i
  simpa using h ((Fintype.equivFin ρ).symm i)

/-- Perform a sequence of indexed expression batches, retaining all previously emitted gates. -/
noncomputable def steps (f : Frame σ τ) (es : ℕ → τ → Expr τ) : ℕ → Frame σ τ
  | 0 => f
  | t + 1 => (steps f es t).step (es t)

@[simp] theorem steps_zero (f : Frame σ τ) (es : ℕ → τ → Expr τ) : f.steps es 0 = f := rfl

theorem steps_succ (f : Frame σ τ) (es : ℕ → τ → Expr τ) (t : ℕ) :
    f.steps es (t + 1) = (f.steps es t).step (es t) := rfl

theorem steps_size_le (f : Frame σ τ) (es : ℕ → τ → Expr τ) (T D : ℕ)
    (h : ∀ t < T, ∀ i, (es t i).size ≤ D) :
    (f.steps es T).size ≤ f.size + T * (Fintype.card τ * D) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [steps_succ, Nat.succ_mul]
    have hp := ih fun t ht => h t (by omega)
    have hs := step_size_le (f.steps es T) (es T) D (h T (by omega))
    omega

/-- Select live outputs without emitting any gates. -/
noncomputable def select (f : Frame σ τ) (wire : ρ → τ) : Frame σ ρ :=
  ⟨⟨f.core.fragment, f.core.wires ∘ Fintype.equivFin τ ∘ wire ∘ (Fintype.equivFin ρ).symm⟩⟩

@[simp] theorem select_size (f : Frame σ τ) (wire : ρ → τ) : (f.select wire).size = f.size := rfl

@[simp] theorem select_eval (f : Frame σ τ) (wire : ρ → τ) (x : σ → Bool) (i : ρ) :
    (f.select wire).eval x i = f.eval x (wire i) := by
  simp [select, eval, CircuitBatch.Frame.eval]

/-- Retain free inputs alongside a block's outputs for later layers. -/
noncomputable def withInput (f : Frame σ τ) : Frame σ (σ ⊕ τ) :=
  ⟨⟨f.core.fragment, fun j => ((Fintype.equivFin (σ ⊕ τ)).symm j).elim
    (fun i => Fin.castLE (Nat.le_add_right _ _) (Fintype.equivFin σ i))
    (fun i => f.core.wires (Fintype.equivFin τ i))⟩⟩

@[simp] theorem withInput_size (f : Frame σ τ) : f.withInput.size = f.size := rfl

@[simp] theorem withInput_eval_inl (f : Frame σ τ) (x : σ → Bool) (i : σ) :
    f.withInput.eval x (.inl i) = x i := by
  simp [withInput, eval, CircuitBatch.Frame.eval, CircuitBatch.Fragment.evalWires_input]

@[simp] theorem withInput_eval_inr (f : Frame σ τ) (x : σ → Bool) (i : τ) :
    f.withInput.eval x (.inr i) = f.eval x i := by
  simp [withInput, eval, CircuitBatch.Frame.eval]

/-- Designate a live wire as the output of the AND/NOT transcript circuit. -/
noncomputable def circuitSize (f : Frame σ τ) (out : τ) : ℕ :=
  CookCircuit.transcriptSize (f.core.toCircuit (Fintype.equivFin τ out))

/-- Compile one selected output of the gate fragment as a single-output Boolean transcript
circuit. -/
noncomputable def circuit (f : Frame σ τ) (out : τ) :
    BooleanTranscript.Circuit σ (f.circuitSize out) :=
  CookCircuit.toTranscriptWith (f.core.toCircuit (Fintype.equivFin τ out))
    (Sum.inl ∘ (Fintype.equivFin σ).symm)

@[simp] theorem circuit_eval (f : Frame σ τ) (out : τ) (x : σ → Bool) :
    (f.circuit out).eval x = f.eval x out :=
  CookCircuit.toTranscriptWith_eval _ _ _

theorem circuitSize_le (f : Frame σ τ) (out : τ) : f.circuitSize out ≤ 4 * f.size :=
  CookCircuit.toTranscript_size_le _

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/OracleTallyCircuit.lean
section

/-!
# Boolean circuit checking row counts

The coefficient oracle of §8.1 counts the selected terminal and production events.
Each event flag may increment the counts of any fixed set of rows. At each stage this
circuit maintains one bit for every row and every count from zero through the number
of flags. Its final layer compares those bits with the supplied one-hot target table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace OracleTally

open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Flag wires followed by the row and count coordinates of the one-hot table. -/
abbrev Input (Rows : Type*) (k : ℕ) := Fin k ⊕ Rows × Fin (k + 1)

variable {Rows : Type*} {k : ℕ}

/-- Number of selected flags that are set in this row. -/
def rowCount (selected : Rows → Fin k → Bool) (x : Fin k → Bool) (r : Rows) : ℕ :=
  ∑ i, if selected r i && x i then 1 else 0

/-- The target marks exactly the attained count in each row. -/
def RowCountsOK (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (target : Rows → Fin (k+1) → Bool) : Prop :=
  ∀ r j, target r j = decide (rowCount selected x r = j.val)

theorem rowCount_le (selected : Rows → Fin k → Bool) (x : Fin k → Bool) (r : Rows) :
    rowCount selected x r ≤ k := by
  calc
    rowCount selected x r ≤ ∑ _ : Fin k, 1 := by
      unfold rowCount
      apply Finset.sum_le_sum
      intro i _
      split <;> decide
    _ = k := by simp

/-- An all-zero target row for a count greater than `k` is rejected as well. -/
theorem rowCountsOK_oneHot_iff (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (wanted : Rows → ℕ) :
    RowCountsOK selected x (fun r j ↦ decide (wanted r = j.val)) ↔
      ∀ r, rowCount selected x r = wanted r := by
  constructor
  · intro h r
    let j : Fin (k+1) := ⟨rowCount selected x r, Nat.lt_succ_of_le (rowCount_le _ _ _)⟩
    have hj := h r j
    simpa [j, eq_comm] using hj
  · intro h r j
    rw [h]

private def prefixCount (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (r : Rows) (t : ℕ) : ℕ :=
  ∑ a ∈ Finset.range t, if h : a < k then
    (if selected r ⟨a,h⟩ && x ⟨a,h⟩ then 1 else 0) else 0

private theorem prefixCount_full (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (r : Rows) : prefixCount selected x r k = rowCount selected x r :=
  (Finset.sum_fin_eq_sum_range (fun i ↦ if selected r i && x i then 1 else 0)).symm

private def initialExpr : Input Rows k → Expr (Input Rows k)
  | .inl i => .input (.inl i)
  | .inr (_, j) => .const (decide (0 = j.val))

private def previousExpr (r : Rows) (j : Fin (k+1)) : Expr (Input Rows k) :=
  if j.val = 0 then .const false
  else .input (.inr (r, ⟨j.val - 1, by have := j.isLt; omega⟩))

private def layerExpr (selected : Rows → Fin k → Bool) (t : ℕ) :
    Input Rows k → Expr (Input Rows k)
  | .inl i => .input (.inl i)
  | .inr (r, j) =>
    if ht : t < k then
      if selected r ⟨t, ht⟩ then
        Expr.mux (.input (.inl ⟨t, ht⟩)) (previousExpr r j) (.input (.inr (r, j)))
      else .input (.inr (r, j))
    else .input (.inr (r, j))

variable [Fintype Rows]

private noncomputable def scan (selected : Rows → Fin k → Bool) (t : ℕ) :
    Frame (Input Rows k) (Input Rows k) :=
  ((Frame.initial id).step initialExpr).steps (layerExpr selected) t

private theorem scan_eval (selected : Rows → Fin k → Bool) (x : Input Rows k → Bool) (t : ℕ) :
    (∀ i, (scan selected t).eval x (.inl i) = x (.inl i)) ∧
    (∀ r j, (scan selected t).eval x (.inr (r,j)) =
      decide (prefixCount selected (x ∘ Sum.inl) r t = j.val)) := by
  induction t with
  | zero =>
    constructor <;> intros <;> simp [scan, initialExpr, Expr.eval, prefixCount]
  | succ t ih =>
    have hs : scan selected (t+1) = (scan selected t).step (layerExpr selected t) := rfl
    constructor
    · intro i
      simpa [hs, layerExpr, Expr.eval] using ih.1 i
    · intro r j
      rw [hs, Frame.step_eval]
      have hc : prefixCount selected (x ∘ Sum.inl) r (t+1) =
          prefixCount selected (x ∘ Sum.inl) r t +
          (if ht : t < k then (if selected r ⟨t,ht⟩ && x (.inl ⟨t,ht⟩) then 1 else 0)
            else 0) := Finset.sum_range_succ _ _
      rw [hc]
      by_cases ht : t < k
      · cases hr : selected r ⟨t, ht⟩ <;> cases hx : x (.inl ⟨t,ht⟩) <;>
          simp [layerExpr, ht, hr, hx, ih.1, ih.2, Expr.eval]
        by_cases hj : j.val = 0
        · simp [previousExpr, hj, Expr.eval]
        · simp only [previousExpr, ite_eq_right hj, Expr.eval, ih.2]
          apply Bool.eq_iff_iff.mpr
          simp
          omega
      · simp [layerExpr, ht, Expr.eval, ih.2]

/-- The completed table of attained counts, before checking the supplied target. -/
noncomputable def counters (selected : Rows → Fin k → Bool) :
    Frame (Input Rows k) (Rows × Fin (k+1)) :=
  (scan selected k).select Sum.inr

theorem counters_eval (selected : Rows → Fin k → Bool) (input : Input Rows k → Bool)
    (r : Rows) (j : Fin (k+1)) :
    (counters selected).eval input (r,j) = decide (rowCount selected (input ∘ Sum.inl) r = j.val) := by
  simp only [counters, Frame.select_eval, (scan_eval selected input k).2, prefixCount_full]

private def mismatch (a : Rows × Fin (k+1)) : Expr (Input Rows k ⊕ Input Rows k) :=
  let target := Expr.input (.inl (.inr a))
  let attained := Expr.input (.inr (.inr a))
  Expr.mux target (.not attained) attained

omit [Fintype Rows] in
private theorem mismatch_eval (v : Input Rows k ⊕ Input Rows k → Bool) (a : Rows × Fin (k+1)) :
    (mismatch a).eval v = true ↔ v (.inl (.inr a)) ≠ v (.inr (.inr a)) := by
  cases ht : v (.inl (.inr a)) <;> cases hc : v (.inr (.inr a)) <;>
    simp [mismatch, Expr.eval, ht, hc]

private noncomputable def outputExpr (_ : Unit) : Expr (Input Rows k ⊕ Input Rows k) :=
  .not (Expr.disjoin (Finset.univ.toList.map mismatch))

/-- Finished network over both the flag bits and the queried target table. -/
noncomputable def frame (selected : Rows → Fin k → Bool) : Frame (Input Rows k) Unit :=
  (scan selected k).withInput.step outputExpr

/-- The output rejects every differing entry, including extra marks in a target row. -/
theorem frame_eval_iff (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (target : Rows → Fin (k+1) → Bool) :
    (frame selected).eval (Sum.elim x (Function.uncurry target)) () = true ↔
      RowCountsOK selected x target := by
  simp only [frame, Frame.step_eval, outputExpr, Expr.eval, Bool.not_eq_true']
  rw [Bool.eq_false_iff]
  simp only [ne_eq, Expr.eval_disjoin_true,  List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    exists_exists_eq_and, mismatch_eval, not_exists, not_not, Frame.withInput_eval_inl,
    Frame.withInput_eval_inr, Sum.elim_inr]
  simp only [Prod.forall, (scan_eval selected _ k).2, prefixCount_full]
  rfl

/-- Deterministic transcript verifier for the row counts. -/
noncomputable def verifier (selected : Rows → Fin k → Bool) :=
  (frame selected).circuit ()

theorem verifier_eval_iff (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (target : Rows → Fin (k+1) → Bool) :
    (verifier selected).eval (Sum.elim x (Function.uncurry target)) = true ↔
      RowCountsOK selected x target := by
  rw [verifier, Frame.circuit_eval, frame_eval_iff]

omit [Fintype Rows] in
private theorem layerExpr_size (selected : Rows → Fin k → Bool) (t : ℕ) (i : Input Rows k) :
    (layerExpr selected t i).size ≤ 8 := by
  rcases i with i | ⟨r,j⟩
  · change 1 ≤ 8
    decide
  · by_cases ht : t < k
    · cases hr : selected r ⟨t,ht⟩ <;> by_cases hj : j.val = 0 <;>
        simp [layerExpr, ht, hr, hj, Expr.mux, Expr.size, previousExpr]
    · simp [layerExpr, ht, Expr.size]

private theorem outputExpr_size (u : Unit) :
    (outputExpr (Rows := Rows) (k := k) u).size ≤ Fintype.card Rows * (k+1) * 10 + 2 := by
  have hs := Expr.size_disjoin_le (Finset.univ.toList.map (mismatch (Rows := Rows) (k := k))) 9
    (fun e he ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp he; rfl)
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hs
  exact Nat.add_le_add_right hs 1

/-- One constant-size local expression per live wire at every clock tick, followed by
one constant-size mismatch check per table entry and a disjunction. -/
theorem frame_size_le (selected : Rows → Fin k → Bool) :
    (frame selected).size ≤
      (k + Fintype.card Rows * (k+1)) + k * ((k + Fintype.card Rows * (k+1)) * 8) +
        (Fintype.card Rows * (k+1) * 10 + 2) := by
  let first : Frame (Input Rows k) (Input Rows k) := (Frame.initial id).step initialExpr
  have hi : first.size ≤ Fintype.card (Input Rows k) := by
    have h := Frame.step_size_le (Frame.initial id) (initialExpr (Rows := Rows) (k := k)) 1
      (by rintro (i | ⟨r,j⟩) <;> rfl)
    simpa [first] using h
  have hs := Frame.steps_size_le first (layerExpr selected) k 8 (fun t _ i ↦ layerExpr_size _ t i)
  have hf := Frame.step_size_le (scan selected k).withInput outputExpr
    (Fintype.card Rows * (k+1) * 10 + 2) outputExpr_size
  simp only [Frame.withInput_size, Fintype.card_unit, one_mul] at hf
  change (frame selected).size ≤ (first.steps (layerExpr selected) k).size + _ at hf
  simp only [Input, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hi hs
  omega

/-- Size bound in the AND/NOT gate model used by the transcript verifier. -/
theorem verifier_size_le (selected : Rows → Fin k → Bool) :
    (frame selected).circuitSize () ≤ 4 *
      ((k + Fintype.card Rows * (k+1)) + k * ((k + Fintype.card Rows * (k+1)) * 8) +
        (Fintype.card Rows * (k+1) * 10 + 2)) :=
  ((frame selected).circuitSize_le ()).trans (Nat.mul_le_mul_left _ (frame_size_le selected))

end OracleTally

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineSplice.lean
section

/-!
# Substitution of compiled Boolean networks

Feeding all outputs of one circuit block into another takes the disjoint union of their
gate lists. Wires of the second block either select an output of the first block or
reference a gate in the appended list. This allows a verifier to use a compiled subroutine
more than once while sharing intermediate wires within each invocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

private def renameGate (wire : ℕ → ℕ) : Gate → Gate
  | .const b => .const b
  | .not i => .not (wire i)
  | .and i j => .and (wire i) (wire j)
  | .or i j => .or (wire i) (wire j)

private theorem renameGate_eval (wire : ℕ → ℕ) (g : Gate) (A : ℕ → Bool) :
    (renameGate wire g).eval A = g.eval (A ∘ wire) := by
  cases g <;> rfl

private theorem renameGate_bounded (wire : ℕ → ℕ) (g : Gate) {a b : ℕ}
    (h : g.Bounded a) (hw : ∀ j < a, wire j < b) : (renameGate wire g).Bounded b := by
  cases g with
  | const => trivial
  | not i => exact hw i h
  | and i j => exact ⟨hw i h.1, hw j h.2⟩
  | or i j => exact ⟨hw i h.1, hw j h.2⟩

private def relocate {p n : ℕ} (g : CircuitBatch.Frame p n) (j : ℕ) : ℕ :=
  if h : j < n then g.wires ⟨j, h⟩ else p + g.fragment.gates.length + (j - n)

private theorem relocate_lt {p n : ℕ} (g : CircuitBatch.Frame p n) {i j : ℕ}
    (hj : j < n + i) : relocate g j < p + g.fragment.gates.length + i := by
  unfold relocate
  split
  · next h => exact lt_of_lt_of_le (g.wires ⟨j, h⟩).isLt (Nat.le_add_right _ _)
  · omega

private theorem relocate_ordered {p n : ℕ} (g : CircuitBatch.Frame p n)
    (f : CircuitBatch.Fragment n) :
    Ordered (p + g.fragment.gates.length) (f.gates.map (renameGate (relocate g))) := by
  intro i hi
  have hi' : i < f.gates.length := by simpa using hi
  rw [List.getElem_map]
  exact renameGate_bounded _ _ (f.ordered i hi') (fun _ hj => relocate_lt g hj)

private def spliceCore {p n m : ℕ} (f : CircuitBatch.Frame n m)
    (g : CircuitBatch.Frame p n) : CircuitBatch.Frame p m where
  fragment := g.fragment.append (f.fragment.gates.map (renameGate (relocate g)))
    (relocate_ordered g f.fragment)
  wires := fun i => ⟨relocate g (f.wires i), by
    simpa [CircuitBatch.Fragment.append, Nat.add_assoc] using relocate_lt g (f.wires i).isLt⟩

private theorem spliceCore_eval {p n m : ℕ} (f : CircuitBatch.Frame n m)
    (g : CircuitBatch.Frame p n) (x : Fin p → Bool) (i : Fin m) :
    (spliceCore f g).eval x i = f.eval (g.eval x) i := by
  let A := (spliceCore f g).fragment.evalWires x
  let gs := f.fragment.gates.map (renameGate (relocate g))
  have hc : Consistent (p + g.fragment.gates.length) gs A :=
    ((consistent_append p g.fragment.gates gs A).mp
      ((spliceCore f g).fragment.evalWires_consistent x)).2
  have hf : Consistent n f.fragment.gates (A ∘ relocate g) := by
    intro k hk
    have h := hc k (by simpa [gs] using hk)
    simp only [gs, List.getElem_map, renameGate_eval] at h
    simpa [Function.comp_apply, relocate] using h
  have hx : ∀ j < n, inputEnv (g.eval x) j = (A ∘ relocate g) j := by
    intro j hj
    simp only [inputEnv, dite_eq_left hj, Function.comp_apply, relocate]
    exact (g.fragment.evalWires_append_old gs (relocate_ordered g f.fragment) x
      (g.wires ⟨j, hj⟩) (g.wires ⟨j, hj⟩).isLt).symm
  exact (run_unique n f.fragment.gates _ _ f.fragment.ordered hf hx _ (f.wires i).isLt).symm

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Substitute a compiled network for the free inputs of another. -/
def subst (f : Frame σ τ) (g : Frame ρ σ) : Frame ρ τ :=
  ⟨spliceCore f.core g.core⟩

@[simp] theorem subst_size (f : Frame σ τ) (g : Frame ρ σ) :
    (f.subst g).size = g.size + f.size := by
  simp [subst, size, spliceCore, CircuitBatch.Fragment.append]

@[simp] theorem subst_eval (f : Frame σ τ) (g : Frame ρ σ) (x : ρ → Bool) (i : τ) :
    (f.subst g).eval x i = f.eval (g.eval x) i := by
  simp [subst, eval, spliceCore_eval, Function.comp_def]

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/OracleCNFExpr.lean
section

/-! # Boolean expressions for the coefficient oracle's CNF

Each clause becomes a disjunction of its signed input flags. Negating the
disjunction of failed clauses enforces their conjunction, including the empty
formula and formulas containing empty clauses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace OracleCNFExpr

open HardnessCNF
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {W : Type*} {k : ℕ}

private def lit (wire : Fin k → W) (l : Literal k) : Expr W :=
  if l.2 then .input (wire l.1) else .not (.input (wire l.1))

private def clause (wire : Fin k → W) (c : List (Literal k)) : Expr W :=
  Expr.disjoin (c.map (lit wire))

/-- Expression testing the CNF on the indicated wires of a larger Boolean frame. -/
def formula (wire : Fin k → W) (φ : CNF k) : VerifierNetwork.Expr W :=
  .not (Expr.disjoin (φ.map (fun c => .not (clause wire c))))

private theorem eval_lit (wire : Fin k → W) (x : W → Bool) (l : Literal k) :
    (lit wire l).eval x = true ↔ x (wire l.1) = l.2 := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [lit, Expr.eval]

private theorem eval_clause (wire : Fin k → W) (x : W → Bool) (c : List (Literal k)) :
    (clause wire c).eval x = true ↔ ∃ l ∈ c, x (wire l.1) = l.2 := by
  rw [clause, Expr.eval_disjoin_true]
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    exact ⟨l, hl, (eval_lit wire x l).mp hv⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨lit wire l, List.mem_map.mpr ⟨l, hl, rfl⟩, (eval_lit wire x l).mpr hv⟩

private theorem eval_not_true (x : W → Bool) (e : Expr W) :
    (Expr.not e).eval x = true ↔ ¬ e.eval x = true := by
  cases h : e.eval x <;> simp [Expr.eval, h]

theorem formula_eval_iff (wire : Fin k → W) (φ : CNF k) (x : W → Bool) :
    (formula wire φ).eval x = true ↔ Satisfies φ (x ∘ wire) := by
  simp [formula, eval_not_true, Expr.eval_disjoin_true, eval_clause, Satisfies]

private theorem clause_size_le (wire : Fin k → W) (c : List (Literal k)) :
    (clause wire c).size ≤ 3 * c.length + 1 := by
  have h := Expr.size_disjoin_le (c.map (lit wire)) 2 (by
    rintro e he
    obtain ⟨⟨i,b⟩, _, rfl⟩ := List.mem_map.mp he
    cases b <;> simp [lit, Expr.size])
  simpa [clause, Nat.mul_comm] using h

/-- The expression has linear size in the number of literals and clauses. -/
theorem formula_size_le (wire : Fin k → W) (φ : CNF k) :
    (formula wire φ).size ≤ 3 * literalCount φ + 3 * φ.length + 2 := by
  induction φ with
  | nil => simp [formula, Expr.disjoin, Expr.size, literalCount]
  | cons c φ ih =>
    have h := clause_size_le wire c
    simp only [formula, List.map_cons, Expr.disjoin, Expr.size, literalCount, List.sum_cons,
      List.length_cons] at ih ⊢
    omega

end OracleCNFExpr

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineDecodeMatch.lean
section

/-!
# Literal substring tests for the universal machine

The table interpreter tests an encoded field or row at a specified position
in its input. Every bit is checked by an input literal. An empty word can match
at the end of the input, and any test that extends past the input fails.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

private def literal {n : ℕ} (i : Fin n) (b : Bool) : Expr (Fin n) :=
  if b then .input i else .not (.input i)

private theorem eval_literal {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (literal i b).eval x = true ↔ x i = b := by
  cases b <;> simp [literal, Expr.eval]

/-- Conjunction of the literals of `word`, starting at zero-based position `j`. -/
def matchAt (n j : ℕ) : Word → Expr (Fin n)
  | [] => .const (decide (j ≤ n))
  | b :: word =>
    if hj : j < n then .and (literal ⟨j, hj⟩ b) (matchAt n (j + 1) word)
    else .const false

theorem eval_matchAt_drop {n : ℕ} (x : Fin n → Bool) (j : ℕ) (word : Word) :
    (matchAt n j word).eval x = true ↔ j ≤ n ∧ ∃ t, (List.ofFn x).drop j = word ++ t := by
  induction word generalizing j with
  | nil => simp [matchAt, Expr.eval]
  | cons b word ih =>
    by_cases hj : j < n
    · have hj' : j < (List.ofFn x).length := by simpa using hj
      rw [List.drop_eq_getElem_cons hj']
      simp [matchAt, Expr.eval, hj, eval_literal, ih, hj.le, Nat.succ_le_of_lt hj]
    · have hd : (List.ofFn x).drop j = [] :=
        List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hj)
      simp [matchAt, hj, Expr.eval, hd]

/-- The input contains `word` after a prefix of length `j`. -/
def MatchAt (input : Word) (j : ℕ) (word : Word) : Prop :=
  ∃ s t, input = s ++ word ++ t ∧ s.length = j

theorem matchAt_iff_drop (input : Word) (j : ℕ) (word : Word) :
    MatchAt input j word ↔ j ≤ input.length ∧ ∃ t, input.drop j = word ++ t := by
  constructor
  · rintro ⟨s, t, rfl, rfl⟩
    exact ⟨by simp, t, by simp [List.append_assoc]⟩
  · rintro ⟨hj, t, ht⟩
    exact ⟨input.take j, t, by rw [List.append_assoc, ← ht, List.take_append_drop],
      by simp [hj]⟩

theorem MatchAt.end_le {input word : Word} {j : ℕ} (h : MatchAt input j word) :
    j + word.length ≤ input.length := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  simp

/-- Matching two adjacent words is equivalent to matching their concatenation. -/
theorem matchAt_append_iff (input : Word) (j : ℕ) (a b : Word) :
    MatchAt input j (a ++ b) ↔ MatchAt input j a ∧ MatchAt input (j + a.length) b := by
  constructor
  · rintro ⟨s, t, rfl, rfl⟩
    exact ⟨⟨s, b ++ t, by simp [List.append_assoc], rfl⟩,
      ⟨s ++ a, t, by simp [List.append_assoc], by simp⟩⟩
  · rintro ⟨⟨s, rest, rfl, rfl⟩, hb⟩
    obtain ⟨_, t, ht⟩ := (matchAt_iff_drop _ _ _).mp hb
    have hrest : rest = b ++ t := by
      rw [← List.length_append, List.drop_left] at ht
      exact ht
    exact ⟨s, t, by simp [hrest, List.append_assoc], rfl⟩

/-- Acceptance is exactly occurrence of the specified word after a prefix of length `j`. -/
theorem eval_matchAt {n : ℕ} (x : Fin n → Bool) (j : ℕ) (word : Word) :
    (matchAt n j word).eval x = true ↔ MatchAt (List.ofFn x) j word := by
  rw [eval_matchAt_drop, matchAt_iff_drop, List.length_ofFn]

/-- Each bit contributes at most an input node, a negation, and a conjunction. -/
theorem size_matchAt (n j : ℕ) (word : Word) :
    (matchAt n j word).size ≤ 3 * word.length + 1 := by
  induction word generalizing j with
  | nil => simp [matchAt, Expr.size]
  | cons b word ih =>
    specialize ih (j + 1)
    by_cases hj : j < n
    · cases b <;> simp [matchAt, hj, literal, Expr.size] <;> omega
    · simp [matchAt, hj, Expr.size]

end VerifierMachineDecode

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineDecodeRows.lean
section

/-!
# One row of the table interpreter

For each possible row ending at a specified input position, the expression
tests its literal encoding and the preceding position's reachability wire.
The row predicate can restrict the transition record for a particular lookup.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Concatenated unary fields of one machine row, including the branch count. -/
def rowBits {extra : ℕ} (b : Branches extra) : Word := (branchFields b).flatMap unary

theorem tableBits_rows (p : UniversalMachine.Program) (h : p.extra ≠ 0) :
    tableBits p = unary (p.extra - 1) ++ p.rows.flatMap rowBits := by
  simp only [tableBits, ite_eq_right h, List.flatMap_cons, List.flatMap_assoc]
  rfl

private def rowStart {n : ℕ} (j : Fin (n + 1)) (len : ℕ) : Fin (n + 1) :=
  ⟨j.val - len, lt_of_le_of_lt (Nat.sub_le ..) j.isLt⟩

private def rowOption {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) : Expr (Fin n ⊕ Fin (n + 1)) :=
  if keep b = true ∧ (rowBits b).length ≤ j.val then
    let i := rowStart j (rowBits b).length
    .and (.input (.inr i)) ((matchAt n i.val (rowBits b)).rename Sum.inl)
  else .const false

private theorem rowOption_eval {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) (x : Fin n → Bool) (prev : Fin (n + 1) → Bool) :
    (rowOption j keep b).eval (Sum.elim x prev) = true ↔
      ∃ i : Fin (n + 1), keep b = true ∧ prev i = true ∧
        i.val + (rowBits b).length = j.val ∧ MatchAt (List.ofFn x) i.val (rowBits b) := by
  by_cases h : keep b = true ∧ (rowBits b).length ≤ j.val
  · simp only [rowOption, ite_eq_left h, Expr.eval, Sum.elim_inr, Expr.eval_rename, Sum.elim_inl,
      Bool.and_eq_true, eval_matchAt]
    constructor
    · rintro ⟨hp, hm⟩
      exact ⟨rowStart j _, h.1, hp, Nat.sub_add_cancel h.2, hm⟩
    · rintro ⟨i, _, hp, hi, hm⟩
      have e : i = rowStart j (rowBits b).length := Fin.ext (by change i.val = j.val - _; omega)
      subst i
      exact ⟨hp, hm⟩
  · simp only [rowOption, ite_eq_right h, Expr.eval, Bool.false_eq_true, false_iff]
    rintro ⟨i, hk, _, hi, _⟩
    exact h ⟨hk, by omega⟩

/-- Reachability of a row endpoint, using the previous layer's start-position wires. -/
noncomputable def rowStep (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool) :
    Expr (Fin n ⊕ Fin (n + 1)) :=
  Expr.disjoin (Finset.univ.toList.map (rowOption j keep))

theorem rowStep_eval (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (x : Fin n → Bool) (prev : Fin (n + 1) → Bool) :
    (rowStep n extra j keep).eval (Sum.elim x prev) = true ↔
      ∃ (b : Branches extra) (i : Fin (n + 1)), keep b = true ∧ prev i = true ∧
        i.val + (rowBits b).length = j.val ∧ MatchAt (List.ofFn x) i.val (rowBits b) := by
  simp [rowStep, Expr.eval_disjoin_true, rowOption_eval]

private theorem size_rowOption {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) : (rowOption j keep b).size ≤ 3 * n + 3 := by
  unfold rowOption
  split
  · rename_i h
    simp only [Expr.size, Expr.size_rename]
    have := size_matchAt n (rowStart j (rowBits b).length).val (rowBits b)
    have := j.isLt
    omega
  · simp [Expr.size]

/-- The number of possible rows is quadratic in the number of states. Each literal
test costs at most linearly many gates in the input length. -/
theorem rowStep_size_le (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (h : extra ≤ n) : (rowStep n extra j keep).size ≤ 200000 * (n + 1) ^ 3 := by
  unfold rowStep
  have hb : ∀ e ∈ Finset.univ.toList.map (rowOption j keep), e.size ≤ 3 * n + 3 := by
    intro e he
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
    exact size_rowOption j keep b
  have hs := Expr.size_disjoin_le _ _ hb
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, card_branches] at hs
  calc
    _ ≤ _ := hs
    _ ≤ (1 + ((n + 2) * 81) + ((n + 2) * 81)^2) * (3 * n + 3 + 1) + 1 := by gcongr
    _ ≤ _ := by ring_nf; omega

end VerifierMachineDecode

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineDecodeLanguage.lean
section

/-!
# A dynamic program for reading the table

Fix the declared table length and the number of running states. After reading each row,
the parser marks the offsets at which the first rows could have ended. A requested slot
constrains just the indexed row. After the prescribed number of rows the marks stay fixed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

/-- Bits preceding the rows of a nonempty table, or the length field for an empty one. -/
def header (len extra : ℕ) : Word :=
  unary len ++ if extra = 0 then [] else unary (extra - 1)

theorem header_length (len extra : ℕ) : (header len extra).length = len + 1 + extra := by
  cases extra <;> simp [header, unary, Nat.add_assoc]
  omega

private theorem rowsKeep_snoc {n extra : ℕ} (q : DecoderWire n)
    (rows : List (Branches extra)) (b : Branches extra) :
    RowsKeep q (rows ++ [b]) ↔ RowsKeep q rows ∧ keepRow q rows.length b = true := by
  constructor
  · intro h
    refine ⟨?_, h rows.length b (by simp)⟩
    intro i b' hi
    exact h i b' (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1, hi])
  · rintro ⟨h, hlast⟩ i b' hi
    by_cases hlt : i < rows.length
    · exact h i b' (by rwa [List.getElem?_append_left hlt] at hi)
    · have hib := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_append, List.length_singleton] at hib
      have heq : i = rows.length := by omega
      subst i
      simp only [List.getElem?_concat_length, Option.some.injEq] at hi
      exact hi ▸ hlast

/-- Position reached by the first `min t (9*extra)` rows, when their bits agree with the input. -/
def Reach {n : ℕ} (input : Word) (q : DecoderWire n) (len extra t pos : ℕ) : Prop :=
  ∃ rows : List (Branches extra), rows.length = min t (9 * extra) ∧ RowsKeep q rows ∧
    pos = (header len extra ++ rows.flatMap rowBits).length ∧
    MatchAt input 0 (header len extra ++ rows.flatMap rowBits)

theorem Reach_zero {n : ℕ} {input : Word} (q : DecoderWire n) (len extra pos : ℕ) :
    Reach input q len extra 0 pos ↔
      pos = (header len extra).length ∧ MatchAt input 0 (header len extra) := by
  simp [Reach, RowsKeep]

theorem Reach_succ_of_le {n : ℕ} {input : Word} (q : DecoderWire n) (len extra t pos : ℕ)
    (h : 9 * extra ≤ t) :
    Reach input q len extra (t+1) pos ↔ Reach input q len extra t pos := by
  simp only [Reach, min_eq_right h, min_eq_right (Nat.le_succ_of_le h)]

theorem Reach_succ_of_lt {n : ℕ} {input : Word} (q : DecoderWire n) (len extra t pos : ℕ)
    (h : t < 9 * extra) :
    Reach input q len extra (t+1) pos ↔
      ∃ (b : Branches extra) (i : Fin (input.length+1)),
        keepRow q t b = true ∧ Reach input q len extra t i.val ∧
          i.val + (rowBits b).length = pos ∧ MatchAt input i.val (rowBits b) := by
  simp only [Reach, min_eq_left (Nat.succ_le_of_lt h), min_eq_left h.le]
  constructor
  · rintro ⟨allRows, hlen, hkeep, hpos, hword⟩
    obtain rfl | ⟨rows, b, rfl⟩ := List.eq_nil_or_concat' allRows
    · simp at hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hlen : rows.length = t := by omega
    obtain ⟨hrows, hb⟩ := (rowsKeep_snoc q rows b).mp hkeep
    let prefixWord := header len extra ++ rows.flatMap rowBits
    have he : header len extra ++ (rows ++ [b]).flatMap rowBits = prefixWord ++ rowBits b := by
      simp [prefixWord, List.flatMap_append, List.append_assoc]
    rw [he] at hpos hword
    obtain ⟨hp, hm⟩ := (matchAt_append_iff input 0 prefixWord (rowBits b)).mp hword
    have hbound := hp.end_le
    exact ⟨b, ⟨prefixWord.length, by omega⟩, hlen ▸ hb, ⟨rows, hlen, hrows, rfl, hp⟩,
      by simpa using hpos.symm, by simpa using hm⟩
  · rintro ⟨b, i, hb, ⟨rows, hlen, hrows, hi, hp⟩, hpos, hm⟩
    let prefixWord := header len extra ++ rows.flatMap rowBits
    have he : header len extra ++ (rows ++ [b]).flatMap rowBits = prefixWord ++ rowBits b := by
      simp [prefixWord, List.flatMap_append, List.append_assoc]
    refine ⟨rows ++ [b], by simp [hlen], (rowsKeep_snoc q rows b).mpr ⟨hrows, hlen ▸ hb⟩, ?_, ?_⟩
    · rw [he, List.length_append, ← hpos, hi]
    · apply (he ▸ (matchAt_append_iff input 0 prefixWord (rowBits b))).mpr
      exact ⟨hp, by simpa [hi, prefixWord] using hm⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineDecodeFinish.lean
section

/-!
# Correctness of the completed row scan

The final endpoint has to agree with both the number of bits actually scanned and the outer
unary length. Together these checks identify exactly the canonical prefix of a valid machine.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

private theorem header_rows (len : ℕ) (p : UniversalMachine.Program) :
    header len p.extra ++ p.rows.flatMap rowBits = unary len ++ tableBits p := by
  by_cases h : p.extra = 0
  · have hrows : p.rows = [] := List.length_eq_zero_iff.mp (by simp [p.rows_length, h])
    simp [header, h, hrows, tableBits]
  · simp [header, h, tableBits_rows p h, List.append_assoc]

private theorem length_programPrefix (p : UniversalMachine.Program) :
    (programPrefix p).length = 2 * (tableBits p).length + 1 := by
  simp [programPrefix, unary]
  omega

/-- Finishing at the end of the announced table length is equivalent to successful decoding
of a program satisfying the requested wire. -/
theorem finished_iff {n : ℕ} (x : Fin n → Bool) (q : DecoderWire n) :
    (∃ len extra : Fin (n + 1), queryAllowed q extra ∧ ∃ pos : Fin (n + 1),
      pos.val = 2 * len.val + 1 ∧ Reach (List.ofFn x) q len extra (9 * n) pos) ↔
      ∃ p, decode (List.ofFn x) = some p ∧ wireHolds p q := by
  constructor
  · rintro ⟨len, extra, hq, pos, hend, rows, hcount, hkeep, hpos, hmatch⟩
    have he : extra.val ≤ n := Nat.lt_succ_iff.mp extra.isLt
    have hr : rows.length = extra.val * 9 := by
      rw [hcount, min_eq_right (Nat.mul_le_mul_left 9 he), Nat.mul_comm]
    let p : UniversalMachine.Program := ⟨extra.val, rows, hr⟩
    have hword : header len extra ++ rows.flatMap rowBits = unary len ++ tableBits p :=
      header_rows len p
    rw [hword, List.length_append] at hpos
    have hul : (unary len).length = len.val + 1 := by simp [unary]
    have hlen : len.val = (tableBits p).length := by omega
    rw [hword, hlen] at hmatch
    obtain ⟨_, payload, hp⟩ := (matchAt_iff_drop _ _ _).mp hmatch
    exact ⟨p, decode_eq_some_iff.mpr ⟨payload, by simpa [programPrefix] using hp⟩,
      (query_iff q p).mpr ⟨hq, hkeep⟩⟩
  · rintro ⟨p, hd, hq⟩
    obtain ⟨payload, hinput⟩ := decode_eq_some_iff.mp hd
    have hprefix : (programPrefix p).length ≤ n := by
      have h := congrArg List.length hinput
      simp only [List.length_ofFn, List.length_append] at h
      omega
    have hbits : (tableBits p).length ≤ n := by rw [length_programPrefix] at hprefix; omega
    have he : p.extra ≤ n := by simpa using decoded_extra_le_length hd
    obtain ⟨hallowed, hkeep⟩ := (query_iff q p).mp hq
    refine ⟨⟨_, Nat.lt_succ_of_le hbits⟩, ⟨_, Nat.lt_succ_of_le he⟩, hallowed,
      ⟨_, Nat.lt_succ_of_le hprefix⟩, length_programPrefix p, p.rows, ?_, hkeep, ?_, ?_⟩
    · rw [p.rows_length, min_eq_right (Nat.mul_le_mul_left 9 he), Nat.mul_comm]
    · rw [header_rows]
      rfl
    · rw [header_rows]
      exact ⟨[], payload, hinput, rfl⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineDecodeNetwork.lean
section

/-!
# Boolean circuit for decoding a literal transition table

The circuit simultaneously tests candidate lengths and state counts. For each output
query it stores a bit at each possible endpoint of the prefix parsed so far. One
layer consumes a complete transition row. Once a candidate has consumed all its
rows, later layers copy its bits. The final disjunction checks the endpoint against
the outer length header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

private abbrev Offset (n : ℕ) := Fin (n + 1)

private abbrev DecodeState (n : ℕ) :=
  Fin n ⊕ (DecoderWire n × Offset n × Offset n × Offset n)

private def beginExpr (n : ℕ) : DecodeState n → Expr (Fin n)
  | .inl i => .input i
  | .inr (_, len, extra, pos) =>
    if pos.val = (header len extra).length then matchAt n 0 (header len extra) else .const false

private noncomputable def nextExpr (n t : ℕ) : DecodeState n → Expr (DecodeState n)
  | .inl i => .input (.inl i)
  | .inr (q, len, extra, pos) =>
    if t < 9 * extra.val then
      (rowStep n extra pos (keepRow q t)).rename
        (Sum.elim Sum.inl (fun i => .inr (q, len, extra, i)))
    else .input (.inr (q, len, extra, pos))

private noncomputable def parse (n t : ℕ) : Frame (Fin n) (DecodeState n) :=
  ((Frame.initial id).step (beginExpr n)).steps (nextExpr n) t

private theorem parse_eval {n : ℕ} (x : Fin n → Bool) (t : ℕ) :
    (∀ i, (parse n t).eval x (.inl i) = x i) ∧
    (∀ (q : DecoderWire n) (len extra pos : Offset n),
      (parse n t).eval x (.inr (q, len, extra, pos)) = true ↔
        Reach (List.ofFn x) q len extra t pos) := by
  induction t with
  | zero =>
    have hx : (Frame.initial id : Frame (Fin n) (Fin n)).eval x = x := by
      funext i
      simp
    constructor
    · intro i
      simp [parse, beginExpr, Expr.eval, hx]
    · intro q len extra pos
      rw [Reach_zero]
      by_cases hp : pos.val = (header len extra).length <;>
        simp [parse, beginExpr, hp, hx, Expr.eval, eval_matchAt]
  | succ t ih =>
    have hstep : parse n (t + 1) = (parse n t).step (nextExpr n t) := rfl
    constructor
    · intro i
      simpa [hstep, nextExpr, Expr.eval] using ih.1 i
    · intro q len extra pos
      rw [hstep, Frame.step_eval]
      by_cases ht : t < 9 * extra.val
      · have he : (fun i : Fin n ⊕ Offset n =>
              (parse n t).eval x (Sum.elim Sum.inl (fun j => .inr (q, len, extra, j)) i)) =
            Sum.elim x (fun j => (parse n t).eval x (.inr (q, len, extra, j))) := by
          funext i
          cases i with
          | inl i => exact ih.1 i
          | inr i => rfl
        simp only [nextExpr, ite_eq_left ht, Expr.eval_rename, he, rowStep_eval, ih.2]
        rw [Reach_succ_of_lt q len extra t pos ht]
        constructor <;> rintro ⟨b, i, hb, hi, hp, hm⟩ <;>
          exact ⟨b, ⟨i.val, by simpa using i.isLt⟩, hb, hi, hp, hm⟩
      · simpa only [nextExpr, ite_eq_right ht, Expr.eval,
          Reach_succ_of_le q len extra t pos (Nat.le_of_not_gt ht)] using ih.2 q len extra pos

private def endpointExpr {n : ℕ} (q : DecoderWire n) :
    Offset n × Offset n × Offset n → Expr (DecodeState n)
  | (len, extra, pos) =>
    if queryAllowed q extra ∧ pos.val = 2 * len.val + 1 then .input (.inr (q, len, extra, pos))
    else .const false

private noncomputable def finishExpr {n : ℕ} (q : DecoderWire n) : Expr (DecodeState n) :=
  Expr.disjoin (Finset.univ.toList.map (endpointExpr q))

private theorem finishExpr_eval {n : ℕ} (q : DecoderWire n) (s : DecodeState n → Bool) :
    (finishExpr q).eval s = true ↔
    ∃ len extra : Offset n, queryAllowed q extra ∧
      ∃ pos : Offset n, pos.val = 2 * len.val + 1 ∧ s (.inr (q, len, extra, pos)) = true := by
  simp only [finishExpr, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨⟨len, extra, pos⟩, h⟩
    simp only [endpointExpr] at h
    split at h
    · rename_i hp
      exact ⟨len, extra, hp.1, pos, hp.2, h⟩
    · contradiction
  · rintro ⟨len, extra, hq, pos, hp, h⟩
    exact ⟨⟨len, extra, pos⟩, by simpa [endpointExpr, hq, hp, Expr.eval] using h⟩

/-- Decode every output bit of the literal table from the same input fragment. -/
noncomputable def decoder (n : ℕ) : Frame (Fin n) (DecoderWire n) :=
  (parse n (9 * n)).step finishExpr

/-- Every accepted bit describes the unique program parsed from the input. -/
theorem decoder_eval_iff {n : ℕ} (x : Fin n → Bool) (q : DecoderWire n) :
    (decoder n).eval x q = true ↔ ∃ p, decode (List.ofFn x) = some p ∧ wireHolds p q := by
  simp only [decoder, Frame.step_eval, finishExpr_eval, (parse_eval x (9 * n)).2]
  exact finished_iff x q

private theorem beginExpr_size_le (n : ℕ) (i : DecodeState n) :
    (beginExpr n i).size ≤ 8 * (n + 1) := by
  rcases i with i | ⟨q, len, extra, pos⟩
  · simp only [beginExpr, Expr.size]
    omega
  · simp only [beginExpr]
    split
    · have h := size_matchAt n 0 (header len extra)
      rw [header_length] at h
      have := len.isLt
      have := extra.isLt
      omega
    · simp only [Expr.size]
      omega

private theorem nextExpr_size_le (n t : ℕ) (i : DecodeState n) :
    (nextExpr n t i).size ≤ 200000 * (n + 1) ^ 3 := by
  rcases i with i | ⟨q, len, extra, pos⟩
  · simp only [nextExpr, Expr.size]
    exact Nat.succ_le_of_lt (by positivity)
  · simp only [nextExpr]
    split
    · rw [Expr.size_rename]
      exact rowStep_size_le n extra pos (keepRow q t) (Nat.le_of_lt_succ extra.isLt)
    · simp only [Expr.size]
      exact Nat.succ_le_of_lt (by positivity)

private theorem finishExpr_size_le {n : ℕ} (q : DecoderWire n) :
    (finishExpr q).size ≤ 2 * (n + 1) ^ 3 + 1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Offset, pow_succ, Nat.mul_assoc, Nat.mul_comm]
  · intro e he
    obtain ⟨⟨len, extra, pos⟩, _, rfl⟩ := List.mem_map.mp he
    simp only [endpointExpr]
    split <;> simp [Expr.size]

private theorem query_count_le (n : ℕ) :
    Fintype.card (DecoderWire n) ≤ 2000 * (n + 1) ^ 2 := by
  rw [decoderWire_card]
  nlinarith [Nat.zero_le (n ^ 2)]

private theorem parse_width_le (n : ℕ) :
    Fintype.card (DecodeState n) ≤ 2001 * (n + 1) ^ 5 := by
  simp only [DecodeState, Offset, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hn : n ≤ (n + 1) ^ 5 := by
    calc n ≤ n + 1 := by omega
         _ ≤ (n + 1) ^ 5 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (n + 1) ^ 5 + 2000 * (n + 1) ^ 2 * ((n + 1) * ((n + 1) * (n + 1))) := by
      gcongr
      exact query_count_le n
    _ = _ := by ring

/-- The number of gates is polynomial even though the table is part of the input. -/
theorem decoder_size_le (n : ℕ) : (decoder n).size ≤ 6000000000 * (n + 1) ^ 9 := by
  let first := (Frame.initial id).step (beginExpr n)
  have hfirst := Frame.step_size_le (Frame.initial id) (beginExpr n) _ (beginExpr_size_le n)
  have hparse := Frame.steps_size_le first (nextExpr n) (9 * n) _
    (fun t _ => nextExpr_size_le n t)
  have hfinish := Frame.step_size_le (parse n (9 * n)) finishExpr _ finishExpr_size_le
  change (decoder n).size ≤ (first.steps (nextExpr n) (9 * n)).size + _ at hfinish
  rw [Frame.initial_size, Nat.zero_add] at hfirst
  change first.size ≤ _ at hfirst
  have hw := parse_width_le n
  have hq := query_count_le n
  calc
    _ ≤ Fintype.card (DecodeState n) * (8 * (n + 1)) +
        9 * n * (Fintype.card (DecodeState n) * (200000 * (n + 1) ^ 3)) +
        Fintype.card (DecoderWire n) * (2 * (n + 1) ^ 3 + 1) := by omega
    _ ≤ 2001 * (n + 1) ^ 5 * (8 * (n + 1)) +
        9 * (n + 1) * (2001 * (n + 1) ^ 5 * (200000 * (n + 1) ^ 3)) +
        2000 * (n + 1) ^ 2 * (2 * (n + 1) ^ 3 + 1) := by
      gcongr
      omega
    _ ≤ _ := by ring_nf; omega

end VerifierMachineDecode

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineSelector.lean
section

/-!
# Selecting one transition from the decoded program

The current state and the two symbols under the heads determine a row. The next witness
bit selects its branch. The disjunction tests every possible instruction in that slot
against a Boolean predicate on its fields. It returns false for a halted state, a missing
branch, or an instruction failing the predicate.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierMachineDecode

/-- Represent an instruction in the fixed range allocated for an input of length `n`. -/
def instructionKey {e n : ℕ} (h : e ≤ n) (a : Instruction e) : InstructionKey n :=
  (a.target.castLE (by omega), a.firstSymbol, a.firstMove, a.secondSymbol, a.secondMove)

theorem keyMatches_iff {e n : ℕ} (h : e ≤ n) (a : Instruction e) (k : InstructionKey n) :
    KeyMatches k a ↔ instructionKey h a = k := by
  rcases k with ⟨q, x, u, y, v⟩
  simp [KeyMatches, instructionKey, Prod.mk.injEq, Fin.ext_iff]

private abbrev SelectIndex (n : ℕ) := Fin n × Symbol × Symbol × InstructionKey n

private def SelectIndex.state {n : ℕ} (z : SelectIndex n) : Fin (n + 2) :=
  ⟨z.1.val + 2, by have := z.1.isLt; omega⟩

private def SelectIndex.row {n : ℕ} (z : SelectIndex n) : Fin (9 * n) :=
  ⟨z.1.val * 9 + z.2.1.val * 3 + z.2.2.1.val, by
    have := z.1.isLt
    have := z.2.1.isLt
    have := z.2.2.1.isLt
    omega⟩

variable {ι : Type*} {n r : ℕ}
variable (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
variable (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (f : InstructionKey n → Bool)

private def selectTerm (z : SelectIndex n) : Expr ι :=
  .and (reg (.inl z.state))
    (.and (reg (.inr (false, windowCenter r, z.2.1)))
      (.and (reg (.inr (true, windowCenter r, z.2.2.1)))
        (.and (.const (f z.2.2.2))
          (Expr.mux choice (slots z.row true z.2.2.2) (slots z.row false z.2.2.2)))))

/-- Test whether the instruction selected by the current state, scanned symbols, and branch bit
satisfies the supplied predicate. -/
noncomputable def selectedExpr : Expr ι :=
  Expr.disjoin (Finset.univ.toList.map (selectTerm slots reg choice f))

private def currentRow {e : ℕ} (c : WindowConfig e r) : ℕ :=
  (c.state.val - 2) * 9 + (c.firstTape (windowCenter r)).val * 3 +
    (c.secondTape (windowCenter r)).val

private theorem rowInstruction_eq_chosen {e : ℕ} (row : Branches e) (bit : Bool) :
    rowInstruction row bit = chosenInstruction row bit := by
  cases row <;> cases bit <;> rfl

private theorem windowInstruction_some (p : Program) (c : WindowConfig p.extra r)
    (bit : Bool) (a : Instruction p.extra) :
    windowInstruction p c bit = some a ↔ 2 ≤ c.state.val ∧
      ∃ row, p.rows[currentRow c]? = some row ∧ rowInstruction row bit = some a := by
  by_cases h : 2 ≤ c.state.val
  · simp only [windowInstruction, h, ite_true, true_and, ← rowInstruction_eq_chosen]
    change rowInstruction (p.rows[currentRow c]?.getD .stop) bit = some a ↔ _
    cases hr : p.rows[currentRow c]? with
    | none => simp [rowInstruction]
    | some b => simp
  · simp [windowInstruction, h]

private theorem eval_selectTerm (z : SelectIndex n) (input : ι → Bool) (p : Program)
    (c : WindowConfig p.extra r) (bit : Bool)
    (hslot : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hreg : ∀ i, (reg i).eval input = registerEncoding c i) (hchoice : choice.eval input = bit) :
    (selectTerm slots reg choice f z).eval input = true ↔
      c.state.val = z.1.val + 2 ∧ c.firstTape (windowCenter r) = z.2.1 ∧
      c.secondTape (windowCenter r) = z.2.2.1 ∧ f z.2.2.2 = true ∧
      wireHolds p (.slot z.row bit z.2.2.2) := by
  cases bit <;>
    simp [selectTerm, Expr.eval, Expr.eval_mux, hreg, hchoice, hslot, registerEncoding,
      SelectIndex.state]

theorem eval_selectedExpr (input : ι → Bool) (p : Program) (h : p.extra ≤ n)
    (c : WindowConfig p.extra r) (bit : Bool)
    (hslot : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hreg : ∀ i, (reg i).eval input = registerEncoding c i) (hchoice : choice.eval input = bit) :
    (selectedExpr slots reg choice f).eval input =
      (windowInstruction p c bit).any (fun a => f (instructionKey h a)) := by
  apply Bool.eq_iff_iff.mpr
  rw [selectedExpr, Expr.eval_disjoin_true, Option.any_eq_true]
  constructor
  · rintro ⟨t, ht, ht'⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hq, hx, hy, hf, row, a, hrow, ha, hk⟩ :=
      (eval_selectTerm slots reg choice f z input p c bit hslot hreg hchoice).mp ht'
    have hr : currentRow c = z.row.val := by simp [currentRow, SelectIndex.row, hq, hx, hy]
    exact ⟨a, (windowInstruction_some p c bit a).mpr
      ⟨by omega, row, hr ▸ hrow, ha⟩, (keyMatches_iff h a _).mp hk ▸ hf⟩
  · rintro ⟨a, ha, hf⟩
    obtain ⟨hrun, row, hrow, hbranch⟩ := (windowInstruction_some p c bit a).mp ha
    let q : Fin n := ⟨c.state.val - 2, by have := c.state.isLt; omega⟩
    let z : SelectIndex n :=
      (q, c.firstTape (windowCenter r), c.secondTape (windowCenter r), instructionKey h a)
    refine ⟨selectTerm slots reg choice f z, List.mem_map.mpr ⟨z, by simp, rfl⟩,
      (eval_selectTerm slots reg choice f z input p c bit hslot hreg hchoice).mpr ?_⟩
    exact ⟨by change c.state.val = c.state.val - 2 + 2; omega, rfl, rfl, hf,
      row, a, hrow, hbranch, (keyMatches_iff h a _).mpr rfl⟩

/-- Each possible source and instruction contributes one constant-depth selector term. -/
theorem size_selectedExpr
    (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (f : InstructionKey n → Bool)
    (C : ℕ) (hslot : ∀ i b k, (slots i b k).size ≤ C) (hreg : ∀ i, (reg i).size ≤ C)
    (hchoice : choice.size ≤ C) : (selectedExpr slots reg choice f).size ≤
      20000 * (n + 2) ^ 2 * (C + 1) := by
  unfold selectedExpr
  have hb : ∀ e ∈ Finset.univ.toList.map (selectTerm slots reg choice f), e.size ≤ 7 * C + 9 := by
    intro e he
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp he
    simp only [selectTerm, Expr.mux, Expr.size]
    have hq := hreg (.inl z.state)
    have h₁ := hreg (.inr (false, windowCenter r, z.2.1))
    have h₂ := hreg (.inr (true, windowCenter r, z.2.2.1))
    have ht := hslot z.row true z.2.2.2
    have hf := hslot z.row false z.2.2.2
    omega
  have hs := Expr.size_disjoin_le _ _ hb
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, SelectIndex,
    InstructionKey, Symbol, Fintype.card_prod, Fintype.card_fin] at hs
  exact hs.trans (by ring_nf; omega)

end UniversalMachine

end VPVNP
end Computability
end OAI

end
