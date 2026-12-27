-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.RAMTapeSortRowBranch
import OAI.Computability.VPVNP.ParseEvents
import OAI.Computability.VPVNP.LinearNormalizationDimension
import OAI.Computability.VPVNP.RAMValidatorPost
import OAI.Computability.VPVNP.LinearNormalizationDirection
import OAI.Computability.VPVNP.ParseIncidenceDefs
import Mathlib.NumberTheory.Chebyshev

-- OAI/Computability/VPVNP/RAMTapeSortRowCrossPass.lean
section

/-!
# Two physical record comparisons for a cross-site row

The first local fetch is compared with the next outgoing field. After that
check consumes the two operands, the routine fetches the local slot again
and compares it with the incoming field to form the layer output.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem crossPass_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (sent peer : RawSlot w) (st rt : List Bool)
    (h : Ready s block i j false keepMin) (hs : s .crossSend = recordBytes sent ++ st)
    (hr : s .crossReceive = recordBytes peer ++ rt) :
    let f := 5*i.val+2+SortGather.cost i.val w
    crossPass.Runs (f + (50*w+18 + (f + (65*w+20)))) (Function.update s .localFlag [])
      (Function.update (result s keepMin (block i) peer (some sent) st rt) .partner (s .partner)) := by
  let t := Function.update s Port.localFlag []
  let a := block i
  let f := 5*i.val+2+SortGather.cost i.val w
  let r₁ := Function.update t Port.left (recordBytes a)
  have ht : FetchReady w t := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₁ : (fetch .first).Runs f t r₁ := by
    have he := fetch_runs .first t block i ht h.block_eq h.row_eq
    change (fetch .first).Runs f t (Function.update t Port.left (recordBytes a ++ t .left)) at he
    simpa only [show t .left = [] from h.left, List.append_nil] using he
  let r₂ := compareResult r₁ .outgoing [] st [] (verifyOK a sent)
  have hcmp₁ : CompareReady w r₁ := ⟨h.width,h.widthBack,h.savedLeft,h.savedRight,h.selectTmp⟩
  have h₂ : verify.Runs (50*w+18) r₁ r₂ := verify_runs r₁ a sent [] st hcmp₁ (by
    change recordBytes a = recordBytes a ++ []
    rw [List.append_nil]) hs
  let r₃ := Function.update r₂ Port.left (recordBytes a)
  have ht₂ : FetchReady w r₂ := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₃ : (fetch .first).Runs f r₂ r₃ := by
    have he := fetch_runs .first r₂ block i ht₂ h.block_eq h.row_eq
    change (fetch .first).Runs f r₂ (Function.update r₂ Port.left (recordBytes a ++ [])) at he
    simpa only [List.append_nil] using he
  have hcmp₃ : CompareReady w r₃ := ⟨h.width,h.widthBack,h.savedLeft,h.savedRight,h.selectTmp⟩
  have h₄ := oriented_runs .incoming r₃ keepMin a peer [] rt hcmp₃ h.orientation (by
    change recordBytes a = recordBytes a ++ []
    rw [List.append_nil]) hr
  have hrun := h₁.followedBy (h₂.followedBy (h₃.followedBy h₄))
  have he :
      compareResult (Function.update r₃ .orientation []) .incoming [] rt
        (recordBytes (chosen keepMin a peer)).reverse (selectOK a peer) =
      Function.update (result s keepMin a peer (some sent) st rt) .partner (s .partner) := by
    funext p
    cases p <;> first | rfl | exact h.left.symm
  rw [he] at hrun
  exact hrun

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortRowCross.lean
section

/-! # The cross-site branch of the physical sorting row -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem program_cross_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (sent peer : RawSlot w) (st rt : List Bool)
    (h : Ready s block i j false keepMin) (hs : s .crossSend = recordBytes sent ++ st)
    (hr : s .crossReceive = recordBytes peer ++ rt) :
    ∃ t ≤ 4096*(B+1)*(w+1), program.Runs t s
      (result s keepMin (block i) peer (some sent) st rt) := by
  let out := result s keepMin (block i) peer (some sent) st rt
  have hp := crossPass_runs s block i j keepMin sent peer st rt h hs hr
  have run := program_of_cross h.localFlag hp
  simp only [Function.update_self, Function.update_idem, h.partner_eq, List.length_replicate] at run
  have hclear : Function.update out Port.partner [] = out := by
    change Function.update out Port.partner (out .partner) = out
    exact Function.update_eq_self ..
  rw [hclear] at run
  have hc := rowCost_le (w := w) i.isLt.le i.isLt.le
  have hj := j.isLt
  refine ⟨_, ?_, run⟩
  omega

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortRowLocal.lean
section

/-!
# The local branch of a physical sorting row

Both comparator operands are read from the current materialized array.
The next block receives the selected record and the validity register
receives its canonical-format check.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem program_local_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (h : Ready s block i j true keepMin) :
    ∃ t ≤ 4096*(B+1)*(w+1), program.Runs t s
      (result s keepMin (block i) (block j) none (s .crossSend) (s .crossReceive)) := by
  let t := Function.update s Port.localFlag []
  let a := block i
  let b := block j
  let u := Function.update t Port.left (recordBytes a)
  let v := Function.update u Port.right (recordBytes b)
  have ht : FetchReady w t := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have hu : FetchReady w u := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₁ : (fetch .first).Runs (5*i.val+2+SortGather.cost i.val w) t u := by
    have he := fetch_runs .first t block i ht h.block_eq h.row_eq
    change (fetch .first).Runs _ t (Function.update t .left (recordBytes a ++ t .left)) at he
    simpa only [show t .left = [] from h.left, List.append_nil] using he
  have h₂ : (fetch .other).Runs (5*j.val+2+SortGather.cost j.val w) u v := by
    have he := fetch_runs .other u block j hu h.block_eq h.partner_eq
    change (fetch .other).Runs _ u (Function.update u .right (recordBytes b ++ u .right)) at he
    simpa only [show u .right = [] from h.right, List.append_nil] using he
  have hcmp : CompareReady w v := ⟨h.width, h.widthBack, h.savedLeft, h.savedRight, h.selectTmp⟩
  have h₃ := oriented_runs .localRegister v keepMin a b [] [] hcmp h.orientation
    (by change recordBytes a = recordBytes a ++ []; rw [List.append_nil])
    (by change recordBytes b = recordBytes b ++ []; rw [List.append_nil])
  let out := result s keepMin a b none (s .crossSend) (s .crossReceive)
  have hpass := h₁.followedBy (h₂.followedBy h₃)
  have he : compareResult (Function.update v .orientation []) .localRegister [] []
      (recordBytes (chosen keepMin a b)).reverse (selectOK a b) =
      Function.update out .partner (s .partner) := by
    funext p
    cases p <;> first | rfl | exact h.left.symm | exact h.right.symm
  rw [he] at hpass
  have run := program_of_local h.localFlag hpass
  simp only [Function.update_self, Function.update_idem, h.partner_eq, List.length_replicate] at run
  have hclear : Function.update out Port.partner [] = out := by
    change Function.update out Port.partner (out .partner) = out
    exact Function.update_eq_self ..
  rw [hclear] at run
  have hc := rowCost_le (w := w) i.isLt.le j.isLt.le
  have hj := j.isLt
  exact ⟨_, by omega, run⟩

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortLayerRows.lean
section

/-!
# Physical execution of a complete sorting layer

The fixed row traversal implements the local and cross-site comparators on
arbitrary five-word inputs. It preserves the input block, consumes exactly
the two exchange fields when the stride crosses sites, and accumulates the
selected records and every canonicality and outgoing-copy check.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

theorem recordVisit_all (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) (i : Word h) :
    recordVisit s v current send recv next sendTail recvTail flags i := by
  let cur := blockBytes (List.ofFn current)
  let output := pushed (selected s v current recv) next i.val
  let ss := pending s send sendTail i.val
  let rr := pending s recv recvTail i.val
  let fs := latched (checks s current send recv) flags i.val
  let data := bank v s.phase s.stride w cur output ss rr fs
  let rs := prepared s v i data ∘ rowPorts
  have hready := prepared_ready s v i current output ss rr fs
  change SortRow.Ready rs current i (peerIndex s i) (decide (s.stride < h)) (keepMin s v i) at hready
  change ∃ t ≤ _, SortRow.program.Runs t rs (SortRow.result rs _ _ _ _ _ _)
  have hs : rs .crossSend = pending s send sendTail i.val := rfl
  have hr : rs .crossReceive = pending s recv recvTail i.val := rfl
  by_cases hj : s.stride < h
  · rw [decide_eq_true hj] at hready
    have run := SortRow.program_local_runs rs current i (peerIndex s i) (keepMin s v i) hready
    simpa only [other, hj, ↓reduceIte, hs, hr, pending] using run
  · rw [decide_eq_false hj] at hready
    have hsend := hs.trans (pending_cross hj send sendTail i)
    have hrecv := hr.trans (pending_cross hj recv recvTail i)
    have run := SortRow.program_cross_runs rs current i (peerIndex s i) (keepMin s v i) (send i) (recv i)
      (pending s send sendTail (i.val+1)) (pending s recv recvTail (i.val+1)) hready hsend hrecv
    simpa only [other, hj, ↓reduceIte] using run


/-- Complete row traversal at the word width of the five-word record format. -/
theorem runs (_hw : 2 ≤ w) (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    ∃ t ≤ budget h d w s.phase s.stride, program.Runs t
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags) h)
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags)) h) :=
  runs_of_visits s v current send recv next sendTail recvTail flags
    (recordVisit_all s v current send recv next sendTail recvTail flags)

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortOneStage.lean
section

/-! # Executing one sorting stage of the transcript validator

The finite routine splits the incident field when the stride crosses sites,
visits every row, then reverses the accumulated output into the current block.
The entire operation uses the live unary phase and stride of the schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMSort RAMBoundary Boundary

/-- Prepare the stage's incident streams, visit every row under its phase and stride, then
expose the selected next block in forward order. -/
def program : FiniteRoutine Port :=
  (prepare.followedBy (SortLayerRows.program.onPorts Sum.inl)).followedBy advance

/-- A single callback for the schedule's nested phase and stride loops. -/
def layer : FiniteRoutine (SortSchedule.Port Port) := program.onPorts schedulePorts

variable {h d w : ℕ}

/-- The validator returns the selected local block, the unconsumed tail of
the incident stream, and the comparator flags in reverse row order. -/
theorem runs (hw : 2 ≤ w) (s : Stage (h+d)) (v : Word d) (left : ℕ)
    (current send recv : Wires h (RawSlot w)) (tail flags : List Bool) :
    ∃ t ≤ budget h d w, layer.Runs t
      (SortSchedule.bank (data v w h current (stream s send recv tail) flags) left s.phase s.stride)
      (SortSchedule.bank (data v w h (SortLayerRows.selected s v current recv) tail
        ((List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags)) left s.phase s.stride) := by
  obtain ⟨t, ht, first⟩ := prepare_runs s v current send recv tail flags
  obtain ⟨u, hu, scan⟩ := SortLayerRows.runs hw s v current send recv [] [] tail flags
  simp only [List.append_nil] at scan
  have rows := rows_runs v s.phase s.stride w h scan
  let out := SortLayerRows.selected s v current recv
  let checks := (List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags
  have move := advance_runs v s.phase s.stride w h (blockBytes (List.ofFn current))
    (blockBytes (List.ofFn out)) tail checks
  have native := (first.followedBy rows).followedBy move
  simp only [length_blockBytes, List.length_ofFn] at native
  refine ⟨_, ?_, schedule_run v s.phase s.stride w h left current out _ flags tail checks
    (native := program) native⟩
  have hu' := hu.trans (SortLayerRows.budget_le s)
  unfold budget
  omega

theorem runs_local (hw : 2 ≤ w) (s : Stage (h+d)) (hl : s.stride < h) (v : Word d) (left : ℕ)
    (current send recv : Wires h (RawSlot w)) (tail flags : List Bool) :
    ∃ t ≤ budget h d w, layer.Runs t (SortSchedule.bank (data v w h current tail flags) left s.phase s.stride)
      (SortSchedule.bank (data v w h (SortLayerRows.selected s v current recv) tail
        ((List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags)) left s.phase s.stride) := by
  simpa only [stream, hl, ↓reduceIte] using runs hw s v left current send recv tail flags

theorem runs_cross (hw : 2 ≤ w) (s : Stage (h+d)) (hc : h ≤ s.stride) (v : Word d) (left : ℕ)
    (current send recv : Wires h (RawSlot w)) (tail flags : List Bool) :
    ∃ t ≤ budget h d w, layer.Runs t
      (SortSchedule.bank (data v w h current (blockBytes (List.ofFn send) ++ (blockBytes (List.ofFn recv) ++ tail))
        flags) left s.phase s.stride)
      (SortSchedule.bank (data v w h (SortLayerRows.selected s v current recv) tail
        ((List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags)) left s.phase s.stride) := by
  simpa only [stream, Nat.not_lt.mpr hc, ↓reduceIte] using runs hw s v left current send recv tail flags

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortStages.lean
section

/-!
# Executable local sorting of the transcript records

The nested stage and offset loops run on the literal site stacks. For every
input bit vector, they consume exactly the suffix after the two successor
fields, materialize the selected block and retain every validity flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStages

open BurstRAM RAMSort RAMLayout RAMBoundary

/-- Registers for the phase and stride scheduler together with the registers used by each
sorting layer. -/
abbrev Port := SortSchedule.Port SortOneStage.Port

/-- Run the finite bitonic sorting schedule with the physical single-layer routine at every
stage. -/
def program : FiniteRoutine Port := SortSchedule.program SortOneStage.layer

variable {h d H w : ℕ}

/-- State between stages, with the actual remaining incident stream. -/
def data (v : Word d) (x : SortReplay.State h w) (stream : List Bool) : Stacks SortOneStage.Port :=
  SortOneStage.data v w h x.1 stream x.2

/-- Fold the site replay update over all bitonic stages on the combined row and site address
bits. -/
def result (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) : SortReplay.State h w :=
  (phases (h+d) (h+d) le_rfl).foldl (SortReplay.update raw v) x

private theorem flags_step (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) (s : Stage (h+d)) :
    (SortReplay.update raw v x s).2.length ≤ x.2.length + 2*2^h := by
  have bound (ls : List (List Bool)) (each : ∀ l ∈ ls, l.length ≤ 2) :
      ls.flatten.length ≤ 2*ls.length := by
    induction ls with
    | nil => rfl
    | cons y ys ih =>
      have hy := each y (by simp)
      have ht := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  let flags := SortLayerRows.checks s x.1 (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1)
  have each (i) : (flags i).length ≤ 2 := by
    simp only [flags, SortLayerRows.checks]; split <;> simp
  have hh := bound (List.ofFn flags).reverse (by
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hl)
    exact each i)
  simp only [List.length_reverse, List.length_ofFn] at hh
  change ((List.ofFn flags).reverse.flatten ++ x.2).length ≤ _
  rw [List.length_append]
  omega

theorem result_flags_length (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) :
    (result raw v x).2.length ≤ x.2.length + 2*2^h*((h+d+1).choose 2) := by
  have aux (ss : List (Stage (h+d))) (y : SortReplay.State h w) :
      (ss.foldl (SortReplay.update raw v) y).2.length ≤ y.2.length + 2*2^h*ss.length := by
    induction ss generalizing y with
    | nil => simp
    | cons s ss ih =>
      have hs := flags_step raw v y s
      have ht := ih (SortReplay.update raw v y s)
      simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
      omega
  simpa only [result, length_phases] using aux (phases (h+d) (h+d) le_rfl) x

/-- Every finite stage callback returns on every raw slot and field value.
Only the public stream lengths enter the clock. -/
theorem run_incident (hw : 2 ≤ w) (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (v : Word d) (x : SortReplay.State h w) :
    ∃ t ≤ ticks h d w, program.Runs t
      (SortSchedule.bank (data v x ((List.ofFn incident).drop (16*w))) (h+d) 0 0)
      (SortSchedule.bank (data v (result raw v x) []) 0 (h+d) 0) := by
  have one (y : SortReplay.State h w) (s : Stage (h+d)) (tail : List Bool) :
      ∃ t ≤ SortOneStage.budget h d w, SortOneStage.layer.Runs t
        (SortSchedule.bank (data v y (SortStream.bytes w raw s ++ tail)) (h+d-s.phase) s.phase s.stride)
        (SortSchedule.bank (data v (SortReplay.update raw v y s) tail) (h+d-s.phase) s.phase s.stride) := by
    have eq : SortOneStage.stream s (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1) tail =
        SortStream.bytes w raw s ++ tail := by
      by_cases hl : s.stride < h <;> simp [SortOneStage.stream, SortStream.bytes, hl, List.append_assoc]
    obtain ⟨t, ht, hr⟩ := SortOneStage.runs hw s v (h+d-s.phase) y.1
      (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1) tail y.2
    rw [eq] at hr
    exact ⟨t, ht, hr⟩
  have trace := SortSchedule.Visits.of_stream SortOneStage.layer (data v) (SortReplay.update raw v)
    (SortStream.bytes w raw) one (phases (h+d) (h+d) le_rfl) x []
  simp only [List.append_nil] at trace
  rw [SortStream.suffix hslots incident raw hraw]
  exact SortSchedule.runs_of_visits SortOneStage.layer trace

/-- The program returns the same decision as the word-level validator.
On every accepted input it returns the same parsed block, including the
final padded record used by the boundary pass. -/
theorem run_checked (hw : 2 ≤ w) (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (v : Word d) (x : SortReplay.State h w) (hcanon : SortReplay.CanonicalBlock hw x.1) :
    let ss := phases (h+d) (h+d) le_rfl
    let scan := scanStages hw raw v ss (SortReplay.decoded hw x.1)
    ∃ t ≤ ticks h d w, ∃ y : SortReplay.State h w, program.Runs t
      (SortSchedule.bank (data v x ((List.ofFn incident).drop (16*w))) (h+d) 0 0)
      (SortSchedule.bank (data v y []) 0 (h+d) 0) ∧
      y.2.all id = (x.2.all id && scan.ok) ∧
      (y.2.all id = true → SortReplay.CanonicalBlock hw y.1 ∧ SortReplay.decoded hw y.1 = scan.block) := by
  obtain ⟨t, ht, hr⟩ := run_incident hw hslots incident raw hraw v x
  exact ⟨t, ht, result raw v x, hr, SortReplay.fold_spec hw raw v _ x hcanon⟩


/-- On the actual live processor input, the final flags check every sorting
send and receive and the successful output is the typed validator's block. -/
theorem run_messages {e : ℕ} (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (b : SendArrays d (2^e) w) (v : Word d) (x : SortReplay.State (2+e) w)
    (hcanon : SortReplay.CanonicalBlock hw x.1) :
    let incident := fun j => (incidentEquiv d (2^e) w b).val (v, (offset d (2^e) w).symm j)
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let mem := (unpackMessages (parseMessages hw hc b)).memory
    ∃ t ≤ ticks (2+e) d w, ∃ y : SortReplay.State (2+e) w, program.Runs t
      (SortSchedule.bank (data v x ((List.ofFn incident).drop (16*w))) ((2+e)+d) 0 0)
      (SortSchedule.bank (data v y []) 0 ((2+e)+d) 0) ∧
      y.2.length ≤ x.2.length + 2*2^(2+e)*(((2+e)+d+1).choose 2) ∧
      (y.2.all id = true ↔ x.2.all id = true ∧ SortCanonical hw hc b v ∧
        RAMSort.checks v ss (physicalFieldsEquiv.{0,0} (2+e) d _ mem.sortSends) (SortReplay.decoded hw x.1)) ∧
      (y.2.all id = true → (fun i => (parsedSlot hw (y.1 i)).record) =
        outputAt mem v (SortReplay.decoded hw x.1)) := by
  intro incident ss mem
  have hraw (k : Fin (width d (2^e) w)) : sortIncident b v k.val = incident k := readIncident_at _ k
  obtain ⟨t, ht, hr⟩ := run_incident hw (record_width e) incident (sortIncident b v) hraw v x
  exact ⟨t, ht, result (sortIncident b v) v x, hr, result_flags_length _ _ _, SortReplay.fold_messages hw hc b v x hcanon,
    SortReplay.fold_messages_output hw hc b v x hcanon⟩

end RAMTape.SortStages

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSitePostBank.lean
section

/-! # The shared bank for sorting and checking the predecessor records -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMBoundary Boundary

/-- Additional post-pass ports for the previous boundary record, sent boundary record, and
unary address width. -/
inductive Extra where | previous | sent | addressWidth deriving DecidableEq
instance : Fintype Extra := derive_fintype% _
/-- Combined bank for the sorting stages and the boundary-record checks. -/
abbrev Port := SortStages.Port ⊕ Extra

/-- Extend a sorting bank with serialized predecessor and sent records and the unary address
width. -/
def bank {w : ℕ} (d : ℕ) (prev sent : RawSlot w) (s : Stacks SortStages.Port) : Stacks Port :=
  Sum.elim s fun
    | .previous => recordBytes prev
    | .sent => recordBytes sent
    | .addressWidth => List.replicate d true

private def row (p : SortRow.Port) : Port := .inl (.inr (.inl (.inl (.inl p))))

/-- Port carrying the serialized block currently being sorted or checked. -/
def blockPort := row .current
/-- Unary word-width port shared by the sorting row and boundary scanner. -/
def widthPort := row .width
/-- Port holding the unary number of slots in the local sorting block. -/
def slotsPort : Port := .inl (.inr (.inr ()))
/-- Port collecting the validity flags produced during sorting. -/
def flagPort := row .flags
/-- Port holding the site address bits for the sorting pass. -/
def addressPort : Port := .inl (.inr (.inl (.inl (.inr .site))))
/-- Port carrying the remaining incident bits to the sorting row’s receive stream. -/
def incidentPort := row .crossReceive
/-- Unary site address width retained for initializing the sorting schedule. -/
def addressWidthPort : Port := .inr .addressWidth
/-- Port containing the serialized incoming predecessor record. -/
def previousPort : Port := .inr .previous
/-- Port containing the serialized record sent at the outgoing boundary. -/
def sentPort : Port := .inr .sent

/-- Connect the final boundary scanner to the sorted block, endpoint records, word width, saved
bits, and slot count. -/
def boundaryPorts : Boundary.Port → Port
  | .block => blockPort
  | .previous => previousPort
  | .sent => sentPort
  | .width => widthPort
  | .widthBack => row .widthBack
  | .saved => row .saved
  | .slots => slotsPort

private def scanTmp := row .lookup

/-- Run the final site-boundary decision and check the flags collected during sorting. -/
def terminal : FiniteRoutine Port := SiteTerminal.routine boundaryPorts addressPort scanTmp flagPort

variable {w h d : ℕ}

/-- Sorting and boundary bank at the initial schedule position, with the full incident tail
available. -/
def initialBank (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :=
  bank d prev sent (SortSchedule.bank (SortStages.data v x tail) (h+d) 0 0)

/-- Sorting and boundary bank at the final schedule position, with the incident tail exhausted. -/
def finalBank (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) :=
  bank d prev sent (SortSchedule.bank (SortStages.data v x []) 0 (h+d) 0)

private theorem boundaryPorts_inj : Function.Injective boundaryPorts := by decide
private theorem flags_disjoint : ∀ j, boundaryPorts j ≠ flagPort := by decide

theorem terminal_count (v : Word d) (prev sent : RawSlot w) (y : SortReplay.State h w)
    (c : ℕ → Stacks Port → ℕ) (extra : ℕ) :
    terminal.body.count c (extra+SiteTerminal.steps d w (2^h) v y.2) (finalBank v prev sent y) =
      (decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id).toNat := by
  have ht := SiteTerminal.count boundaryPorts boundaryPorts_inj addressPort scanTmp flagPort
    (by decide) flags_disjoint prev sent (List.ofFn y.1) v (finalBank v prev sent y) rfl rfl
    (by intro j; cases j <;> first | rfl | simp [boundaryPorts, slotsPort, finalBank, bank,
        SortSchedule.bank, SortStages.data, SortOneStage.data, SortOneStage.bank, Boundary.store,
        SiteTerminal.inputs]) c extra
  simpa only [List.length_ofFn, show finalBank v prev sent y flagPort = y.2 from rfl, terminal] using ht

theorem terminal_total (v : Word d) (prev sent : RawSlot w) (y : SortReplay.State h w)
    (c : ℕ → Stacks Port → Prop) (extra : ℕ) :
    terminal.body.AllStops c (extra+SiteTerminal.steps d w (2^h) v y.2) (finalBank v prev sent y) := by
  have ht := SiteTerminal.total boundaryPorts boundaryPorts_inj addressPort scanTmp flagPort
    (by decide) flags_disjoint prev sent (List.ofFn y.1) v (finalBank v prev sent y) rfl rfl
    (by intro j; cases j <;> first | rfl | simp [boundaryPorts, slotsPort, finalBank, bank,
        SortSchedule.bank, SortStages.data, SortOneStage.data, SortOneStage.bank, Boundary.store,
        SiteTerminal.inputs]) c extra
  simpa only [List.length_ofFn, show finalBank v prev sent y flagPort = y.2 from rfl, terminal] using ht

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSitePostSpec.lean
section

/-!
# Correctness of the physical sort and boundary decisions

For the actual shared sorting fields the checked block determines the
terminal predecessor test. On a passing sorting transcript the physical
last-slot test therefore compares exactly the replayed block with the
edge records. A failed comparator contributes zero regardless of that block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMLayout RAMSort RAMBoundary Boundary

variable {d e w : ℕ}

theorem boundary_decision (hw : 2 ≤ w) {B S : ℕ} (hB : 0 < B)
    (messages : RAMBoundary.Sends S (Word w)) (v : Fin S) (previous sent : RawSlot w)
    (block : Fin B → RawSlot w)
    (hp : (parsedSlot hw previous).record = RAMBoundary.receive messages v)
    (hs : v.val+1 < S → (parsedSlot hw sent).record = RAMBoundary.outgoing messages v)
    (hzero : v.val = 0 → (recordBytes previous).all (!·) = true)
    (hlast : S ≤ v.val+1 → (recordBytes sent).all (!·) = true) :
    decision (decide (0<v.val)) (decide (v.val+1<S)) previous sent (List.ofFn block) = true ↔
      RAMBoundary.checkAt hB messages v (fun i => (parsedSlot hw (block i)).record) := by
  have iff := Boundary.path_count_checkAt_iff hw hB messages v previous sent block hp hs
  dsimp only at iff
  have cnt := Boundary.path_count (decide (0<v.val)) (decide (v.val+1<S)) previous sent (List.ofFn block)
  simp only [List.length_ofFn] at cnt
  rw [cnt, Bool.toNat_eq_one] at iff
  exact ⟨fun h => (iff.mp h).2.1, fun h => iff.mpr ⟨hzero,h,hlast⟩⟩

theorem decision_iff (hw : 2 ≤ w) (hc : 2^d*2^e<2^w) (b : SendArrays d (2^e) w) (v : Word d)
    (x y : SortReplay.State (2+e) w) (prev sent : RawSlot w) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let m := (unpackMessages (parseMessages hw hc b)).memory
    (y.2.all id = true ↔ x.2.all id = true ∧ SortCanonical hw hc b v ∧ RAMSort.checks v ss
      (physicalFieldsEquiv.{0,0} (2+e) d _ m.sortSends) (SortReplay.decoded hw x.1)) →
    (y.2.all id = true → (fun i => (parsedSlot hw (y.1 i)).record) = outputAt m v (SortReplay.decoded hw x.1)) →
    (parsedSlot hw prev).record = RAMBoundary.receive m.lastRecords v →
    (v.val+1 < 2^d → (parsedSlot hw sent).record = RAMBoundary.outgoing m.lastRecords v) →
    (v.val = 0 → (recordBytes prev).all (!·) = true) →
    (2^d ≤ v.val+1 → (recordBytes sent).all (!·) = true) →
    ((decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id) = true ↔
      x.2.all id = true ∧ SortCanonical hw hc b v ∧ MemoryAt m v (SortReplay.decoded hw x.1)) := by
  intro ss m flagSort blockSort hp hs hz hl
  have hb := boundary_decision hw (Nat.two_pow_pos (2+e)) m.lastRecords v prev sent y.1 hp hs hz hl
  rw [Bool.and_eq_true, hb, MemoryAt]
  constructor
  · rintro ⟨hb, hf⟩
    obtain ⟨h₁,h₂,h₃⟩ := flagSort.mp hf
    rw [blockSort hf] at hb
    exact ⟨h₁,h₂,h₃,hb⟩
  · rintro ⟨h₁,h₂,h₃,hb⟩
    have hf := flagSort.mpr ⟨h₁,h₂,h₃⟩
    rw [blockSort hf]
    exact ⟨hb,hf⟩

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAM.lean
section

/-!
# Two-pass assembly of the inputs to the primed coefficient counter

The first pass branches at every internal bit's designated physical cell.
The second pass reads one fixed header or scratch address when needed,
then writes the resulting bit to a separate rectangular input array. The
proof identifies the result, at every parse leaf, with the full primed
coefficient-machine input. No validator is called on any shared bit string.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

/-- Number of input cells in one rectangular pass, with n bits per site in each of two groups
of 2^r sites. -/
abbrev positions (n r : ℕ) := (2 * 2^r) * n

/-- The two rectangular arrays are placed after the auxiliary headers.
The three supplied cut lengths have addresses 0, 1, 2. The histogram
may occupy reserved addresses beyond the bit arrays before `scratchBase`. -/
structure Layout (L : Lengths) (n r H w : ℕ) where
  /-- Universal-machine program whose literal prefix is embedded in every assembled processor
  input. -/
  program : UniversalMachine.Program
  fits : ProcessorInput.Fits program n r H w
  middleFits : L.middleCut ≤ 2^r
  /-- Beginning of the first-pass choice rectangle in external memory. -/
  scratchBase : ℕ
  headersFit : Header.count L ≤ scratchBase
  addressesFit : scratchBase + positions n r + positions n r ≤ 2^w

variable {L : Lengths} {n r H w : ℕ}

namespace Layout

variable (Q : Layout L n r H w)

/-- The loop counters range over row-major cells of the `2R` full tapes. -/
def coordinates :
    (Site r × RowField Q.program n r H w) ≃ Fin (positions n r) :=
  (finProdFinEquiv.prodCongr (rowIndex Q.program Q.fits)).trans finProdFinEquiv

/-- Whether this rectangular position is the designated location that chooses a shared internal
bit. -/
def owns (i : Fin (positions n r)) : Bool := cellOwner L (Q.coordinates.symm i)

/-- Exact equivalence between internal summation indices and branch cells
of the actual flattened first-pass loop. -/
def internalOwner : Internal L r H w ≃ {i : Fin (positions n r) // Q.owns i = true} :=
  (ownerEquiv _ _ Q.middleFits).trans (Q.coordinates.subtypeEquiv (by
    intro c; simp [owns]))

/-- Injective word address of a first-pass scratch cell, obtained by offsetting its rectangular
index from the scratch base. -/
def bitAddress : Fin (positions n r) ↪ Word w :=
  scratchAddress Q.scratchBase (by have := Q.addressesFit; omega)

/-- Injective word address in the second-pass output rectangle immediately following first-pass
scratch. -/
def outputAddress : Fin (positions n r) ↪ Word w :=
  scratchAddress (Q.scratchBase + positions n r) Q.addressesFit

/-- Word address of the specified header field below the scratch rectangle. -/
def readHeader (j : Header L) : Word w :=
  ⟨j.address.val, j.address.isLt.trans_le (Q.headersFit.trans (by have := Q.addressesFit; omega))⟩

/-- Inverse of the chosen-address map for the branch stream. -/
def assignment (bits : Internal L r H w → Bool) : Assignment Q.owns :=
  bits ∘ Q.internalOwner.symm

/-- All admissible branch streams, including those encoding inconsistent
primed messages, are enumerated exactly once. -/
def streamEquiv (bitWord : Bool → Word w) (initial : Memory w) :
    {bs : List Bool // (firstPass Q.owns Q.bitAddress bitWord bs initial).isSome = true} ≃
      (Internal L r H w → Bool) :=
  (admissibleEquiv Q.owns Q.bitAddress bitWord initial).trans
    (Q.internalOwner.symm.arrowCongr (Equiv.refl _))

private def reference (i : Fin (positions n r)) : Ref L r H w :=
  cellRef L (UniversalMachine.programPrefix Q.program).get (Q.coordinates.symm i)

/-- Resolve a literal, header reference or shared internal bit to the immediate word or RAM
address used by the copy pass. -/
def refSource (bitWord : Bool → Word w) : Ref L r H w → CopySource w
  | .literal b => .literal (bitWord b)
  | .header j => .fetch (Q.readHeader j)
  | .shared b => .fetch (Q.bitAddress (Q.internalOwner b).val)

/-- Source of the second-pass copy for this rectangular input position. -/
def source (bitWord : Bool → Word w) (i : Fin (positions n r)) : CopySource w :=
  Q.refSource bitWord (Q.reference i)

private theorem separated (bitWord : Bool → Word w) :
    CopySeparated Q.outputAddress (Q.source bitWord) := by
  intro i j a h
  unfold source at h
  cases hr : Q.reference i with
  | literal b => simp [hr, refSource] at h
  | header k =>
    simp [hr, refSource] at h
    subst a
    intro he
    have hh := congrArg Fin.val he
    change k.address.val = Q.scratchBase + positions n r + j.val at hh
    have := k.address.isLt
    have := Q.headersFit
    omega
  | shared b =>
    simp [hr, refSource] at h
    subst a
    intro he
    have hh := congrArg Fin.val he
    change Q.scratchBase + (Q.internalOwner b).val.val = Q.scratchBase + positions n r + j.val at hh
    have := (Q.internalOwner b).val.isLt
    omega

/-- Store the chosen bits and perform all deterministic copies. -/
def assemble (bitWord : Bool → Word w) (bs : List Bool) (initial : Memory w) : Option (Memory w) :=
  (firstPass Q.owns Q.bitAddress bitWord bs initial).map
    (secondPass Q.outputAddress (Q.source bitWord))

/-- Final RAM after storing the given internal bit assignment at its owners and copying every
processor-input cell. -/
def assembled (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (initial : Memory w) : Memory w :=
  secondPass Q.outputAddress (Q.source bitWord)
    (store Q.bitAddress (bitWord ∘ bitAt (Q.assignment bits)) (owners Q.owns) initial)

theorem assemble_branches (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (initial : Memory w) :
    Q.assemble bitWord (branches (Q.assignment bits)) initial = some (Q.assembled bitWord bits initial) := by
  simp only [assemble, firstPass_branches, Option.map_some, assembled]

private theorem read_ref (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (hdr : Header L → Bool) (initial : Memory w)
    (hi : ∀ j, initial j.address.val = bitWord (hdr j)) (ref : Ref L r H w) :
    CopySource.get (store Q.bitAddress (bitWord ∘ bitAt (Q.assignment bits)) (owners Q.owns) initial)
      (Q.refSource bitWord ref) = bitWord (ref.value hdr bits) := by
  cases ref with
  | literal b => rfl
  | header j =>
    change store _ _ _ initial j.address.val = bitWord (hdr j)
    rw [bitAddress, store_header _ _ _ _ initial (j.address.isLt.trans_le Q.headersFit), hi]
  | shared b =>
    have hb := (Q.internalOwner b).property
    change store _ _ _ initial (Q.bitAddress (Q.internalOwner b).val).val = bitWord (bits b)
    rw [store_at _ _ _ _ ((mem_owners _ _).mpr hb)]
    simp [bitAt, hb, assignment]

/-- After the two passes, the grammar parser can fetch the selected leaf bit
in a single word read. This holds for every internal assignment. -/
theorem assembled_input (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (hdr : Header L → Bool) (initial : Memory w)
    (hi : ∀ j, initial j.address.val = bitWord (hdr j)) (u : Site r) (j : Fin n) :
    Q.assembled bitWord bits initial (Q.outputAddress (finProdFinEquiv (finProdFinEquiv u,j))).val =
      bitWord (input Q.program Q.fits hdr bits u j) := by
  obtain ⟨f,rfl⟩ := (rowIndex Q.program Q.fits).surjective j
  change Q.assembled bitWord bits initial (Q.outputAddress (Q.coordinates (u,f))).val = _
  rw [assembled, secondPass_at _ _ _ (Q.separated bitWord), source, read_ref _ _ _ _ _ hi,
    reference, Equiv.symm_apply_apply, input_at]

/-- Number of calls plus probes of the two passes. The first pass makes at
most one write per cell. The second makes at most one read and one write. -/
theorem twoPass_cost (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (next₁ next₂ : Fin (positions n r) → Word w) (initial : Memory w) :
    let cells := List.finRange (positions n r)
    let f := bitAt (Q.assignment bits)
    let m := store Q.bitAddress (bitWord ∘ f) (owners Q.owns) initial
    RAMBuckets.cost Report.probes (reports Q.owns Q.bitAddress next₁ bitWord f cells) +
      RAMBuckets.cost Report.probes (copyReports Q.outputAddress (Q.source bitWord) next₂ cells m) ≤
      5 * positions n r := by
  dsimp only
  rw [reports_cost, List.length_finRange]
  have h1 := owners_length_le Q.owns
  have h2 := copyReports_cost_le Q.outputAddress (Q.source bitWord) next₂ (List.finRange _)
    (store Q.bitAddress (bitWord ∘ bitAt (Q.assignment bits)) (owners Q.owns) initial)
  rw [List.length_finRange] at h2
  change (List.filter Q.owns (List.finRange (positions n r))).length ≤ _ at h1
  omega

end Layout
end PrimedInputRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMHeaders.lean
section

/-!
# Prescribed headers for the auxiliary RAM

The pair's cut lengths occupy words 0, 1 and 2. After them come the two
fixed-width group index fields, the advice field, and two equal-capacity
exterior fields. Each bit occupies one word. The nominated histogram
follows these fields, and all unused header positions are zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {w : ℕ}

/-- Represent a Boolean header or shared bit by a zero or one RAM word. -/
def encodeBit (w : ℕ) (b : Bool) : Word w := if b then 1 else 0

@[simp] theorem encodeBit_eq_one (hw : 0 < w) (b : Bool) :
    encodeBit w b = 1 ↔ b = true := by
  cases b
  · have h : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
    simp [encodeBit, Fin.ext_iff, Nat.mod_eq_of_lt h]
  · simp [encodeBit]

/-- The left, middle or right cut length stored in the corresponding one of the first three
header words. -/
def cutLength (L : Lengths) (i : Fin 3) : ℕ :=
  if i = 0 then L.leftCut else if i = 1 then L.middleCut else L.rightCut

/-- Lay out the three cut lengths, group indices, advice, exterior bits and nominated histogram
in external memory, padding the unused cells with zero. -/
def headerMemory (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w)) (a : ℕ) : Word w :=
  if h : a < 3 then Fin.ofNat _ (cutLength L ⟨a,h⟩) else
  if h : a < 3 + L.index then encodeBit w (hdr (.group 0 ⟨a-3, by omega⟩)) else
  if h : a < 3 + 2*L.index then encodeBit w (hdr (.group 1 ⟨a-3-L.index, by omega⟩)) else
  if h : a < 3 + 2*L.index + L.advice then
    encodeBit w (hdr (.advice ⟨a-(3+2*L.index), by omega⟩)) else
  let base := 3 + 2*L.index + L.advice
  if h : a < base + L.leftCut then encodeBit w (hdr (.leftCut ⟨a-base, by omega⟩)) else
  if hcut : a < base + L.cutCapacity then 0 else
  if h : a < base + L.cutCapacity + L.rightCut then
    encodeBit w (hdr (.rightCut ⟨a-(base+L.cutCapacity), by omega⟩)) else
  if a < Header.count L then 0 else hist[a-Header.count L]?.getD 0

@[simp] theorem headerMemory_length (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w))
    (j : Fin 3) :
    headerMemory L hdr hist j.val = Fin.ofNat _ (cutLength L j) := by
  simp [headerMemory, j.isLt]

@[simp] theorem headerMemory_bits (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w))
    (j : Header L) : headerMemory L hdr hist j.address.val = encodeBit w (hdr j) := by
  cases j with
  | group g i =>
    have hg : g.val = 0 ∨ g.val = 1 := by have := g.isLt; omega
    rcases hg with hg | hg
    · obtain rfl : g = 0 := Fin.ext hg
      simp [Header.address, headerMemory, i.isLt]
    · obtain rfl : g = 1 := Fin.ext hg
      have hi := i.isLt
      simp only [Header.address, Fin.val_one, headerMemory]
      simp only [Nat.one_mul]
      split_ifs <;> first | rfl | omega | (congr 4; omega)
  | advice i =>
    have hi := i.isLt
    simp only [Header.address, headerMemory]
    simp only [Nat.add_sub_cancel_left]
    split_ifs <;> first | rfl | omega
  | leftCut i =>
    have hi := i.isLt
    simp only [Header.address, headerMemory]
    simp only [Nat.add_sub_cancel_left]
    split_ifs <;> first | rfl | omega
  | rightCut i =>
    have hi := i.isLt
    have hc := L.leftFit
    simp only [Header.address, headerMemory]
    simp only [Nat.add_sub_cancel_left]
    split_ifs <;> first | rfl | omega

/-- Read the supplied word for one histogram entry, or zero if it lies beyond the end. -/
theorem headerMemory_hist (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w)) (j : ℕ) :
    headerMemory L hdr hist (Header.count L+j) = hist[j]?.getD 0 := by
  have := L.leftFit
  have := L.rightFit
  unfold headerMemory Header.count
  dsimp only
  split_ifs <;> first | omega | simp

variable {L : Lengths} {n r H : ℕ}

namespace Layout

/-- The stream obtained from the inverse path-counting equivalence consists
of exactly the bits consumed by the first pass, in physical order. -/
theorem streamEquiv_symm (Q : Layout L n r H w) (bitWord : Bool → Word w) (initial : Memory w)
    (bits : Internal L r H w → Bool) :
    ((Q.streamEquiv bitWord initial).symm bits).val = branches (Q.assignment bits) := rfl

/-- A parser can read each output bit directly from RAM following any admissible
first-pass branch sequence. The three cut lengths and the actual bit-valued
words in the initialization are fixed by the header format above. -/
theorem assemble_stream (Q : Layout L n r H w) (hdr : Header L → Bool) (hist : List (Word w))
    (bs : {bs : List Bool //
      (firstPass Q.owns Q.bitAddress (encodeBit w) bs (headerMemory L hdr hist)).isSome = true}) :
    let init := headerMemory L hdr hist
    let bits := Q.streamEquiv (encodeBit w) init bs
    ∃ final, Q.assemble (encodeBit w) bs.val init = some final ∧
      ∀ u : Site r, ∀ j : Fin n,
        final (Q.outputAddress (finProdFinEquiv (finProdFinEquiv u,j))).val =
          encodeBit w (input Q.program Q.fits hdr bits u j) := by
  let init := headerMemory L hdr hist
  let bits := Q.streamEquiv (encodeBit w) init bs
  have hb : branches (Q.assignment bits) = bs.val :=
    congrArg Subtype.val ((Q.streamEquiv (encodeBit w) init).symm_apply_apply bs)
  refine ⟨Q.assembled (encodeBit w) bits init, ?_, ?_⟩
  · rw [← hb]
    exact Q.assemble_branches ..
  · exact Q.assembled_input _ _ _ _ (fun j ↦ headerMemory_bits L hdr hist j)

end Layout
end PrimedInputRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMDispatch.lean
section

/-!
# Arithmetic dispatch for each position in the pair counter

The two passes of Section 11 enumerate the rectangular input positions in
row-major order. Division and remainder identify the group, site, and tape
offset. Comparisons with the public field boundaries decide whether the bit
is literal, comes from a header word, or must be read at a designated
scratch address. The same computation marks the first-pass branch sites.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM RAMLayout RAMSerialization

/-- Raw addresses precede conversion to the bounded address word. -/
inductive RawCopy where
  | literal (value : Bool)
  | fetch (address : ℕ)

/-- The group, site and tape bit designate a row-major scratch word. -/
def rectangleAddress (base n r g v j : ℕ) : ℕ :=
  base + (2 ^ r * g + v) * n + j

private abbrev Decision := RawCopy × Bool

private def zero : Decision := (.literal false, false)

/-- Decide which of the header and path bits to fetch. The middle cut
always resides in the outgoing cut slot of group zero. -/
def dispatchHeader (L : Lengths) (base n r P g v j : ℕ) : Decision :=
  let middle := RawCopy.fetch (rectangleAddress base n r 0 v (P + r + 3))
  match j with
  | 0 => if v < L.index then (.fetch (3 + g * L.index + v), false) else zero
  | 1 => if v < L.advice then (.fetch (3 + 2 * L.index + v), false) else zero
  | 2 =>
    if g = 0 then
      if v < L.leftCut then (.fetch (3 + 2 * L.index + L.advice + v), false) else zero
    else if v < L.middleCut then (middle, false) else zero
  | _ =>
    if g = 0 then
      if v < L.middleCut then (middle, true) else zero
    else if v < L.rightCut then (.fetch (3 + 2 * L.index + L.advice + L.cutCapacity + v), false)
    else zero

/-- Resolve the transcript part of the row. No parsing is applied to
the data at the designated location. -/
def dispatchPort (base n r H w P g v k : ℕ) : Decision × ℕ :=
  let sender := rawSource r H w v k
  match sender.1 with
  | none => (zero, sender.2 + 1)
  | some (u, t) =>
    ((.fetch (rectangleAddress base n r g u (P + r + 4 + t)), decide (u = v ∧ t = k)),
      sender.2 + 14)

/-- Dispatch within one row. The prefix is a private public-data array, and
the field lengths and widths are public registers. Charges cover boundary
arithmetic, comparisons, branching, and the calculation of the result. -/
def dispatchRow (L : Lengths) (n r H w base P : ℕ) (prefixAt : ℕ → Bool) (g v j : ℕ) :
    Decision × ℕ :=
  if j < P then ((.literal (prefixAt j), false), 3)
  else if j < P + r then ((.literal (v.testBit (j - P)), false), 8)
  else if j < P + r + 4 then (dispatchHeader L base n r P g v (j - (P + r)), 26)
  else if j < P + r + 4 + width r H w then
    let result := dispatchPort base n r H w P g v (j - (P + r + 4))
    (result.1, result.2 + 12)
  else (zero, 12)

/-- Scalar program, with group, site and within-row bit extracted from the
enumeration counter. The four quotient/remainder operations and the shift
constructing `2^r` cost five word steps. -/
def dispatch (L : Lengths) (n r H w base P : ℕ) (prefixAt : ℕ → Bool) (i : ℕ) :
    Decision × ℕ :=
  let row := i / n
  let result := dispatchRow L n r H w base P prefixAt (row / 2 ^ r) (row % 2 ^ r) (i % n)
  (result.1, result.2 + 5)

theorem dispatch_work (L : Lengths) (n r H w base P : ℕ) (prefixAt : ℕ → Bool) (i : ℕ) :
    (dispatch L n r H w base P prefixAt i).2 ≤ 6 * r + 63 := by
  simp only [dispatch, dispatchRow]
  split_ifs <;> try omega
  rename_i hj
  have h := rawSource_work r H w (i / n % 2 ^ r) (i % n - (P + r + 4))
  simp only [dispatchPort]
  split <;> omega

variable {L : Lengths} {n r H w : ℕ}

namespace Layout

variable (Q : Layout L n r H w)

private abbrev P := (UniversalMachine.programPrefix Q.program).length

/-- The prefix table is indexed in private storage and padded by zero. -/
def prefixAt (j : ℕ) : Bool := (UniversalMachine.programPrefix Q.program)[j]?.getD false

private def rawRef : Ref L r H w → RawCopy
  | .literal b => .literal b
  | .header j => .fetch j.address.val
  | .shared b => .fetch (Q.bitAddress (Q.internalOwner b).val).val

private theorem middle_raw (v : Fin L.middleCut) :
    Q.rawRef (.shared (.inl v)) =
      .fetch (rectangleAddress Q.scratchBase n r 0 v.val (Q.P + r + 3)) := by
  unfold rawRef
  apply congrArg RawCopy.fetch
  change Q.scratchBase + (Q.P + (r + 3) + n * (v.val + 2 ^ r * 0)) = _
  simp [rectangleAddress, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem port_raw (g : Fin 2) (p : SharedBit r H w) :
    Q.rawRef (.shared (.inr (g, p))) = .fetch (rectangleAddress Q.scratchBase n r g.val p.val.1.val
      (Q.P + r + 4 + (offset r H w p.val.2).val)) := by
  unfold rawRef
  apply congrArg RawCopy.fetch
  change Q.scratchBase + (Q.P + (r + (4 + (offset r H w p.val.2).val)) +
    n * (p.val.1.val + 2 ^ r * g.val)) = _
  simp [rectangleAddress, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem dispatchHeader_eq (g : Fin 2) (v : Fin (2 ^ r)) (j : Fin 4) :
    dispatchHeader L Q.scratchBase n r Q.P g.val v.val j.val =
      (Q.rawRef (headerRef L g v j), decide (j = 3 ∧ g = 0 ∧ v.val < L.middleCut)) := by
  fin_cases j <;> fin_cases g <;>
    simp [dispatchHeader, headerRef, zero] <;>
    split_ifs <;> (try simp only [middle_raw]) <;> simp_all [rawRef, Header.address, rectangleAddress]

private theorem dispatchPort_eq (g : Fin 2) (v : Fin (2 ^ r)) (p : Slot r H w) :
    (dispatchPort Q.scratchBase n r H w Q.P g.val v.val (offset r H w p).val).1 =
      (Q.rawRef (cellRef L (UniversalMachine.programPrefix Q.program).get
        ((g,v), (.inr (.inr (.inr (.inl p))) : RowField Q.program n r H w))), decide (IsSend (v,p))) := by
  simp only [cellRef]
  split
  · rename_i hs
    have hd : ¬ IsSend (v, p) := by
      intro h
      have he := (sourcePort_eq_self_iff _).mpr ((designated_iff _).mpr h)
      rw [sourcePort_eq_source, hs] at he
      contradiction
    simp [dispatchPort, rawSource_offset, sourcePort_eq_source, hs, zero, rawRef, hd]
  · rename_i y hs
    simp only [dispatchPort, rawSource_offset, sourcePort_eq_source, hs, Option.map_some]
    rw [port_raw]
    have he : y.1.val = v.val ∧ (offset r H w y.2).val = (offset r H w p).val ↔ IsSend (v, p) := by
      rw [← designated_iff, ← sourcePort_eq_self_iff, sourcePort_eq_source, hs, Option.some.injEq]
      constructor
      · rintro ⟨ha,hb⟩
        exact Prod.ext (Fin.ext ha) ((offset r H w).injective (Fin.ext hb))
      · rintro rfl
        exact ⟨rfl, rfl⟩
    rw [decide_eq_decide.mpr he]

private theorem testBit_wordBits (v : Word r) (a : Fin r) : v.val.testBit a.val = wordBits r v a := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (v.val / 2 ^ a.val % 2 = 1) = (finFunctionFinEquiv.symm v a == 1)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]
  rfl

private theorem dispatchRow_eq (g : Fin 2) (v : Fin (2 ^ r)) (f : RowField Q.program n r H w) :
    (dispatchRow L n r H w Q.scratchBase Q.P Q.prefixAt g.val v.val (rowIndex Q.program Q.fits f).val).1 =
      (Q.rawRef (cellRef L (UniversalMachine.programPrefix Q.program).get ((g,v), f)),
        cellOwner L ((g,v), f)) := by
  rcases f with p | (a | (t | (port | pad)))
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ p.val).1 = (.literal _, false)
    have hp : p.val < Q.P := p.isLt
    simp [dispatchRow, hp, prefixAt]
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + a.val)).1 = (.literal (wordBits r v a), false)
    have ha := a.isLt
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      testBit_wordBits]
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + (r + t.val))).1 = _
    have ht := t.isLt
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [show Q.P + (r + t.val) - (Q.P + r) = t.val by omega]
    exact Q.dispatchHeader_eq g v t
  · let k := (offset r H w port).val
    change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + (r + (4 + k)))).1 = _
    have hk : k < width r H w := (offset r H w port).isLt
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    rw [show Q.P + (r + (4 + k)) - (Q.P + r + 4) = k by omega]
    exact Q.dispatchPort_eq g v port
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + (r + (4 + (width r H w + pad.val))))).1 = zero
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

private theorem dispatch_coordinates (g : Fin 2) (v : Fin (2 ^ r)) (f : RowField Q.program n r H w) :
    (PrimedInputRAM.dispatch L n r H w Q.scratchBase Q.P Q.prefixAt (Q.coordinates ((g,v), f)).val).1 =
      (Q.rawRef (cellRef L (UniversalMachine.programPrefix Q.program).get ((g,v), f)),
        cellOwner L ((g,v), f)) := by
  let j := (rowIndex Q.program Q.fits f).val
  have hj : j < n := (rowIndex Q.program Q.fits f).isLt
  let row := v.val + 2 ^ r * g.val
  have hq : (Q.coordinates ((g,v), f)).val = j + n * row := rfl
  have hrow : (j + n * row) / n = row := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hbit : (j + n * row) % n = j := by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hg : row / 2 ^ r = g.val := by
    rw [show row = v.val + 2 ^ r * g.val by rfl, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r),
      Nat.div_eq_of_lt v.isLt, Nat.zero_add]
  have hv : row % 2 ^ r = v.val := by simp [row, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
  simp only [PrimedInputRAM.dispatch, hq, hrow, hbit, hg, hv]
  exact Q.dispatchRow_eq g v f

/-- Every header or scratch address returned by the natural-number
calculation fits the physical address word before the conversion. -/
theorem dispatch_fetch_lt (i : Fin (positions n r)) {a : ℕ}
    (ha : (PrimedInputRAM.dispatch L n r H w Q.scratchBase
      (UniversalMachine.programPrefix Q.program).length Q.prefixAt i.val).1.1 = .fetch a) : a < 2 ^ w := by
  obtain ⟨⟨⟨g,v⟩, f⟩, rfl⟩ := Q.coordinates.surjective i
  rw [Q.dispatch_coordinates g v f] at ha
  cases hr : cellRef L (UniversalMachine.programPrefix Q.program).get ((g,v), f) with
  | literal b => simp [hr, rawRef] at ha
  | header j =>
    simp [hr, rawRef] at ha
    exact ha ▸ (Q.readHeader j).isLt
  | shared b =>
    simp [hr, rawRef] at ha
    exact ha ▸ (Q.bitAddress (Q.internalOwner b).val).isLt

/-- Convert the arithmetic result into the actual source instruction of a
bounded-word burst RAM. At every valid position the fetch address fits. -/
def compileCopy (bitWord : Bool → Word w) : RawCopy → CopySource w
  | .literal b => .literal (bitWord b)
  | .fetch a => .fetch (Fin.ofNat (2 ^ w) a)

private theorem compile_rawRef (bitWord : Bool → Word w) (ref : Ref L r H w) :
    compileCopy bitWord (Q.rawRef ref) = Q.refSource bitWord ref := by
  cases ref with
  | literal b => rfl
  | header j =>
    apply congrArg CopySource.fetch
    exact Fin.ext (Nat.mod_eq_of_lt (Q.readHeader j).isLt)
  | shared b =>
    apply congrArg CopySource.fetch
    exact Fin.ext (Nat.mod_eq_of_lt (Q.bitAddress (Q.internalOwner b).val).isLt)

/-- Both instructions needed by the two loops at this flattened position. -/
def dispatch (bitWord : Bool → Word w) (i : Fin (positions n r)) : CopySource w × Bool :=
  let d := PrimedInputRAM.dispatch L n r H w Q.scratchBase Q.P Q.prefixAt i.val
  (compileCopy bitWord d.1.1, d.1.2)

/-- The scalar dispatcher recovers both the second-pass copy source and
the first-pass owner decision at every position. -/
theorem dispatch_eq (bitWord : Bool → Word w) (i : Fin (positions n r)) :
    Q.dispatch bitWord i = (Q.source bitWord i, Q.owns i) := by
  obtain ⟨⟨⟨g,v⟩, f⟩, rfl⟩ := Q.coordinates.surjective i
  change (compileCopy bitWord (PrimedInputRAM.dispatch _ _ _ _ _ _ _ _ _).1.1, _) =
    (Q.refSource bitWord (cellRef L (UniversalMachine.programPrefix Q.program).get
      (Q.coordinates.symm (Q.coordinates ((g,v),f)))),
      cellOwner L (Q.coordinates.symm (Q.coordinates ((g,v),f))))
  rw [Equiv.symm_apply_apply, Q.dispatch_coordinates g v f, Q.compile_rawRef]

end Layout
end PrimedInputRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMOpcodes.lean
section

/-!
# Fixed word code for the two input passes

The persistent cursor ranges first over the chosen-bit rectangle, then over
the assembled-input rectangle. A common dispatch computes the bit's source
and its owner flag. The port arithmetic routine supplies the sender site and
within-port offset. All other field handling, including the three supplied
cut lengths, is given by the explicit word instructions below.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Opcodes

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

/-- Structured word code for the primed input passes, with 48 private registers and 16 public
words. -/
abbrev Code := PrimedInputRAM.Flow 48 16
/-- Index of a private register in the primed input dispatcher. -/
abbrev Reg := Fin 48
/-- Index of a public parameter word of the primed input dispatcher. -/
abbrev Pub := Fin 16

/-- Code for a single arithmetic or word-memory instruction. -/
def line (op : Op 48 16) : Code := .line op

/-- Load a two-bit literal into the destination register. -/
def set (dst : Reg) (value : Word 2) := line (.constant dst value)
/-- Load the indexed public word into a private register. -/
def load (dst : Reg) (j : Pub) := line (.publicWord dst j)
/-- Apply a binary word operation to two registers and store its result in the destination
register. -/
def bin (op : BinaryOp) (dst x y : Reg) := line (.binary op dst x y)
/-- Copy a word by adding the source to register 0, which the parameter loader initializes to
zero. -/
def copy (dst src : Reg) := bin .add dst src 0
/-- Read an external word at the address held in a register into the destination register. -/
def read (dst addr : Reg) := line (.read dst addr)
/-- Write the source register's word to the external address held in the address register. -/
def write (addr src : Reg) := line (.write addr src)

/-- Straight sequence of instructions or structured blocks. -/
def sequence (first : Code) (rest : List Code) : Code := rest.foldl Flow.seq first

/-- Constants, public geometry, persistent cursor, and the pair-specific
cut lengths supplied by the three external header words. -/
def parameterTail : List (Op 48 16) :=
  [.constant 1 1, .constant 2 2, .constant 3 3, .stateWord 4, .publicWord 5 0,
    .publicWord 6 1, .publicWord 7 2, .publicWord 8 3, .publicWord 9 4, .publicWord 10 5,
    .publicWord 11 6, .publicWord 12 7, .publicWord 13 8, .publicWord 14 9, .publicWord 15 10,
    .publicWord 16 11, .publicWord 17 12, .read 18 0, .read 19 1, .read 20 2]

/-- Initialize the constants, load the persistent cursor and public layout words, then read the
three cut lengths from external memory. -/
def loadParameters : Code := parameterTail.foldl (fun a op ↦ .seq a (.line op)) (set 0 0)

/-- Registers 21 through 24 hold the flat index, group, site and within-row
offset. Register 29 is the next persistent cursor and 30 is the output
address of the current pass. -/
def unpackCursor : Code := sequence (bin .mod 21 4 5)
  [bin .div 31 21 6, bin .div 22 31 7, bin .mod 23 31 7, bin .mod 24 21 6,
    bin .add 29 4 1, bin .add 30 11 4]

/-- Result registers are 26 (address or bit), 27 (fetch flag), 28 (owner
flag). Writing all three on each branch also covers a missing or padded bit. -/
def literalZero : Code := sequence (set 26 0) [set 27 0, set 28 0]

/-- Extract the indicated bit by shifting and masking, then mark the result as a literal
without a first-pass choice. -/
def literalBit (src amount : Reg) : Code := sequence (bin .shiftRight 26 src amount)
  [bin .bitAnd 26 26 1, set 27 0, set 28 0]

/-- Run the supplied address computation and flag the result as a memory fetch, recording
whether this cell owns a first-pass choice. -/
def fetched (addressCode : Code) (own : Bool) : Code :=
  sequence addressCode [set 27 1, set 28 (if own then 1 else 0)]

/-- Fetch the index bit of this very group, with zero beyond the supplied
fixed length. Header bit arrays start immediately after the length words. -/
def indexField : Code := .ifLt 23 14
  (fetched (sequence (bin .mul 26 22 14) [bin .add 26 26 23, bin .add 26 26 3]) false)
  literalZero

/-- Compute the fixed base `3 + 2*indexLength` of the advice array. -/
def adviceBase : Code := sequence (bin .mul 26 2 14) [bin .add 26 26 3]

/-- Resolve the site's advice bit to its header address within the supplied advice length, and
to a literal zero beyond it. -/
def adviceField : Code := .ifLt 23 15
  (fetched (sequence adviceBase [bin .add 26 26 23]) false) literalZero

/-- Resolve an incoming outer cut bit using the left cut length and its header offset
immediately after the advice. -/
def leftField : Code := .ifLt 23 18
  (fetched (sequence adviceBase [bin .add 26 26 15, bin .add 26 26 23]) false) literalZero

/-- Resolve an outgoing outer cut bit using the right cut length and its header offset beyond
the reserved left cut array. -/
def rightField : Code := .ifLt 23 20
  (fetched (sequence adviceBase [bin .add 26 26 15, bin .add 26 26 16, bin .add 26 26 23]) false)
  literalZero

/-- A middle cut bit is read from the first group's outgoing slot. -/
def middleField (own : Bool) : Code := .ifLt 23 19
  (fetched (sequence (bin .mul 26 23 6)
    [bin .add 26 26 11, bin .add 26 26 12, bin .add 26 26 8, bin .add 26 26 3]) own)
  literalZero

/-- Dispatch the four one-bit fields using their offset in register 25. -/
def headerFields : Code :=
  .ifEq 25 0 indexField (.ifEq 25 1 adviceField
    (.ifEq 25 2 (.ifEq 22 0 leftField (middleField false)) (.ifEq 22 0 (middleField true) rightField)))

/-- Translate a raw transcript sender into its chosen-bit scratch address.
The port routine sets registers 32 (present), 33 (sender), 34 (offset). -/
def portResult : Code := .ifEq 32 0 literalZero
  (sequence (bin .mul 26 22 7) [bin .add 26 26 33, bin .mul 26 26 6, bin .add 26 26 11,
    bin .add 26 26 12, bin .add 26 26 8, bin .add 26 26 3, bin .add 26 26 1, bin .add 26 26 34,
    set 27 1, .ifEq 23 33 (.ifEq 25 34 (set 28 1) (set 28 0)) (set 28 0)])

/-- Extract the address bit or identify one of the fixed-width header/port
intervals by comparisons against their exclusive ends. Register 35 holds
a temporary boundary; the port block can reuse it after entering. -/
def dispatch (port : Code) : Code := .ifLt 24 12 (literalBit 17 24)
  (sequence (bin .add 35 12 8) [
    .ifLt 24 35 (sequence (bin .sub 25 24 12) [literalBit 23 25])
      (sequence (bin .sub 25 24 35) [bin .add 35 35 3, bin .add 35 35 1,
        .ifLt 24 35 headerFields
          (sequence (bin .sub 25 24 35) [bin .add 35 35 13,
            .ifLt 24 35 (sequence port [portResult]) literalZero])])])

/-- A designated cell has two different paths even if the stored value
already equals the chosen value. A nondesignated cell takes only the
deterministic skip. Second-pass cells always write one output word. -/
def act : Code := .ifLt 4 5
  (.ifEq 28 1 (.branch (write 30 1) (write 30 0)) (set 28 0))
  (.ifEq 27 1 (sequence (read 26 26) [write 30 26]) (write 30 26))

/-- Fixed body of a data call. Its exit register is 29. The terminal cursor
may enter the next phase of the auxiliary machine. -/
def dataCall (port : Code) : Code := sequence loadParameters [unpackCursor, dispatch port, act]

/-- A physical opcode table with constant instruction count across lengths
when the port block is fixed. -/
def table (port : Code) := (dataCall port).template (some 29)

/-- The template executes the control graph with the true burst interpreter
for every raw memory and branch stream. -/
theorem table_executes (port : Code) {w : ℕ} (pub : Pub → Word w) (state : Word w)
    (mem : Memory w) (bits : List Bool) (fuel : ℕ) :
    let cmd := dataCall port
    let M := (table port).instantiate w pub
    execute M.program fuel (M.program.start state) mem bits =
      Flow.run cmd pub state
        (fun left rs mem' bs => execute M.program left ⟨cmd.exitPC,state,rs,fun _ => 0⟩ mem' bs)
        fuel cmd.entry (fun _ => 0) mem bits :=
  Flow.template_executes (dataCall port) (some 29) pub state mem bits fuel

end PrimedInputRAM.Opcodes

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SmallPrime.lean
section

/-!
# A small characteristic preserving a nonzero integer minor

Section 8.2 of *VP and VNP differ over every field* needs a prime avoiding a
nonzero integer determinant. If the determinant has absolute value at most
`2 ^ B`, the prime may be taken at most `2 * (B + 2) ^ 2`. The elementary
estimate for the least common multiple of the first `n` integers gives this
polynomial bound directly.
-/

namespace OAI
namespace Computability
namespace VPVNP

/-- A positive integer of at most `B + 1` binary digits has a nondividing
prime bounded quadratically in `B`. -/
theorem exists_small_prime_not_dvd {D B : ℕ} (hD : D ≠ 0) (hB : D ≤ 2 ^ B) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * (B + 2) ^ 2 ∧ ¬ p ∣ D := by
  let n := 2 * (B + 2) ^ 2
  let k := 2 * (B + 2)
  have hn : n ≠ 0 := by dsimp [n]; positivity
  have hsize : n + 1 ≤ 2 ^ k := Nat.two_mul_sq_add_one_le_two_pow_two_mul _
  by_contra! hall
  have hlcm : Nat.lcmUpto n ∣ D ^ k := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n) (pow_ne_zero _ hD)).mp
    intro p hp
    rw [Nat.factorization_lcmUpto n hp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hpn : p ≤ n
    · have he : p.log n ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <|
        (Nat.pow_le_pow_left hp.two_le _).trans ((Nat.pow_log_le_self p hn).trans (by omega))
      have hpos := hp.factorization_pos_of_dvd hD (hall p hp hpn)
      exact he.trans (Nat.le_mul_of_pos_right _ hpos)
    · simp [Nat.log_of_lt (by omega : n < p)]
  have hbound : 2 ^ n ≤ 2 ^ (k + B * k) := calc
    2 ^ n ≤ (n + 1) * Nat.lcmUpto n := Chebyshev.two_pow_le_mul_lcmUpto n
    _ ≤ 2 ^ k * (2 ^ B) ^ k := Nat.mul_le_mul hsize
      ((Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hD)) hlcm).trans (Nat.pow_le_pow_left hB _))
    _ = _ := by rw [pow_add, pow_mul (2 : ℕ) B k]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbound
  dsimp [n, k] at this
  nlinarith

/-- The integer minor stays nonzero modulo a prime with the same bound. -/
theorem exists_small_prime_not_dvd_int {D : ℤ} {B : ℕ} (hD : D ≠ 0) (hB : D.natAbs ≤ 2 ^ B) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * (B + 2) ^ 2 ∧ ¬ (p : ℤ) ∣ D := by
  obtain ⟨p, hp, hbound, hn⟩ := exists_small_prime_not_dvd (Int.natAbs_ne_zero.mpr hD) hB
  exact ⟨p, hp, hbound, fun h ↦ hn (by simpa using (Int.natAbs_dvd_natAbs.mpr h))⟩

end VPVNP
end Computability
end OAI

end
