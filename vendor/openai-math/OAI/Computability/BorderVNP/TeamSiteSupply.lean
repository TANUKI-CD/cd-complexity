-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalResidueRAM
import OAI.Computability.BorderVNP.TeamSiteEndpointHalt
import OAI.Computability.BorderVNP.TeamBurstCallbackReplay
import OAI.Computability.BorderVNP.TransmissionISA
import OAI.Computability.BorderVNP.TeamSiteSupplyGuard

-- OAI/Computability/BorderVNP/TeamSiteConsistencyHandoff.lean
section

/-! # Gluing the physically shared handoff fields across all real sites

An internal sender and its successor inspect the identical raw bits in the actual wire
assignment. Canonical frame encoding is injective, so the decoded incoming control and
clock are the preceding outgoing control and clock. The final halt is checked locally and
adds no wire variable. All these checks also apply to a valid zero-weight path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamContraction.Wires TeamTapeHandoff
open BurstRAM (Word)
open TeamSite.Endpoint (closeMode)

variable {r k w : ℕ}

/-- The internal array consists of the non-final real processor outputs in index order. -/
def internalFrames (out : Fin r → Frame w k) (i : Fin (r-1)) : Frame w k :=
  out ⟨i.val,by have := i.isLt; omega⟩

/-- Register-link readout at the incoming and outgoing checks of the actual processors,
with the program's public first frame taking the place of a missing predecessor. -/
structure FrameChecks (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (input out : Fin r → Frame w k) : Prop where
  /-- Public first-processor state. -/
  initial : ∀ j, j.val = 0 → input j = first
  /-- Decoded canonical predecessor at each real internal boundary. -/
  received : ∀ j, 0 < j.val → (input j).bits = frameInput raw true j
  /-- Actual transmitted canonical output at each real internal boundary. -/
  sent : ∀ j, j.val+1 < r → (out j).bits = frameInput raw false j

/-- The real finish table returns its successful label exactly for a correct frame.
This includes `sg = none`: the validity check precedes the signed zero contribution. -/
theorem finishLabel_done_iff {p a pub m g : ℕ} {P : TeamOpcode.Program p k pub a} {Q : Type}
    (sg : Option Bool) (live : Option (Fin p)) (last : Bool) (regs : Fin k → Word w)
    (elapsed : Word w) (candidate : List Bool) :
    TeamSite.Endpoint.finishLabel sg (TeamSite.Endpoint.valid (closeMode live) last regs elapsed candidate) =
      (TeamSite.Endpoint.Label.done sg : TeamSite.Endpoint.Label P Q m g) ↔
      if last then live = none else (TeamLocalClock.Finish.frame (closeMode live) regs elapsed).bits = candidate := by
  cases last with
  | false =>
    by_cases h : (TeamLocalClock.Finish.frame (closeMode live) regs elapsed).bits = candidate <;>
      simp [TeamSite.Endpoint.finishLabel,TeamSite.Endpoint.valid,h]
  | true =>
    cases live <;> simp [TeamSite.Endpoint.finishLabel,TeamSite.Endpoint.valid,closeMode,TeamLocalClock.Finish.Mode.halted]

/-- Raw slot agreement forces exact equality of the two neighboring typed frames. -/
theorem FrameChecks.adjacent {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) (i j : Fin r) (h : j.val = i.val+1) : input j = out i := by
  have hi := i.isLt
  have hj := j.isLt
  let b : Fin (r-1) := ⟨i.val,by omega⟩
  have ei : i = ⟨b.val,by have := b.isLt; omega⟩ := rfl
  have ej : j = ⟨b.val+1,by have := b.isLt; omega⟩ := Fin.ext h
  have same := adjacent_frame b
  rw [← ei,← ej] at same
  apply Frame.bits_injective
  rw [checks.received _ (by omega),checks.sent _ (by omega),frameInput,frameInput,same]

/-- Internal output bits uniquely determine every actual raw frame wire, even when the
first processor also happens to be the final processor. -/
theorem FrameChecks.assignment {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) : raw = frameAssignment (internalFrames out) := by
  funext i
  apply List.ofFn_injective
  rw [frameAssignment_bits]
  let j : Fin r := ⟨i.val,by have := i.isLt; omega⟩
  have hj : j.val+1 < r := by have := i.isLt; dsimp [j]; omega
  have he := checks.sent j hj
  simpa [frameInput,frameIndex,j,internalFrames,show i.val+1 < r from hj] using he.symm

private theorem chain_indices (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (r : ℕ) (first : Frame w k) (input out : Fin r → Frame w k) (chunks : Fin r → List (TeamRAM.Event w))
    (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val=i.val+1 → input j = out i)
    (step : ∀ j, nextFrame P limit (input j) (chunks j) = some (out j)) :
    Chain P limit first (List.ofFn chunks) (List.ofFn out) := by
  induction r generalizing first with
  | zero => simp [Chain]
  | succ r ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    refine ⟨(head 0 rfl ▸ step 0),?_⟩
    apply ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => chunks j.succ)
    · intro j h; apply adj 0 j.succ; simp [h]
    · intro i j h; apply adj i.succ j.succ; simp [h]
    · intro j; exact step j.succ

/-- Canonical physical predecessor decoding and sender equality join the local transition
tables to the original sequential register chain, without a further link assumption. -/
theorem FrameChecks.chain {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (chunks : Fin r → List (TeamRAM.Event w))
    (step : ∀ j, nextFrame P limit (input j) (chunks j) = some (out j)) :
    Chain P limit first (List.ofFn chunks) (List.ofFn out) :=
  chain_indices P limit r first input out chunks checks.initial checks.adjacent step

/-- A native sequential chain and any locally validated physical chain yield the same
complete frame list and the same canonical interior register-link bits. -/
theorem FrameChecks.native_frames {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (chunks : Fin r → List (TeamRAM.Event w)) (frames : Fin r → Frame w k)
    (native : Chain P limit first (List.ofFn chunks) (List.ofFn frames))
    (step : ∀ j, nextFrame P limit (input j) (chunks j) = some (out j)) :
    out = frames ∧ raw = frameAssignment (internalFrames frames) := by
  have he := List.ofFn_injective (chain_unique P limit (checks.chain P limit chunks step) native)
  exact ⟨he, he ▸ checks.assignment⟩

/-- Input to site zero is public; later sites receive the exact preceding native output. -/
def predecessor (first : Frame w k) (out : Fin r → Frame w k) (j : Fin r) : Frame w k :=
  if h : 0 < j.val then out ⟨j.val-1,by have := j.isLt; omega⟩ else first

/-- Conversely, the native frames fill the true handoff wires once and pass the receiver
and sender tests at every endpoint. -/
theorem native_frame_checks (first : Frame w k) (out : Fin r → Frame w k) :
    FrameChecks (frameAssignment (internalFrames out)) first (predecessor first out) out := by
  constructor
  · intro j h; simp [predecessor,h]
  · intro j h; simp [predecessor,frameInput,frameIndex,h,frameAssignment_bits,internalFrames]
  · intro j h; simp [frameInput,frameIndex,h,frameAssignment_bits,internalFrames]

private theorem indexed_step (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (r : ℕ) (first : Frame w k) (input out : Fin r → Frame w k) (chunks : Fin r → List (TeamRAM.Event w))
    (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val=i.val+1 → input j = out i)
    (chain : Chain P limit first (List.ofFn chunks) (List.ofFn out)) :
    ∀ j, nextFrame P limit (input j) (chunks j) = some (out j) := by
  induction r generalizing first with
  | zero => intro j; exact j.elim0
  | succ r ih =>
    rw [List.ofFn_succ,List.ofFn_succ] at chain
    refine Fin.cases (head 0 rfl ▸ chain.1) ?_
    apply ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => chunks j.succ) _ _ chain.2
    · intro j h; apply adj 0 j.succ; simp [h]
    · intro i j h; apply adj i.succ j.succ; simp [h]

/-- Each physical owner's predecessor in the canonical native assignment realizes exactly
the next-frame equation of the global native register chain. -/
theorem native_step (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (first : Frame w k) (out : Fin r → Frame w k) (chunks : Fin r → List (TeamRAM.Event w))
    (chain : Chain P limit first (List.ofFn chunks) (List.ofFn out)) (j : Fin r) :
    nextFrame P limit (predecessor first out j) (chunks j) = some (out j) :=
  let checks := native_frame_checks first out
  indexed_step P limit r first _ out chunks checks.initial checks.adjacent chain j

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTraversal.lean
section

/-! # Reading arbitrary proposed register links in physical processor order

Only the public initial frame is known in advance. For a tuple of locally accepted
physical leaves, the first sender checks a canonical output word, and the next
receiver sees exactly that word. Induction gives a decoded frame at every site
without imposing canonicality on the externally supplied assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency

variable {r k w : ℕ} {A : Type*}

/-- The first site uses the public frame, all others see its predecessor's exact bits. -/
def Reads (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k) (j : Fin r) (f : Frame w k) : Prop :=
  if j.val = 0 then f = first else f.bits = frameInput raw true j

/-- A nonfinal sender checks its outgoing bits; the final site instead checks acceptance. -/
def Writes (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (j : Fin r) (f : Frame w k) : Prop :=
  if j.val+1 < r then f.bits = frameInput raw false j else f.halted = true

private noncomputable def readCanonical (xs : List Bool) : Frame w k := by
  classical
  exact if h : ∃ f : Frame w k, f.bits = xs then h.choose else .accepted 0

private theorem readCanonical_bits (f : Frame w k) : readCanonical f.bits = f := by
  classical
  unfold readCanonical
  have h : ∃ g : Frame w k, g.bits = f.bits := ⟨f,rfl⟩
  rw [dite_eq_left h]
  exact Frame.bits_injective h.choose_spec

private noncomputable def inputFrame (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (j : Fin r) : Frame w k := if j.val=0 then first else readCanonical (frameInput raw true j)

private theorem adjacent_bits (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (i j : Fin r) (h : j.val=i.val+1) :
    frameInput raw false i = frameInput raw true j := by
  have hi : i.val+1 < r := h ▸ j.isLt
  have eq : frameIndex false i = frameIndex true j := by
    simp [frameIndex,hi,h]
  simp only [frameInput, eq]

/-- Traversing accepted rows constructs all native chunks and typed outputs in order,
as well as the exact physical frame checks and final accepted status. The row predicate
may also retain its emitted records, local sorting verdict, choice bits and sign. -/
theorem collect (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (R : Fin r → Frame w k → A → Frame w k → Prop)
    (row : ∀ j f, Reads raw first j f → ∃ a g, R j f a g ∧ Writes raw j g) :
    ∃ payload : Fin r → A, ∃ input output : Fin r → Frame w k,
      FrameChecks raw first input output ∧
      (∀ j, R j (input j) (payload j) (output j)) ∧ ∀ j, j.val+1=r → (output j).halted=true := by
  let input := inputFrame raw first
  have validN (n : ℕ) : ∀ h : n < r, Reads raw first ⟨n,h⟩ (input ⟨n,h⟩) := by
    induction n with
    | zero => intro h; simp [Reads,input,inputFrame]
    | succ n ih =>
      intro h
      let i : Fin r := ⟨n,by omega⟩
      let j : Fin r := ⟨n+1,h⟩
      obtain ⟨a,g,_,sent⟩ := row i _ (ih i.isLt)
      have hs : g.bits = frameInput raw false i := by simpa only [Writes,show i.val+1<r from h,ite_true] using sent
      have incoming := hs.trans (adjacent_bits raw i j rfl)
      change Reads raw first j (input j)
      simp only [Reads,input,inputFrame,show j.val≠0 from Nat.succ_ne_zero n,ite_false,← incoming,readCanonical_bits]
  choose dat output certified sent using fun j => row j (input j) (validN j.val j.isLt)
  refine ⟨dat,input,output,⟨?_,?_,?_⟩,certified,?_⟩
  · intro j h; simp [input,inputFrame,h]
  · intro j h; simpa [Reads,Nat.ne_of_gt h] using validN j.val j.isLt
  · intro j h; simpa [Writes,h] using sent j
  · intro j h; simpa [Writes,h] using sent j

/-- An already validated array passes the same per-site predecessor and output tests. -/
theorem frame_conditions (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (ins outs : Fin r → Frame w k) (frames : FrameChecks raw first ins outs)
    (final : ∀ j, j.val+1=r → (outs j).halted=true) (j : Fin r) :
    Reads raw first j (ins j) ∧ Writes raw j (outs j) := by
  constructor
  · by_cases hj : j.val=0
    · simpa [Reads,hj] using frames.initial j hj
    · simpa [Reads,hj] using frames.received j (Nat.pos_of_ne_zero hj)
  · by_cases hj : j.val+1<r
    · simpa [Writes,hj] using frames.sent j hj
    · simpa [Writes,hj] using final j (by have := j.isLt; omega)

/-- For one physical assignment the canonical incoming frames agree regardless of the
path witnesses used to reconstruct them. -/
theorem same_inputs {raw : Fin (r-1) → Fin (frameWidth k w) → Bool} {first : Frame w k}
    {i₁ o₁ i₂ o₂ : Fin r → Frame w k} (a : FrameChecks raw first i₁ o₁) (b : FrameChecks raw first i₂ o₂) :
    i₁ = i₂ := by
  funext j
  by_cases h : j.val=0
  · exact (a.initial j h).trans (b.initial j h).symm
  · exact Frame.bits_injective ((a.received j (Nat.pos_of_ne_zero h)).trans (b.received j (Nat.pos_of_ne_zero h)).symm)

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteChunkFrame.lean
section

/-!
# Greedy finite-PC chunks and the transmitted word-sized register frame

A locally executed prefix evolves the architectural registers and cumulative
clock exactly as the word-PC replay used by the global handoff chain. At its
boundary, a remaining instruction yields a live handoff precisely when its full
charge exceeds the residual local budget. A terminal instruction yields the
canonical accepted frame even if the local countdown has reached zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamRAM
open TeamLocalClock

variable {w p r k m : ℕ}

/-- End-of-block status on a valid native continuation. -/
def chunkMode (tail : List (TeamRAM.Event w)) (s : TeamOpcode.State w p r) : Finish.Mode p :=
  if tail.isEmpty then .accepted else .live s.pc

/-- Physical pre-callback clock exit for a completed block. -/
def chunkExit (tail : List (TeamRAM.Event w)) (s : TeamOpcode.State w p r) : TeamLocalClock.Loop.Exit p r m :=
  if tail.isEmpty then .accepted else .handoff s.pc

/-- The word-sized register replay on every actual locally charged chunk returns the
encoded finite-PC state reached by the very same guessed words and branch bits. -/
theorem Chunk.word_advance {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin) (fits : p ≤ 2^w) :
    TeamTapeHandoff.advance (Model.wordFetch P pub lib) (Model.encode s) es = some (Model.encode z) := by
  induction run with
  | nil => rfl
  | cons action step budget bound rest ih =>
    simp only [TeamTapeHandoff.advance, Model.fetch_encode P pub lib fits, Model.advance_mapControl,
      step, Option.map_some, ih]

/-- Capturing the word-sized continuation transmits exactly its finite PC and registers
until the residual native path is empty, when it transmits the canonical halt. -/
theorem capture_local (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w m) (z : TeamOpcode.State w p r) (fits : p ≤ 2^w)
    (tail : List (TeamRAM.Event w)) (valid : Local (P.fetch pub lib) z tail) (elapsed : Word w) :
    capture (Model.wordFetch P pub lib) (Model.encode z) elapsed =
      Finish.frame (chunkMode tail z) z.reg elapsed := by
  rw [capture, Model.fetch_encode P pub lib fits]
  cases tail with
  | nil =>
    change P.fetch pub lib z = .accept at valid
    rw [valid]; rfl
  | cons e es =>
    have ha := valid.1
    cases h : P.fetch pub lib z <;> first | rfl | simp [h, TeamRAM.Instr.action] at ha

/-- The full-word handoff chain tests the exact outcome produced by the finite-PC
signed local execution, including the non-wrapping cumulative elapsed clock. -/
theorem Chunk.nextFrame {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es tail : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin)
    (valid : Local (P.fetch pub lib) z tail) (fits : p ≤ 2^w) (limit : Word w)
    (total : limit.val = c.elapsed.val+c.global.val) :
    TeamTapeHandoff.nextFrame (Model.wordFetch P pub lib) limit
      (.live (packed w s.pc.val) s.reg c.elapsed) es =
      some (Finish.frame (chunkMode tail z) z.reg fin.elapsed) := by
  have safe : c.Safe := by change c.elapsed.val + c.global.val < 2^w; rw [← total]; exact limit.isLt
  obtain ⟨_,hg,_,_,_,ht,_⟩ := run.clock safe
  have cap : c.elapsed.val + cost es ≤ limit.val := by omega
  have he : packed w (c.elapsed.val+cost es) = fin.elapsed := by
    apply Fin.ext
    rw [packed_val (lt_of_le_of_lt cap limit.isLt), ht]
  change (if c.elapsed.val + cost es ≤ limit.val then
    (TeamTapeHandoff.advance (Model.wordFetch P pub lib) (Model.encode s) es).map
      (fun a => capture (Model.wordFetch P pub lib) a (packed w (c.elapsed.val+cost es))) else none) = _
  simp only [cap, ite_true, run.word_advance fits, Option.map_some, he, capture_local P pub lib z fits tail valid]

/-- A locally charged chunk has the prescribed physical end exit exactly when it is greedy.
The residual path's first opcode is inspected with its full burst before any mutation. -/
theorem Chunk.close_iff_maximal {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es tail : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin)
    (valid : Local (P.fetch pub lib) z tail) (safe : c.Safe)
    (burst : ∀ e ∈ tail, e.action.extra ≤ fin.cap.val) :
    TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
      (chunkExit tail z, fin.bank pub z) ↔ Team.MaximalBlock (fun e => e.action.extra) c.block.val es tail := by
  obtain ⟨hb,_,_,hfin,_,_,_⟩ := run.clock safe
  cases tail with
  | nil =>
    change P.fetch pub lib z = .accept at valid
    have hk := (accept_iff P pub lib z).mp valid
    simp [TeamLocalClock.Loop.result, hk, chunkExit, Window.bank, Team.MaximalBlock, hb]
  | cons e xs =>
    have act := valid.1
    have eq := opcodeBurst_eq P pub lib z _ act
    have hr := result_action P pub lib z fin _ act (burst e (by simp))
    have max : Team.MaximalBlock (fun e : TeamRAM.Event w => e.action.extra) c.block.val es (e::xs) ↔
        fin.block.val < 1 + (opcodeBurst P z).val := by
      simp [Team.MaximalBlock, hb, eq]
      unfold TeamTapeHandoff.cost at hfin hb
      omega
    rw [hr, max, ← decision_handoff_iff fin.block.val fin.global.val (opcodeBurst P z).val]
    cases hd : decision fin.block.val fin.global.val (opcodeBurst P z).val <;>
      simp [TeamLocalClock.Loop.afterGuard, hd, chunkExit, Window.bank]

/-- A greedy valid processor block closes with exactly the frame expected by the global
word-PC chain. The bank returned by its physical preflight is the complete end bank
of this signed local chunk. -/
theorem Chunk.scheduled {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es tail : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin)
    (valid : Local (P.fetch pub lib) z tail) (fits : p ≤ 2^w) (limit : Word w)
    (total : limit.val = c.elapsed.val+c.global.val) (burst : ∀ e ∈ tail, e.action.extra ≤ fin.cap.val)
    (greedy : Team.MaximalBlock (fun e => e.action.extra) c.block.val es tail) :
    TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap = (chunkExit tail z, fin.bank pub z) ∧
      TeamTapeHandoff.nextFrame (Model.wordFetch P pub lib) limit
        (.live (packed w s.pc.val) s.reg c.elapsed) es =
        some (Finish.frame (chunkMode tail z) z.reg fin.elapsed) :=
  ⟨(run.close_iff_maximal valid (by change c.elapsed.val + c.global.val < 2^w; rw [← total]; exact limit.isLt) burst).mpr greedy, run.nextFrame valid fits limit total⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteChunkSchedule.lean
section

/-!
# Complete charged-block schedules for a finite signed RAM

A row begins on a live frame decoded from the shared predecessor, or propagates
an already accepted halt. A live row executes actual finite-PC charged events,
then tests the next opcode against its residual clock. Over a complete locally
accepting RAM path these row conditions are equivalent to the paper's greedy
partition together with its canonical word-sized handoff chain.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a : ℕ}

/-- Initial local and global countdowns installed from a decoded elapsed timestamp. -/
def blockWindow (H limit elapsed cap : Word w) : Window w :=
  ⟨H, packed w (limit.val - elapsed.val), elapsed, cap⟩

theorem blockWindow_total (H limit elapsed cap : Word w) (ht : elapsed ≤ limit) :
    limit.val = (blockWindow H limit elapsed cap).elapsed.val + (blockWindow H limit elapsed cap).global.val := by
  change limit.val = elapsed.val + (packed w (limit.val - elapsed.val)).val
  have h : elapsed.val ≤ limit.val := ht
  rw [packed_val (lt_of_le_of_lt (Nat.sub_le _ _) limit.isLt)]; omega

private theorem blockWindow_safe (H limit elapsed cap : Word w) (ht : elapsed ≤ limit) :
    (blockWindow H limit elapsed cap).Safe := by
  unfold Window.Safe
  rw [← blockWindow_total H limit elapsed cap ht]
  exact limit.isLt

/-- A local row with its actual finite-PC run and observed end exit. The tail determines
which next opcode the greedy test must inspect. -/
def ChargedRow (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) (input : Frame w r) (es tail : List (TeamRAM.Event w)) (output : Frame w r) : Prop :=
  match input with
  | .accepted elapsed => es = [] ∧ elapsed ≤ limit ∧ output = .accepted elapsed
  | .live word regs elapsed =>
    elapsed ≤ limit ∧ ∃ (pc : Fin p) (z : TeamOpcode.State w p r) (fin : Window w),
      word = packed w pc.val ∧
      Chunk (P.fetch pub lib) ⟨pc,regs⟩ (blockWindow H limit elapsed cap) es z fin ∧
      TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap = (chunkExit tail z, fin.bank pub z) ∧
      output = Finish.frame (chunkMode tail z) z.reg fin.elapsed

/-- All rows of the actual native finite-PC schedule with one transmitted frame at each end. -/
def ChargedRows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) : Frame w r → List (List (TeamRAM.Event w)) → List (Frame w r) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, es::rows, next::fs => ChargedRow P pub lib H limit cap f es rows.flatten next ∧
    ChargedRows P pub lib H limit cap next rows fs

private theorem accept_of_exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (z : TeamOpcode.State w p r) (fin : Window w)
    (accept : (TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap).1 = .accepted) :
    P.fetch pub lib z = .accept := by
  apply (accept_iff P pub lib z).mpr
  cases h : TeamLocalClock.Loop.kind P z.pc with
  | accept => rfl
  | reject => simp [TeamLocalClock.Loop.result, h] at accept
  | ordinary =>
    cases hd : decision fin.block.val fin.global.val 0 <;>
      simp [TeamLocalClock.Loop.result, h, TeamLocalClock.Loop.afterGuard, hd] at accept
  | burst j =>
    by_cases size : z.reg j ≤ fin.cap
    · cases hd : decision fin.block.val fin.global.val (z.reg j).val <;>
        simp [TeamLocalClock.Loop.result, h, size, TeamLocalClock.Loop.afterGuard, hd] at accept
    · simp [TeamLocalClock.Loop.result, h, size] at accept

/-- Propagating an accepted status forces every subsequent block to be empty. -/
theorem ChargedRows.empty_halted {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap elapsed : Word w}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (.accepted elapsed) rows frames) : rows.flatten = [] := by
  induction rows generalizing frames with
  | nil => rfl
  | cons es rest ih =>
    cases frames with
    | nil => exact False.elim hs
    | cons f fs =>
      obtain ⟨rfl,_,rfl⟩ := hs.1
      simpa only [List.flatten_cons, List.nil_append] using ih hs.2

/-- Physical rows recover the whole finite-PC local path by concatenating the actual
charged chunks across the shared PC/register frames. No row is given the validity
of a future native path. -/
theorem ChargedRows.local_live {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap elapsed : Word w} {s : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (.live (packed w s.pc.val) s.reg elapsed) rows frames)
    (fits : p ≤ 2^w) (ne : rows ≠ []) : TeamRAM.Local (P.fetch pub lib) s rows.flatten := by
  induction rows generalizing s elapsed frames with
  | nil => contradiction
  | cons es rest ih =>
    cases frames with
    | nil => exact False.elim hs
    | cons next fs =>
      obtain ⟨entry,regs⟩ := s
      obtain ⟨_,pc,z,fin,hw,run,close,rfl⟩ := hs.1
      have eq : entry = pc := by
        apply Fin.ext
        simpa only [packed_val (entry.isLt.trans_le fits), packed_val (pc.isLt.trans_le fits)] using congrArg Fin.val hw
      subst pc
      apply run.append_local
      cases hh : rest.flatten with
      | nil =>
        have hc := congrArg Prod.fst close
        simp only [chunkExit, hh, List.isEmpty_nil, ite_true] at hc
        exact accept_of_exit P pub lib z fin hc
      | cons e xs =>
        have tail := hs.2
        simp only [chunkMode, hh, List.isEmpty_cons, Bool.false_eq_true, ite_false, Finish.frame] at tail
        have nrest : rest ≠ [] := by rintro rfl; simp at hh
        rw [← hh]
        exact ih tail nrest

/-- A checked row followed by the checked remainder is greedy and its actual serialized
result equals the word-PC successor. The lookahead comes from that shared successor's
physical rows, or from the current physical accept instruction at the end. -/
theorem ChargedRow.spec {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f next : Frame w r} {es : List (TeamRAM.Event w)}
    {rest : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (h : ChargedRow P pub lib H limit cap f es rest.flatten next)
    (tail : ChargedRows P pub lib H limit cap next rest frames) (fit : p ≤ 2^w)
    (bound : ∀ e ∈ rest.flatten, e.action.extra ≤ cap.val) :
    Team.MaximalBlock (fun e => e.action.extra) H.val es rest.flatten ∧
      nextFrame (Model.wordFetch P pub lib) limit f es = some next := by
  cases f with
  | accepted t =>
    obtain ⟨rfl,ht,rfl⟩ := h
    simp [tail.empty_halted, Team.MaximalBlock, RAMBuckets.cost, nextFrame, ht]
  | live word regs elapsed =>
    obtain ⟨ht,pc,z,fin,rfl,run,hclose,rfl⟩ := h
    have safe := blockWindow_safe H limit elapsed cap ht
    have same := (run.clock safe).2.2.2.2.2.2
    have localPath : TeamRAM.Local (P.fetch pub lib) z rest.flatten := by
      cases hh : rest.flatten with
      | nil =>
        have hc := congrArg Prod.fst hclose
        simp only [chunkExit, hh, List.isEmpty_nil, ite_true] at hc
        exact accept_of_exit P pub lib z fin hc
      | cons e xs =>
        simp only [chunkMode, hh, List.isEmpty_cons, Bool.false_eq_true, ite_false, Finish.frame] at tail
        rw [← hh]
        exact tail.local_live fit (by rintro rfl; simp at hh)
    exact ⟨(run.close_iff_maximal localPath safe (fun e he => same ▸ bound e he)).mp hclose,
      run.nextFrame localPath fit limit (blockWindow_total H limit elapsed cap ht)⟩

/-- A checked schedule induces the greedy partition and the canonical shared frame chain. -/
theorem ChargedRows.spec {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r} {rows : List (List (TeamRAM.Event w))}
    {fs : List (Frame w r)} (hs : ChargedRows P pub lib H limit cap f rows fs) (fit : p ≤ 2^w)
    (bound : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val) :
    Team.ValidBlocks (fun e => e.action.extra) H.val rows ∧ Chain (Model.wordFetch P pub lib) limit f rows fs := by
  induction rows generalizing f fs with
  | nil => exact ⟨trivial, hs⟩
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim hs
    | cons next tail =>
      have bb (e) (he : e ∈ rest.flatten) := bound e (List.mem_append_right es he)
      obtain ⟨hmax,hnext⟩ := hs.1.spec hs.2 fit bb
      obtain ⟨hblocks,hchain⟩ := ih hs.2 bb
      exact ⟨⟨hmax,hblocks⟩,hnext,hchain⟩

private theorem exists_rows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w)
    (s : TeamOpcode.State w p r) (elapsed : Word w) (input : Frame w r)
    (hin : input = .live (packed w s.pc.val) s.reg elapsed ∨ (P.fetch pub lib s = .accept ∧ input = .accepted elapsed))
    (rows : List (List (TeamRAM.Event w))) (path : TeamRAM.Local (P.fetch pub lib) s rows.flatten)
    (bounds : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val) (time : elapsed.val + cost rows.flatten ≤ limit.val)
    (greedy : Team.ValidBlocks (fun e => e.action.extra) H.val rows) :
    ∃ fs, ChargedRows P pub lib H limit cap input rows fs := by
  induction rows generalizing s elapsed input with
  | nil => exact ⟨[],rfl⟩
  | cons es rest ih =>
    change elapsed.val + cost (es ++ rest.flatten) ≤ limit.val at time
    rw [show cost (es ++ rest.flatten) = cost es + cost rest.flatten from RAMBuckets.cost_append ..] at time
    have ht : elapsed ≤ limit := show elapsed.val ≤ limit.val by omega
    have bb (e) (he : e ∈ rest.flatten) := bounds e (List.mem_append_right es he)
    rcases hin with rfl | ⟨ha,rfl⟩
    · let c := blockWindow H limit elapsed cap
      have hc := blockWindow_total H limit elapsed cap ht
      have safe := blockWindow_safe H limit elapsed cap ht
      obtain ⟨z,fin,run,valid⟩ := chunk_of_prefix (c := c) path
        (fun e he => bounds e (List.mem_append_left _ he)) greedy.1.1
        (by change cost es ≤ (packed w (limit.val-elapsed.val)).val; rw [packed_val (lt_of_le_of_lt (Nat.sub_le _ _) limit.isLt)]; omega) safe
      obtain ⟨_,_,_,_,_,clock,capEq⟩ := run.clock safe
      have localBurst (e) (he : e ∈ rest.flatten) : e.action.extra ≤ fin.cap.val := capEq ▸ bb e he
      have finish := (run.close_iff_maximal valid safe localBurst).mpr greedy.1
      let next := Finish.frame (chunkMode rest.flatten z) z.reg fin.elapsed
      have hrow : ChargedRow P pub lib H limit cap (.live (packed w s.pc.val) s.reg elapsed) es rest.flatten next :=
        ⟨ht,s.pc,z,fin,rfl,run,finish,rfl⟩
      have cont : next = .live (packed w z.pc.val) z.reg fin.elapsed ∨
          (P.fetch pub lib z = .accept ∧ next = .accepted fin.elapsed) := by
        cases hh : rest.flatten with
        | nil => exact Or.inr ⟨by rw [hh] at valid; exact valid, by simp [next, chunkMode, hh, Finish.frame]⟩
        | cons => exact Or.inl (by simp [next, chunkMode, hh, Finish.frame])
      obtain ⟨fs,hfs⟩ := ih z fin.elapsed next cont valid bb
        (by rw [clock]; change elapsed.val + cost es + cost rest.flatten ≤ limit.val; omega) greedy.2
      exact ⟨next::fs,hrow,hfs⟩
    · have empty : es ++ rest.flatten = [] := by
        cases he : es ++ rest.flatten with
        | nil => rfl
        | cons e xs =>
          change TeamRAM.Local (P.fetch pub lib) s (es ++ rest.flatten) at path
          rw [he] at path
          have h := path.1
          simp [ha, TeamRAM.Instr.action] at h
      obtain ⟨rfl,htail⟩ := List.append_eq_nil_iff.mp empty
      have cont : TeamRAM.Local (P.fetch pub lib) s rest.flatten := by rw [htail]; exact ha
      obtain ⟨fs,hfs⟩ := ih s elapsed (.accepted elapsed) (Or.inr ⟨ha,rfl⟩) cont bb
        (by simpa only [htail, cost, RAMBuckets.cost, Nat.add_zero] using (show elapsed.val ≤ limit.val from ht)) greedy.2
      exact ⟨.accepted elapsed::fs,⟨rfl,ht,rfl⟩,hfs⟩

/-- For any locally accepting, burst- and time-bounded complete path, every proposed
partition and proposed list of frames are accepted by the finite-PC charged rows exactly
when the partition is greedy and the full-word chain accepts those same frames. -/
theorem chargedRows_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fit : p ≤ 2^w)
    (s : TeamOpcode.State w p r) (rows : List (List (TeamRAM.Event w))) (fs : List (Frame w r))
    (path : TeamRAM.Local (P.fetch pub lib) s rows.flatten) (bounds : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val)
    (time : cost rows.flatten ≤ limit.val) :
    ChargedRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) rows fs ↔
      Team.ValidBlocks (fun e => e.action.extra) H.val rows ∧
      Chain (Model.wordFetch P pub lib) limit (initial (packed w s.pc.val) s.reg) rows fs := by
  refine ⟨fun h => h.spec fit bounds, ?_⟩
  rintro ⟨hg,hc⟩
  obtain ⟨fs',hs⟩ := exists_rows P pub lib H limit cap s 0 _ (Or.inl rfl) rows path bounds (by simpa using time) hg
  obtain rfl := chain_unique _ _ (hs.spec fit bounds).2 hc
  exact hs

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteChunkJoint.lean
section

/-!
# Finite-PC charged rows of the unique native execution transcript

The quantitative native path correspondence fixes not just a word-PC handoff
chain, but the actual finite-PC charged execution in each block. Arbitrary
signed private choices, old-word guesses, and globally compared memory records
are retained in the same transcript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock Filter

variable {w p r k a teams h : ℕ}

/-- Local accepting path replay is invariant under finite-PC encoding, including the
precise sign and old-word data required at each continuation. -/
theorem local_encode (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (fits : p ≤ 2^w) (s : TeamOpcode.State w p r) (es : List (TeamRAM.Event w)) :
    TeamRAM.Local (Model.wordFetch P pub lib) (Model.encode s) es ↔ TeamRAM.Local (P.fetch pub lib) s es := by
  induction es generalizing s with
  | nil =>
    change Model.wordFetch P pub lib (Model.encode s) = .accept ↔ P.fetch pub lib s = .accept
    rw [Model.fetch_encode P pub lib fits]
    cases P.fetch pub lib s <;> simp [Model.mapControl]
  | cons e xs ih =>
    simp only [TeamRAM.Local, Model.fetch_encode P pub lib fits, Model.action_mapControl, Model.advance_mapControl]
    apply and_congr_right
    intro _
    cases ha : (P.fetch pub lib s).advance e.choices e.old with
    | none => simp
    | some z =>
      obtain ⟨next,sg⟩ := z
      simp [ih]

/-- A valid joint signed-RAM transcript directly supplies finite-PC charged rows for
every physical processor, with its own admitted bursts, precise clock and terminal frame. -/
theorem joint_chargedRows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fits : p ≤ 2^w) (s : TeamOpcode.State w p r)
    (t : Joint w r teams h) {hr : 0 < teams} {I : ℕ} {header : ℕ → Word w} {es : List (TeamRAM.Event w)}
    {bits : List (List Bool)} {place : Equiv.Perm (Fin (2^(h+Nat.clog 2 teams)))}
    (valid : t.Valid hr H.val (Model.wordFetch P pub lib) (Model.encode s) limit I header es bits place)
    (bounds : ∀ e ∈ es, e.action.extra ≤ cap.val) (time : cost es ≤ limit.val) :
    ChargedRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) t.history.chunks t.frames := by
  have flat := valid.1.2.1
  have path := (local_encode P pub lib fits s es).mp valid.2.1
  apply (chargedRows_iff P pub lib H limit cap fits s _ _ (flat ▸ path)
    (fun e he => bounds e (flat ▸ he)) (flat ▸ time)).mpr
  exact ⟨valid.1.2.2.1,valid.2.2.2.2.1⟩

/-- At the paper's quantitative team clock the native finite-PC accepting path is
equivalent to one joint transcript with both actual finite-PC charged rows and the
globally checked signed memory and successor data. -/
theorem eventually_execute_iff_charged {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3/2) :
    ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, ∀ {w p r k a : ℕ}
      (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a),
      p ≤ 2^w → ∀ (start : TeamOpcode.State w p r) (H limit cap : Word w),
      H.val = TeamScales.block ξ n → limit.val = TeamScales.ticks ξ teams n → cap.val = TeamScales.width n (1/2) →
      ∀ I : ℕ, I ≤ teams*(3*H.val) →
      ∀ (header : ℕ → Word w) (es : List (TeamRAM.Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ cap.val) → cost es ≤ limit.val →
      let h := Nat.clog 2 (4*H.val)
      ∀ place : Equiv.Perm (Fin (2^(h+Nat.clog 2 teams))),
        TeamRAM.execute (P.fetch pub lib) start (RAMMemory.initialMemory I header) bits = some es ↔
        ∃! t : Joint w r teams h,
          t.Valid hr H.val (Model.wordFetch P pub lib) (Model.encode start) limit I header es bits place ∧
          ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) t.history.chunks t.frames := by
  filter_upwards [Model.eventually_execute_iff_joint hξ hξ'] with n native
  intro teams hr w p r k a P pub lib fits start H limit cap hH hlim hcap I hI header es bits bounds time h place
  have raw := native teams hr P pub lib fits start limit hlim I (hH ▸ hI) header es bits
    (fun e he => hcap ▸ bounds e he) time
  rw [← hH] at raw
  rw [raw place]
  apply existsUnique_congr
  intro t
  exact ⟨fun ht => ⟨ht,joint_chargedRows P pub lib H limit cap fits start t ht bounds time⟩,fun ht => ht.1⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteConsistencySchedules.lean
section

/-!
# Finite schedule uniqueness and soundness

At any positive processor count the complete finite array of charged blocks and
outgoing frames is uniquely determined by the path if the explicit capacities
suffice. Conversely, a successful array starting from the public live registers
recovers the locally accepting native path without a supplied native-run premise.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a teams : ℕ}

/-- A complete finite-PC checked schedule from the public live state recovers its
native local accepting path, by concatenating checked rows across their shared
register frames. At least one row is required. -/
theorem ChargedRows.local_initial {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {start : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) rows frames)
    (fits : p ≤ 2^w) (ne : rows ≠ []) :
    TeamRAM.Local (P.fetch pub lib) start rows.flatten :=
  hs.local_live fits ne

private def array {α : Type*} (xs : List α) (size : xs.length = teams) (i : Fin teams) : α :=
  xs[i.val]'(size.symm ▸ i.isLt)

private theorem ofFn_array {α : Type*} (xs : List α) (size : xs.length = teams) :
    List.ofFn (array xs size) = xs := by
  apply List.ext_getElem (by simp [size])
  intro i h₁ h₂; simp [array]

/-- The exact finite hypotheses of the greedy decomposition suffice for one and only
one array of actual charged rows and outgoing frames. The final processor has the
canonical accepted status at the exact total tick count. -/
theorem existsUnique_schedule (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fits : p ≤ 2^w) (hr : 0 < teams)
    (start : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (path : TeamRAM.Local (P.fetch pub lib) start es) (bound : ∀ e ∈ es, e.action.extra ≤ cap.val)
    (time : cost es ≤ limit.val) (capacity : cost es ≤ teams*(H.val-cap.val)) :
    ∃! rows : (Fin teams → List (TeamRAM.Event w)) × (Fin teams → Frame w r),
      (List.ofFn rows.1).flatten = es ∧
      ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) (List.ofFn rows.1) (List.ofFn rows.2) ∧
      (List.ofFn rows.2).getLast? = some (.accepted (packed w (cost es))) := by
  obtain ⟨bs,⟨hb,hf,hg⟩,hu⟩ := Team.existsUnique_teamBlocks (fun e : TeamRAM.Event w => e.action.extra)
    H.val cap.val teams es bound capacity
  let input := initial (packed w start.pc.val) start.reg
  let src := Model.wordFetch P pub lib
  have wordPath := (local_encode P pub lib fits start es).mpr path
  obtain ⟨fs,hc,hlen,hend⟩ := exists_chain src (Model.encode start) 0 limit input (Or.inl rfl)
    bs (hf ▸ wordPath) (by simpa only [hf, Fin.val_zero, Nat.zero_add] using time)
  have nonempty : bs ≠ [] := by rintro rfl; simp at hb; omega
  have hrow := (chargedRows_iff P pub lib H limit cap fits start bs fs (hf ▸ path)
    (fun e he => bound e (hf ▸ he)) (hf ▸ time)).mpr ⟨hg,hc⟩
  have hlast : fs.getLast? = some (.accepted (packed w (cost es))) := by simpa only [hf, Fin.val_zero, Nat.zero_add] using hend nonempty
  let rb := array bs hb
  let rf := array fs (hlen.trans hb)
  have eb : List.ofFn rb = bs := ofFn_array bs hb
  have ef : List.ofFn rf = fs := ofFn_array fs (hlen.trans hb)
  refine ⟨(rb,rf),?_,?_⟩
  · simpa only [eb,ef] using And.intro hf (And.intro hrow hlast)
  · rintro ⟨blocks,out⟩ ⟨flat,checked,_⟩
    obtain ⟨maximal, chain⟩ := checked.spec fits (fun e he => bound e (flat ▸ he))
    have eql := hu (List.ofFn blocks) ⟨List.length_ofFn,flat,maximal⟩
    rw [eql] at chain
    have eqf := chain_unique src limit chain hc
    exact Prod.ext (List.ofFn_injective (eql.trans eb.symm)) (List.ofFn_injective (eqf.trans ef.symm))

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteConsistencyExits.lean
section

/-!
# Independent physical end modes force the greedy schedule

Each site can decide only its own guarded exit. Its local certificate below
does not refer to any future instruction or even whether later blocks contain
events. A final accepted frame, together with the shared state and clock, forces
these independent exits to agree with the globally recovered accepting path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a teams : ℕ}

/-- The semantic certificate of one actual physical endpoint, reading only the incident
input/output state and its own charged signed events. -/
def EndpointRow (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) (input : Frame w r) (es : List (TeamRAM.Event w)) (output : Frame w r) : Prop :=
  match input with
  | .accepted elapsed => es = [] ∧ elapsed ≤ limit ∧ output = .accepted elapsed
  | .live word regs elapsed =>
    elapsed ≤ limit ∧ ∃ (pc : Fin p) (z : TeamOpcode.State w p r) (fin : Window w),
      word = packed w pc.val ∧ Chunk (P.fetch pub lib) ⟨pc,regs⟩ (blockWindow H limit elapsed cap) es z fin ∧
      ((TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
          (.accepted,fin.bank pub z) ∧ output = .accepted fin.elapsed) ∨
        (TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
          (.handoff z.pc,fin.bank pub z) ∧ output = .live (packed w z.pc.val) z.reg fin.elapsed))

/-- Consecutive physical rows identify only their adjacent frames. -/
def EndpointRows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) : Frame w r → List (List (TeamRAM.Event w)) → List (Frame w r) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, es::rows, next::fs => EndpointRow P pub lib H limit cap f es next ∧ EndpointRows P pub lib H limit cap next rows fs

/-- The charged schedule supplies a certificate for each independent physical exit. -/
theorem ChargedRows.endpoints {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)} (hs : ChargedRows P pub lib H limit cap f rows fs) :
    EndpointRows P pub lib H limit cap f rows fs := by
  induction rows generalizing f fs with
  | nil => exact hs
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim hs
    | cons out tail =>
      refine ⟨?_, ih hs.2⟩
      cases f with
      | accepted => exact hs.1
      | live word regs elapsed =>
        obtain ⟨ht,pc,z,fin,hw,run,exit,hframe⟩ := hs.1
        refine ⟨ht,pc,z,fin,hw,run,?_⟩
        cases hh : rest.flatten with
        | nil => exact Or.inl (by simpa [chunkExit, chunkMode, hh, Finish.frame] using And.intro exit hframe)
        | cons => exact Or.inr (by simpa [chunkExit, chunkMode, hh, Finish.frame] using And.intro exit hframe)

/-- Independent physical endpoints plus the final accepted-halt requirement recover the
charged schedule. In particular a live handoff cannot precede a completely empty suffix
of accepted processors: that would require the exact same PC to be both accepting and
denied by the clock guard. -/
theorem EndpointRows.charged {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)}
    (physical : EndpointRows P pub lib H limit cap f rows fs) (fits : p ≤ 2^w)
    (last : ∀ out, fs.getLast? = some out → out.halted = true) :
    ChargedRows P pub lib H limit cap f rows fs := by
  induction rows generalizing f fs with
  | nil => exact physical
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim physical
    | cons out tail =>
      have lastTail (x) (hx : tail.getLast? = some x) : x.halted = true := by
        apply last x
        cases tail with
        | nil => simp at hx
        | cons y ys => simpa only [List.getLast?_cons_cons] using hx
      have checked := ih physical.2 lastTail
      refine ⟨?_,checked⟩
      cases f with
      | accepted => exact physical.1
      | live word regs elapsed =>
        obtain ⟨ht,pc,z,fin,hw,run,hend⟩ := physical.1
        refine ⟨ht,pc,z,fin,hw,run,?_⟩
        rcases hend with ⟨exit,rfl⟩ | ⟨exit,rfl⟩
        · simp [chunkExit, chunkMode, checked.empty_halted, Finish.frame, exit]
        · have future : rest.flatten ≠ [] := by
            by_cases hr : rest = []
            · subst rest
              have ht0 : tail = [] := checked
              subst tail
              have := last (.live (packed w z.pc.val) z.reg fin.elapsed) rfl
              contradiction
            · intro flat
              have h := checked.local_live fits hr
              rw [flat] at h
              have halt := (accept_iff P pub lib z).mp h
              simp [TeamLocalClock.Loop.result, halt] at exit
          cases hh : rest.flatten with
          | nil => contradiction
          | cons => simp [chunkExit, chunkMode, Finish.frame, exit]

/-- A physically checked complete array starting at the prescribed registers recovers
the native locally accepting sequence without any assumed validity of a future path. -/
theorem EndpointRows.local_initial {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {s : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)}
    (physical : EndpointRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) rows fs)
    (fits : p ≤ 2^w) (ne : rows ≠ []) (last : ∀ f, fs.getLast? = some f → f.halted = true) :
    TeamRAM.Local (P.fetch pub lib) s rows.flatten :=
  (physical.charged fits last).local_initial fits ne

/-- Unique finite array of genuine independent endpoints, with no lookahead and an
explicit final accepted frame at the cumulative charged time. -/
theorem existsUnique_endpointSchedule (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fits : p ≤ 2^w) (hr : 0 < teams)
    (start : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (path : TeamRAM.Local (P.fetch pub lib) start es) (bound : ∀ e ∈ es, e.action.extra ≤ cap.val)
    (time : cost es ≤ limit.val) (capacity : cost es ≤ teams*(H.val-cap.val)) :
    ∃! rows : (Fin teams → List (TeamRAM.Event w)) × (Fin teams → Frame w r),
      (List.ofFn rows.1).flatten = es ∧
      EndpointRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) (List.ofFn rows.1) (List.ofFn rows.2) ∧
      (List.ofFn rows.2).getLast? = some (.accepted (packed w (cost es))) := by
  apply (existsUnique_congr (q := fun rows : (Fin teams → List (TeamRAM.Event w)) × (Fin teams → Frame w r) =>
    (List.ofFn rows.1).flatten = es ∧ ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg)
      (List.ofFn rows.1) (List.ofFn rows.2) ∧ (List.ofFn rows.2).getLast? = some (.accepted (packed w (cost es)))) ?_).mpr
  · exact existsUnique_schedule P pub lib H limit cap fits hr start es path bound time capacity
  · intro rows
    refine ⟨fun ⟨flat,h,last⟩ => ⟨flat,h.charged fits ?_,last⟩,
      fun ⟨flat,h,last⟩ => ⟨flat,h.endpoints,last⟩⟩
    intro f hf
    rw [last, Option.some.injEq] at hf
    subst f; rfl

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteEndpointArray.lean
section

/-! # Array form of independent physical processor endpoints

The finite array of shared outgoing frames is checked at each site's own input
and output. In row zero the input is the public frame; all other rows use the
immediately preceding output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP BurstRAM TeamTapeHandoff TeamSiteConsistency

variable {w p r k a teams : ℕ}

private theorem endpoint_indices (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (teams : ℕ) (first : Frame w r)
    (input out : Fin teams → Frame w r) (blocks : Fin teams → List (TeamRAM.Event w))
    (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val = i.val+1 → input j = out i) :
    EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out) ↔
      ∀ j, EndpointRow P pub lib H limit cap (input j) (blocks j) (out j) := by
  induction teams generalizing first with
  | zero => simp [EndpointRows]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,EndpointRows,Fin.forall_fin_succ,head 0 rfl]
    apply and_congr_right
    intro _
    apply ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => blocks j.succ)
    · intro j h; apply adj 0 j.succ; simp [h]
    · intro i j h; apply adj i.succ j.succ; simp [h]

/-- The complete native-PC handoff schedule is precisely the family of independently
checked processor rows, with their actual shared predecessor words. -/
theorem endpointRows_iff_pointwise (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (first : Frame w r)
    (blocks : Fin teams → List (TeamRAM.Event w)) (out : Fin teams → Frame w r) :
    EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out) ↔
      ∀ j, EndpointRow P pub lib H limit cap (predecessor first out j) (blocks j) (out j) :=
  let checked := native_frame_checks first out
  endpoint_indices P pub lib H limit cap teams first _ out blocks checked.initial checked.adjacent

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteConsistencyEndpointBounds.lean
section

/-! # Bounds forced by each real processor's charged events

Every private read passes the burst cap before emitting. Every choice list in a private
call is the exact native run prefix, while a native branch takes one bit. These give the
burst and private-choice bounds needed to interpret physical histories as native paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape TeamRAM TeamSite TeamTapeHandoff
open BurstRAM (Word)
variable {Q Γ : Type} {w p r k a m g d : ℕ}

/-- An admitted chunk checked the true read length at every instruction. -/
theorem chunk_bursts {P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)}
    {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)} (run : Chunk P s c es z fin) :
    ∀ e ∈ es, e.action.extra ≤ c.cap.val := by
  induction run with
  | nil => simp
  | cons _ _ _ hb _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · exact hb
    · exact ih _ ht

/-- The cap survives all genuine physical handoffs and is checked on every real event. -/
theorem endpoint_bursts {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : TeamOpcode.Macros w a}
    {H limit cap : Word w} {f : Frame w r} {rows : List (List (Event w))} {fs : List (Frame w r)}
    (h : EndpointRows P pub lib H limit cap f rows fs) :
    ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val := by
  induction rows generalizing f fs with
  | nil => simp
  | cons es rows ih =>
    cases fs with
    | nil => exact False.elim h
    | cons out fs =>
      intro e he
      rcases List.mem_append.mp he with head | tail
      · have one := h.1
        cases f with
        | accepted elapsed => obtain ⟨rfl,_,_⟩ := one; contradiction
        | live word regs elapsed =>
          obtain ⟨_,pc,z,fin,_,run,_⟩ := one
          exact chunk_bursts run e head
      · exact ih h.2 _ tail

private theorem native_choices {T : TeamPrivateTape.Table Q d} {n state tapes bits result u}
    (run : TeamPrivateFragment.Run T n state tapes bits result u) : bits.length ≤ n := by
  induction run with
  | stop => simp
  | one _ _ ih => omega
  | two _ _ _ ih => simpa using ih

private theorem at_exit (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (bank : BurstRAM.PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bs : List Bool) (vs : List (Word w))
    {st : TeamOpcode.State w p r} {sg : Sign}
    (go : (out.action (TeamSiteEvents.macros lib fuel) bank).advance bs vs = some (st,sg)) :
    bs.length ≤ max 1 (fuel-1) := by
  cases out with
  | sign b pc => cases bs <;> cases vs <;> first | contradiction | simp
  | native cb =>
    cases cb <;> cases bs with
    | nil => simp
    | cons b bs => cases bs <;> cases vs <;> first | exact le_max_left _ _ | contradiction
  | call j addr len pc =>
    change (if vs.length = (bank.reg len).val then
      ((lib j).eval fuel vs bs).map (fun x => ((⟨pc,bank.reg⟩ : TeamOpcode.State w p r),x)) else none) = some _ at go
    split at go <;> try contradiction
    obtain ⟨out,he,_⟩ := Option.map_eq_some_iff.mp go
    obtain ⟨n,hn,_,_,run,_⟩ := ((lib j).eval_iff ..).mp he
    exact (native_choices run).trans ((show n ≤ fuel-1 by omega).trans (le_max_right _ _))

/-- The actual native clock bounds the exact choice tape of every ordinary or private
instruction on every locally replayed path. -/
theorem local_choice_bounds_pred (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {start : TeamOpcode.State w p r} {es : List (Event w)}
    (path : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) start es) :
    ∀ e ∈ es, e.choices.length ≤ max 1 (fuel-1) := by
  induction es generalizing start with
  | nil => simp
  | cons e es ih =>
    obtain ⟨_,next,go,rest⟩ := path
    intro f hf
    rcases List.mem_cons.mp hf with rfl | ht
    · rw [← TeamOpcode.prepare_action] at go
      exact at_exit lib fuel _ _ _ _ go
    · exact ih rest _ ht

/-- The same private-prefix bound expressed directly in the evaluator's fuel. -/
theorem local_choice_bounds (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {start : TeamOpcode.State w p r} {es : List (Event w)}
    (path : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) start es) :
    ∀ e ∈ es, e.choices.length ≤ max 1 fuel :=
  fun e he => (local_choice_bounds_pred P pub lib fuel path e he).trans (by omega)

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteEndpointTimes.lean
section

/-!
# Elapsed times recovered from the shared physical frame array

Each accepted local block spends exactly its cumulative native instruction and
burst charge. Summing the verified local transitions identifies the incoming
offset of every processor and fixes the final word-sized elapsed timestamp.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamSiteConsistency

variable {w p r k a teams : ℕ}

/-- The clock recorded by a single independent physical endpoint is exactly the
incoming clock plus the charged local path, without wraparound. -/
theorem EndpointRow.elapsed_cost {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first out : Frame w r}
    {es : List (TeamRAM.Event w)} (row : EndpointRow P pub lib H limit cap first es out) :
    out.elapsed.val = first.elapsed.val + cost es ∧ out.elapsed ≤ limit := by
  cases first with
  | accepted t =>
    obtain ⟨rfl,ht,rfl⟩ := row
    exact ⟨by simp [Frame.elapsed,cost,RAMBuckets.cost],ht⟩
  | live word regs t =>
    obtain ⟨ht,pc,z,fin,_,run,endMode⟩ := row
    have tot := blockWindow_total H limit t cap ht
    have safe : (blockWindow H limit t cap).Safe := by unfold Window.Safe; rw [← tot]; exact limit.isLt
    obtain ⟨_,hg,_,_,_,hz,_⟩ := run.clock safe
    change limit.val = t.val+(blockWindow H limit t cap).global.val at tot
    change fin.elapsed.val = t.val+cost es at hz
    have bounded : fin.elapsed ≤ limit := show fin.elapsed.val ≤ limit.val by omega
    rcases endMode with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact ⟨hz,bounded⟩

private theorem offset_indices (teams : ℕ) (first : Frame w r) (input out : Fin teams → Frame w r)
    (blocks : Fin teams → List (TeamRAM.Event w)) (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val = i.val+1 → input j = out i)
    (time : ∀ j, (out j).elapsed.val = (input j).elapsed.val + cost (blocks j)) :
    ∀ j, (input j).elapsed.val = first.elapsed.val + blockOffset blocks j := by
  induction teams generalizing first with
  | zero => intro j; exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_
    · simp [head 0 rfl,blockOffset,RAMBuckets.cost]
    · intro j
      have sub := ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => blocks j.succ)
        (fun j h => adj 0 j.succ (by simp [h]))
        (fun i j h => adj i.succ j.succ (by simp [h])) (fun j => time j.succ) j
      rw [sub,time 0,head 0 rfl]
      simp [blockOffset,cost,Nat.add_assoc]

/-- The physical incoming clock agrees with the timestamp used to lay out this
processor's sorter records. This holds even for empty trailing blocks after acceptance. -/
theorem EndpointRows.predecessor_elapsed {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first : Frame w r}
    {blocks : Fin teams → List (TeamRAM.Event w)} {out : Fin teams → Frame w r}
    (rows : EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out)) (j : Fin teams) :
    (predecessor first out j).elapsed.val = first.elapsed.val + blockOffset blocks j :=
  let checks := native_frame_checks first out
  offset_indices teams first _ out blocks checks.initial checks.adjacent
    (fun i => (((endpointRows_iff_pointwise ..).mp rows i).elapsed_cost).1) j

/-- The final elapsed word stores the total charge of the concatenated native path. -/
theorem EndpointRows.last_elapsed {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first final : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {out : List (Frame w r)}
    (checked : EndpointRows P pub lib H limit cap first rows out) (last : out.getLast? = some final) :
    final.elapsed.val = first.elapsed.val + cost rows.flatten := by
  induction rows generalizing first out with
  | nil =>
    have eq : out = [] := checked
    simp [eq] at last
  | cons es rest ih =>
    cases out with
    | nil => simp at last
    | cons next fs =>
      have here := checked.1.elapsed_cost.1
      cases fs with
      | nil =>
        have e : next = final := by simpa using last
        subst final
        cases rest with
        | nil => simpa [cost] using here
        | cons => exact False.elim checked.2
      | cons f fs =>
        have hz := ih checked.2 (by simpa only [List.getLast?_cons_cons] using last)
        simp [hz,here,cost,Nat.add_assoc]

/-- Testing only the actual final halt bit recovers the complete canonical final frame
and exact total time when the initial public timestamp is zero. -/
theorem EndpointRows.final_frame {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first final : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {out : List (Frame w r)}
    (checked : EndpointRows P pub lib H limit cap first rows out) (zero : first.elapsed = 0)
    (last : out.getLast? = some final) (halt : final.halted = true) :
    out.getLast? = some (.accepted (packed w (cost rows.flatten))) := by
  have he := checked.last_elapsed last
  rw [zero,Fin.val_zero,Nat.zero_add] at he
  cases final with
  | live => contradiction
  | accepted t =>
    change t.val = cost rows.flatten at he
    have word : t = packed w (cost rows.flatten) := by
      apply Fin.ext
      rw [packed_val (he ▸ t.isLt),he]
    exact word ▸ last

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteConsistencyHistory.lean
section

/-! # Actual finite processor histories and transmitted interior bits

The sites store their native instruction events, canonical typed successor state and
one assignment on all real frame and sort wires. Shared physical receive and send
checks identify the typed inputs from the predecessor, including an accepted idle site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamContraction.Wires
open TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- Fields of a complete one-team validator path. All physical interior wires occur once. -/
structure RawHistory (teams r w e : ℕ) where
  /-- The actual ordered events at each real site. -/
  blocks : Fin teams → List (Event w)
  /-- Complete outgoing register frame, with the accepted frame propagated across idle sites. -/
  frames : Fin teams → Frame w r
  /-- Every physical register, sorter-send and boundary field bit. -/
  links : Edge teams r w e (w+1) → Bool

/-- Actual typed inputs and raw frame wires are forced by the outgoing frames. -/
theorem frameChecks_iff {first : Frame w r} {ins out : Fin teams → Frame w r}
    {raw : Fin (teams-1) → Fin (frameWidth r w) → Bool} :
    FrameChecks raw first ins out ↔ raw = frameAssignment (internalFrames out) ∧ ins = predecessor first out := by
  constructor
  · intro check
    refine ⟨check.assignment,?_⟩
    funext j
    by_cases h : 0 < j.val
    · let i : Fin teams := ⟨j.val-1,by have := j.isLt; omega⟩
      have hij : j.val = i.val+1 := by dsimp [i]; omega
      simpa only [predecessor,dite_eq_left_iff,h,↓reduceDIte] using check.adjacent i j hij
    · simpa [predecessor,h] using check.initial j (by omega)
  · rintro ⟨rfl,rfl⟩
    exact native_frame_checks first out

/-- The finite-PC schedule checked on the physical path, including the mandatory
accepted frame on the final real processor. -/
def Scheduled (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (start : TeamOpcode.State w p r) (H limit cap : Word w) (es : List (Event w))
    (blocks : Fin teams → List (Event w)) (out : Fin teams → Frame w r) : Prop :=
  (List.ofFn blocks).flatten = es ∧ TeamSite.ChargedRows P pub lib H limit cap
    (initial (packed w start.pc.val) start.reg) (List.ofFn blocks) (List.ofFn out) ∧
    (List.ofFn out).getLast? = some (.accepted (packed w (cost es)))

/-- Both raw handoff checks and all actual real-owner memory checks, including the
secondary virtual lane when one is assigned to that owner. -/
def RawHistory.WireChecks (z : RawHistory teams r w e) (first : Frame w r) (input : Fin teams → List Bool)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) : Prop :=
  FrameChecks (edgeEquiv z.links).1 first (predecessor first z.frames) z.frames ∧
    ∀ j, ownerValid hw hc (edgeEquiv z.links).2 (array e input z.blocks) (primary j) (secondary j)

private theorem wireChecks_iff_owners (z : RawHistory teams r w e) (first : Frame w r) (input : Fin teams → List Bool)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) :
    z.WireChecks first input hw hc ↔ OwnerChecks hw hc input z.blocks (internalFrames z.frames) z.links := by
  simp only [RawHistory.WireChecks,OwnerChecks,frameChecks_iff,eq_self,and_true]
  apply and_congr_left'
  constructor
  · intro eq j; rw [eq,frameAssignment_bits]
  · intro h; funext j; exact List.ofFn_injective ((h j).trans (frameAssignment_bits _ _).symm)

/-- The real sender/receiver conditions and paired buffer checks at each site recover
the native execution and force the actual bit assignment, for every proposed path. -/
theorem RawHistory.wireChecks_iff_execute (z : RawHistory teams r w e) (first : Frame w r)
    (input : Fin teams → List Bool) {S : Type*} {P : S → Instr w S} {start : S}
    (hr : 0 < teams) (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (loc : Local P start (List.ofFn z.blocks).flatten)
    (time : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w)
    (size : ∀ j, (realRows input z.blocks j).length ≤ 4*2^e) :
    z.WireChecks first input hw hc ↔ z.links = canonicalLinks hw (internalFrames z.frames) (array e input z.blocks) ∧
      execute P start (inputMemory w input) ((List.ofFn z.blocks).flatten.map Event.choices) =
        some (List.ofFn z.blocks).flatten :=
  (wireChecks_iff_owners ..).trans (ownerChecks_iff_execute hr hw hc input z.blocks _ z.links loc time header size)

/-- Signed contribution of all actual per-processor event paths, including an absorbed zero. -/
def RawHistory.weight (z : RawHistory teams r w e) : ℤ :=
  ((List.ofFn z.blocks).map fun es => (TeamPrivateCall.sign (TeamSite.chunkSign (some false) es)).value).prod

theorem RawHistory.weight_eq (z : RawHistory teams r w e) :
    z.weight = ((List.ofFn z.blocks).flatten.map (Sign.value ∘ Event.sign)).prod := by
  unfold RawHistory.weight
  have weight (es : List (Event w)) : (TeamPrivateCall.sign (TeamSite.chunkSign (some false) es)).value =
      (es.map (Sign.value ∘ Event.sign)).prod := by
    rw [TeamSite.chunkSign_value]
    change 1 * _ = _
    exact one_mul _
  simp_rw [weight]
  exact Team.prod_block_weights (Sign.value ∘ Event.sign) rfl

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteSupply.lean
section

/-! # Finite processor executions on arbitrary choice supplies

One local processor follows its signed RAM instructions until acceptance, greedy
handoff or rejection. Every successful instruction reduces the local countdown
by at least one. This gives a finite execution on every infinite choice supply,
including branches of signed private routines that return zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- End of a processor's local execution. A handoff retains the final state's PC. -/
inductive Verdict where
  | accepted | handoff | reject
  deriving DecidableEq

/-- Exact guarded instruction history for a single processor on one branch supply.
The final state/window are the ones reached after the listed successful events. -/
inductive Run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) :
    TeamOpcode.State w p r → Window w → Supply → List (TeamRAM.Event w) →
    TeamOpcode.State w p r → Window w → Verdict → Prop
  | accept {s c supply} (terminal : exit P pub s c = .accepted) :
      Run P pub lib fuel s c supply [] s c .accepted
  | handoff {s c supply} (refused : exit P pub s c = .handoff s.pc) :
      Run P pub lib fuel s c supply [] s c .handoff
  | rejectGuard {s c supply} (refused : exit P pub s c = .reject) :
      Run P pub lib fuel s c supply [] s c .reject
  | rejectCallback {s c supply} (admit : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
      (failed : decode P pub lib fuel s c supply = none)
      (reason : Invalid (TeamOpcode.prepare P pub s).2 (TeamOpcode.prepare P pub s).1) :
      Run P pub lib fuel s c supply [] s c .reject
  | cons {s c supply z es last fin verdict}
      (admit : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
      (decoded : decode P pub lib fuel s c supply = some z)
      (fits : c.Fits z.event.action.extra)
      (tail : Run P pub lib fuel z.state (c.charge z.event.action.extra) (drop supply z.bits.length) es last fin verdict) :
      Run P pub lib fuel s c supply (z.event::es) last fin verdict

/-- The generated prepared event agrees with the original RAM fetch and its advance.
The next processor instruction gets the suffix following the complete event spelling. -/
theorem decode_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (z : Next w p r) :
    decode P pub lib fuel s c supply = some z ↔
      (P.fetch pub (macros lib fuel) s).action = some z.event.action ∧
      (P.fetch pub (macros lib fuel) s).advance z.event.choices z.event.old = some (z.state,z.event.sign) ∧
      z.event.action.extra ≤ c.cap.val ∧ Prefix supply z.bits := by
  rw [decode, generate_iff, TeamOpcode.prepare_action]

/-- Every supplied stream has a finite local execution. The native private clock
is required only on word lists admitted by the processor's burst cap. -/
theorem exists_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (safe : c.Safe)
    (bounded : ∀ j vs, vs.length ≤ c.cap.val → (lib j).bounded fuel (vs : List (Word w))) :
    ∃ es last fin verdict, Run P pub lib fuel s c supply es last fin verdict := by
  cases hg : exit P pub s c with
  | accepted => exact ⟨_,_,_,_,.accept hg⟩
  | reject => exact ⟨_,_,_,_,.rejectGuard hg⟩
  | handoff pc => obtain rfl := handoff_pc P pub s c pc hg; exact ⟨_,_,_,_,.handoff hg⟩
  | callback out =>
    obtain ⟨rfl, fits, _⟩ := callback_info P pub s c out hg
    cases hd : decode P pub lib fuel s c supply with
    | none => exact ⟨_,_,_,_,.rejectCallback hg hd (invalid_of_none P pub lib fuel s c supply hg hd bounded)⟩
    | some z =>
      obtain ⟨ha,_,_,_⟩ := (decode_iff ..).mp hd
      rw [opcodeBurst_eq P pub (macros lib fuel) s z.event.action ha] at fits
      have charged := c.charged_values z.event.action.extra safe fits
      obtain ⟨es,last,fin,v,tail⟩ := exists_run P pub lib fuel z.state (c.charge z.event.action.extra)
        (drop supply z.bits.length) charged.2.2.2 bounded
      exact ⟨_,last,fin,v,.cons hg hd fits tail⟩
termination_by c.block.val
decreasing_by
  rw [charged.1]
  have := fits.1
  omega

variable {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g}
  {fuel : ℕ} {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- The events before the terminal verdict form a genuine guarded signed RAM chunk. -/
theorem Run.chunk (run : Run P pub lib fuel s c supply es last fin verdict) :
    Chunk (P.fetch pub (macros lib fuel)) s c es last fin := by
  induction run with
  | accept | handoff | rejectGuard | rejectCallback => exact .nil ..
  | cons _ decoded fits _ ih =>
    obtain ⟨ha,hn,hcap,_⟩ := (decode_iff ..).mp decoded
    exact .cons ha hn fits hcap ih

/-- The successful instruction history consumes exactly one finite initial segment.
The terminating refusal or failure consumes no additional choices. -/
theorem Run.prefix (run : Run P pub lib fuel s c supply es last fin verdict) :
    Prefix supply (chunkBits es) := by
  induction run with
  | accept | handoff | rejectGuard | rejectCallback => rfl
  | cons _ decoded _ _ ih =>
    exact (prefix_append ..).mpr ⟨((decode_iff ..).mp decoded).2.2.2,ih⟩

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end
