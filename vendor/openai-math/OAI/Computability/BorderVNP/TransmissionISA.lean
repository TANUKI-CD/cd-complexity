-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalResidueRAM
import OAI.Computability.BorderVNP.TeamGuard
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.Computability.BorderVNP.PackedScanSpec
import OAI.Computability.BorderVNP.TeamBurstCallbackReplay
import OAI.Computability.BorderVNP.TeamLocalClockStartupLayout
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.BorderVNP.RoutingISAAddress

-- OAI/Computability/BorderVNP/TeamSiteLayoutFrames.lean
section

/-! # Cutting raw register handoffs from a signed processor tape

The first processor reads a pinned initial frame from the literal. Every later processor
reads its predecessor frame from the incident interior bits. Every processor with a
successor reads its proposed outgoing frame from the same stream. The sorter receives
the remaining bytes in their original order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Layout

open VPVNP BurstRAM RAMTape

variable {r k d w : ℕ}

/-- One tag and one word each for the PC, the registers, and the elapsed clock. -/
def frameSize (r w : ℕ) := 1+(r+2)*w

local notation "P" => Port r k d

private def marks : ℕ → FiniteRoutine P
  | 0 => .ofRoutine { entry := (), code := fun _ => .push .frameWidth true none }
  | n+1 => (WordCopy.mapWord .tmp .frameWidth (fun _ => true) .width).followedBy (marks n)

private theorem marks_runs (n : ℕ) (s : Stacks P) (ht : s .tmp = []) :
    (marks n).Runs (n*(5*(s .width).length+2)+1) s
      (Function.update s .frameWidth (List.replicate (1+n*(s .width).length) true ++ s .frameWidth)) := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, List.replicate_one, List.singleton_append]
    exact .cons (.push rfl) (.nil ..)
  | succ n ih =>
    let L := (s .width).length
    let mid := Function.update s .frameWidth (List.replicate L true ++ s .frameWidth)
    have h₁ : (WordCopy.mapWord .tmp .frameWidth (fun _ => true) .width).Runs (5*L+2) s mid := by
      simpa [mid,L,List.map_const'] using WordCopy.mapWord_run (.tmp : P) .frameWidth (fun _ => true)
        (show (Port.width : P) ≠ .tmp by intro e; cases e) (by intro e; cases e)
        (by intro e; cases e) s ht
    have h₂ := ih mid (by simpa [mid] using ht)
    change (marks n).Runs (n*(5*L+2)+1) mid
      (Function.update mid .frameWidth (List.replicate (1+n*L) true ++ mid .frameWidth)) at h₂
    change (marks (n+1)).Runs ((n+1)*(5*L+2)+1) s
      (Function.update s .frameWidth (List.replicate (1+(n+1)*L) true ++ s .frameWidth))
    rw [show (n+1)*(5*L+2)+1 = (5*L+2)+(n*(5*L+2)+1) by ring,
      show 1+(n+1)*L = (1+n*L)+L by ring, List.replicate_add, List.append_assoc]
    simpa only [marks,mid,Function.update_idem,Function.update_self] using h₁.followedBy h₂

/-- Prepare a reusable unary frame width from the measured logical word width. -/
def frameMarks : FiniteRoutine P := marks (r+2)

/-- The constructor uses one marker per tag or word bit, independent of all frame values. -/
theorem frameMarks_runs (s : Stacks P) (hw : (s .width).length = w)
    (hs : s .frameWidth = []) (ht : s .tmp = []) :
    frameMarks.Runs ((r+2)*(5*w+2)+1) s
      (Function.update s .frameWidth (List.replicate (frameSize r w) true)) := by
  simpa only [frameMarks,frameSize,hw,hs,List.append_nil] using marks_runs (r+2) s ht

/-- Whether a physical frame is supplied as public initialization, predecessor data,
or a candidate successor. -/
inductive FrameSource | literal | previous | next
  deriving DecidableEq

/-- The physical field supplying this frame. -/
def FrameSource.source : FrameSource → P
  | .literal => metadata
  | .previous | .next => incident

/-- The endpoint checker consumes predecessor and successor data on distinct stacks. -/
def FrameSource.dest : FrameSource → P
  | .literal | .previous => .incoming
  | .next => .outgoing

private def wordPorts (f : FrameSource) : SuccessorFields.WordPort → P
  | .input => f.source
  | .width => .frameWidth
  | .tmp => .tmp
  | .out => f.dest

private theorem wordPorts_injective (f : FrameSource) : Function.Injective (wordPorts (r := r) (k := k) (d := d) f) := by
  intro i j h; cases f <;> cases i <;> cases j <;> simp_all [wordPorts,FrameSource.source,FrameSource.dest]

/-- Consume exactly one fixed-size raw frame. Its tags and canonicality are checked by the
endpoint machine after extraction. -/
def takeFrame (f : FrameSource) : FiniteRoutine P :=
  FiniteRoutine.ofStackCode SuccessorFields.wordCode (wordPorts f) .collect (fun q => decide (q = .done))

/-- The extracted frame preserves every bit, including invalid payloads, and the route
stream now begins with the next field. -/
theorem takeFrame_runs (f : FrameSource) (s : Stacks P) (data tail : List Bool)
    (hin : s f.source = data ++ tail) (hw : s .frameWidth = List.replicate data.length true)
    (ht : s .tmp = []) (he : s f.dest = []) :
    (takeFrame f).Runs (6*data.length+2) s
      (Function.update (Function.update s f.source tail) f.dest data) := by
  let small := s ∘ wordPorts f
  unfold takeFrame
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective f)
    (src := SuccessorFields.wordCode) (normal := fun q => decide (q = .done)) (entry := .collect)
    (exit := .done) rfl rfl (fun q h => by obtain rfl := of_decide_eq_true h; rfl)
    (SuccessorFields.word_runs small data tail hin hw ht) (fun _ => rfl)
  · intro q
    cases f <;> cases q <;> simp_all [small,wordPorts,FrameSource.source,FrameSource.dest]
  · intro p h
    have hi := Ne.symm (h .input)
    have ho := Ne.symm (h .out)
    simp only [wordPorts] at hi ho
    simp [hi,ho]

end TeamSite.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateMeterReset.lean
section

/-! # Restoring the physical private clock at the beginning of each call

The caller retains one trusted unary template. The routine copies it into an empty
loader, restores the template, and spreads the encoded clock symbol across the
right stacks of the added native tape. The first clock symbol remains in finite control.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterReset

open VPVNP RAMTape
variable {g : ℕ}

/-- The two copy ports and the existing first-symbol loader's ports. -/
inductive Port (g : ℕ) where
  | template
  | copyScratch
  | loader (p : TeamPrivateInput.Port g)
  deriving DecidableEq, Fintype

/-- Copy the number of trusted remaining steps and restore the original template. -/
def copy (g : ℕ) : FiniteRoutine (Port g) :=
  FiniteRoutine.ofRoutine (Tally.copyAdd .template (.loader .raw) .copyScratch)

private def source (g N : ℕ) : Tally.State (Port g)
  | .template => N
  | _ => 0

/-- The initial physical port image for a fresh call, with all clock-private scratch empty. -/
def initial (g N : ℕ) : Stacks (Port g) := Tally.encode (source g N)

private def copied (g N : ℕ) : Stacks (Port g) :=
  Tally.encode (Function.update (source g N) (.loader .raw) N)

/-- The terminal physical stacks: the original template, empty scratch, and the encoded
right neighbors of the unary timer. The left timer stacks are outside this port set. -/
def filled (markBits : Fin g → Bool) (N : ℕ) : Stacks (Port g)
  | .template => List.replicate N true
  | .loader (.lane j) => List.replicate (N-1) (markBits j)
  | _ => []

/-- Fixed finite control that performs the copy followed by loading the unary symbols. -/
abbrev State (g : ℕ) := (copy g).State ⊕ TeamPrivateInput.State g

/-- On completion of the unary copy, the original clock-symbol input loader takes
control and records the first symbol in its finite state. -/
def code (markBits : Fin g → Bool) : StackCode (Port g) (State g)
  | .inl q => ((copy g).body.code q).rename id (Option.elim · (.inr .start) Sum.inl)
  | .inr q => (TeamPrivateInput.code (fun _ => markBits) q).rename Port.loader Sum.inr

/-- Entry to the native clock reset fragment. -/
def entry (g : ℕ) : State g := .inl (copy g).body.entry

/-- Exact physical reset steps, independent of the macro input and choices. -/
def steps (g N : ℕ) := (5*N+2) + ((g+4)*(N-1)+3)

private theorem copy_runs (g N : ℕ) : (copy g).Runs (5*N+2) (initial g N) (copied g N) := by
  have run := Tally.copyAdd_runs (.template : Port g) (.loader .raw) .copyScratch
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (source g N) rfl
  change (copy g).Runs (5*N+2) (initial g N) (Tally.encode (Function.update (source g N) (.loader .raw) (0+N))) at run
  simpa only [Nat.zero_add,copied] using run

/-- An elementary finite reset preserving the original trusted template, with a
correct initial head marker on both empty and positive budgets. -/
theorem runs (markBits : Fin g → Bool) (N : ℕ) :
    StackRuns (code markBits) (steps g N) (entry g) (initial g N)
      (.inr (.done (List.replicate N true).head?)) (filled markBits N) := by
  let label (z : Option (copy g).State) : State g := z.elim (.inr .start) Sum.inl
  have row (q) (hc : ((copy g).body.standalone q).returns = false) :
      code markBits (label q) = ((copy g).body.standalone q).rename id label := by
    cases q with
    | none => contradiction
    | some q => rfl
  have first := (copy_runs g N).lift id Function.injective_id label (initial g N) row
  have ident (s : Stacks (Port g)) : installStacks id (initial g N) s = s := by
    funext i; exact installStacks_at Function.injective_id ..
  rw [ident,ident] at first
  have inj : Function.Injective (@Port.loader g) := fun _ _ => Port.loader.inj
  let word := List.replicate N true
  have body := (TeamPrivateInput.runs (fun _ => markBits) word).lift Port.loader inj
    (target := code markBits) Sum.inr (copied g N) (fun _ _ => rfl)
  have before (i : TeamPrivateInput.Port g) : copied g N (.loader i) =
      TeamPrivateInput.store word [] (fun _ => []) i := by
    cases i <;> simp [copied,source,Tally.encode,TeamPrivateInput.store,word]
  have after (i : TeamPrivateInput.Port g) : filled markBits N (.loader i) =
      TeamPrivateInput.store [] [] (fun j => word.tail.map fun _ => markBits j) i := by
    cases i with
    | raw | scratch => rfl
    | lane j => cases N <;> simp [filled,TeamPrivateInput.store,word,List.replicate_succ]
  have outside (p : Port g) (hp : ∀ i, Port.loader i ≠ p) : filled markBits N p = copied g N p := by
    cases p with
    | template | copyScratch => rfl
    | loader i => exact (hp i rfl).elim
  rw [installStacks_eq inj _ _ before,installStacks_frame inj after outside] at body
  have size : TeamPrivateInput.steps g word = (g+4)*(N-1)+3 := by cases N <;> simp [TeamPrivateInput.steps,word,List.replicate_succ]
  rw [size] at body
  exact first.trans body

/-- Embed the reset in the true clock-wrapped site. Its three temporary stacks
are disjoint from the real burst input and from every original private tape. -/
def wired (reg k m g : ℕ) : Port g → TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))
  | .template => .tally .fuel
  | .copyScratch => .reader .tmp
  | .loader .raw => .reader .input
  | .loader .scratch => .reader .size
  | .loader (.lane j) => .user (TeamSite.Layout.site (.track (finProdFinEquiv ((0 : Fin (m+1)),j),true)))

/-- Distinct reset ports are distinct actual site stacks. -/
theorem wired_injective (reg k m g : ℕ) : Function.Injective (wired reg k m g) := by
  rintro (_ | _ | (_ | _ | i)) (_ | _ | (_ | _ | j)) eq <;> simp_all [wired,TeamSite.Layout.site]

/-- A linked reset on the physical processor leaves all unrelated processor stacks
untouched and replaces exactly the timer lane values. -/
theorem runs_wired {reg k m : ℕ} {Q : Type} (markBits : Fin g → Bool) (N : ℕ)
    (target : StackCode (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))) Q) (label : State g → Q)
    (s : Stacks (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))))
    (ready : ∀ i, s (wired reg k m g i) = initial g N i)
    (rows : ∀ q, (code markBits q).returns = false →
      target (label q) = (code markBits q).rename (wired reg k m g) label) :
    StackRuns target (steps g N) (label (entry g)) s (label (.inr (.done (List.replicate N true).head?)))
      (installStacks (wired reg k m g) s (filled markBits N)) := by
  have run := (runs markBits N).lift _ (wired_injective reg k m g) label s rows
  rwa [installStacks_eq (wired_injective reg k m g) _ _ ready] at run

end TeamPrivateMeterReset

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateMeterCallBanks.lean
section

/-! # Physical banks of a private call with a trusted time budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterCall

open VPVNP.RAMTape TeamPrivateTape
variable {Q Γ : Type} {m g : ℕ}

/-- The caller's template, three reset stacks, and the entire private data bank. -/
inductive Port (m g : ℕ) where
  | template | copyScratch | meterRaw | meterScratch
  | native (p : TeamPrivateInput.NativePort (m+1) g)
  deriving DecidableEq, Fintype

/-- The physical data tape is shifted by one position to leave tape zero for the timer. -/
def dataPorts (i : Fin m) (p : TeamPrivateInput.Port g) : Port m g :=
  .native (TeamPrivateInput.ports i.succ p)

/-- The private track bank including the additional clock tape. -/
def trackPort (p : TeamPrivateTape.Port ((m+1)*g)) : Port m g := .native (.inr p)

/-- The reset routine writes the right neighbors of the first tape. -/
def meterPorts : TeamPrivateMeterReset.Port g → Port m g
  | .template => .template
  | .copyScratch => .copyScratch
  | .loader .raw => .meterRaw
  | .loader .scratch => .meterScratch
  | .loader (.lane j) => trackPort (finProdFinEquiv ((0 : Fin (m+1)),j),true)

/-- Independent input loader ports. -/
theorem dataPorts_injective (i : Fin m) : Function.Injective (dataPorts (g := g) i) :=
  fun _ _ h => TeamPrivateInput.ports_injective i.succ (Port.native.inj h)

/-- Independent private tape ports. -/
theorem trackPort_injective : Function.Injective (trackPort (m := m) (g := g)) :=
  fun _ _ h => Sum.inr_injective (Port.native.inj h)

/-- Independent meter reset ports. -/
theorem meterPorts_injective : Function.Injective (meterPorts (m := m) (g := g)) := by
  rintro (_ | _ | (_ | _ | i)) (_ | _ | (_ | _ | j)) h <;> simp_all [meterPorts,trackPort]

/-- Install the call in the processor containing the startup-generated template. -/
def wired (reg k m g : ℕ) : Port m g → TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))
  | .template => .tally .fuel
  | .copyScratch => .reader .tmp
  | .meterRaw => .reader .input
  | .meterScratch => .reader .size
  | .native p => .user (TeamSite.Layout.site (TeamSite.privateTape p))

/-- Every private port has its own physical stack. -/
theorem wired_injective (reg k m g : ℕ) : Function.Injective (wired reg k m g) := by
  rintro (_ | _ | _ | _ | i) (_ | _ | _ | _ | j) h <;> simp_all [wired]
  exact TeamSite.privateTape_injective (TeamSite.Layout.site_injective h)

/-- Before loading, the true burst and the trusted template are on disjoint stacks. -/
def initial (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native p => TeamPrivateInput.initial bs p
  | _ => []

/-- Input has been loaded, the timer tape is still blank. -/
def loaded (M : TeamSite.Macro Q Γ m g) (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native p => TeamPrivateInput.loaded M.alphabet M.digit M.inputTape.succ bs p
  | _ => []

/-- The actual binary tracks of the loaded data and the separate clock tape. -/
def timedInput (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :=
  tracks M.alphabet (TeamPrivateTimeout.timedTapes M.alphabet.blank mark [] N
    (input M.alphabet.blank M.digit M.inputTape bs))

/-- The physical bank immediately before entering the bounded native simulator. -/
def clocked (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native (.inr p) => bank (timedInput M mark bs N) p
  | _ => []

/-- After a return the persistent clock template is ready for the next call. -/
def finished (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | _ => []

/-- Initial scanned bits are computed from the first pop of each loader. -/
def timedHeads (M : TeamSite.Macro Q Γ m g) (mark : Γ) (data timer : Option Bool) :
    Fin ((m+1)*g) → Bool := fun i =>
  let (t,j) := finProdFinEquiv.symm i
  Fin.cases (M.alphabet.bits (timer.elim M.alphabet.blank (fun _ => mark)) j)
    (fun v => TeamPrivateInput.headBits M.alphabet M.digit M.inputTape data (finProdFinEquiv (v,j))) t

/-- The two returned loader heads are the actual scanned symbols of the timed machine. -/
theorem timedHeads_eq (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    timedHeads M mark bs.head? (List.replicate N true).head? = heads (timedInput M mark bs N) := by
  funext i
  obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  refine Fin.cases ?_ (fun v => ?_) t
  · cases N <;> simp [timedHeads,timedInput,heads,tracks,TeamPrivateTimeout.timedTapes,
      TeamPrivateTimeout.meter,SymbolTape.track,List.replicate_succ]
  · simp [timedHeads,TeamPrivateInput.headBits_eq,heads,timedInput,tracks,TeamPrivateTimeout.timedTapes]

open private loaded_at loaded_outside from OAI.Computability.BorderVNP.TeamGuard

/-- Installing the small loader's terminal image gives the full loaded bank. -/
theorem install_data (M : TeamSite.Macro Q Γ m g) (bs : List Bool) (N : ℕ) :
    installStacks (dataPorts M.inputTape) (initial bs N)
      (TeamPrivateInput.store [] [] (fun j => bs.tail.map (fun b => M.alphabet.bits (M.digit b) j))) =
      loaded M bs N := by
  apply installStacks_frame (dataPorts_injective M.inputTape)
  · exact loaded_at M.alphabet M.digit M.inputTape.succ bs
  · intro p outside
    cases p with
    | native p =>
      exact loaded_outside M.alphabet M.digit M.inputTape.succ bs p
        (fun j h => outside j (congrArg Port.native h))
    | _ => rfl

/-- The clock reset encounters the saved true template and empty private reset scratch. -/
theorem loaded_meter (M : TeamSite.Macro Q Γ m g) (bs : List Bool) (N : ℕ)
    (p : TeamPrivateMeterReset.Port g) :
    loaded M bs N (meterPorts p) = TeamPrivateMeterReset.initial g N p := by
  cases p with
  | template | copyScratch => rfl
  | loader p =>
    cases p with
    | raw | scratch => rfl
    | lane j => simp [loaded,meterPorts,trackPort,TeamPrivateInput.loaded,bank,tracks,input,SymbolTape.track]
                rfl

/-- Installing the restored meter preserves the burst tape and produces the timed bank. -/
theorem install_meter (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    installStacks meterPorts (loaded M bs N) (TeamPrivateMeterReset.filled (M.alphabet.bits mark) N) =
      clocked M mark bs N := by
  apply installStacks_frame meterPorts_injective
  · rintro (_ | _ | (_ | _ | j)) <;> try rfl
    cases N <;> simp [clocked,meterPorts,trackPort,timedInput,bank,tracks,SymbolTape.track,
      TeamPrivateTimeout.timedTapes,TeamPrivateTimeout.meter,TeamPrivateMeterReset.filled]
  · rintro (_ | _ | _ | _ | (b | ⟨i,side⟩)) outside <;> try rfl
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    revert outside
    refine Fin.cases ?_ (fun v => ?_) t
    · intro outside
      cases side with
      | true => exact (outside (.loader (.lane j)) rfl).elim
      | false => cases N <;> simp [clocked,loaded,TeamPrivateInput.loaded,timedInput,bank,tracks,
          SymbolTape.track,input,TeamPrivateTimeout.timedTapes,TeamPrivateTimeout.meter,Ne.symm (Fin.succ_ne_zero M.inputTape)]
    · intro _
      cases side <;> simp [clocked,loaded,TeamPrivateInput.loaded,timedInput,bank,tracks,
        input,TeamPrivateTimeout.timedTapes]

/-- Cleaning all simulated tracks leaves only the trusted caller template. -/
theorem install_empty (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    installStacks trackPort (clocked M mark bs N) (fun _ => []) = finished N := by
  apply installStacks_frame trackPort_injective
  · intro _; rfl
  rintro (_ | _ | _ | _ | (b | p)) outside <;> try rfl
  exact (outside p rfl).elim

end TeamPrivateMeterCall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateMeterCall.lean
section

/-! # Complete fixed private code with per-call initialization of the native timer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterCall

open VPVNP.RAMTape TeamPrivateTape
variable {Q Γ : Type} {m g : ℕ}

/-- Finite private control remembers the first burst digit during the independent clock reset. -/
inductive Control (Q : Type) (m g : ℕ) where
  | load (q : TeamPrivateInput.State g)
  | reset (inputHead : Option Bool) (q : TeamPrivateMeterReset.State g)
  | run (q : TeamPrivateFragment.Label Q ((m+1)*g))
  | result (out : Option Bool)

noncomputable instance [Fintype Q] : Fintype (Control Q m g) := derive_fintype% _

private def dataLabel : TeamPrivateInput.State g → Control Q m g
  | .done h => .reset h (TeamPrivateMeterReset.entry g)
  | q => .load q

private def resetLabel (M : TeamSite.Macro Q Γ m g) (mark : Γ) (data : Option Bool) :
    TeamPrivateMeterReset.State g → Control Q m g
  | .inr (.done meter) => .run (.inl (.ready M.start (timedHeads M mark data meter)))
  | q => .reset data q

/-- Fixed program loading both tapes and clearing all private tape stacks at the signed return. -/
noncomputable def code (M : TeamSite.Macro Q Γ m g) (mark : Γ) : StackCode (Port m g) (Control Q m g)
  | .load q => (TeamPrivateInput.code (fun b => M.alphabet.bits (M.digit b)) q).rename
      (dataPorts M.inputTape) dataLabel
  | .reset data q => (TeamPrivateMeterReset.code (M.alphabet.bits mark) q).rename
      meterPorts (resetLabel M mark data)
  | .run q => TeamPrivateFragment.rows
      (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      trackPort Control.run Control.result q
  | .result out => .halt out.isSome

/-- Exact elementary steps of both deterministic loaders, the timed native simulation, and cleanup. -/
def steps {m g : ℕ} (bs : List Bool) (N n : ℕ) (u : Fin ((m+1)*g) → Track) :=
  TeamPrivateInput.steps g bs + TeamPrivateMeterReset.steps g N +
    (n * (2*((m+1)*g)+2) + 1 + TeamPrivateCleanup.steps (bank u))

/-- A physical call replays the exact native choices and returns with its reusable template intact. -/
theorem run_input (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ)
    {n choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      n M.start (timedInput M mark bs N) choices out u) (suffix : List Bool) :
    StackRuns (TeamPrivateFragment.replay (code M mark)) (steps bs N n u)
      (.load .start, choices ++ suffix) (initial bs N) (.result out, suffix) (finished N) := by
  have loadRun := (TeamPrivateInput.runs (fun b => M.alphabet.bits (M.digit b)) bs).lift
    (dataPorts M.inputTape) (dataPorts_injective M.inputTape) dataLabel (initial bs N)
    (target := code M mark) (by
      intro q h
      cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  have before (p : TeamPrivateInput.Port g) : initial bs N (dataPorts M.inputTape p) =
      TeamPrivateInput.store bs [] (fun _ => []) p := by cases p <;> rfl
  rw [installStacks_eq (dataPorts_injective M.inputTape) _ _ before,install_data] at loadRun
  have resetRun := (TeamPrivateMeterReset.runs (M.alphabet.bits mark) N).lift
    meterPorts meterPorts_injective (resetLabel M mark bs.head?) (loaded M bs N)
    (target := code M mark) (by
      intro q h
      rcases q with (q | q)
      · rfl
      · cases q <;> first | rfl | simp [TeamPrivateMeterReset.code,TeamPrivateInput.code,StackOp.rename] at h)
  rw [installStacks_eq meterPorts_injective _ _ (loaded_meter M bs N),install_meter] at resetRun
  simp only [resetLabel,timedHeads_eq] at resetRun
  have run := TeamPrivateFragment.run_linked native trackPort trackPort_injective Control.run Control.result
    (code M mark) (fun _ => rfl) (clocked M mark bs N) suffix
  rw [installStacks_eq trackPort_injective (clocked M mark bs N) (bank (timedInput M mark bs N))
    (fun _ => rfl),install_empty] at run
  exact (TeamPrivateFragment.replay_segment (loadRun.trans resetRun) (choices ++ suffix)).trans run

/-- Embed the entire clocked call at named labels of the physical site. Other caller stacks retain
their contents, and the entry's private choice suffix is returned without consuming extra bits. -/
theorem run_wired {reg k : ℕ} {R : Type} (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ)
    {n choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      n M.start (timedInput M mark bs N) choices out u) (suffix : List Bool)
    (target : StackCode (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))) R)
    (label : Control Q m g → R) (base : Stacks (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))))
    (ready : ∀ p, base (wired reg k m g p) = initial bs N p)
    (rows : ∀ q, (code M mark q).returns = false → target (label q) =
      (code M mark q).rename (wired reg k m g) label) :
    StackRuns (TeamPrivateFragment.replay target) (steps bs N n u)
      (label (.load .start), choices ++ suffix) base (label (.result out), suffix)
      (installStacks (wired reg k m g) base (finished N)) := by
  have lift := TeamLink.replay_lift (run_input M mark bs N native suffix) target (wired reg k m g)
    (wired_injective reg k m g) label base rows
  rwa [installStacks_eq (wired_injective reg k m g) _ _ ready] at lift

end TeamPrivateMeterCall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateMeterCallCost.lean
section

/-! # Physical time for the trusted private clock, including resetting and cleaning its tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterCall

open TeamPrivateTape
variable {Q Γ : Type} {m g : ℕ}

private theorem cells_eq_sum (a : Alphabet Γ g) {v : ℕ} (ts : Fin v → SymbolTape Γ) :
    cells (tracks a ts) = ∑ i : Fin v, ∑ j : Fin g,
      (((ts i).track a j).left.length + ((ts i).track a j).right.length) := by
  unfold cells tracks
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun z : Fin v × Fin g =>
    ((ts z.1).track a z.2).left.length + ((ts z.1).track a z.2).right.length) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]

/-- The initial tapes occupy at most one encoded input string and one encoded unary clock. -/
theorem timedInput_cells_le (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    cells (timedInput M mark bs N) ≤ (N+bs.length)*g := by
  rw [timedInput,cells_eq_sum,Fin.sum_univ_succ]
  simp only [TeamPrivateTimeout.timedTapes,Fin.cons_zero,Fin.cons_succ]
  rw [← cells_eq_sum]
  have data := input_cells_le M.alphabet M.digit M.inputTape bs
  have timer : ∑ j : Fin g, (((TeamPrivateTimeout.meter M.alphabet.blank mark [] N).track M.alphabet j).left.length +
        ((TeamPrivateTimeout.meter M.alphabet.blank mark [] N).track M.alphabet j).right.length) ≤ N*g := by
    cases N <;> simp [TeamPrivateTimeout.meter,SymbolTape.track]
    nlinarith
  rw [Nat.add_mul]
  exact Nat.add_le_add timer data

/-- A uniform linear physical time bound in the actual burst, unary budget, and native steps. -/
theorem steps_le (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) {n choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      n M.start (timedInput M mark bs N) choices out u) :
    steps bs N n u ≤ (2*g+4)*bs.length + (2*g+9)*N + n*(3*((m+1)*g)+2) + 2*((m+1)*g)+10 := by
  have cleanup := TeamPrivateFragment.run_cost_le native
  have init := timedInput_cells_le M mark bs N
  have len : bs.tail.length ≤ bs.length := by simp
  have reset : N-1 ≤ N := Nat.sub_le ..
  have lenBound := Nat.mul_le_mul_left (g+4) len
  have resetBound := Nat.mul_le_mul_left (g+4) reset
  unfold steps TeamPrivateInput.steps TeamPrivateMeterReset.steps
  nlinarith

end TeamPrivateMeterCall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamLocalClockStartup.lean
section

/-!
# Entering the clocked processor from its physical successor link

The receiver decodes into the ISA and clock registers, reconstructs its finite
instruction label and initializes its remaining global budget. A prior accepted
halt checks its elapsed time before propagating. Processor zero enters at its
public instruction label
with the canonical time-zero architecture.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

/-- Fixed entry labels for processor zero, the incident decoder, PC lookup and clock guard. -/
inductive State (p r : ℕ) where
  | first (pc : Fin p) | decode (q : (Codec.decode r).State)
  | lookup (q : TeamLocalClockPC.State p) | clock (pc : Fin p) (q : StartupState)
  | haltClock (q : SuccessorCap.State) | done (result : Outcome p)
  deriving Fintype

private def afterDecode : Option (Codec.decode r).State → State p r
  | some q => .decode q
  | none => .lookup .status

private def afterLookup : TeamLocalClockPC.State p → State p r
  | .done (.live pc) => .clock pc (.scan (.left true))
  | .done .accepted => .haltClock (.left true)
  | .done .reject => .done .reject
  | q => .lookup q

private def afterClock (pc : Fin p) : StartupState → State p r
  | .done ok => .done (if ok then .live pc else .reject)
  | q => .clock pc q

private abbrev pcPorts : TeamLocalClockPC.Port → Port r k :=
  codecPorts ∘ TeamLocalClockPC.framePorts

private abbrev meterPorts : ISA.Port 6 0 → Port r k := Port.clock ∘ TeamLocalClock.Port.meter

private def haltPorts : TapeWord.ScanPort → Port r k
  | .left => meterPorts (.reg 2)
  | .right => meterPorts (.reg 1)
  | .tmp => meterPorts (.work 0)
  | .out => meterPorts (.work 1)

private theorem haltPorts_injective : Function.Injective (@haltPorts r k) := by
  intro x y h
  cases x <;> cases y <;> simp_all [haltPorts, meterPorts]

private def afterHaltClock : SuccessorCap.State → State p r
  | .done ok => .done (if ok then .accepted else .reject)
  | q => .haltClock q

/-- The fixed control for starting a processor. Runtime width, clock budgets and the incoming
PC do not enter its instruction table. The outgoing terminal is available to a caller. -/
def code (p r k : ℕ) : StackCode (Port r k) (State p r)
  | .first pc => .goto (.done (.live pc))
  | .decode q => ((Codec.decode r).body.code q).rename codecPorts afterDecode
  | .lookup q => (TeamLocalClockPC.code p q).rename pcPorts afterLookup
  | .clock pc q => (startupCode q).rename meterPorts (afterClock pc)
  | .haltClock q => (SuccessorCap.code q).rename haltPorts afterHaltClock
  | .done .reject => .halt false
  | .done _ => .halt true

/-- Start of the noninitial processor's incident-message decoder. -/
def entry (p r : ℕ) : State p r := .decode (Codec.decode r).body.entry

private theorem decode_run (pub : Fin k → Word w) (f : Frame w r) (H limit max : Word w)
    (suffix : List Bool) :
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3) (entry p r)
      (input pub H limit max (f.bits ++ suffix)) (.lookup .status)
      (decoded pub f H limit max suffix) := by
  let start := input (r := r) pub H limit max (f.bits ++ suffix)
  have h := (Codec.decode_runs f suffix).lift (target := code p r k) codecPorts
    codecPorts_injective afterDecode start (fun q hh => by cases q <;> first | rfl | contradiction)
  have eq := installStacks_eq codecPorts_injective start (Codec.incoming r w (f.bits ++ suffix))
    (fun u => installStacks_at codecPorts_injective _ _ u)
  rw [eq, decoded_install] at h
  exact h

private theorem pcRows (q : TeamLocalClockPC.State p)
    (hq : (TeamLocalClockPC.code p q).returns = false) :
    code p r k (afterLookup q) = (TeamLocalClockPC.code p q).rename pcPorts afterLookup := by
  cases q with
  | done o => cases o <;> contradiction
  | _ => rfl

private theorem lookup_run (pub : Fin k → Word w) (pcWord elapsed : Word w)
    (regs : Fin r → Word w) (H limit max : Word w) (suffix : List Bool) :
    let f := Frame.live pcWord regs elapsed
    let s := decoded pub f H limit max suffix
    StackRuns (code p r k) (4 * w + 4) (.lookup .status) s
      (afterLookup (.done (TeamLocalClockPC.lookup p pcWord.val))) s := by
  intro f s
  let ports : TeamLocalClockPC.Port → Port r k := pcPorts
  have inj : Function.Injective ports :=
    codecPorts_injective.comp TeamLocalClockPC.framePorts_injective
  have ht (i) : s (ports i) = Codec.bank f suffix (TeamLocalClockPC.framePorts i) :=
    decoded_codec pub f H limit max suffix _
  have hs := TeamLocalClockPC.live_run p (s ∘ ports) [] (ht .tag) (ht .tmp)
  have lifted := hs.lift ports inj afterLookup s pcRows
  rw [installStacks_eq inj s (s ∘ ports) (fun _ => rfl)] at lifted
  have hp : (s ∘ ports) .pc = wordBits pcWord := (ht .pc).trans rfl
  rw [hp, length_wordBits, TapeWord.value_wordBits] at lifted
  exact lifted

private theorem clock_run (pub : Fin k → Word w) (f : Frame w r) (pc : Fin p)
    (H limit max : Word w) (suffix : List Bool) :
    ∃ t ≤ 8 * w + 2 + 150 * (w + 1) ^ 2,
      StackRuns (code p r k) t (.clock pc (.scan (.left true))) (decoded pub f H limit max suffix)
        (.done (if f.elapsed ≤ limit then .live pc else .reject))
        (decoded pub f H (if f.elapsed ≤ limit then packed w (limit.val - f.elapsed.val)
          else limit) max suffix) := by
  obtain ⟨t, ht, hr⟩ := startup_run H limit f.elapsed 0 (0 : Word w) []
  let s := decoded pub f H limit max suffix
  have inj : Function.Injective (@meterPorts r k) :=
    fun _ _ he => TeamLocalClock.Port.meter.inj (Port.clock.inj he)
  have lifted := hr.lift (target := code p r k) meterPorts inj (afterClock pc) s
    (fun q h => by cases q <;> first | rfl | contradiction)
  have he := installStacks_eq inj s
    (ISA.bank Fin.elim0 0 (startupRegisters H limit f.elapsed 0) []) (fun _ => rfl)
  rw [he] at lifted
  refine ⟨t, ht, ?_⟩
  by_cases h : f.elapsed ≤ limit <;>
    simpa only [s, h, decide_true, decide_false, afterClock, startupRegisters, Bool.false_eq_true,
      ite_false, ite_true, meter_install] using lifted

/-- The actual checked predecessor's words initialize both register banks. A valid program label
is recovered exactly, and clock overruns reject before the first opcode. -/
theorem live_run (pub : Fin k → Word w) (pc : Fin p) (fits : p ≤ 2 ^ w)
    (regs : Fin r → Word w) (H limit elapsed max : Word w) (suffix : List Bool) :
    let f := Frame.live (packed w pc.val) regs elapsed
    ∃ t ≤ (r + 2) * (6 * w + 2) + 3 + (4 * w + 4) + (8 * w + 2 + 150 * (w + 1) ^ 2),
      StackRuns (code p r k) t (entry p r) (input pub H limit max (f.bits ++ suffix))
        (.done (if elapsed ≤ limit then .live pc else .reject))
        (decoded pub f H (if elapsed ≤ limit then packed w (limit.val - elapsed.val)
          else limit) max suffix) := by
  intro f
  have first := decode_run (p := p) pub f H limit max suffix
  have second := lookup_run (p := p) pub (packed w pc.val) elapsed regs H limit max suffix
  dsimp only at second
  rw [TeamLocalClockPC.lookup_packed pc fits] at second
  obtain ⟨t, ht, last⟩ := clock_run pub f pc H limit max suffix
  exact ⟨_, by omega, (first.trans second).trans last⟩

/-- A live wire PC outside the finite instruction table rejects without changing the incoming
fields, even if the word encoding itself is otherwise well formed. -/
theorem invalidPC_run (pub : Fin k → Word w) (pcWord elapsed : Word w) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) (invalid : p ≤ pcWord.val) :
    let f := Frame.live pcWord regs elapsed
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3 + (4 * w + 4)) (entry p r)
      (input pub H limit max (f.bits ++ suffix)) (.done .reject)
      (decoded pub f H limit max suffix) := by
  intro f
  have second := lookup_run (p := p) pub pcWord elapsed regs H limit max suffix
  dsimp only at second
  rw [(TeamLocalClockPC.lookup_reject_iff ..).mpr invalid] at second
  exact (decode_run pub f H limit max suffix).trans second

/-- A canonical accepted frame propagates exactly when its elapsed tick fits the
public cap. This comparison restores all operands and leaves the suffix intact. -/
theorem halted_run (p : ℕ) (pub : Fin k → Word w) (H limit elapsed max : Word w)
    (suffix : List Bool) :
    let f : Frame w r := .accepted elapsed
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3 + 2 + (8 * w + 2)) (entry p r)
      (input pub H limit max (f.bits ++ suffix))
      (.done (if elapsed ≤ limit then .accepted else .reject))
      (decoded pub f H limit max suffix) := by
  intro f
  let s := decoded pub f H limit max suffix
  have h := TeamLocalClockPC.halted_run p (s ∘ pcPorts) []
    (decoded_codec pub f H limit max suffix .tag)
  have inj : Function.Injective (@pcPorts r k) :=
    codecPorts_injective.comp TeamLocalClockPC.framePorts_injective
  have last := h.lift pcPorts inj afterLookup s pcRows
  rw [installStacks_eq inj s (s ∘ pcPorts) (fun _ => rfl)] at last
  have guard := SuccessorCap.run_lift haltPorts haltPorts_injective
    (target := code p r k) afterHaltClock
    (by intro q hq; cases q <;> first | rfl | contradiction) s
    (show (wordBits elapsed).length = (wordBits limit).length by simp) rfl rfl
  change StackRuns _ (8 * (wordBits elapsed).length + 2) _ _
    (afterHaltClock (.done (decide (TapeWord.value (wordBits elapsed) ≤
      TapeWord.value (wordBits limit))))) _ at guard
  simp only [length_wordBits, TapeWord.value_wordBits, afterHaltClock, decide_eq_true_eq] at guard
  exact ((decode_run pub f H limit max suffix).trans last).trans guard

/-- Processor zero starts at the public label with the canonical initial register frame, zero
elapsed ticks and full global budget. It has no predecessor wire to read. -/
theorem first_run (pub : Fin k → Word w) (pc : Fin p) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) :
    let f := initial (packed w pc.val) regs
    let s := decoded pub f H limit max suffix
    StackRuns (code p r k) 1 (.first pc) s (.done (.live pc)) s :=
  .cons (.goto rfl) (.nil ..)

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamLocalClockFinish.lean
section

/-!
# Emitting and checking the computed successor frame

A continuing handoff copies the architectural registers, the elapsed clock and
a binary word generated from the retained finite PC. An accepted halt copies
one canonical zero word into all instruction fields. Register contents in the
architectural bank are preserved in both cases. The computed stream is compared
with the actual successor-link bits; the last processor simply requires a halt.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Finish

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k : ℕ}

/-- Only these three extra bit stacks are needed outside the shared loop bank. -/
inductive Port (r k : ℕ) where
  | clock (u : TeamLocalClock.Port r k)
  | payload | candidate | tmp
  deriving DecidableEq, Fintype

/-- The terminal outcome or the retained program-counter label for a live handoff. -/
inductive Mode (p : ℕ) where
  | accepted | live (pc : Fin p)
  deriving Fintype

/-- The bit for the physical outgoing register frame. -/
def Mode.halted : Mode p → Bool
  | .accepted => true
  | .live _ => false

/-- Integer literal to be staged into the PC/zero word workspace. -/
def Mode.pcValue : Mode p → ℕ
  | .accepted => 0
  | .live pc => pc.val

/-- Exact typed frame read from the current architectural registers and cumulative time. -/
def frame (mode : Mode p) (regs : Fin r → Word w) (elapsed : Word w) : Frame w r :=
  match mode with
  | .accepted => .accepted elapsed
  | .live pc => .live (packed w pc.val) regs elapsed

/-- Fixed layout for arbitrary actual candidate bits and an in-progress encoded payload. -/
def bank (core : Stacks (TeamLocalClock.Port r k)) (payload candidate : List Bool) : Stacks (Port r k)
  | .clock u => core u
  | .payload => payload
  | .candidate => candidate
  | .tmp => []

private theorem install_clock (core core' : Stacks (TeamLocalClock.Port r k)) (payload raw : List Bool) :
    installStacks Port.clock (bank core payload raw) core' = bank core' payload raw := by
  funext p
  cases p with
  | clock i => exact installStacks_at (fun _ _ he => Port.clock.inj he) _ _ _
  | payload | candidate | tmp => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

private def sources (mode : Mode p) : List (TeamLocalClock.Port r k) :=
  .meter (.reg 5) :: (List.ofFn fun j : Fin r => if mode.halted then .meter (.reg 5) else .isa (.reg j)) ++
    [.meter (.reg 2)]

private def copyFields : List (TeamLocalClock.Port r k) → FiniteRoutine (Port r k)
  | [] => .ret
  | x :: xs => (copyFields xs).followedBy (SuccessorFields.prependCopy (.clock x) .payload .tmp)

private theorem copy_fields_run (fields : List (TeamLocalClock.Port r k))
    (core : Stacks (TeamLocalClock.Port r k)) (payload raw : List Bool) (width : ℕ)
    (hw : ∀ i ∈ fields, (core i).length = width) :
    (copyFields fields).Runs (fields.length*(5*width+2)+1) (bank core payload raw)
      (bank core (fields.flatMap core ++ payload) raw) := by
  induction fields with
  | nil => simp only [copyFields, List.length_nil, zero_mul, zero_add, List.flatMap_nil, List.nil_append]; exact Routine.runs_ret _
  | cons x xs ih =>
    have tail := ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
    let mid := bank core (xs.flatMap core ++ payload) raw
    have hp := SuccessorFields.prependCopy_runs (Port.clock x) Port.payload Port.tmp
      (by simp) (by simp) (by simp) mid rfl
    have he : Function.update mid Port.payload (core x ++ (xs.flatMap core ++ payload)) =
        bank core ((x::xs).flatMap core ++ payload) raw := by
      funext i; cases i <;> simp [bank, mid, List.append_assoc]
    change (SuccessorFields.prependCopy (Port.clock x) Port.payload Port.tmp).Runs (5*(core x).length+2)
      mid (Function.update mid Port.payload (core x ++ (xs.flatMap core ++ payload))) at hp
    rw [he, hw x (List.mem_cons_self ..)] at hp
    rw [show (x::xs).length*(5*width+2)+1 = (xs.length*(5*width+2)+1)+(5*width+2) by simp only [List.length_cons, Nat.succ_mul]; omega]
    exact tail.followedBy hp

private def literal (n : ℕ) : FiniteRoutine (Port r k) :=
  ((ISA.loadLiteral n (5 : Fin 6)).onPorts TeamLocalClock.Port.meter).onPorts Port.clock

private theorem literal_run (n : ℕ) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (regs : Fin 6 → Word w) (max : Word w) (stamp payload raw : List Bool) :
    (literal n).Runs (8*w+3) (bank (banks pub s regs max stamp) payload raw)
      (bank (banks pub s (Function.update regs 5 (packed w n)) max stamp) payload raw) := by
  have hm := meter_runs pub s regs _ max stamp (ISA.loadLiteral_run n (5 : Fin 6) Fin.elim0 (0 : Word w) regs [])
  simpa only [literal, packed, install_clock] using ((ISA.loadLiteral n (5 : Fin 6)).onPorts TeamLocalClock.Port.meter).runs_onPorts
    (fun _ _ he => Port.clock.inj he) (bank (banks pub s regs max stamp) payload raw) hm

/-- The physical serializer stages the actual PC literal and clears its workspace before
return. For a halt its all-zero PC word also supplies every canonical zero register. -/
def serialize (mode : Mode p) : FiniteRoutine (Port r k) :=
  (((literal mode.pcValue).followedBy (copyFields (sources mode))).followedBy
    (.ofRoutine (Routine.push .payload mode.halted))).followedBy (literal 0)

private theorem source_data (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp : List Bool) :
    let reg := Function.update (chargeRegisters l g elapsed 0) 5 (packed w mode.pcValue)
    let core := banks pub s reg max stamp
    (sources (r := r) (k := k) mode).flatMap core = (frame mode s.reg elapsed).words.flatMap wordBits ∧
      ∀ i ∈ sources mode, (core i).length = w := by
  intro reg core
  cases mode with
  | live pc =>
    constructor
    · simp [sources, Mode.halted, Mode.pcValue, frame, Frame.words, core, banks, reg, ISA.bank,
        chargeRegisters]
      rw [List.flatMap_def, List.flatMap_def, List.map_ofFn, List.map_ofFn]; rfl
    · intro i hi
      simp [sources, Mode.halted] at hi
      rcases hi with h | ⟨j, h⟩ | h <;> subst i <;>
        simp [core, banks, reg, ISA.bank, ISA.configBank, chargeRegisters]
  | accepted =>
    constructor
    · simp [sources, Mode.halted, Mode.pcValue, frame, Frame.words, core, banks, reg, ISA.bank,
        chargeRegisters, List.ofFn_const]
      rw [List.flatMap_def, List.flatMap_def, List.map_replicate, List.map_replicate]; rfl
    · intro i hi
      simp [sources, Mode.halted] at hi
      rcases hi with h | ⟨j, h⟩ | h <;> subst i <;> simp [core, banks, reg, ISA.bank, chargeRegisters]

/-- Finish serialization yields precisely the typed frame and restores the original clock
and architectural bank. Its cost is linear in the physical word width. -/
theorem serialize_run (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp raw : List Bool) :
    let core := banks pub s (chargeRegisters l g elapsed 0) max stamp
    (serialize (r := r) (k := k) mode).Runs (2*(8*w+3)+(r+2)*(5*w+2)+2) (bank core [] raw)
      (bank core (frame mode s.reg elapsed).bits raw) := by
  intro core
  let regs := chargeRegisters l g elapsed 0
  let mid := Function.update regs 5 (packed w mode.pcValue)
  let arch := banks pub s mid max stamp
  let f := frame mode s.reg elapsed
  have load := literal_run mode.pcValue pub s regs max stamp [] raw
  obtain ⟨hbits, hwidth⟩ := source_data mode pub s l g elapsed max stamp
  have copy := copy_fields_run (sources mode) arch [] raw w hwidth
  have hcount : (sources (r := r) (k := k) mode).length = r+2 := by simp [sources]
  change (sources mode).flatMap arch = f.words.flatMap wordBits at hbits
  rw [hbits, List.append_nil, hcount] at copy
  have htag : (FiniteRoutine.ofRoutine (Routine.push (Port.payload : Port r k) mode.halted)).Runs 1
      (bank arch (f.words.flatMap wordBits) raw) (bank arch f.bits raw) := by
    have hp := Routine.runs_push (Port.payload : Port r k) mode.halted (bank arch (f.words.flatMap wordBits) raw)
    have eq : Function.update (bank arch (f.words.flatMap wordBits) raw) .payload
        (mode.halted :: (f.words.flatMap wordBits)) = bank arch f.bits raw := by
      funext z; cases z <;> cases mode <;> simp [f, frame, Frame.bits, Frame.halted, Mode.halted, bank]
    rw [← eq]; exact hp
  have clear := literal_run 0 pub s mid max stamp f.bits raw
  have he : Function.update mid 5 (packed w 0) = regs := by
    funext j; fin_cases j <;> rfl
  rw [he] at clear
  have total := ((load.followedBy copy).followedBy htag).followedBy clear
  rw [show 2*(8*w+3)+(r+2)*(5*w+2)+2 = (((8*w+3)+((r+2)*(5*w+2)+1))+1)+(8*w+3) by ring]
  exact total

/-- The fixed sender controller compares the computed physical frame against the
shared candidate, or directly tests the final halt on the last processor. -/
inductive Label (p r k : ℕ) where
  | enter (mode : Mode p) (last : Bool)
  | write (mode : Mode p) (q : (serialize (r := r) (k := k) mode).State)
  | compare (q : CompareState)
  | done (ok : Bool)
  deriving Fintype

private def cmpPorts : Bool → Port r k
  | false => .payload
  | true => .candidate

private def cmpLabel : CompareState → Label p r k
  | .done ok => .done ok
  | q => .compare q

/-- The sender and last-processor controls have no nondeterministic rows. -/
def rows : StackCode (Port r k) (Label p r k)
  | .enter mode last => .goto (if last then .done mode.halted else .write mode (serialize mode).body.entry)
  | .write mode q => ((serialize mode).body.code q).rename id (fun next => next.elim (.compare (.left true)) (.write mode))
  | .compare q => (compareCode q).rename cmpPorts cmpLabel
  | .done ok => .halt ok

/-- With no successor, a processor must have accepted. No guessed link or path choice
is introduced. -/
theorem last_run (mode : Mode p) (s : Stacks (Port r k)) :
    StackRuns rows 1 (.enter mode true) s (.done mode.halted) s :=
  .cons (.goto (by simp [rows])) (.nil ..)

/-- On a nonfinal processor exactly the computed frame passes the successor comparison.
The architecture, elapsed time, local probe stamp, and read cap are unaffected. -/
theorem successor_run (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp raw : List Bool) :
    let core := banks pub s (chargeRegisters l g elapsed 0) max stamp
    let f := frame mode s.reg elapsed
    ∃ out : Stacks (Port r k), StackRuns rows
      ((2*(8*w+3)+(r+2)*(5*w+2)+2) + (2*min (1+(r+2)*w) raw.length+2)+1)
      (.enter mode false) (bank core [] raw) (.done (decide (f.bits=raw))) out ∧
      ∀ j, out (.clock j) = core j := by
  intro core f
  let label (u : Option (serialize (r := r) (k := k) mode).State) : Label p r k :=
    u.elim (.compare (.left true)) (.write mode)
  have r₁ := (serialize_run mode pub s l g elapsed max stamp raw).lift id Function.injective_id label
    (bank core [] raw) (target := rows) (by
      rintro (_ | q) h
      · contradiction
      · rfl)
  have hi (u : Stacks (Port r k)) : installStacks id (bank core [] raw) u = u :=
    funext fun j => installStacks_at Function.injective_id _ _ j
  rw [hi, hi] at r₁
  obtain ⟨t, rt⟩ := outgoing_checked f raw
  have hinj : Function.Injective (cmpPorts (r := r) (k := k)) := by intro x y h; cases x <;> cases y <;> first | rfl | contradiction
  let b := bank core f.bits raw
  have r₂ := rt.lift cmpPorts hinj (cmpLabel (p := p)) b (target := rows (p := p)) (by
    intro q h; cases q <;> rfl)
  have hb : installStacks cmpPorts b (streams f.bits raw) = b :=
    installStacks_eq hinj _ _ (by intro j; cases j <;> rfl)
  rw [hb] at r₂
  refine ⟨_, .cons (.goto (by simp [rows, label])) (r₁.trans r₂), ?_⟩
  intro j
  rw [installStacks_outside (hl := fun a => by cases a <;> simp [cmpPorts])]
  rfl

/-- Acceptance of an arbitrary outgoing link by the actual finish routine
determines the exact canonical frame generated from the physical register bank. -/
theorem successor_accept_iff (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp raw : List Bool) :
    let core := banks pub s (chargeRegisters l g elapsed 0) max stamp
    (∃ t out, StackRuns rows t (.enter mode false) (bank core [] raw) (.done true) out) ↔
      (frame mode s.reg elapsed).bits = raw := by
  intro core
  obtain ⟨st, run, _⟩ := successor_run mode pub s l g elapsed max stamp raw
  constructor
  · rintro ⟨t, out, h⟩
    let bound := (2*(8*w+3)+(r+2)*(5*w+2)+2) + (2*min (1+(r+2)*w) raw.length+2)+1
    have a := h.paths (bound+1)
    have b := run.paths (t+1)
    rw [show bound+1+t = t+1+bound by omega, b] at a
    simpa [stackPaths, rows] using a
  · intro he
    exact ⟨_, _, by simpa only [he, decide_true] using run⟩

end TeamLocalClock.Finish

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteEndpoint.lean
section

/-!
# Starting and finishing a physical processor block

The incident predecessor and successor frames occupy separate bit streams.
Startup, the signed RAM instruction loop and finish share one register bank
and one cumulative clock. A propagated halt bypasses the instruction loop,
whereas a live frame starts the loop with sign +1. Each processor returns
its own sign after checking its successor frame or the final halt.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM TeamLocalClock TeamPrivateFragment

variable {w p r k a d m g : ℕ} {Q Γ : Type}

/-- Shared physical stacks for a processor's incident frame and signed instruction loop. -/
inductive Port (r k d : ℕ) where
  | site (u : TeamSite.Port r k d)
  | incoming | outgoing | width | tag | pc | tmp | payload
  deriving DecidableEq, Fintype

/-- Startup consumes the incoming frame and fills the live loop's own registers. -/
def startup : Startup.Port r k → Port r k d
  | .clock u => .site (.clock u)
  | .wire => .incoming
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag
  | .pc => .pc

/-- Finish reads the same physical register bank and consumes the candidate successor bits. -/
def finish : Finish.Port r k → Port r k d
  | .clock u => .site (.clock u)
  | .candidate => .outgoing
  | .tmp => .tmp
  | .payload => .payload

theorem startup_injective : Function.Injective (@startup r k d) := by
  intro i j h; cases i <;> cases j <;> simp_all [startup]

theorem finish_injective : Function.Injective (@finish r k d) := by
  intro i j h; cases i <;> cases j <;> simp_all [finish]

/-- Finite controller from public or predecessor startup to the signed block result. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | startup (last : Bool) (q : Startup.State p r)
  | loop (last : Bool) (q : TeamSite.Loop.Label P Q m g)
  | finish (sign : Option Bool) (q : Finish.Label p r k)
  | done (sign : Option Bool)
  | invalid

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) :=
  derive_fintype% _

/-- Transition from a checked startup. Local signs begin positive at each processor. -/
def afterStartup {P : TeamOpcode.Program p r k a} (last : Bool) :
    TeamLocalClockPC.Outcome p → Label P Q m g
  | .live pc => .loop last (.clock (some false) (.enter pc))
  | .accepted => .finish (some false) (.enter .accepted last)
  | .reject => .invalid

/-- The program counter lives in finite control; halt serializes canonical zero instruction fields. -/
def closeMode : Option (Fin p) → Finish.Mode p
  | none => .accepted
  | some pc => .live pc

/-- A successful zero-weight private path has a verified frame and a distinct terminal
from a malformed incident frame. The enclosing processor sends every successful
path to its record-buffer and sorting checks. -/
def finishLabel {P : TeamOpcode.Program p r k a} (sign : Option Bool) (ok : Bool) :
    Label P Q m g := if ok then .done sign else .invalid

/-- The processor's finite signed stack machine. The controls before and after the
instruction loop never introduce path choices or multiply the path weight. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (Label P Q m g)
  | .startup last (.done out) => .goto (afterStartup last out)
  | .startup last q => (Startup.code p r k q).rename startup (.startup last)
  | .loop last (.close sg live) => .goto (.finish sg (.enter (closeMode live) last))
  | .loop _ .reject => .goto .invalid
  | .loop last q => (TeamSite.Loop.code P lib q).rename Port.site (.loop last)
  | .finish sg (.done ok) => .goto (finishLabel sg ok)
  | .finish sg q => (Finish.rows q).rename finish (.finish sg)
  | .done sg => .halt sg.isSome
  | .invalid => .halt false

/-- The sign of an accepted endpoint execution. Rejection and absorbed zero halt with value zero. -/
def negative {P : TeamOpcode.Program p r k a} : Label P Q m g → Bool
  | .done (some true) => true
  | _ => false

/-- The signed value visible to a caller, including rejected frames and verified private zero. -/
def weight {P : TeamOpcode.Program p r k a} : Label P Q m g → ℤ
  | .done sign => (TeamPrivateCall.sign sign).value
  | _ => 0

/-- Failed validation has zero signed contribution; successful validation exposes the
unchanged local contribution and permits downstream sorting even when it is zero. -/
theorem weight_finishLabel {P : TeamOpcode.Program p r k a} (sg : Option Bool) (ok : Bool) :
    weight (finishLabel (P := P) (Q := Q) (m := m) (g := g) sg ok) =
      if ok then (TeamPrivateCall.sign sg).value else 0 := by cases ok <;> rfl

/-- Startup uses no choice bits and passes the complete suffix to the signed loop,
the propagated halt, or the rejecting exit. -/
theorem startup_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) {t q s result out} (hr : StackRuns (Startup.code p r k) t q s (.done result) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ startup = s) (bits : List Bool) :
    StackRuns (replay (code P lib)) (t+1) (.startup last q,bits) base
      (afterStartup last result,bits) (installStacks startup base out) := by
  have h := hr.lift startup startup_injective (Label.startup last) base (target := code P lib) (by
    intro q h; cases q with
    | done res => cases res <;> contradiction
    | _ => rfl)
  rw [installStacks_eq startup_injective base s (congrFun ready)] at h
  have lastStep : StackRuns (code P lib) 1 (.startup last (.done result)) (installStacks startup base out)
      (afterStartup last result) (installStacks startup base out) := .cons (.goto rfl) (.nil ..)
  exact replay_segment (h.trans lastStep) bits

/-- Install any finite signed-loop replay segment onto the shared physical site ports.
Every branch bit consumed by the installed segment is one consumed by the inner loop. -/
theorem loop_segment (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) {t q bits s q' rest out}
    (hr : StackRuns (replay (TeamSite.Loop.code P lib)) t (q,bits) s (q',rest) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ Port.site = s) :
    StackRuns (replay (code P lib)) t (.loop last q,bits) base (.loop last q',rest)
      (installStacks Port.site base out) := by
  have h := TeamLink.replay_lift hr (code P lib) Port.site (fun _ _ he => Port.site.inj he)
    (Label.loop last) base (by intro q h; cases q <;> first | rfl | simp [TeamSite.Loop.code] at h)
  rw [installStacks_eq (fun _ _ he => Port.site.inj he) base s (congrFun ready)] at h
  exact h

/-- Exact prefix of path choices consumed by the inner loop, including arbitrary private branches.
The frame checker receives the same local sign and live program counter as that loop. -/
theorem loop_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) {t q bits s sg live rest out}
    (hr : StackRuns (replay (TeamSite.Loop.code P lib)) t (q,bits) s (.close sg live,rest) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ Port.site = s) :
    StackRuns (replay (code P lib)) (t+1) (.loop last q,bits) base
      (.finish sg (.enter (closeMode live) last),rest) (installStacks Port.site base out) := by
  have h := loop_segment P lib last hr base ready
  have go : StackRuns (code P lib) 1 (.loop last (.close sg live)) (installStacks Port.site base out)
      (.finish sg (.enter (closeMode live) last)) (installStacks Port.site base out) := .cons (.goto rfl) (.nil ..)
  exact h.trans (replay_segment go rest)

/-- A rejecting instruction loop stops with weight zero before validating a successor frame. -/
theorem loop_reject (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (last : Bool)
    (s : Stacks (Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) 1 (.loop last .reject,bits) s (.invalid,bits) s :=
  replay_segment (C := code P lib) (.cons (.goto rfl) (.nil ..)) bits

/-- Finality or physical outgoing-frame comparison returns the accumulated local sign exactly
on success, with no consumption of choice bits. -/
theorem finish_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) {t q s ok out} (hr : StackRuns (Finish.rows (p := p)) t q s (.done ok) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ finish = s) (bits : List Bool) :
    StackRuns (replay (code P lib)) (t+1) (.finish sg q,bits) base
      (finishLabel sg ok,bits) (installStacks finish base out) := by
  have h := hr.lift finish finish_injective (Label.finish sg) base (target := code P lib) (by
    intro q h; cases q <;> first | rfl | contradiction)
  rw [installStacks_eq finish_injective base s (congrFun ready)] at h
  have go : StackRuns (code P lib) 1 (.finish sg (.done ok)) (installStacks finish base out)
      (finishLabel sg ok) (installStacks finish base out) := .cons (.goto rfl) (.nil ..)
  exact replay_segment (h.trans go) bits

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessor.lean
section

/-! # A single signed universal program for one processor

The program begins with the raw input alone. It initializes the local memory records,
loads the fixed parameters, extracts the physical handoff fields, and runs the signed
RAM block. On a successful endpoint check it closes the same record buffer and verifies
both sorting lanes that the public metadata assigns to the processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g d : ℕ}

/-- The processor endpoint sees the initializer's record buffer through its normal RAM ports. -/
def endpoint : Endpoint.Port r k d → Layout.Port r k d
  | .site p => site p
  | .incoming => .incoming
  | .outgoing => .outgoing
  | .width => .width
  | .tag => .tag
  | .pc => .pc
  | .tmp => .tmp
  | .payload => .payload

/-- Frame scratch and RAM ports are all distinct after the processor installation. -/
theorem endpoint_injective : Function.Injective (endpoint (r := r) (k := k) (d := d)) := by
  intro i j h
  cases i with
  | site i =>
    cases j with
    | site j => exact congrArg _ (site_injective h)
    | _ =>
      cases i <;> first | contradiction | (rename_i u; cases u <;> first | contradiction |
        (rename_i v; cases v <;> contradiction))
  | _ =>
    cases j <;> first | rfl | contradiction | (rename_i i; cases i <;> first | contradiction |
      (rename_i u; cases u <;> first | contradiction | (rename_i v; cases v <;> contradiction)))

/-- The source of the incoming frame at the given role. -/
abbrev incomingSource (first : Bool) := if first then FrameSource.literal else FrameSource.previous

/-- Every phase and every branch label is independent of the word width and input length. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | initialize (q : TeamTapeInput.Entry.program.State)
  | parameters (q : (TeamPublicStartup.program (k+8)).State)
  | measure (q : (frameMarks (r := r) (k := k) (d := m*g)).State)
  | first
  | last (first : Bool)
  | incoming (first last : Bool) (q : (takeFrame (r := r) (k := k) (d := m*g) (incomingSource first)).State)
  | outgoing (q : (takeFrame (r := r) (k := k) (d := m*g) .next).State)
  | block (q : Endpoint.Label P Q m g)
  | close (sign : Option Bool) (q : RecordBuffer.close.State)
  | sort (sign : Option Bool) (q : Option TeamTapeInputRoute.Verify.processor.State)
  | reject

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) := derive_fintype% _

/-- Enter the shared predecessor decoder even on the first site, where the decoded
frame comes from the fixed literal. -/
def beginBlock {P : TeamOpcode.Program p r k a} (last : Bool) : Label P Q m g :=
  .block (.startup last (TeamLocalClock.Startup.entry p r))

/-- After ingress the last owner begins its block directly. Other owners read the outgoing link. -/
def afterReceive {P : TeamOpcode.Program p r k a} (last : Bool) : Label P Q m g :=
  if last then beginBlock true else .outgoing (takeFrame .next).body.entry

/-- A legitimate zero-weight path still executes the physical verifier to its terminal
label. At its accepting sorter row the universal coefficient receives zero. -/
def withWeight {K S : Type} (sg : Option Bool) (C : StackCode K S) : StackCode K S :=
  fun q => match C q with
  | .halt valid => .halt (valid && sg.isSome)
  | op => op

/-- Fixed finite table of the complete local processor. Every sign is read from the
path's actual endpoint result and carried to both physical sorting lanes. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Layout.Port r k (m*g)) (Label P Q m g)
  | .initialize q => (TeamTapeInput.Entry.program.body.code q).rename entry
      (fun z => z.elim (.parameters (TeamPublicStartup.program (k+8)).body.entry) .initialize)
  | .parameters q => ((TeamPublicStartup.program (k+8)).body.code q).rename publicPort
      (fun z => z.elim (.measure frameMarks.body.entry) .parameters)
  | .measure q => (frameMarks.body.code q).rename id (fun z => z.elim .first .measure)
  | .first => .pop metadata (fun b => b.elim .reject .last)
  | .last first => .pop metadata (fun b => b.elim .reject (fun last =>
      .incoming first last (takeFrame (incomingSource first)).body.entry))
  | .incoming first last q => ((takeFrame (incomingSource first)).body.code q).rename id
      (fun z => z.elim (afterReceive last) (.incoming first last))
  | .outgoing q => ((takeFrame FrameSource.next).body.code q).rename id
      (fun z => z.elim (beginBlock false) .outgoing)
  | .block (.done sg) => .goto (.close sg RecordBuffer.close.body.entry)
  | .block q => (Endpoint.code P lib q).rename endpoint .block
  | .close b q => (RecordBuffer.close.body.code q).rename buffer
      (fun z => z.elim (.sort b (some TeamTapeInputRoute.Verify.processor.body.entry)) (.close b))
  | .sort b q => (withWeight b TeamTapeInputRoute.Verify.processor.body.standalone q).rename Layout.Port.route (.sort b)
  | .reject => .halt false

/-- The only successful halts lie in the final sorter. Each retains the accumulated sign. -/
def negative {P : TeamOpcode.Program p r k a} : Label P Q m g → Bool
  | .sort b _ => b.getD false
  | _ => false

/-- The raw initialization routine always executes first. -/
def start {P : TeamOpcode.Program p r k a} : Label P Q m g := .initialize TeamTapeInput.Entry.program.body.entry

/-- Signed universal tape program carried by the physical literal itself. -/
noncomputable def machine [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    UniversalMachine.Program := TeamClocked.machine input 36 (code P lib) negative start

/-- The whole processor on its own prefix is physically clocked at the paper's
universal bound, even for a malformed register frame or sorting message. -/
theorem eventually_value [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ payload : List Bool,
      let raw := UniversalMachine.programPrefix (machine P lib) ++ payload
      raw.length = n → signedCount raw.get =
        TeamStack.paths (code P lib) negative (n^36) start (StackCompiler.labeledInput input raw) :=
  TeamClocked.eventually_prefix_value input 36 (by decide) (by decide) (code P lib) negative start

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionISA.lean
section

/-!
# Physical transmissions and local wire guesses

For each seven-word range the evaluator skips unrelated teams before scanning its bits.
The origin of a remote delivery compares the physical link to its own data. The receiver
reads its corresponding endpoint. A local shared wire chooses a bit once and writes that
bit to both consumers. Registers 0 through 16 carry the persistent range state, and the
fixed endpoint-address routine occupies the upper register bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

namespace Transmission

/-- Initialization of the local team, constants, range and prefix-directory cursors. -/
def setup : Code := .block [
  readFrame 0 27 28 0, .constant 1 1, .constant 2 0, readFrame 3 27 28 12,
  readFrame 4 27 28 13, .copy 5 2, readFrame 6 27 28 20]

/-- Load a directory word and advance the cursor by one. -/
def popWord (dst cursor : Reg) : Code := .seq (.load dst cursor) (.binary .add cursor cursor 1)

/-- The seven directory fields are kind, both teams, length, source, and two destinations.
The eighth word in the separate directory is this range's ordinal within its team pair. -/
def loadRange : Code := .block [
  popWord 8 3, popWord 9 3, popWord 10 3, popWord 11 3,
  popWord 12 3, popWord 13 3, popWord 14 3, popWord 15 6, .copy 16 2]

/-- Place the current bit at the same offset in one of the cell input arrays. -/
def writeBit (dest : Reg) : Code := .seq (.binary .add 17 dest 16) (.store 17 19)

/-- Fetch the origin's actual literal or prepared substituted pin bit. -/
def sourceBit : Code := .seq (.binary .add 17 12 16) (.load 19 17)

/-- Locally shared variables are unconstrained by physical links. Guess once, then fill both
slots from the same register. -/
def localShared : Code := .block [
  .choose (.copy 19 1) (.copy 19 2), writeBit 13, writeBit 14]

/-- When the delivery's two teams coincide, read the source directly. -/
def localData : Code := .seq sourceBit (writeBit 14)

/-- Call the physical address calculation for this range's current bit. -/
def endpoint (peer : Reg) : Code := .block [
  .copy 30 peer, .binary .add 31 15 16, endpointAddress]

/-- Copy a bit of the actual physical endpoint to a local consumer. -/
def receive (peer dest : Reg) : Code := .block [endpoint peer, .load 19 48, writeBit dest]

/-- A remote origin checks its data against the value supplied on the actual link. -/
def send : Code := .block [endpoint 10, .load 20 48, sourceBit, .ifEq 19 20 .nop .reject]

/-- Scan a range once, terminating after its declared number of bits. -/
def scan (bit : Code) : Code :=
  .whileLt 16 11 (.seq bit (.binary .add 16 16 1))

/-- A shared range uses two local slots, or one slot at each of two remote endpoints. -/
def shared : Code :=
  .ifEq 0 9 (.ifEq 9 10 (scan localShared) (scan (receive 10 13)))
    (.ifEq 0 10 (scan (receive 9 14)) .nop)

/-- A data range uses a source bit on team A and a single destination on team B. -/
def delivery : Code :=
  .ifEq 0 9 (.ifEq 9 10 (scan localData) (scan send))
    (.ifEq 0 10 (scan (receive 9 14)) .nop)

/-- Dispatch one decoded range, rejecting a malformed type tag. -/
def dispatch : Code := .ifEq 8 2 shared (.ifEq 8 1 delivery .reject)

/-- Load, process, and advance one public range descriptor. -/
def step : Code := .block [loadRange, dispatch, .binary .add 5 5 1]

end Transmission

/-- The fixed ISA program which handles every data and shared-wire range on one team. -/
def transmitRanges : Code := .seq Transmission.setup (.whileLt 5 4 Transmission.step)

end RoutingISA

end BorderVNP
end Computability
end OAI

end
