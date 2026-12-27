-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.Computability.BorderVNP.ParseBooleanPhysical
import OAI.Computability.BorderVNP.DiagonalLayoutFieldContraction
import OAI.Computability.BorderVNP.TransmissionISA
import OAI.Computability.BorderVNP.PackedScanSpec
import OAI.Computability.BorderVNP.TeamContractionNative
import OAI.Computability.BorderVNP.RoutingISACallInversion
import OAI.Computability.BorderVNP.TeamSiteSupplyGuard
import OAI.Computability.BorderVNP.TeamBurstCallbackReplay
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.TeamSiteSupplyBank
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.ModelExtension
import OAI.Computability.VPVNP.ParseIncidenceDefs
import Mathlib.LinearAlgebra.Dimension.Constructions

-- OAI/Computability/BorderVNP/FiniteProcessorWeight.lean
section

/-! # Finite-field weights on the actual team processor

The field accumulator changes only on a successful native private halt, where
the finite control still holds the routine number, native state and all scanned
symbols. The signed block subsequently incorporates that halt's sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateTape UniversalMachine Filter
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Each routine's arbitrary field output depends on its true scanned symbols
and native terminal state and sign. -/
abbrev Returns (Q Γ F : Type*) (m a : ℕ) := Fin a → FieldSelect.Return Q Γ F m

/-- Decode the live finite-control head bits into the native symbol on every tape. -/
noncomputable def symbols (A : Alphabet Γ g) (bits : Fin (m*g) → Bool) : Fin m → Γ :=
  fun i => A.read (fun j => bits (finProdFinEquiv (i,j)))

omit [Field F] [Fintype F] in
/-- Decoding synchronized track heads reads precisely the original symbols. -/
theorem symbols_tracks (A : Alphabet Γ g) (ts : Fin m → SymbolTape Γ) :
    symbols A (heads (tracks A ts)) = fun i => (ts i).head := by
  funext i
  simpa only [symbols,heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using A.read_bits (ts i).head

/-- Compensate the original signed halt without dividing by any scalar. -/
def signed (sg : Bool) (z : F) : F := if sg then -z else z

omit [Fintype F] in
/-- The signed terminal multiplication converts the compensating field factor
back to the exact desired value, including zero in all characteristics. -/
theorem signed_cancel (sg : Bool) (z : F) :
    signed sg z * (if sg then -1 else 1) = z := by cases sg <;> simp [signed]

/-- The factor at a private stack control. Loading, sweeping and cleanup are neutral. -/
noncomputable def privateFactor (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) :
    TeamPrivateCompiler.Control Q m g → F
  | .run (.inl (.ready q bs)) => match (trackTable M.alphabet M.table) q bs with
    | .halt true neg => signed neg (w q (symbols M.alphabet bs) neg)
    | _ => 1
  | _ => 1

/-- The actual processor's finite-control multiplier. Every preparation, probe,
handoff and sorting instruction is neutral. -/
noncomputable def factor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : Processor.Label P Q m g → F
  | .block (.loop _ (.privateCall _ j _ q)) => privateFactor (lib j) (w j) q
  | _ => 1

/-- The signed endpoint value retained by the final sorter. -/
def terminal {P : TeamOpcode.Program p r k a} (q : Processor.Label P Q m g) : F :=
  if Processor.negative q then -1 else 1

/-- The unchanged processor instruction table with a finite field accumulator. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) :=
  FieldStack.productCode (Processor.code P lib) (factor lib w)

/-- Literal field program carrying the ordinary local validator and the finite accumulator. -/
noncomputable def machine [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : UniversalMachine.Program :=
  FieldStack.clockedMachine TeamSite.Layout.input 36 (code P lib w)
    (FieldStack.productOutput (factor lib w) terminal) (Processor.start,Fintype.equivFin F 1)

/-- At the actual processor exponent 36, its field universal tensor on every
physical payload agrees with the weighted value of the original instruction table. -/
theorem eventually_value [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word, let raw := programPrefix (machine P lib w) ++ payload
      raw.length = n → FPath.U F raw.get = FieldStack.productPaths (Processor.code P lib)
        (factor lib w) terminal (n^36) Processor.start (StackCompiler.labeledInput TeamSite.Layout.input raw) := by
  filter_upwards [FieldStack.eventually_prefix_value TeamSite.Layout.input 36 (by decide) (by decide)
    (code P lib w) (FieldStack.productOutput (factor lib w) terminal) (Processor.start,Fintype.equivFin F 1)] with n hn
  intro payload raw h
  simpa only [raw,machine,code,FieldStack.productCode_value,one_mul] using hn payload h

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorWeightSegments.lean
section

/-! # Neutral loader, track sweeps and cleanup in the field processor

The accumulated field element is carried by the same elementary transitions of
the existing private compiler. Only an accepting ready row will change it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP.RAMTape TeamSite TeamPrivateTape TeamPrivateFragment
open private ambient install_eq from OAI.Computability.BorderVNP.PackedScanSpec
variable {Q Γ : Type} {m g : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Field instrumentation of the exact private compiler before its installation. -/
noncomputable def privateCode (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) :=
  FieldStack.productCode (TeamPrivateCompiler.code M.alphabet M.digit M.inputTape M.table M.start) (privateFactor M w)

omit [Field F] in
private theorem rename_acc {K L Q R : Type} (op : StackOp K Q) (ports : K → L) (labels : Q → R) (acc : F) :
    (op.rename ports labels).rename id (fun q => (q,Fintype.equivFin F acc)) =
      op.rename ports (fun z => (labels z,Fintype.equivFin F acc)) := by cases op <;> rfl

/-- The synchronized tracks update and move at the signed compiler's original cost.
No control internal to this sweep updates the field value. -/
theorem sweep (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (c : Command Q (m*g))
    (t : Fin (m*g) → Track) (acc : F) :
    StackRuns (privateCode M w) (2*(m*g)+1)
      (.run (.inl (.sweep c 0 (heads t))),Fintype.equivFin F acc) (ambient t)
      (.run (.inl (.ready c.next (heads (c.apply t)))),Fintype.equivFin F acc) (ambient (c.apply t)) := by
  let T := trackTable M.alphabet M.table
  let dummy : Table Q (m*g) := fun _ _ => .halt false false
  let label := fun q : State Q (m*g) => (TeamPrivateCompiler.Control.run (.inl q),Fintype.equivFin F acc)
  have r := (sweep_run dummy c t).lift Sum.inr Sum.inr_injective label (ambient t) (target := privateCode M w) (by
    intro q hc
    have neutral : privateFactor M w (.run (.inl q)) = 1 := by
      cases q <;> first | rfl | simp [dummy,TeamPrivateTape.code] at hc
    have same : TeamPrivateTape.code T q = TeamPrivateTape.code dummy q := by
      cases q <;> first | rfl | simp [dummy,TeamPrivateTape.code] at hc
    simp only [privateCode,FieldStack.productCode,label,Equiv.symm_apply_apply,neutral,mul_one,
      TeamPrivateCompiler.code,TeamPrivateFragment.rows]
    dsimp only [T] at same
    rw [same]
    cases op : TeamPrivateTape.code dummy q <;> first
      | exact rename_acc _ _ _ _
      | simp [op,StackOp.returns] at hc)
  simpa only [install_eq,label] using r

/-- All private cleanup ports are cleared with the accumulator preserved. -/
theorem cleanup (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (out : Option Bool)
    (t : Fin (m*g) → Track) (acc : F) :
    StackRuns (privateCode M w) (TeamPrivateCleanup.steps (bank t))
      (.run (.inr (out,(TeamPrivateCleanup.all (Port (m*g))).body.entry)),Fintype.equivFin F acc) (ambient t)
      (.result out,Fintype.equivFin F acc) (fun _ => []) := by
  let label : (TeamPrivateCleanup.all (Port (m*g))).State → FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F := fun z =>
    (TeamPrivateCompiler.Control.run (.inr (out,z)),Fintype.equivFin F acc)
  have r := TeamPrivateCleanup.all_linked (privateCode M w) Sum.inr Sum.inr_injective label
    (.result out,Fintype.equivFin F acc) (ambient t) (by
    intro q
    simp only [privateCode,FieldStack.productCode,label,privateFactor,Equiv.symm_apply_apply,mul_one,
      TeamPrivateCompiler.code,TeamPrivateFragment.rows,rename_acc]
    congr 1
    funext v
    cases v <;> rfl)
  have he : installStacks Sum.inr (ambient t) (fun _ => []) = fun _ => [] := by
    funext k; cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rwa [he] at r

/-- The physical loader accepts any binary word, preserving the current field element. -/
theorem load (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (bits : List Bool) (acc : F) :
    let t := tracks M.alphabet (input M.alphabet.blank M.digit M.inputTape bits)
    StackRuns (privateCode M w) (TeamPrivateInput.steps g bits)
      (.load .start,Fintype.equivFin F acc) (TeamPrivateInput.initial bits)
      (.run (.inl (.ready M.start (heads t))),Fintype.equivFin F acc) (ambient t) := by
  let lab : TeamPrivateInput.State g → FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F := fun z => (TeamPrivateCompiler.Control.load z,Fintype.equivFin F acc)
  let enter : (Fin (m*g) → Bool) → FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F := fun bs => (TeamPrivateCompiler.Control.run (.inl (.ready M.start bs)),Fintype.equivFin F acc)
  apply TeamPrivateInput.native_runs M.alphabet M.digit M.inputTape bits (privateCode M w) lab enter
  intro q hc
  have eq (v : TeamPrivateInput.State g) :
      TeamPrivateInput.withHead M.alphabet M.digit M.inputTape lab enter v =
      (TeamPrivateInput.withHead M.alphabet M.digit M.inputTape TeamPrivateCompiler.Control.load
        (fun bs => .run (.inl (.ready M.start bs))) v,Fintype.equivFin F acc) := by cases v <;> rfl
  have hload : TeamPrivateInput.withHead M.alphabet M.digit M.inputTape lab enter q = lab q := by
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at hc
  rw [hload]
  simp only [privateCode,FieldStack.productCode,lab,privateFactor,Equiv.symm_apply_apply,mul_one,
    TeamPrivateCompiler.code,rename_acc]
  congr 1
  funext v
  exact (eq v).symm

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorWeightPrivate.lean
section

/-! # Accumulated field products along native private paths

All choices of a bounded native path replay on the same input and at the
original elementary clock. Its sole field update occurs at the native halt,
before the private workspace is cleared.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP.RAMTape TeamSite TeamPrivateTape TeamPrivateFragment
open private ambient from OAI.Computability.BorderVNP.PackedScanSpec

variable {Q Γ : Type} {m g d : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Decode the arbitrary field value on the synchronized native bit tracks. -/
def trackReturn (T : Table Q d) (w : Q → (Fin d → Bool) → Bool → F) :
    ℕ → Q → (Fin d → Track) → List Bool → Option F
  | 0, _, _, _ => none
  | f+1, q, ts, bs => match T q (heads ts) with
    | .halt ok neg => if ok && bs.isEmpty then some (w q (heads ts) neg) else none
    | .one c => trackReturn T w f c.next (c.apply ts) bs
    | .two l h => match bs with
      | [] => none
      | b :: tail => let c := if b then h else l; trackReturn T w f c.next (c.apply ts) tail

omit [Field F] [Fintype F] in
/-- The field-valued native observation is the same on symbol tapes and their synchronized tracks. -/
theorem trackReturn_eq (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m)
    (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (bs : List Bool) :
    trackReturn (trackTable M.alphabet M.table) (fun q h b => w q (symbols M.alphabet h) b)
      f q (tracks M.alphabet ts) bs =
      FieldSelect.nativeReturn M.table M.alphabet.blank w f q ts bs := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    have sym := symbols_tracks M.alphabet ts
    change (fun i : Fin m => M.alphabet.read (fun j => heads (tracks M.alphabet ts) (finProdFinEquiv (i,j)))) =
      (fun i => (ts i).head) at sym
    cases h : M.table q (fun i => (ts i).head) with
    | halt ok sg => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,symbols_tracks]
    | one c => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,tracks_apply]; exact ih ..
    | two l r =>
      cases bs with
      | nil => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h]
      | cons b bs =>
        cases b <;> simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,Bool.false_eq_true,
          ite_false,ite_true,tracks_apply] <;> exact ih ..

/-- The adjustment applied at the unique native terminal. A native rejection
keeps the field accumulator while the original signed validator records rejection. -/
def adjustment (out : Option Bool) (ret : Option F) : F :=
  match out,ret with
  | some sg, some v => signed sg v
  | _, _ => 1

theorem ready_run (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m)
    {n q t bs out u} (h : Run (trackTable M.alphabet M.table) n q t bs out u) (fuel : ℕ) (hf : n < fuel)
    (acc : F) (suffix : List Bool) :
    let ret := trackReturn (trackTable M.alphabet M.table) (fun q h b => w q (symbols M.alphabet h) b) fuel q t bs
    StackRuns (replay (privateCode M w)) (n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u))
      ((.run (.inl (.ready q (heads t))),Fintype.equivFin F acc),bs++suffix) (ambient t)
      ((.result out,Fintype.equivFin F (acc * adjustment out ret)),suffix) (fun _ => []) := by
  induction h generalizing fuel with
  | @stop q t ok sg op =>
    cases fuel with
    | zero => omega
    | succ f =>
      let out := if ok then some sg else none
      let delta := if ok then signed sg (w q (symbols M.alphabet (heads t)) sg) else 1
      have row : privateCode M w (.run (.inl (.ready q (heads t))),Fintype.equivFin F acc) =
          .goto (.run (.inr (out,(TeamPrivateCleanup.all (Port (m*g))).body.entry)),Fintype.equivFin F (acc*delta)) := by
        cases ok <;> simp [privateCode,FieldStack.productCode,privateFactor,TeamPrivateCompiler.code,
          TeamPrivateFragment.rows,TeamPrivateTape.code,TeamPrivateTape.negative,op,delta,out,StackOp.rename]
      have r := replay_segment (cleanup M w out t (acc*delta)) suffix
      have first := StackRuns.cons (StackStep.goto (q := ((.run (.inl (.ready q (heads t))),Fintype.equivFin F acc),suffix)) (by simp [replay,row])) r
      cases ok <;> simpa only [trackReturn,op,adjustment,Bool.false_and,Bool.true_and,List.isEmpty_nil,
        Bool.false_eq_true,ite_false,ite_true,Nat.zero_mul,Nat.zero_add,List.nil_append,Nat.add_comm 1,
        delta,out,mul_one] using first
  | @one q t c n bs out u op _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have row : privateCode M w (.run (.inl (.ready q (heads t))),Fintype.equivFin F acc) =
          .goto (.run (.inl (.sweep c 0 (heads t))),Fintype.equivFin F acc) := by
        simp [privateCode,FieldStack.productCode,privateFactor,TeamPrivateCompiler.code,TeamPrivateFragment.rows,
          TeamPrivateTape.code,op,StackOp.rename]
      have tail := (replay_segment (sweep M w c t acc) (bs++suffix)).trans (ih f (by omega))
      rw [show (n+1)*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u) =
        ((2*(m*g)+1)+(n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))+1 by ring]
      simpa only [trackReturn,op] using StackRuns.cons (StackStep.goto (by simp [replay,row])) tail
  | @two q t l r n bs out u b op _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      let c := if b then r else l
      have row : privateCode M w (.run (.inl (.ready q (heads t))),Fintype.equivFin F acc) =
          .choose (.run (.inl (.sweep l 0 (heads t))),Fintype.equivFin F acc)
            (.run (.inl (.sweep r 0 (heads t))),Fintype.equivFin F acc) := by
        simp [privateCode,FieldStack.productCode,privateFactor,TeamPrivateCompiler.code,TeamPrivateFragment.rows,
          TeamPrivateTape.code,op,StackOp.rename]
      have tail := (replay_segment (sweep M w c t acc) (bs++suffix)).trans (ih f (by omega))
      rw [show (n+1)*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u) =
        ((2*(m*g)+1)+(n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))+1 by ring]
      simp only [trackReturn,op]
      apply StackRuns.cons _ tail
      apply StackStep.goto
      cases b <;> simp [replay,row,c]

/-- The entire field-instrumented private execution starts at raw input and ends
with cleared stacks. It has the same clock and consumes precisely the same bits
as the native private path, with its real symbol-level value in the accumulator. -/
theorem private_run (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (raw : List Bool)
    {n choices out u} (h : Run (trackTable M.alphabet M.table) n M.start
      (tracks M.alphabet (input M.alphabet.blank M.digit M.inputTape raw)) choices out u)
    (fuel : ℕ) (hf : n < fuel) (acc : F) (suffix : List Bool) :
    let ret := FieldSelect.nativeReturn M.table M.alphabet.blank w fuel M.start
      (input M.alphabet.blank M.digit M.inputTape raw) choices
    StackRuns (replay (privateCode M w))
      (TeamPrivateInput.steps g raw + (n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))
      ((.load .start,Fintype.equivFin F acc),choices++suffix) (TeamPrivateInput.initial raw)
      ((.result out,Fintype.equivFin F (acc * adjustment out ret)),suffix) (fun _ => []) := by
  have hrun := ready_run M w h fuel hf acc suffix
  dsimp only at hrun ⊢
  rw [trackReturn_eq] at hrun
  exact (replay_segment (load M w raw acc) (choices++suffix)).trans hrun

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorWeightRun.lean
section

/-! # Exact field-valued private executions inside the physical validator

The compiled private routine is installed at the actual block, loop and callback
labels and the actual named work ports of the processor. Its original instruction
count and choice string are retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateTape TeamPrivateFragment
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The private compiler ports, installed at the physical processor. -/
def ports : TeamPrivateInput.NativePort m g → TeamSite.Layout.Port r k (m*g) :=
  TeamSite.Layout.site ∘ TeamSite.privateTape

omit [Field F] [Fintype F] in
/-- Distinct work tapes remain distinct after every nested installation. -/
theorem ports_injective : Function.Injective (ports (r := r) (k := k) (m := m) (g := g)) :=
  TeamSite.Layout.site_injective.comp TeamSite.privateTape_injective

/-- Actual processor control of a private field execution, with all outer continuation
information and its current field accumulator. -/
def installed {P : TeamOpcode.Program p r k a} (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p)
    (s : FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F) :
    FieldStack.ProductState (Processor.Label P Q m g) F :=
  (.block (.loop last (.privateCall sg j pc s.1)),s.2)

private theorem installed_rows (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p)
    (q : FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F)
    (hc : ((privateCode (lib j) (w j)) q).returns = false) :
    code P lib w (installed last sg j pc q) =
      ((privateCode (lib j) (w j)) q).rename ports (installed last sg j pc) := by
  rcases q with ⟨q,acc⟩
  cases q with
  | result out => simp [privateCode,FieldStack.productCode,TeamPrivateCompiler.code,StackOp.returns] at hc
  | load z =>
    simp only [code,FieldStack.productCode,installed,factor,Processor.code,Endpoint.code,Loop.code,
      Macro.rows,privateCode]
    cases TeamPrivateCompiler.code (lib j).alphabet (lib j).digit (lib j).inputTape (lib j).table (lib j).start (.load z) <;> rfl
  | run z =>
    simp only [code,FieldStack.productCode,installed,factor,Processor.code,Endpoint.code,Loop.code,
      Macro.rows,privateCode]
    cases TeamPrivateCompiler.code (lib j).alphabet (lib j).digit (lib j).inputTape (lib j).table (lib j).start (.run z) <;> rfl

/-- A native private path, on the actual received raw words, is replayed by the
full field processor. The accumulator records precisely the correcting factor for
that source return, and every external stack outside the call bank is preserved. -/
theorem installed_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p) (raw : List Bool)
    {n choices out u} (run : Run (trackTable (lib j).alphabet (lib j).table) n (lib j).start
      (tracks (lib j).alphabet (input (lib j).alphabet.blank (lib j).digit (lib j).inputTape raw)) choices out u)
    (fuel : ℕ) (hf : n < fuel) (acc : F) (suffix : List Bool)
    (base : Stacks (TeamSite.Layout.Port r k (m*g))) (hb : base ∘ ports = TeamPrivateInput.initial raw) :
    let ret := FieldSelect.nativeReturn (lib j).table (lib j).alphabet.blank (w j) fuel (lib j).start
      (input (lib j).alphabet.blank (lib j).digit (lib j).inputTape raw) choices
    StackRuns (replay (code P lib w)) (TeamPrivateInput.steps g raw+(n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))
      (installed last sg j pc (.load .start,Fintype.equivFin F acc),choices++suffix) base
      (installed last sg j pc (.result out,Fintype.equivFin F (acc*adjustment out ret)),suffix)
      (installStacks ports base (fun _ => [])) := by
  intro ret
  have h := private_run (lib j) (w j) raw run fuel hf acc suffix
  have lifted := TeamLink.replay_lift h (code P lib w) ports ports_injective (installed last sg j pc)
    base (installed_rows P lib w last sg j pc)
  rwa [installStacks_eq ports_injective base (TeamPrivateInput.initial raw) (congrFun hb)] at lifted

/-- At the genuine callback return the original loop updates its accumulated sign
and the field accumulator carries the exact source correction to the reset state. -/
theorem return_step (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p) (out : Option Bool) (acc : F)
    (suffix : List Bool) (base : Stacks (TeamSite.Layout.Port r k (m*g))) :
    StackRuns (replay (code P lib w)) 1
      (installed last sg j pc (.result out,Fintype.equivFin F acc),suffix) base
      ((.block (.loop last (Loop.resume (Loop.times sg out) pc)),Fintype.equivFin F acc),suffix) base := by
  apply StackRuns.cons _ (StackRuns.nil ..)
  exact .goto (by simp [replay,code,FieldStack.productCode,installed,Processor.code,Endpoint.code,
    Loop.code,factor,privateFactor,StackOp.rename])

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorWeightContraction.lean
section

/-! # The field processor contraction over the original signed branch tapes

All interface wires, instructions, local replay strings and site clock limits
are unchanged by the finite field accumulator. Each original accepting leaf is
assigned the exact terminal field output of its unique instrumented replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamContraction UniversalMachine Filter
open scoped BigOperators Classical

variable {Q Γ : Type} [Fintype Q] {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]
variable {R batch t d link inner n : ℕ} {Edge : Type}

/-- Weight of one actual original signed physical leaf under the finite-field processor. -/
noncomputable def leafValue (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) (G : Wiring R batch t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R batch link → Bool) (int : Edge → Bool) (team : Fin (R+1)) (j : Fin batch)
    (x : ↥(TeamContraction.physicalLeaves G TeamSite.Layout.input (Processor.code P lib) Processor.negative
      Processor.start 36 pin ext int team j)) : F :=
  ((FieldStack.leafEquiv (Processor.code P lib) (factor lib w) terminal Processor.negative (n^36)
    Processor.start (StackCompiler.labeledInput TeamSite.Layout.input (G.input pin ext int team j)) 1) x).val.2

/-- With its own true field prefix, the actual team contraction sums exactly the
same accepted original branch tapes, weighted by their instrumented outputs. -/
theorem eventually_contraction (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) :
    ∀ᶠ n : ℕ in atTop, ∀ (R batch t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R batch t d link inner n Edge), G.program = programPrefix (machine P lib w) →
      ∀ pin, FieldTeam.fieldContraction G F pin =
        ∑ ext : Exterior R batch link → Bool, ∏ team : Fin (R+1), ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin batch) → ↥(TeamContraction.physicalLeaves G TeamSite.Layout.input
            (Processor.code P lib) Processor.negative Processor.start 36 pin ext int team j),
            ∏ j, leafValue P lib w G pin ext int team j (leaves j) := by
  filter_upwards [FieldTeam.eventually_replay_contraction TeamSite.Layout.input 36 (by decide) (by decide)
    (code P lib w) (FieldStack.productOutput (factor lib w) terminal) (Processor.start,Fintype.equivFin F 1)] with n h
  intro R batch t d link inner Edge _ G hg pin
  rw [h _ _ _ _ _ _ _ G hg]
  apply Finset.sum_congr rfl
  intro ext _
  apply Finset.prod_congr rfl
  intro team _
  apply Finset.sum_congr rfl
  intro int _
  let E := Equiv.piCongrRight (fun j : Fin batch => FieldStack.leafEquiv (Processor.code P lib) (factor lib w)
    terminal Processor.negative (n^36) Processor.start
    (StackCompiler.labeledInput TeamSite.Layout.input (G.input pin ext int team j)) 1)
  exact (E.sum_comp (fun xs => ∏ j, (xs j).val.2)).symm

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorWeightEvents.lean
section

/-! # Native finite-field path weights with the actual adaptive routine identifier

The signed external event records its old words and choice tape. Its source
program counter determines which private routine computes the field factor.
Replaying the architectural transitions retains that information at every call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP TeamSite TeamRAM TeamPrivateFragment TeamPrivateTape TeamContraction
open VPVNP.BurstRAM (Word)
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g width : ℕ} {F : Type*} [Field F]

omit [Field F] in
private theorem track_isSome {d : ℕ} {T : Table Q d} {n q t bs out u} (h : Run T n q t bs out u)
    (w : Q → (Fin d → Bool) → Bool → F) (fuel : ℕ) (hf : n < fuel) :
    (trackReturn T w fuel q t bs).isSome = out.isSome := by
  induction h generalizing fuel with
  | @stop q t ok sg op =>
    cases fuel with
    | zero => omega
    | succ f => cases ok <;> simp [trackReturn,op]
  | one op _ ih =>
    cases fuel with
    | zero => omega
    | succ f => simpa only [trackReturn,op] using ih f (by omega)
  | two b op _ ih =>
    cases fuel with
    | zero => omega
    | succ f => simpa only [trackReturn,op] using ih f (by omega)

/-- The selected native routine sees its actual words and its own exact branch tape. -/
noncomputable def returned (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (fuel : ℕ) (e : Event width) : Option F :=
  FieldSelect.nativeReturn M.table M.alphabet.blank w fuel M.start
    (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits e.old)) e.choices

/-- Scalar factor of the source instruction fetched at the actual program counter. -/
noncomputable def eventWeight (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (tag : TeamOpcode.Exit p r a) (e : Event width) : F :=
  match tag with
  | .call j .. => (returned (lib j) (w j) fuel e).getD 0
  | _ => (e.sign.value : F)

/-- The factor added by the field instrumentation of that same private instruction. -/
noncomputable def eventAdjustment (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (tag : TeamOpcode.Exit p r a) (e : Event width) : F :=
  match tag with
  | .call j .. => adjustment (signBit e.sign) (returned (lib j) (w j) fuel e)
  | _ => 1

/-- On a fetched native transition, the signed event weight times the processor's
correction is precisely the original finite-field value, even on a zero return. -/
theorem event_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (s next : TeamOpcode.State width p r) (e : Event width)
    (adv : (P.fetch pub (TeamSiteEvents.macros lib fuel) s).advance e.choices e.old = some (next,e.sign)) :
    eventWeight lib w fuel (TeamOpcode.prepare P pub s).1 e = (e.sign.value : F) * eventAdjustment lib w fuel (TeamOpcode.prepare P pub s).1 e := by
  rw [← TeamOpcode.prepare_action] at adv
  cases tag : (TeamOpcode.prepare P pub s).1 with
  | native | sign => simp [eventWeight,eventAdjustment]
  | call j addr len pc =>
    simp only [tag,TeamOpcode.Exit.action,Instr.advance] at adv
    split at adv <;> try contradiction
    obtain ⟨sg,eval,eq⟩ := Option.map_eq_some_iff.mp adv
    have hs : sg = e.sign := congrArg Prod.snd eq
    obtain ⟨n,hn,out,u,native,hsg⟩ := ((lib j).eval_iff ..).mp eval
    have hnz := track_isSome native (fun q h b => w j q (symbols (lib j).alphabet h) b) fuel hn
    unfold Macro.initial at hnz
    rw [trackReturn_eq] at hnz
    change (returned (lib j) (w j) fuel e).isSome = out.isSome at hnz
    rw [← hs,← hsg]
    cases out with
    | none =>
      have hz : returned (lib j) (w j) fuel e = none := by cases hz : returned (lib j) (w j) fuel e <;> simp_all
      simp [eventWeight,eventAdjustment,hz,TeamPrivateCall.sign,Sign.value,signBit]
    | some sg =>
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hnz
      cases sg <;> simp [eventWeight,eventAdjustment,hz,← hs,← hsg,TeamPrivateCall.sign,Sign.value,signBit,adjustment,signed]

/-- Fold native event factors by reconstructing the actual next program counter
and registers at every branch, including data-dependent read instructions. -/
noncomputable def foldEvents (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (factor : TeamOpcode.Exit p r a → Event width → F) :
    TeamOpcode.State width p r → List (Event width) → F
  | _, [] => 1
  | s, e :: es => match (P.fetch pub (TeamSiteEvents.macros lib fuel) s).advance e.choices e.old with
    | none => 0
    | some (next,_) => factor (TeamOpcode.prepare P pub s).1 e * foldEvents P pub lib fuel factor next es

/-- Full source-side field product along an adaptive architectural path. -/
noncomputable def pathProduct (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ) :=
  foldEvents P pub lib fuel (eventWeight lib w fuel)

/-- The processor's sign compensation multiplies over the true fetched private calls. -/
theorem pathProduct_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (s : TeamOpcode.State width p r) (es : List (Event width))
    (localSteps : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) s es) :
    pathProduct P pub lib w fuel s es = (pathWeight es : F) * foldEvents P pub lib fuel (eventAdjustment lib w fuel) s es := by
  induction es generalizing s with
  | nil => simp [pathProduct,foldEvents,pathWeight]
  | cons e es ih =>
    obtain ⟨_,next,adv,tail⟩ := localSteps
    simp only [pathProduct,foldEvents,adv,pathWeight,List.map_cons,List.prod_cons,Function.comp_apply,Int.cast_mul]
    rw [event_eq P pub lib w fuel s next e adv]
    have eq := ih next tail
    change foldEvents P pub lib fuel (eventWeight lib w fuel) next es = _ at eq
    rw [eq]
    unfold pathWeight
    ring

/-- Discarding signed-zero native paths preserves the full field-valued sum.
A genuine private return of scalar zero at a successful signed halt remains
among the indexed paths with its exact choice bits. -/
theorem sum_nonzero (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (start : TeamOpcode.State width p r) (I : ℕ) (header : ℕ → Word width) (ticks burst clock : ℕ) :
    let M : MachineInput width (TeamOpcode.State width p r) := ⟨P.fetch pub (TeamSiteEvents.macros lib fuel),start,I,header⟩
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    (∑ z : NativePath M ticks burst clock, pathProduct P pub lib w fuel start z.val) =
      ∑ z : NonzeroPath M ticks burst clock, pathProduct P pub lib w fuel start z.val.val := by
  intro M
  let := Fintype.ofFinite (NativePath M ticks burst clock)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z : NativePath M ticks burst clock => pathWeight z.val ≠ 0)
    (fun z => pathProduct P pub lib w fuel start z.val)]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro z _
  have eq : pathWeight z.val.val = 0 := not_ne_iff.mp z.property
  rw [pathProduct_eq _ _ _ _ _ _ _ (execute_spec z.val.property.1).1,eq,Int.cast_zero,zero_mul]

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorTrace.lean
section

/-! # The field product of the assembled word evaluator

The fetched program counter identifies the actual routine even when two private
opcodes read identical words and have identical signed outcomes. Recording those
identifiers during the native trace makes field-valued sequence composition exact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor
open scoped BigOperators

variable {w p a r k : ℕ} {Q Γ : Type} {m g : ℕ} {F : Type*} [Field F]

/-- A marked event retains the resolved private routine identifier; ordinary
word operations and signs have no identifier. -/
abbrev Mark (a w : ℕ) := Option (Fin a) × TeamRAM.Event w

/-- The routine identifier actually selected by the current register bank. -/
def privateID : TeamOpcode.Exit p r a → Option (Fin a)
  | .call j .. => some j
  | _ => none

/-- Read an exact chronological instruction trace with the fetched private ID
attached to each event. The source machine determines each next PC. -/
def trace (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (mac : TeamOpcode.Macros w a) :
    TeamOpcode.State w p r → List (TeamRAM.Event w) → List (Mark a w)
  | _, [] => []
  | s, e :: es => match (P.fetch pub mac s).advance e.choices e.old with
    | none => []
    | some (z,_) => (privateID (TeamOpcode.prepare P pub s).1,e) :: trace P pub mac z es

/-- Field scalar of the actual selected routine on the true read words and
binary choices, or the ordinary signed field factor of a native operation. -/
noncomputable def value (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m a) (fuel : ℕ) (x : Mark a w) : F :=
  match x.1 with
  | some j => (returned (lib j) (ret j) fuel x.2).getD 0
  | none => (x.2.sign.value : F)

variable {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {mac : TeamOpcode.Macros w a}

/-- Trace attachment commutes with concatenation from the native machine's
actual intermediate control and memory. -/
theorem trace_append {s mem es z mz} (walk : NativePrefix (P.fetch pub mac) s mem es z mz) (rest : List (TeamRAM.Event w)) :
    trace P pub mac s (es++rest) = trace P pub mac s es ++ trace P pub mac z rest := by
  induction walk with
  | nil => rfl
  | cons _ step _ ih => simp only [List.cons_append,trace,step,ih]

/-- The field path product in the assembled program equals the chronological
product of its resolved marks on any native prefix, including a zero private return. -/
theorem trace_value (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m a) (fuel : ℕ) {s mem es z mz}
    (h : NativePrefix (P.fetch pub (TeamSiteEvents.macros lib fuel)) s mem es z mz) :
    pathProduct P pub lib ret fuel s es = ((trace P pub (TeamSiteEvents.macros lib fuel) s es).map (value lib ret fuel)).prod := by
  induction h with
  | nil => rfl
  | @cons s mem action bits next sg rest z mz _ step _ ih =>
    simp only [pathProduct,foldEvents,trace,step,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    cases tag : (TeamOpcode.prepare P pub s).1 <;> rfl

/-- Forgetting the IDs of a real marked trace recovers every original event. -/
theorem trace_events {s mem es z mz} (h : NativePrefix (P.fetch pub mac) s mem es z mz) :
    (trace P pub mac s es).map Prod.snd = es := by
  induction h with
  | nil => rfl
  | cons _ step _ ih => simp only [trace,step,List.map_cons,ih]

private def burstAction : TeamTranscript.Action (Word w) → Bool
  | .burst .. => true
  | .ordinary .. => false

/-- Whether a real physical event reads a private burst, including length zero. -/
def burst (e : TeamRAM.Event w) : Bool := burstAction e.action

private theorem native_ordinary (a : CallAction w (PrivateRAM.LogConfig w p r)) {x : TeamTranscript.Action (Word w)}
    (ok : (TeamOpcode.nativeAction a).action = some x) : burstAction x = false := by
  cases a with
  | finish z => cases z <;> contradiction
  | reject => contradiction
  | _ => obtain rfl := Option.some.inj ok; rfl

/-- Every actual burst mark has exactly its fetched routine ID. This includes
zero-length private reads, which ordinary charge-based filters would omit. -/
theorem trace_bursts {s mem es z mz} (h : NativePrefix (P.fetch pub mac) s mem es z mz) :
    ∀ x ∈ trace P pub mac s es, x.1.isSome = burst x.2 := by
  induction h with
  | nil => simp [trace]
  | @cons s mem act bs next sg rest z mz action step _ ih =>
    rw [trace,step]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · let e : TeamRAM.Event w := ⟨act,previous mem act,bs,sg⟩
      change (privateID (TeamOpcode.prepare P pub s).1).isSome = burst e
      rw [← TeamOpcode.prepare_action] at action
      cases tag : (TeamOpcode.prepare P pub s).1 with
      | native cb =>
        rw [tag] at action
        exact (native_ordinary (cb.action (TeamOpcode.prepare P pub s).2) action).symm
      | sign b pc =>
        rw [tag] at action
        have eq := Option.some.inj action
        change TeamTranscript.Action.ordinary none = act at eq
        simp only [burst,burstAction,e,← eq,privateID,Option.isSome_none]
      | call j addr len pc =>
        rw [tag] at action
        simp only [TeamOpcode.Exit.action,Instr.action] at action
        split at action <;> try contradiction
        have eq := Option.some.inj action
        simp only [burst,burstAction,e,← eq,privateID,Option.isSome_some]
    · exact ih x hx

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorLink.lean
section

/-! # Relocating chronological field traces within the assembled evaluator

A normal return carries a fixed marked event history in every table containing
its actual instruction rows. The continuation may be the next stage or a loop test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM

variable {w p : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The private identifiers occurring in a structured source fragment. -/
def uses (j : Macro) : Code → Bool
  | .call i .. => decide (i=j)
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => uses j a || uses j b
  | .whileLt _ _ a => uses j a
  | _ => false

/-- One chronological list of marked events read by every linked occurrence of the
fragment, and its actual private opcodes occur in the fragment's finite code. -/
structure Spelling (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (c : Code) (s : Bank w)
    (es : List (TeamRAM.Event w)) (xs : List (Mark 8 w)) : Prop where
  linked : ∀ (main : Code) (lab : ℕ → Fin (main.slots+1)) start finish, Contains main.row lab start finish c →
    trace main.program pub mac ⟨lab start,s⟩ es = xs
  ids : ∀ j e, (some j,e) ∈ xs → uses j c = true

/-- Actual native endpoint of a fragment in a containing structured table. -/
theorem linkedPrefix {c s mem es z mz} (run : Runs pub mac c s mem es z mz) {main : Code}
    {lab : ℕ → Fin (main.slots+1)} {start finish} (h : Contains main.row lab start finish c) :
    NativePrefix (main.program.fetch pub mac) ⟨lab start,s⟩ mem es ⟨lab finish,z⟩ mz := by
  simpa only [show fetch main.row pub mac = main.program.fetch pub mac from funext (fetch_row main pub mac)] using run.nativePrefix main.row lab h

/-- Both actual code intervals of a sequence. -/
theorem seq_intervals {main a b : Code} {lab : ℕ → Fin (main.slots+1)} {start finish}
    (h : Contains main.row lab start finish (.seq a b)) :
    Contains main.row lab start (start+a.slots) a ∧ Contains main.row lab (start+a.slots) finish b := by
  constructor <;> intro i hi hj
  · rw [h i hi (by simp only [Code.slots]; omega)]; simp [Code.emit,hj]
  · rw [h i (by omega) (by simp only [Code.slots]; omega)]; simp [Code.emit,not_lt.mpr hi]

private theorem tag_native (P : TeamOpcode.Program p 64 32 8) (pub : Arg → Word w) (pc : Fin p) (bank : Bank w)
    (h : P.tag pc = .native) : privateID (TeamOpcode.prepare P pub ⟨pc,bank⟩).1 = none := by
  simp only [TeamOpcode.prepare,h]
  split <;> rfl

private def atomID : Code → Option Macro
  | .call j .. => some j
  | _ => none

private theorem atomSpelling {c s mem action next sg bs} (hc : c.isAtom=true)
    (ha : (c.atom pub mac s).action = some action)
    (step : (c.atom pub mac s).advance bs (previous mem action) = some (next,sg)) :
    let e : TeamRAM.Event w := ⟨action,previous mem action,bs,sg⟩
    Spelling pub mac c s [e] [(atomID c,e)] := by
  intro e
  constructor
  · intro main lab start finish H
    have op := (fetch_entry H pub mac s).trans (fetch_atom lab start start finish c hc pub mac s)
    rw [fetch_row] at op
    have idEq : privateID (TeamOpcode.prepare main.program pub ⟨lab start,s⟩).1 = atomID c := by
      have tag : main.program.tag (lab start) = (c.emit lab start start finish).2 :=
        congrArg Prod.snd (H start le_rfl (Nat.lt_add_of_pos_right c.slots_pos))
      cases c <;> try contradiction
      all_goals simp only [Code.emit] at tag
      all_goals first
        | exact tag_native main.program pub (lab start) s tag
        | (simp only [TeamOpcode.prepare,tag,privateID,atomID])
    simp only [trace,e,op,resume_advance,step,Option.map_some,idEq]
  · intro j z hz
    have eq := congrArg Prod.fst (List.mem_singleton.mp hz)
    change some j = atomID c at eq
    cases c <;> try contradiction
    simp [atomID] at eq
    simp [uses,eq]

private inductive Fork where
  | eq (x y : Reg)
  | lt (x y : Reg)
  | guess (bit : Bool)

private def Fork.code : Fork → Code → Code → Code
  | .eq x y => .ifEq x y
  | .lt x y => .ifLt x y
  | .guess _ => .choose

private def Fork.bit (s : Bank w) : Fork → Bool
  | .eq x y => decide (s x = s y)
  | .lt x y => decide (s x < s y)
  | .guess b => b

private def Fork.event : Fork → TeamRAM.Event w
  | .eq .. | .lt .. => tick w
  | .guess b => choiceTick w b

private theorem forkSpelling (f : Fork) (a b : Code) {s es xs}
    (child : Spelling pub mac (if f.bit s then a else b) s es xs) :
    Spelling pub mac (f.code a b) s (f.event::es) ((none,f.event)::xs) := by
  constructor
  · intro main lab start finish H
    let dest := if f.bit s then start+1 else start+1+a.slots
    have part : Contains main.row lab dest finish (if f.bit s then a else b) := by
      dsimp only [dest]
      split
      · apply H.forkLeft (b := b) (by cases f <;> rfl)
        intro i hlo hhi; cases f <;> simp only [Fork.code,Code.emit,ite_eq_right (Nat.ne_of_gt hlo),ite_eq_left hhi]
      · apply H.forkRight (a := a) (by cases f <;> rfl)
        intro i hlo hhi; cases f <;> simp only [Fork.code,Code.emit,ite_eq_right (Nat.ne_of_gt hlo),ite_eq_right (not_lt.mpr hhi)]
    have op := fetch_entry H pub mac s
    rw [fetch_row] at op
    have idEq : privateID (TeamOpcode.prepare main.program pub ⟨lab start,s⟩).1 = none := by
      apply tag_native
      have tag := congrArg Prod.snd (H start le_rfl (Nat.lt_add_of_pos_right (f.code a b).slots_pos))
      cases f <;> simpa only [Fork.code,Code.program,Code.emit,ite_true] using tag
    have step : (main.program.fetch pub mac ⟨lab start,s⟩).advance (f.event (w := w)).choices f.event.old =
        some (⟨lab dest,s⟩,.plus) := by
      rw [op]
      cases f <;> simp only [Fork.code,Fork.event,Code.emit,ite_true,fetch_jumpEq,fetch_jumpLt,fetch_choose,Instr.advance,tick,choiceTick,dest,Fork.bit,decide_eq_true_eq]
      all_goals split <;> simp_all
    simp only [trace,step,idEq,child.linked main lab dest finish part]
  · intro j e he
    rcases List.mem_cons.mp he with he | he
    · cases he
    · have idOk := child.ids j e he
      cases f <;> simp only [Fork.code,uses] <;> split at idOk <;> simp [idOk]

private theorem loopChild {main a : Code} {x y : Reg} {lab : ℕ → Fin (main.slots+1)} {start finish}
    (h : Contains main.row lab start finish (.whileLt x y a)) : Contains main.row lab (start+1) start a := by
  intro i hlo hhi
  rw [h i (by omega) (by simp only [Code.slots]; omega)]
  simp only [Code.emit,ite_eq_right (by omega : i≠start)]

private theorem loopHead {main a : Code} {x y : Reg} {lab : ℕ → Fin (main.slots+1)} {start finish}
    (h : Contains main.row lab start finish (.whileLt x y a)) (s : Bank w) (rest : List (TeamRAM.Event w)) :
    trace main.program pub mac ⟨lab start,s⟩ (tick w :: rest) =
      (none,tick w)::trace main.program pub mac ⟨if s x<s y then lab (start+1) else lab finish,s⟩ rest := by
  have op := fetch_entry h pub mac s
  rw [fetch_row] at op
  have tag : main.program.tag (lab start) = .native := by
    have hi := congrArg Prod.snd (h start le_rfl (Nat.lt_add_of_pos_right (Code.whileLt x y a).slots_pos))
    simpa only [Code.program,Code.emit,ite_true] using hi
  simp only [trace,tick,op,Code.emit,ite_true,fetch_jumpLt,Instr.advance,tag_native main.program pub (lab start) s tag]

/-- All actual instruction fetches in any linked occurrence of the run have
the same chronological words, branch scripts and routine identifiers. -/
theorem spelling {c s mem es z mz} (h : Runs pub mac c s mem es z mz) :
    ∃ xs, Spelling pub mac c s es xs := by
  induction h with
  | atom hc ha step => exact ⟨_,atomSpelling hc ha step⟩
  | seq first second ih1 ih2 =>
    obtain ⟨xs,hx⟩ := ih1
    obtain ⟨ys,hy⟩ := ih2
    refine ⟨xs++ys,⟨?_,?_⟩⟩
    · intro main lab start finish H
      obtain ⟨left,right⟩ := seq_intervals H
      rw [trace_append (linkedPrefix first left),hx.linked _ _ _ _ left,hy.linked _ _ _ _ right]
    · intro j e he
      exact (List.mem_append.mp he).elim (fun h => by simp [uses,hx.ids _ _ h]) (fun h => by simp [uses,hy.ids _ _ h])
  | @ifEq x y a b s _ _ _ _ _ ih =>
    obtain ⟨xs,hx⟩ := ih
    exact ⟨_,forkSpelling (.eq x y) a b (by simpa only [Fork.bit,decide_eq_true_eq] using hx)⟩
  | @ifLt x y a b s _ _ _ _ _ ih =>
    obtain ⟨xs,hx⟩ := ih
    exact ⟨_,forkSpelling (.lt x y) a b (by simpa only [Fork.bit,decide_eq_true_eq] using hx)⟩
  | @choose a b s _ _ _ _ bit _ ih =>
    obtain ⟨xs,hx⟩ := ih
    exact ⟨_,forkSpelling (.guess bit) a b hx⟩
  | whileDone guard =>
    exact ⟨[(none,tick w)],⟨fun _ _ _ _ H => by rw [loopHead H]; rfl,fun _ _ h => by simp at h⟩⟩
  | whileStep guard first tail ih1 ih2 =>
    obtain ⟨xs,hx⟩ := ih1
    obtain ⟨ys,hy⟩ := ih2
    refine ⟨(none,tick w)::(xs++ys),⟨?_,?_⟩⟩
    · intro main lab start finish H
      have body := loopChild H
      rw [loopHead H,ite_eq_left guard,trace_append (linkedPrefix first body),hx.linked _ _ _ _ body,hy.linked _ _ _ _ H]
    · intro j e he
      rcases List.mem_cons.mp he with h | h
      · cases h
      · exact (List.mem_append.mp h).elim (hx.ids _ _) (hy.ids _ _)

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSequence.lean
section

/-! # Composing finite-field returns of the real emitted program

The two field products on the right are read from the standalone program
counters. The product on the left is read from the assembled program counters
after each private instruction has been relocated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor
open scoped BigOperators

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]

/-- The self-linkage labels of one concrete finite table. -/
def label (c : Code) (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩

/-- Every opcode of a standalone source block occupies its actual emitted row. -/
theorem selfContains (c : Code) : Contains c.row (label c) 0 c.slots c := by
  intro i _ hi
  have hlt : i<c.slots := by omega
  simp [label,Code.row,min_eq_left hlt.le,hlt]
  rfl

/-- All genuine returns of a linked fragment retain the same resolved private IDs
and ordered events as execution starting at its own program counter zero. -/
theorem linked_trace {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {c s mem es t mt}
    (run : Runs pub mac c s mem es t mt) (main : Code) (lab : ℕ → Fin (main.slots+1)) {start finish}
    (H : Contains main.row lab start finish c) :
    trace main.program pub mac ⟨lab start,s⟩ es = trace c.program pub mac ⟨0,s⟩ es := by
  obtain ⟨xs,hx⟩ := spelling run
  have own := hx.linked c (label c) 0 c.slots (selfContains c)
  rw [show label c 0=0 by ext; simp [label]] at own
  exact (hx.linked main lab start finish H).trans own.symm

variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)

/-- Field product over the actual standalone instruction fetches of a fragment. -/
noncomputable def weight (c : Code) (s : Bank w) (es : List (TeamRAM.Event w)) : F :=
  pathProduct c.program pub lib ret fuel ⟨0,s⟩ es

/-- The exact field weight of a fragment survives linkage into an enclosing machine. -/
theorem linked_weight {c s mem es t mt} (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es t mt)
    (main : Code) (lab : ℕ → Fin (main.slots+1)) {start finish} (H : Contains main.row lab start finish c) :
    pathProduct main.program pub lib ret fuel ⟨lab start,s⟩ es = weight pub lib ret fuel c s es := by
  rw [trace_value lib ret fuel (linkedPrefix run H),linked_trace run main lab H]
  exact (trace_value lib ret fuel (DiagonalResidueRAM.at_last run)).symm

/-- Genuine consecutive fragments multiply even when their private routines
have different field return functions, share the same words, or return zero. -/
theorem weight_seq {a b s mem es t mt fs z mz}
    (r : Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt)
    (q : Runs pub (TeamSiteEvents.macros lib fuel) b t mt fs z mz) :
    weight pub lib ret fuel (.seq a b) s (es++fs) =
      weight pub lib ret fuel a s es * weight pub lib ret fuel b t fs := by
  let c := Code.seq a b
  obtain ⟨left,right⟩ := seq_intervals (selfContains c)
  have atZero : label c 0=0 := by ext; simp [label]
  rw [weight,trace_value lib ret fuel (DiagonalResidueRAM.at_last (r.seq q)),← atZero,
    trace_append (linkedPrefix r left),linked_trace r c (label c) left,linked_trace q c (label c) right,
    List.map_append,List.prod_append]
  exact congrArg₂ (· * ·) (trace_value lib ret fuel (DiagonalResidueRAM.at_last r)).symm
    (trace_value lib ret fuel (DiagonalResidueRAM.at_last q)).symm

/-- Exact dependent field-valued sum over physical return histories of a sequence.
Each second-stage return is indexed in the true bank and memory left by the first. -/
theorem sum_seq (a b : Code) (s : Bank w) (mem : Memory w)
    [Fintype (Evaluator.Returns a pub (TeamSiteEvents.macros lib fuel) s mem)]
    [∀ x : Evaluator.Returns a pub (TeamSiteEvents.macros lib fuel) s mem,
      Fintype (Evaluator.Returns b pub (TeamSiteEvents.macros lib fuel) x.val.2.1 x.val.2.2)]
    [Fintype (Evaluator.Returns (.seq a b) pub (TeamSiteEvents.macros lib fuel) s mem)] :
    (∑ x : Evaluator.Returns (.seq a b) pub (TeamSiteEvents.macros lib fuel) s mem,
      weight pub lib ret fuel (.seq a b) s x.val.1) =
    ∑ x : Evaluator.Returns a pub (TeamSiteEvents.macros lib fuel) s mem,
      ∑ y : Evaluator.Returns b pub (TeamSiteEvents.macros lib fuel) x.val.2.1 x.val.2.2,
        weight pub lib ret fuel a s x.val.1 * weight pub lib ret fuel b x.val.2.1 y.val.1 := by
  classical
  rw [← (Evaluator.seqReturnEquiv a b pub (TeamSiteEvents.macros lib fuel) s mem).sum_comp,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => weight_seq pub lib ret fuel x.property y.property

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorStatic.lean
section

/-! # The fetched field factors of a single-routine evaluator stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA FieldProcessor TeamRAM

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]

/-- The field factor of one native event when all private instructions in the
stage call the indicated routine. Every ordinary event retains its own sign. -/
noncomputable def atID (j : Macro) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8)
    (fuel : ℕ) (e : TeamRAM.Event w) : F :=
  if burst e then (returned (lib j) (ret j) fuel e).getD 0 else (e.sign.value : F)

/-- Read every native field factor from the true routine, whose identity is
verified from the actual compiled control flow of the stage. -/
theorem weight_atID (j : Macro) (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8)
    (fuel : ℕ) {c s mem es z mz} (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es z mz)
    (only : ∀ i, uses i c = true → i=j) :
    weight pub lib ret fuel c s es = (es.map (atID j lib ret fuel)).prod := by
  obtain ⟨xs,hx⟩ := spelling run
  have own := hx.linked c (label c) 0 c.slots (selfContains c)
  rw [show label c 0 = 0 by ext; simp [label]] at own
  have h := DiagonalResidueRAM.at_last run
  have agree := trace_bursts h
  have events := trace_events h
  rw [own] at agree events
  rw [weight,trace_value lib ret fuel h,own,← events,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨id,e⟩ he
  have hb := agree _ he
  cases id with
  | none =>
    change false = burst e at hb
    simp [atID,value,hb.symm]
  | some i =>
    have id := only i (hx.ids i e he)
    change true = burst e at hb
    simp [atID,value,id,hb.symm]

/-- When all ordinary operations are positive, the product is the product of the
true private returns, including private calls with zero input words. -/
theorem positive_weight (j : Macro) (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (ret : Returns Q Γ F m 8) (fuel : ℕ) {c s mem es z mz}
    (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es z mz)
    (only : ∀ i, uses i c = true → i=j) (clean : ∀ e ∈ es, e.sign = .plus) :
    weight pub lib ret fuel c s es = ((es.filter burst).map (fun e => (returned (lib j) (ret j) fuel e).getD 0)).prod := by
  rw [weight_atID j pub lib ret fuel run only]
  clear run only
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hp := clean e List.mem_cons_self
    have rest := ih (fun v hv => clean v (List.mem_cons_of_mem _ hv))
    cases hb : burst e <;> simp [hb,atID,hp,Sign.value,rest]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSiteProcessor.lean
section

/-! # Reaching the physical RAM block from the actual signed site input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Processor TeamTapeHandoff

variable {pc reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The clock allowance for parsing and building the initialization pairs from a raw site. -/
def entryBudget (w n e size : ℕ) : ℕ :=
  46*n+19+(3*(w+1)+9*Nat.clog 2 (n+1)+7*(2^e)+4) +
    (10*(w+1)+20*(2^e)+13+TeamTapeInputEmit.budget (w+1) size)

omit [Fintype Q] in
set_option maxRecDepth 3000 in
/-- The fixed processor starts on the tape carrying the supplied physical interpreter.
At its first RAM block instruction, both the endpoint and its assigned sorter see their
correct inputs, including the true initial record buffer and unmodified handoffs. -/
theorem sitePreludeWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
    (lib : Fin routines → Macro Q Γ m g) (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    let incoming := ingress (S.start P u) int j
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ t bank, t ≤ preludeTime (entryBudget w n e data.length) reg k w (last j) ∧
      StackRuns (Processor.code P lib) t Processor.start (StackCompiler.labeledInput Layout.input raw)
        (beginBlock (last j)) bank ∧
      bank ∘ endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input
        (S.publicWords u) S.block S.limit S.burst incoming ∧
      Work.Ready (by omega : 2 ≤ w+1) (2^e) (TeamTapeInputEmit.records (w+1) base data)
        (bank ∘ Layout.site) ∧
      RouteReady n (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) bank ∧
      bank .outgoing = egress int j ∧ bank .payload = [] ∧ bank .tmp = [] := by
  intro G F data stride base raw incoming room cap
  obtain ⟨ticks,out,clock,init,ready,incident,addr,peek,bits,high,scratch,bucket⟩ :=
    entryReadyWith physical P S d link n e fit hw hH u j pin ext int ibase hbase starbase room cap
  let pad := List.replicate (n-(stride+Wires.innerWidth r reg w e (w+1))) false
  let rest := (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad
  let metadataRest := metadataTail (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
    (S.advice u j) (S.free u j) ++ rest
  have width : (out (.inr .start)).length = w+1 := by rw [addr,length_wordBits]
  have pubData : out (.inl (.peek .input)) =
      TeamPublicWords.bytes (Layout.parameters (S.publicWords u) S.block S.limit S.burst) ++
        roleBytes (first j) (last j) incoming metadataRest := by
    rw [peek]
    simpa only [rest,metadataRest,incoming,List.append_assoc] using
      payload_roles (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
        (S.advice u j) (S.free u j) int rest
  have linkData := incident.trans (ownerStream_roles (S.start P u) int j)
  let outgoing := egress int j
  let marks := List.replicate (Layout.frameSize reg w) true
  let bank := Bank.loaded (r := reg) (d := m*g) out (S.publicWords u) S.block S.limit S.burst
    metadataRest (sortTail int j) marks incoming (if last j then [] else outgoing)
  have prefixRun := prelude_run P lib raw out init (S.publicWords u) S.block S.limit S.burst (first j) (last j)
    incoming outgoing metadataRest (sortTail int j) width pubData linkData
      (ingress_size ..) (egress_size int j)
  refine ⟨preludeTime ticks reg k w (last j),bank,?_,prefixRun,Bank.startup_view ..,?_,?_,?_,rfl,rfl⟩
  · change ticks ≤ entryBudget w n e data.length at clock
    unfold preludeTime
    omega
  · apply Bank.workReady
    exact ready
  · apply Bank.routeReady
    · unfold metadataRest metadataTail
      simp only [List.append_assoc]
      exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact width
    · rw [bucket,List.length_replicate]
    · exact bits
    · exact high
    · exact scratch
  · change (if last j then [] else outgoing) = egress int j
    cases h : last j with
    | false => rfl
    | true => exact (egress_at_last int j h).symm

set_option maxRecDepth 3000 in
/-- The actual fixed signed machine starts with its unmodified contraction tape alone.
At its first RAM block instruction, both the endpoint and its assigned sorter see their
correct inputs, including the true initial record buffer and unmodified handoffs. -/
theorem sitePrelude (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    let incoming := ingress (S.start P u) int j
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ t bank, t ≤ preludeTime (entryBudget w n e data.length) reg k w (last j) ∧
      StackRuns (Processor.code P lib) t Processor.start (StackCompiler.labeledInput Layout.input raw)
        (beginBlock (last j)) bank ∧
      bank ∘ endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input
        (S.publicWords u) S.block S.limit S.burst incoming ∧
      Work.Ready (by omega : 2 ≤ w+1) (2^e) (TeamTapeInputEmit.records (w+1) base data)
        (bank ∘ Layout.site) ∧
      RouteReady n (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) bank ∧
      bank .outgoing = egress int j ∧ bank .payload = [] ∧ bank .tmp = [] :=
  sitePreludeWith (Processor.machine P lib) P lib S d link n e fit hw hH u j pin ext int ibase hbase starbase

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedInstalled.lean
section

/-! # The timed processor on its real wired slot input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape UniversalMachine Filter
open TeamContraction TeamContraction.ProcessorSlots TeamTapeHandoff

variable {pc reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "physical" => machine P lib mark
local notation "body" => code P lib mark
local notation "input" => Layout.input (r := reg) (k := k) (d := (m+1)*g)

/-- The coefficient program compiled before the length and physical data are chosen
uses the true n^25 template and the remaining independently measured processor fuel. -/
theorem physical_value :
    ∀ᶠ n : ℕ in atTop, ∀ payload : List Bool, let raw := programPrefix physical ++ payload
      raw.length = n → signedCount raw.get =
        TeamStack.paths body (negative P) (n^36-TeamClocked.prepSteps 25 n)
          (.site Processor.start) (TrustedClock.installed input raw) :=
  TrustedClock.eventually_value input body (negative P) (.site Processor.start)

/-- The actual wire row, including the program's own description, supplies the complete
native prelude and reaches the first endpoint instruction with the same register, memory,
frame and sorting data as the ordinary site. Its private timer was constructed from
the length of this row, before any untrusted data or call was read. -/
theorem wired_start (S : SiteData R r reg k w a) (d link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (hw : 0 < w) (hH : 2^e ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Wires.Edge r reg w e (w+1) → Bool) (ib hb sb : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ib hb sb
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    let start := Label.site (P := P) (Q := Q) (m := m) (g := g) Processor.start
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks bank, ticks ≤ Processor.preludeTime (entryBudget w n e data.length) reg k w (last j) ∧
      let physicalBank := installStacks TeamClocked.Port.user (TrustedClock.installed input raw) bank
      StackRuns (TrustedClock.code input body start) (TeamClocked.prepSteps 25 n+ticks)
        (.inl (TeamClocked.startup input 25).body.entry) (StackCompiler.labeledInput (.user input) raw)
        (.inr (.site (Processor.beginBlock (last j)))) physicalBank ∧
      MeterReady physicalBank (n^25) ∧ physicalBank ∘ TeamClocked.Port.user = bank ∧
      bank ∘ Processor.endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input
        (S.publicWords u) S.block S.limit S.burst (ingress (S.start P u) int j) ∧
      Work.Ready (by omega : 2 ≤ w+1) (2^e) (TeamTapeInputEmit.records (w+1) base data) (bank ∘ Layout.site) ∧
      Processor.RouteReady n (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) bank ∧
      bank .outgoing = egress int j ∧ bank .payload = [] ∧ bank .tmp = [] := by
  intro G F data stride base raw start room capacity
  obtain ⟨t,b,bound,pre,args,work,route,out,buffer,tmp⟩ :=
    sitePreludeWith physical P (fun j => extend (lib j) (mark j)) S d link n e fit hw hH u j pin ext int ib hb sb room capacity
  have earlier : ¬ TrustedClock.afterStartup P (Processor.beginBlock (Q := Q) (m := m+1) (g := g) (last j)) := by
    change ¬ False; exact not_false
  have inside := prelude_run P lib mark raw pre earlier
  let origin := TrustedClock.installed input raw
  have lift := inside.lift id Function.injective_id Sum.inr origin (target := TrustedClock.code input body start)
    (fun _ _ => rfl)
  have eqs (s : Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g)))) : installStacks id origin s = s := by
    funext p; exact installStacks_at Function.injective_id origin s p
  simp only [eqs] at lift
  have run := (TrustedClock.prepare input body start raw).trans lift
  have len : raw.length = n := List.length_ofFn
  rw [len] at run
  have ready := (installed_ready (reg := reg) (k := k) (m := m) (g := g) raw).install b
  rw [len] at ready
  exact ⟨t,b,bound,run,ready,funext fun p => installStacks_at (fun _ _ => TeamClocked.Port.user.inj) origin b p,
    args,work,route,out,buffer,tmp⟩

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedCoefficient.lean
section

/-! # The signed coefficient on the actual clocked processor rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape UniversalMachine Filter
open TeamContraction TeamContraction.ProcessorSlots TeamTapeHandoff

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)

local notation "physical" => machine P lib mark
local notation "body" => code P lib mark
local notation "input" => Layout.input (r := reg) (k := k) (d := (m+1)*g)

/-- One length threshold works for every team, live pin, exterior and interior
assignment, private site data and installed scalar values. The true polynomial
coefficient runs the timed table on the physically constructed input. -/
theorem eventually_wired_value :
    ∀ᶠ n : ℕ in atTop, ∀ {R r w a d link e : ℕ} (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
      (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool),
      let G := wiringWith physical P S d link n e fit
      let raw := List.ofFn (G.word pin ext int u j)
      signedCount (G.word pin ext int u j) =
        TeamStack.paths body (negative P) (n^36-TeamClocked.prepSteps 25 n)
          (.site Processor.start) (TrustedClock.installed input raw) := by
  filter_upwards [physical_value P lib mark] with n sized
  intro R r w a d link e S fit u j pin ext int G raw
  let F := G.processorFields u pin ext 0 0 0
  let pad := List.replicate (n-(entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link+
    Wires.innerWidth r reg w e (w+1))) false
  let tail := List.ofFn (G.literal u j) ++ (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad
  have row := wordEqWith physical P S d link n e fit u j pin ext int 0 0 0
  have eq : raw = programPrefix physical ++ tail := by
    change raw = F.row j ++ ownerStream int j ++ pad at row
    rw [row]
    change ((((programPrefix physical ++ List.ofFn (G.literal u j)) ++ (F.exterior j).flatten) ++ F.pins j)
      ++ ownerStream int j) ++ pad = _
    simp only [tail,List.append_assoc]
  have len : (programPrefix physical ++ tail).length = n := eq ▸ List.length_ofFn
  have value := sized tail len
  rw [← eq] at value
  change signedCount (List.ofFn (G.word pin ext int u j)).get = _ at value
  simpa only [signedCount,List.ofFn_get,List.length_ofFn,List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self] using value

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchIncidenceCount.lean
section

/-!
# Counting coefficients in a finite incidence algebra

To choose the weighted slices in §9.2, record one remainder exponent below
`r` for each of `h` roots. Each of these slots is a polynomial in the `h`
graph parameters. Monomials in the `h` roots and one graph coordinate form
a strictly larger vector space at the degree used below.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial BranchSpecialization

/-- Side radius of the box of source monomials in the dimension argument. -/
def radius (h r d : ℕ) := (max r 1 * ((h+1)*d+1))^h

/-- The extra source coordinate forces a strict dimension deficit even after
counting all `r^h` incidence slots. -/
theorem card_slots_lt (h r d : ℕ) :
    Fintype.card ((Fin h → Fin r) × BoundedMonomial (Fin h) ((h+1)*radius h r d*d)) <
      Fintype.card (Fin (h+1) → Fin (radius h r d+1)) := by
  let k := radius h r d
  have hcard : Fintype.card (BoundedMonomial (Fin h) ((h+1)*k*d)) ≤ ((h+1)*k*d+1)^h := by
    simpa using card_boundedMonomial_le (Fin h) ((h+1)*k*d)
  have hr : r ≤ max r 1 := le_max_left ..
  have hterm : (h+1)*k*d+1 ≤ ((h+1)*d+1)*(k+1) := by nlinarith
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  change r^h * Fintype.card (BoundedMonomial (Fin h) ((h+1)*k*d)) < (k+1)^(h+1)
  calc
    _ ≤ (max r 1)^h * (((h+1)*d+1)*(k+1))^h :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hr _) (hcard.trans (Nat.pow_le_pow_left hterm _))
    _ = k * (k+1)^h := by rw [mul_pow, ← mul_assoc, ← mul_pow]; rfl
    _ < (k+1)^(h+1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

/-- A linear dependence for a table of polynomials, simultaneously in all
remainder slots. The weights are scalars in the ground field. -/
theorem exists_slot_relation {K : Type*} [Field K] (h r d : ℕ)
    (table : (Fin (h+1) → Fin (radius h r d+1)) →
      (Fin h → Fin r) → MvPolynomial (Fin h) K)
    (hdeg : ∀ i j, (table i j).totalDegree ≤ (h+1)*radius h r d*d) :
    ∃ c : (Fin (h+1) → Fin (radius h r d+1)) → K, (∃ i, c i ≠ 0) ∧
      ∀ j, ∑ i, c i • table i j = 0 := by
  classical
  let b := (h+1)*radius h r d*d
  let vector (i) (j : (Fin h → Fin r) × BoundedMonomial (Fin h) b) := (table i j.1).coeff j.2.val
  have hdep : ¬ LinearIndependent K vector := by
    intro hi
    exact (card_slots_lt h r d).not_ge (by simpa only [Module.finrank_pi] using hi.fintype_card_le_finrank)
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c, ⟨i₀, hi₀⟩, ?_⟩
  intro j
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree ≤ b
  · simpa [vector, coeff_sum, coeff_smul, Finset.sum_apply] using congrFun hc (j, ⟨a, ha⟩)
  · have hzero (i) : (table i j).coeff a = 0 := by
      by_contra hne
      exact ha ((le_totalDegree (mem_support_iff.mpr hne)).trans (hdeg i j))
    simp [hzero]

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end
