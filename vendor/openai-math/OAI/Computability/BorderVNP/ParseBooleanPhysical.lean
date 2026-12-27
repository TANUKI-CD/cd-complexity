-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.Computability.BorderVNP.PackedScanSpec
import OAI.Computability.VPVNP.LinearNormalizationDimension
import OAI.Computability.BorderVNP.TeamGuard
import Mathlib.Data.Fin.VecNotation
import OAI.Computability.BorderVNP.DiagonalPostInputMap

-- OAI/Computability/BorderVNP/FiniteOutputSelect.lean
section

/-! # Selecting a field-valued private return in §7.2

Select one numbered field element by binary choices. The ordinary private tape
verifier then checks that the native accepting halt returns that element. Each
accepted path has a unique successful selection. A zero return still has its
successful verifier path and contributes zero to the field sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] {Q Γ : Type} {m : ℕ}

/-- Native field return can depend on the final control, scanned symbols, and sign flag. -/
abbrev Return (Q Γ F : Type*) (m : ℕ) := Q → (Fin m → Γ) → Bool → F

/-- Accept a native halt exactly in its selected output class. A source rejection
remains a rejection in every class. -/
noncomputable def selectTable (P : TapeTable Q Γ m) (w : Return Q Γ F m) (v : F) :
    TapeTable Q Γ m := by
  classical
  exact fun q h => match P q h with
    | .halt ok sign => .halt (ok && decide (w q h sign = v)) false
    | .one c => .one c
    | .two l r => .two l r

/-- The field-valued sum over the native multitape paths, with arbitrary finite
field output for each accepting halt. -/
def tapeValue (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m) :
    ℕ → Q → (Fin m → SymbolTape Γ) → F
  | 0, _, _ => 0
  | t+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt ok sign => if ok then w q (fun i => (ts i).head) sign else 0
    | .one c => tapeValue P blank w t c.next (c.apply blank ts)
    | .two l r => tapeValue P blank w t l.next (l.apply blank ts) + tapeValue P blank w t r.next (r.apply blank ts)

omit [Field F] [Fintype F] in
/-- Selecting an output class has no effect on the native path clock. -/
theorem stops_iff (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m)
    (t : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (v : F) :
    TapeStops (selectTable P w v) blank t q ts ↔ TapeStops P blank t q ts := by
  induction t generalizing q ts with
  | zero => rfl
  | succ t ih =>
    rw [TapeStops, TapeStops]
    cases h : P q (fun i => (ts i).head) <;> simp only [selectTable, h, ih]

/-- Partitioning the signed verifier sums by the actual finite field output recovers
the native path sum, including repeated branches arriving at the same halt. -/
theorem tapeValue_eq_select (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m)
    (t : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) :
    tapeValue P blank w t q ts = ∑ v : F, (tapePaths (selectTable P w v) blank t q ts : F) * v := by
  classical
  induction t generalizing q ts with
  | zero => simp [tapeValue,tapePaths]
  | succ t ih =>
    rw [tapeValue]
    cases hp : P q (fun i => (ts i).head) with
    | halt ok sg =>
      cases ok <;> simp [tapePaths, selectTable, hp, TeamTape.haltWeight, ite_mul]
    | one cmd => simpa only [tapePaths, selectTable, hp] using ih _ _
    | two l r => simp only [tapePaths, selectTable, hp, Int.cast_add, add_mul, Finset.sum_add_distrib, ih]

variable {K S : Type} [DecidableEq K] {k : ℕ}

/-- Selector phase or a verifier running in the selected class. -/
inductive State (k : ℕ) (S : Type) where
  | select (remaining : Fin (k+1))
  | body (idx : Fin k) (q : S)
  deriving Fintype

/-- Guess at most one output class and run its ordinary bounded verifier. The
unused final selector branch rejects without producing an additional value. -/
def code (program : Fin k → StackCode K S) (start : S) : StackCode K (State k S)
  | .select j => if h : j.val = 0 then .halt false else
      let i : Fin k := ⟨j.val-1,by have := j.isLt; omega⟩
      .choose (.body i start) (.select i.castSucc)
  | .body i q => (program i q).rename id (.body i)

/-- Only a successful verifier halt supplies a field output. -/
def output (w : Fin k → S → F) : State k S → F
  | .select _ => 0
  | .body i q => w i q

omit [Fintype F] in
private theorem body_value (p : Fin k → StackCode K S) (w : Fin k → S → F) (start : S)
    (t : ℕ) (i : Fin k) (q : S) (s : Stacks K) :
    FieldStack.paths (code p start) (output w) t (.body i q) s = FieldStack.paths (p i) (w i) t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih => cases h : p i q <;> simp [FieldStack.paths, code, h, StackOp.rename, ih, output]

omit [Fintype F] in
/-- Each numbered class occurs once, and the fixed number of choice steps is
sufficient for every class verifier's unchanged physical budget. -/
theorem selection_value (p : Fin k → StackCode K S) (w : Fin k → S → F) (start : S)
    (s : Stacks K) (target : Fin k → F) (budget : ℕ)
    (each : ∀ i, ∀ ticks ≥ budget, FieldStack.paths (p i) (w i) ticks start s = target i) :
    ∀ j (hj : j ≤ k) ticks, budget+j ≤ ticks →
      FieldStack.paths (code p start) (output w) ticks (.select ⟨j,by omega⟩) s =
        ∑ i : Fin j, target (i.castLE hj) := by
  intro j
  induction j with
  | zero => intro hj ticks _; cases ticks <;> simp [FieldStack.paths, code]
  | succ j ih =>
    intro hj ticks hb
    obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    let i : Fin k := ⟨j,by omega⟩
    change FieldStack.paths (code p start) (output w) (ticks+1) (.select i.succ) s = _
    simp only [FieldStack.paths, code, Fin.val_succ, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
    rw [body_value, each _ ticks (by omega), Fin.sum_univ_castSucc]
    have h := ih (by omega : j ≤ k) ticks (by omega)
    exact (congrArg (target i + ·) h).trans (add_comm ..)

omit [Fintype F] in
/-- Multiplying each selected signed path by a fixed field element commutes with
the bounded stack semantics, with no division in characteristic two. -/
theorem signed_scalar (p : StackCode K S) (neg : S → Bool) (v : F) (t : ℕ) (q : S) (s : Stacks K) :
    FieldStack.paths p (fun r => if neg r then -v else v) t q s =
      (TeamStack.paths p neg t q s : F) * v := by
  induction t generalizing q s with
  | zero => simp [FieldStack.paths,TeamStack.paths]
  | succ t ih =>
    cases hp : p q with
    | push | pop | goto => simpa only [FieldStack.paths,TeamStack.paths,hp] using ih _ _
    | choose l r => simp [FieldStack.paths,TeamStack.paths,hp,ih,add_mul]
    | halt ok => cases ok <;> cases hn : neg q <;> simp [FieldStack.paths,TeamStack.paths,hp,hn,TeamTape.haltWeight]

end FieldSelect

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FinitePrivateCall.lean
section

/-! # The finite-field private tape call in the team RAM

Use a single elementary bit-stack program for input loading, class selection,
native tape simulation and cleanup. The input words may have arbitrary contents.
The overhead for selecting a return class is bounded by the size of the fixed field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] {Q Γ : Type} {m g : ℕ}

/-- The ordinary private verifier of one numbered output class. -/
noncomputable def classCode (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m)
    (P : TapeTable Q Γ m) (weight : Return Q Γ F m) (start : Q) (v : Fin (Fintype.card F)) :=
  TeamPrivateCompiler.code a digit i (selectTable P weight ((Fintype.equivFin F).symm v)) start

/-- The literal stack-level field-output call, including guessing the return class. -/
noncomputable def call (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m)
    (P : TapeTable Q Γ m) (weight : Return Q Γ F m) (start : Q) :
    StackCode (TeamPrivateInput.NativePort m g) (State (Fintype.card F) (TeamPrivateCompiler.Control Q m g)) :=
  code (classCode a digit i P weight start) (.load .start)

/-- The selected field element multiplies the verified path weight at the terminal state. -/
noncomputable def callOutput : State (Fintype.card F) (TeamPrivateCompiler.Control Q m g) → F :=
  output (fun v q => if TeamPrivateCompiler.negative q then -(Fintype.equivFin F).symm v else (Fintype.equivFin F).symm v)

/-- At the concrete loading, simulation and selection budget, the compiled call returns
exactly the sum of the original field-valued multitape paths. -/
theorem call_value (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (weight : Return Q Γ F m) (start : Q) (bs : List Bool) (f ticks : ℕ)
    (stop : TapeStops P a.blank f start (input a.blank digit i bs))
    (fits : TeamPrivateInput.steps g bs + budget f (tracks a (input a.blank digit i bs)) +
      Fintype.card F ≤ ticks) :
    FieldStack.paths (call a digit i P weight start) callOutput ticks (.select (Fin.last _))
      (TeamPrivateInput.initial bs) = tapeValue P a.blank weight f start (input a.blank digit i bs) := by
  let bound := TeamPrivateInput.steps g bs + budget f (tracks a (input a.blank digit i bs))
  let val (j : Fin (Fintype.card F)) : F :=
    (tapePaths (selectTable P weight ((Fintype.equivFin F).symm j)) a.blank f start (input a.blank digit i bs) : F) *
      (Fintype.equivFin F).symm j
  have he (j) (t : ℕ) (ht : bound ≤ t) :
      FieldStack.paths (classCode a digit i P weight start j)
        (fun q => if TeamPrivateCompiler.negative q then -(Fintype.equivFin F).symm j else (Fintype.equivFin F).symm j)
        t (.load .start) (TeamPrivateInput.initial bs) = val j := by
    rw [signed_scalar]
    have hs := (stops_iff P a.blank weight f start (input a.blank digit i bs) ((Fintype.equivFin F).symm j)).mpr stop
    unfold classCode val
    rw [(input_value a digit i (selectTable P weight ((Fintype.equivFin F).symm j)) start bs f hs t ht).2]
  calc
    _ = ∑ j, val j := selection_value _ _ _ _ val bound he (Fintype.card F) le_rfl ticks fits
    _ = _ := by rw [tapeValue_eq_select]; exact (Fintype.equivFin F).symm.sum_comp (fun v => (tapePaths (selectTable P weight v) a.blank f start (input a.blank digit i bs) : F) * v)

end FieldSelect

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteTeamSelectionReplay.lean
section

/-! # Choice-tape accounting for the finite-field return selector

A numbered return class introduces one canonical prefix. The remainder of the
tape is exactly the branch tape of that class's native verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape
variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] {k : ℕ}

/-- Once a return class is entered, the branch tape and terminal weight are exactly
those of its private verifier, at the same clock. -/
theorem leaves_body (p : Fin k → StackCode K Q) (w : Fin k → Q → F) (start : Q)
    (t : ℕ) (i : Fin k) (q : Q) (s : Stacks K) :
    FieldReplay.leaves (code p start) (output w) t (.body i q) s =
      FieldReplay.leaves (p i) (w i) t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    cases op : p i q <;> simp only [FieldReplay.leaves, code, output, op, StackOp.rename,
      Function.id_def, Function.comp_apply, ih]

/-- Skipping classes uses one true bit per skip and the selecting false bit. -/
def choiceTape (skip : ℕ) (rest : List Bool) : List Bool :=
  List.replicate skip true ++ false :: rest

private theorem tape_succ (d : ℕ) (tail : List Bool) :
    choiceTape (d+1) tail = true :: choiceTape d tail := by
  simp [choiceTape,List.replicate_succ]

/-- The exact physical choice strings, including the clock paid for the selector.
An empty field class and the unused final rejection contribute no successful string. -/
theorem mem_selection_iff (p : Fin k → StackCode K Q) (w : Fin k → Q → F) (start : Q)
    (s : Stacks K) (v : F) (j : ℕ) (hj : j ≤ k) (ticks : ℕ) (bs : List Bool) :
    (bs,v) ∈ FieldReplay.leaves (code p start) (output w) ticks (.select ⟨j,by omega⟩) s ↔
      ∃ (i : Fin k) (skip : ℕ), i.val + skip + 1 = j ∧ ∃ rest,
        bs = choiceTape skip rest ∧ (rest,v) ∈ FieldReplay.leaves (p i) (w i) (ticks-(skip+1)) start s := by
  induction j generalizing ticks bs with
  | zero =>
    cases ticks <;> simp [FieldReplay.leaves,code]
  | succ j ih =>
    cases ticks with
    | zero => simp [FieldReplay.leaves]
    | succ ticks =>
      let i : Fin k := ⟨j,by omega⟩
      have op : code p start (.select i.succ) = .choose (.body i start) (.select i.castSucc) := by
        simp [code,i,Fin.succ,Fin.castSucc]
      change (bs,v) ∈ FieldReplay.leaves (code p start) (output w) (ticks+1) (.select i.succ) s ↔ _
      rw [FieldReplay.mem_choose_iff _ _ _ _ _ _ _ op,leaves_body]
      constructor
      · rintro (⟨rest,rfl,hm⟩ | ⟨tail,rfl,hm⟩)
        · exact ⟨i,0,by simp [i],rest,rfl,by simpa using hm⟩
        · obtain ⟨a,d,hd,rest,rfl,hchild⟩ := (ih (by omega : j ≤ k) ticks tail).mp hm
          exact ⟨a,d+1,by omega,rest,(tape_succ ..).symm,by simpa using hchild⟩
      · rintro ⟨a,d,ha,rest,rfl,hm⟩
        cases d with
        | zero =>
          have eq : a = i := Fin.ext (by dsimp [i]; omega)
          subst a
          exact Or.inl ⟨rest,rfl,by simpa using hm⟩
        | succ d =>
          apply Or.inr
          refine ⟨choiceTape d rest,tape_succ ..,(ih (by omega : j ≤ k) ticks _).mpr ?_⟩
          exact ⟨a,d,by omega,rest,rfl,by simpa using hm⟩

/-- The branch tape determines both the selected class's unary prefix and the
consumed native verifier suffix, regardless of any bits following the delimiter. -/
theorem choiceTape_injective {j k : ℕ} {xs ys : List Bool}
    (h : choiceTape j xs = choiceTape k ys) : j = k ∧ xs = ys := by
  induction j generalizing k with
  | zero => cases k with
            | zero => simpa [choiceTape] using h
            | succ k => simp [choiceTape,List.replicate_succ] at h
  | succ j ih =>
    cases k with
    | zero => simp [choiceTape,List.replicate_succ] at h
    | succ k =>
      rw [tape_succ,tape_succ,List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := ih h.2
      exact ⟨rfl,rfl⟩

end FieldSelect

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FinitePrivateReplay.lean
section

/-! # Exact branch tapes of the physical private compiler

At the same bounded native and physical clocks used for the private value, an
accepting physical tape decodes to the actual bounded track-table execution.
The loader, synchronized track sweeps and cleanup consume no choice bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue
open private ambient sweep cleanup from OAI.Computability.BorderVNP.PackedScanSpec

variable {Q Γ : Type} {m g d : ℕ} {F : Type*}

/-- A deterministic segment preserves the entire leaf dictionary when its exact
elementary time is accounted for. -/
theorem leaves_segment {K S : Type} [DecidableEq K] {C : StackCode K S}
    {n q s u out} (r : StackRuns C n q s u out) (w : S → F) (ticks : ℕ) :
    FieldReplay.leaves C w (ticks+n) q s = FieldReplay.leaves C w ticks u out := by
  induction r with
  | nil => rfl
  | cons step _ ih => cases step <;> simp_all [FieldReplay.leaves]

/-- Read a native signed halt on an exact supplied choice string. Rejects and
unread or missing choice bits all have empty observation. -/
def observe (P : Table Q d) (f : ℕ) (q : Q) (t : Fin d → Track) (bs : List Bool) : Option Bool :=
  (TeamPrivateCall.evaluate P f q t bs).bind Prod.fst

private theorem ready_leaf (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (w : TeamPrivateCompiler.Control Q m g → F) (f : ℕ) (q : Q) (t : Fin (m*g) → Track)
    (hs : Stops (trackTable a P) f q t) (ticks : ℕ) (ht : budget f t ≤ ticks)
    (bs : List Bool) (v : F) :
    (bs,v) ∈ FieldReplay.leaves (TeamPrivateCompiler.code a digit i P start) w ticks
      (.run (.inl (.ready q (heads t)))) (ambient t) ↔
    ∃ sg, observe (trackTable a P) f q t bs = some sg ∧ w (.result (some sg)) = v := by
  induction f generalizing q t ticks bs with
  | zero => exact hs.elim
  | succ f ih =>
    let M := TeamPrivateCompiler.code a digit i P start
    have hh : 0 < ticks := by unfold budget at ht; omega
    obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have cont (c : Command Q (m*g)) (hs' : Stops (trackTable a P) f c.next (c.apply t)) (bits : List Bool) :
        (bits,v) ∈ FieldReplay.leaves M w ticks (.run (.inl (.sweep c 0 (heads t)))) (ambient t) ↔
        ∃ sg, observe (trackTable a P) f c.next (c.apply t) bits = some sg ∧ w (.result (some sg)) = v := by
      have hb := cells_apply_le c t
      have hfit : budget f (c.apply t) + (2*(m*g)+1) ≤ ticks := by unfold budget at ht ⊢; rw [Nat.succ_mul] at ht; omega
      let d := 2*(m*g)+1
      have he : ticks = (ticks-d)+d := by dsimp [d]; omega
      rw [he, leaves_segment (sweep a digit i P start c t)]
      exact ih _ _ hs' _ (by dsimp [d]; omega) bits
    change (bs,v) ∈ FieldReplay.leaves M w (ticks+1) (.run (.inl (.ready q (heads t)))) (ambient t) ↔ _
    cases op : (trackTable a P) q (heads t) with
    | halt accept sign =>
      let out := if accept then some sign else none
      have row : M (.run (.inl (.ready q (heads t)))) =
          .goto (.run (.inr (out, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code,
          TeamPrivateTape.negative, op, out]
      have hfit : TeamPrivateCleanup.steps (bank t) < ticks := by
        unfold budget at ht
        rw [TeamPrivateCleanup.steps,bank_cells,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
        omega
      let cost := TeamPrivateCleanup.steps (bank t)
      have he : ticks = (ticks-cost)+cost := by dsimp [cost]; omega
      rw [FieldReplay.leaves,row]
      change (bs,v) ∈ FieldReplay.leaves M w ticks (.run (.inr (out,_))) (ambient t) ↔ _
      rw [he,leaves_segment (cleanup a digit i P start out t)]
      obtain ⟨fuel,hf⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hfit).ne'
      rw [show ticks-cost = fuel+1 from hf]
      cases accept <;> cases bs <;>
        simp [FieldReplay.leaves,TeamPrivateCompiler.code,out,observe,TeamPrivateCall.evaluate,op,eq_comm]
    | one c =>
      have row : M (.run (.inl (.ready q (heads t)))) = .goto (.run (.inl (.sweep c 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, op]
      simp only [Stops,op] at hs
      simpa only [FieldReplay.leaves,row,observe,TeamPrivateCall.evaluate,op] using cont c hs bs
    | two l r =>
      have row : M (.run (.inl (.ready q (heads t)))) =
          .choose (.run (.inl (.sweep l 0 (heads t)))) (.run (.inl (.sweep r 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, op]
      simp only [Stops,op] at hs
      rw [FieldReplay.mem_choose_iff _ _ _ _ _ _ _ row]
      cases bs with
      | nil => simp [observe,TeamPrivateCall.evaluate,op]
      | cons b bits => cases b <;> simp [cont l hs.1, cont r hs.2, observe,TeamPrivateCall.evaluate,op]

/-- The compiled private verifier consumes exactly the native choices that lead
to the observed accepting halt, and the physical scalar is its terminal weight. -/
theorem private_leaf_iff (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (w : TeamPrivateCompiler.Control Q m g → F) (raw : List Bool) (f ticks : ℕ)
    (hs : TapeStops P a.blank f start (input a.blank digit i raw))
    (ht : TeamPrivateInput.steps g raw + budget f (tracks a (input a.blank digit i raw)) ≤ ticks)
    (bits : List Bool) (v : F) :
    (bits,v) ∈ FieldReplay.leaves (TeamPrivateCompiler.code a digit i P start) w ticks
      (.load .start) (TeamPrivateInput.initial raw) ↔
      ∃ sg, observe (trackTable a P) f start (tracks a (input a.blank digit i raw)) bits = some sg ∧
        w (.result (some sg)) = v := by
  let entry (hs : Fin (m*g) → Bool) : TeamPrivateCompiler.Control Q m g := .run (.inl (.ready start hs))
  have load := TeamPrivateInput.native_runs a digit i raw (TeamPrivateCompiler.code a digit i P start) .load entry (by
    intro q h; cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  let time := TeamPrivateInput.steps g raw
  have he : ticks = (ticks-time)+time := by dsimp [time]; omega
  rw [he, leaves_segment load]
  exact ready_leaf a digit i P start w _ _ _ ((track_stops_iff ..).mpr hs) _ (by dsimp [time]; omega) bits v

end FieldSelect

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FinitePrivateReturnTape.lean
section

/-! # Canonical choice strings for finite-field private returns

On raw input, a physical private call accepts precisely the tape obtained by
prefixing the original native choices with the code of their actual return
class. Thus guessing the return class preserves every native path once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open TeamPrivateTape TeamPrivateValue
variable {Q Γ : Type} {F : Type*} {m g : ℕ}

/-- Observe the field output of a native finite-alphabet routine on exactly its
consumed choices. The halt uses one clock tick. -/
def nativeReturn (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m) :
    ℕ → Q → (Fin m → SymbolTape Γ) → List Bool → Option F
  | 0, _, _, _ => none
  | t+1, q, ts, bits => match P q (fun i => (ts i).head) with
    | .halt ok sign => if ok && bits.isEmpty then some (w q (fun i => (ts i).head) sign) else none
    | .one c => nativeReturn P blank w t c.next (c.apply blank ts) bits
    | .two l h => match bits with
      | [] => none
      | b :: tail => let c := if b then h else l; nativeReturn P blank w t c.next (c.apply blank ts) tail

private theorem observe_class [DecidableEq F] (a : Alphabet Γ g) (P : TapeTable Q Γ m)
    (w : Return Q Γ F m) (v : F) (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (bs : List Bool) :
    observe (trackTable a (selectTable P w v)) f q (tracks a ts) bs =
      (if nativeReturn P a.blank w f q ts bs = some v then some false else none) := by
  classical
  induction f generalizing q ts bs with
  | zero => simp [observe,TeamPrivateCall.evaluate,nativeReturn]
  | succ f ih =>
    have heads_eq : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using a.read_bits (ts i).head
    cases op : P q (fun i => (ts i).head) with
    | halt ok sign =>
      cases ok <;> cases bs <;> by_cases test : w q (fun i => (ts i).head) sign = v <;>
        simp [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,test]
    | one c =>
      simp only [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,tracks_apply]
      change observe _ f c.next (tracks a (c.apply a.blank ts)) bs = _
      rw [ih]
    | two l h =>
      cases bs with
      | nil => simp [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op]
      | cons b bs =>
        cases b
        · simp only [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,
            Bool.false_eq_true,ite_false,tracks_apply]
          change observe _ f l.next (tracks a (l.apply a.blank ts)) bs = _
          rw [ih]
        · simp only [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,
            ite_true,tracks_apply]
          change observe _ f h.next (tracks a (h.apply a.blank ts)) bs = _
          rw [ih]

variable [Field F] [Fintype F]

/-- The exact physical choice prefix for one field return. -/
noncomputable def returnTape (z : F) (bits : List Bool) : List Bool :=
  choiceTape (Fintype.card F - ((Fintype.equivFin F z).val + 1)) bits

/-- The real loader, output-class selector, finite-alphabet tape machine and cleanup
have exactly the native accepting paths. Only the prefix determined by the genuine
return element can pass, even when that element is zero. -/
theorem mem_call_iff (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (w : Return Q Γ F m) (start : Q) (raw : List Bool) (f ticks : ℕ)
    (hs : TapeStops P a.blank f start (input a.blank digit i raw))
    (ht : TeamPrivateInput.steps g raw + budget f (tracks a (input a.blank digit i raw)) + Fintype.card F ≤ ticks)
    (tape : List Bool) (z : F) :
    (tape,z) ∈ FieldReplay.leaves (call a digit i P w start) callOutput ticks (.select (Fin.last _))
      (TeamPrivateInput.initial raw) ↔ ∃ bits,
      tape = returnTape z bits ∧ nativeReturn P a.blank w f start (input a.blank digit i raw) bits = some z := by
  classical
  let cls := (Fintype.equivFin F).symm
  let weight := fun (j : Fin (Fintype.card F)) (u : TeamPrivateCompiler.Control Q m g) =>
    if TeamPrivateCompiler.negative u then -(cls j) else cls j
  let ts := input a.blank digit i raw
  have body (j : Fin (Fintype.card F)) (skip : ℕ) (hj : j.val + skip + 1 = Fintype.card F) (bs : List Bool) :
      (bs,z) ∈ FieldReplay.leaves (classCode a digit i P w start j) (weight j) (ticks-(skip+1))
        (.load .start) (TeamPrivateInput.initial raw) ↔
      nativeReturn P a.blank w f start ts bs = some (cls j) ∧ cls j = z := by
    have hstop := (stops_iff P a.blank w f start ts (cls j)).mpr hs
    rw [classCode, private_leaf_iff a digit i _ start _ raw f _ hstop (by omega),observe_class]
    by_cases test : nativeReturn P a.blank w f start ts bs = some (cls j)
    · simp [weight,cls,TeamPrivateCompiler.negative,ts] at test ⊢
    · simp [weight,cls,TeamPrivateCompiler.negative,ts] at test ⊢
  change (tape,z) ∈ FieldReplay.leaves (code (classCode a digit i P w start) (.load .start)) (output weight) ticks
    (.select (Fin.last (Fintype.card F))) (TeamPrivateInput.initial raw) ↔ _
  refine (mem_selection_iff (classCode a digit i P w start) weight (.load .start) (TeamPrivateInput.initial raw) z
    (Fintype.card F) le_rfl ticks tape).trans ?_
  constructor
  · rintro ⟨j,skip,hj,bs,he,hm⟩
    obtain ⟨hv,hz⟩ := (body j skip hj bs).mp hm
    have heq : Fintype.equivFin F z = j := by rw [← hz]; exact (Fintype.equivFin F).apply_symm_apply j
    refine ⟨bs,?_,by simpa only [← hz] using hv⟩
    rw [he,returnTape,heq,show Fintype.card F - (j.val+1) = skip by omega]
  · rintro ⟨bs,he,hv⟩
    let j := Fintype.equivFin F z
    let skip := Fintype.card F - (j.val+1)
    have hj : j.val + skip + 1 = Fintype.card F := by have := j.isLt; dsimp [skip]; omega
    have hz : cls j = z := (Fintype.equivFin F).symm_apply_apply z
    exact ⟨j,skip,hj,bs,he,(body j skip hj bs).mpr ⟨by simpa only [hz] using hv,hz⟩⟩

end FieldSelect

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteNeutralReplay.lean
section

/-! # Neutral field weights on protected regions of a stack program

A forward-closed region protects a closing or sorting execution. A region with
forward-closed complement protects an execution that ends in its startup phase.
Both proofs lift the original choice string, stacks and exact elapsed time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape TeamPrivateFragment
open private lift_step from OAI.Computability.BorderVNP.FiniteProductReplay

variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

/-- Every continuing successor of a primitive instruction has the stated property. -/
def AllNext (P : Q → Prop) : StackOp K Q → Prop
  | .goto q | .push _ _ q => P q
  | .pop _ f => ∀ b, P (f b)
  | .choose q r => P q ∧ P r
  | .halt _ => True

omit [DecidableEq K] in
/-- A routine whose labels all lie in a region has no successor outside it. -/
theorem allNext_rename {L R : Type} (P : Q → Prop) (op : StackOp L R) (ports : L → K) (labels : R → Q)
    (h : ∀ z, P (labels z)) : AllNext P (op.rename ports labels) := by
  cases op <;> simp only [AllNext,StackOp.rename,Function.comp_apply] <;> first | exact h _ | exact ⟨h _,h _⟩ | exact fun _ => h _

private theorem next_of_step {C : StackCode K Q} {q s u out} (h : StackStep C q s u out)
    (P : Q → Prop) (hn : AllNext P (C q)) : P u := by
  cases h with
  | push op | goto op => rwa [op] at hn
  | pop op => rw [op] at hn; exact hn _

private theorem next_of_replay {C : StackCode K Q} {q s u out} (h : StackStep (replay C) q s u out)
    (P : Q → Prop) (hn : AllNext P (C q.1)) : P u.1 := by
  apply next_of_step h (fun z => P z.1)
  rcases q with ⟨q,bs⟩
  cases op : C q with
  | choose l r =>
    rw [op] at hn
    cases bs with
    | nil => simp [replay,op,AllNext]
    | cons b bs => cases b <;> simp [replay,op,AllNext,hn.1,hn.2]
  | halt b => simp [replay,op,AllNext]
  | push _ _ _ | pop _ _ | goto _ => simpa [replay,op,AllNext,StackOp.rename,Function.comp_def] using hn

/-- Lift a replay starting in a neutral forward-closed region without changing
the field element. -/
theorem neutral_forward (C : StackCode K Q) (w : Q → F) (P : Q → Prop) (acc : F)
    (neutral : ∀ q, P q → w q = 1) (closed : ∀ q, P q → AllNext P (C q))
    {q s u out t} (h : StackRuns (replay C) t q s u out) (hq : P q.1) :
    StackRuns (replay (productCode C w)) t ((q.1,Fintype.equivFin F acc),q.2) s ((u.1,Fintype.equivFin F acc),u.2) out := by
  induction h with
  | nil => exact .nil ..
  | cons step _ ih =>
    have hs := lift_step C w step acc
    rw [neutral _ hq,mul_one] at hs
    exact .cons hs (ih (next_of_replay step P (closed _ hq)))

/-- Lift a replay ending in a neutral region whose complement is forward-closed.
This applies to startup even when the program subsequently contains weighted calls. -/
theorem neutral_backward (C : StackCode K Q) (w : Q → F) (P : Q → Prop) (acc : F)
    (neutral : ∀ q, P q → w q = 1) (closed : ∀ q, ¬P q → AllNext (fun z => ¬P z) (C q))
    {q s u out t} (h : StackRuns (replay C) t q s u out) (hu : P u.1) :
    StackRuns (replay (productCode C w)) t ((q.1,Fintype.equivFin F acc),q.2) s ((u.1,Fintype.equivFin F acc),u.2) out := by
  have aux {q' s' u' out' t'} (run : StackRuns (replay C) t' q' s' u' out') (endGood : P u'.1) : P q'.1 := by
    induction run with
    | nil => exact endGood
    | cons step _ ih => exact of_not_not (fun hbad => next_of_replay step _ (closed _ hbad) (ih endGood))
  induction h with
  | nil => exact .nil ..
  | cons step tail ih =>
    have hs := lift_step C w step acc
    rw [neutral _ (aux (.cons step tail) hu),mul_one] at hs
    exact .cons hs (ih hu)

end FieldStack

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBooleanRows.lean
section

/-! # Local tests for a proposed shared Boolean computation

Every gate is checked on its two operand references (one in the case of negation)
and its proposed output. These tests force the entire gate assignment uniquely.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanRows

open VPVNP.BooleanTranscript

variable {σ : Type*}

/-- The instruction at position `i` can reference exactly the preceding positions. -/
def row : {n : ℕ} → Program σ n → (i : Fin n) → Gate σ i.val
  | _, .nil => fun i => i.elim0
  | _, .snoc p g => Fin.lastCases g (fun i => row p i)

/-- The values of the wires before `i`. -/
def before {n : ℕ} (v : Fin n → Bool) (i : Fin n) (j : Fin i.val) : Bool :=
  v ⟨j.val, j.isLt.trans i.isLt⟩

private theorem before_cast {n : ℕ} (v : Fin (n+1) → Bool) (i : Fin n) :
    before v i.castSucc = before (Fin.init v) i := rfl

private theorem before_last {n : ℕ} (v : Fin (n+1) → Bool) :
    before v (Fin.last n) = Fin.init v := rfl

/-- The product of the local constraints has a single satisfying gate transcript. -/
theorem rows_iff {n : ℕ} (p : Program σ n) (x : σ → Bool) (v : Fin n → Bool) :
    (∀ i, (row p i).eval x (before v i) = v i) ↔ v = p.run x := by
  induction p with
  | nil => simp [Subsingleton.elim v (Program.nil.run x)]
  | @snoc k p g ih =>
    constructor
    · intro h
      have prev : Fin.init v = p.run x := (ih (Fin.init v)).mp fun i => by
        simpa only [row, Fin.lastCases_castSucc, before_cast, Fin.init] using h i.castSucc
      have last : g.eval x (Fin.init v) = v (Fin.last k) := by
        simpa only [row, Fin.lastCases_last, before_last] using h (Fin.last k)
      funext i
      induction i using Fin.lastCases with
      | last => simpa [Program.run, ← prev] using last.symm
      | cast i => simpa only [Program.run, Fin.snoc_castSucc, Fin.init] using congrFun prev i
    · rintro rfl i
      induction i using Fin.lastCases with
      | last => simp [row, before_last, Program.run]
      | cast i =>
        simpa only [row, Fin.lastCases_castSucc, before_cast, Program.run, Fin.init_snoc,
          Fin.snoc_castSucc] using (ih (p.run x)).mpr rfl i

end ParseBatch.BooleanRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBooleanLayout.lean
section

/-! # Ternary factors for a shared Boolean circuit and weighted guesses

Only the distinguished unary factors need non-Boolean entries. Two private
wires, checked against their names, provide the two Boolean constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP (Ref)
open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ}

/-- Private guesses, intermediate Boolean gate values and two fixed Boolean constants. -/
abbrev Hidden (W : Type) (s : ℕ) := W ⊕ (Fin s ⊕ Bool)

/-- The gate constraints, constant checks, output acceptance and unary weight factors. -/
abbrev Tests (J : Type) (s : ℕ) := Fin s ⊕ (Bool ⊕ (Unit ⊕ J))

/-- Every Boolean gate test takes two operands and its output. All other tests are unary. -/
abbrev arity : Tests J s → ℕ := Sum.elim (fun _ => 3) (fun _ => 1)

private def wire {k : ℕ} (emb : Fin k → Fin s) : Ref Bool (X ⊕ W) k → X ⊕ Hidden W s
  | .var (.inl x) => .inl x
  | .var (.inr w) => .inr (.inl w)
  | .gate i => .inr (.inr (.inl (emb i)))
  | .const b => .inr (.inr (.inr b))

private def earlier (i : Fin s) (j : Fin i.val) : Fin s := ⟨j.val,j.isLt.trans i.isLt⟩

private def gateArgs (i : Fin s) (g : Gate (X ⊕ W) i.val) : Fin 3 → X ⊕ Hidden W s :=
  match g with
  | .and a b => ![wire (earlier i) a, wire (earlier i) b, .inr (.inr (.inl i))]
  | .not a => ![wire (earlier i) a, .inr (.inr (.inr false)), .inr (.inr (.inl i))]

/-- Assignment of each local argument to its original variable. -/
def args (c : Circuit (X ⊕ W) s) (weighted : J → W) :
    (t : Tests J s) → Fin (arity t) → X ⊕ Hidden W s
  | .inl i => gateArgs i (BooleanRows.row c.program i)
  | .inr (.inl b) => fun _ => .inr (.inr (.inr b))
  | .inr (.inr (.inl _)) => fun _ => wire id c.output
  | .inr (.inr (.inr j)) => fun _ => .inr (.inl (weighted j))

variable {R : Type*} [CommSemiring R]

private def gateOk {σ : Type} {k : ℕ} (g : Gate σ k) (z : Fin 3 → Bool) : Bool :=
  match g with
  | .and _ _ => (z 0 && z 1) == z 2
  | .not _ => (!z 0) == z 2

/-- The local tensor tables of the Boolean computation. -/
def factor (c : Circuit (X ⊕ W) s) (weight : J → Bool → R) :
    (t : Tests J s) → (Fin (arity t) → Bool) → R
  | .inl i => fun z => if gateOk (BooleanRows.row c.program i) z then 1 else 0
  | .inr (.inl b) => fun z => if z (0 : Fin 1) = b then 1 else 0
  | .inr (.inr (.inl _)) => fun z => if z (0 : Fin 1) then 1 else 0
  | .inr (.inr (.inr j)) => fun z => weight j (z (0 : Fin 1))

/-- A particular truth assignment before splitting variables across their occurrences. -/
def assignment (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) (k : Bool → Bool) :
    X ⊕ Hidden W s → Bool := Sum.elim x (Sum.elim w (Sum.elim v k))

private theorem read_wire {k : ℕ} (emb : Fin k → Fin s) (r : Ref Bool (X ⊕ W) k)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) :
    assignment x w v id (wire emb r) = r.read id (Sum.elim x w) (v ∘ emb) := by
  cases r with
  | var a => cases a <;> rfl
  | gate i => rfl
  | const b => rfl

private theorem check_gate (i : Fin s) (g : Gate (X ⊕ W) i.val)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) :
    gateOk g (assignment x w v id ∘ gateArgs i g) =
      decide (g.eval (Sum.elim x w) (BooleanRows.before v i) = v i) := by
  cases g with
  | and a b =>
    change ((assignment x w v id (wire (earlier i) a) &&
      assignment x w v id (wire (earlier i) b)) == v i) = _
    rw [read_wire, read_wire]
    rfl
  | not a =>
    change ((!assignment x w v id (wire (earlier i) a)) == v i) = _
    rw [read_wire]
    rfl

/-- Multiplying all local factors enforces the Boolean transcript and its accepted output. -/
theorem factors_eq [Fintype J] (c : Circuit (X ⊕ W) s) (weighted : J → W) (weight : J → Bool → R)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) (k : Bool → Bool) :
    (∏ t, factor c weight t (assignment x w v k ∘ args c weighted t)) =
      if k = id then if v = c.program.run (Sum.elim x w) then
        (if c.eval (Sum.elim x w) then 1 else 0) * ∏ j, weight j (w (weighted j))
      else 0 else 0 := by
  classical
  let test (i : Fin s) := gateOk (BooleanRows.row c.program i)
    (assignment x w v k ∘ gateArgs i (BooleanRows.row c.program i))
  have expand :
      (∏ t, factor c weight t (assignment x w v k ∘ args c weighted t)) =
        (∏ i : Fin s, (if test i then 1 else 0 : R)) *
        ((∏ b : Bool, (if k b = b then 1 else 0 : R)) *
        ((if assignment x w v k (wire id c.output) then 1 else 0) *
          ∏ j, weight j (w (weighted j)))) := by
    simp only [test, Fintype.prod_sum_type, Fintype.prod_unique, factor, args,
      Function.comp_apply, assignment, Sum.elim_inl, Sum.elim_inr]
    rfl
  have constCheck : (∏ b : Bool, (if k b = b then 1 else 0 : R)) =
      if k = id then 1 else 0 := by
    rw [Fintype.prod_boole]
    congr 1
    exact propext ⟨fun h => funext h, fun h b => congrFun h b⟩
  rw [expand, constCheck]
  by_cases hk : k = id
  · subst k
    have good : (∀ i, test i = true) ↔ v = c.program.run (Sum.elim x w) := by
      simpa only [test, check_gate, decide_eq_true_eq] using
        (BooleanRows.rows_iff c.program (Sum.elim x w) v)
    simp only [Fintype.prod_boole, good]
    by_cases hv : v = c.program.run (Sum.elim x w)
    · subst v
      have out : assignment x w (c.program.run (Sum.elim x w)) id (wire id c.output) =
          c.eval (Sum.elim x w) := read_wire id c.output x w _
      simp [out]
    · simp [hv]
  · simp [hk]

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBooleanNetwork.lean
section

/-! # Weighted Boolean verifiers as bounded-degree bit networks

The network sums over each original guess once. The checks fix the two constant
wires and all intermediate gate values, and the chains fix every copy bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ} [Fintype X] [Fintype W] [Fintype J]

/-- The physical layout of the verifier and its unary weights. -/
noncomputable def layout (c : Circuit (X ⊕ W) s) (weighted : J → W) :
    Layout X (Hidden W s) (Tests J s) := Layout.ofArguments arity (args c weighted)

private theorem sum_split {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (f : (α ⊕ β → Bool) → R) :
    ∑ z, f z = ∑ a : α → Bool, ∑ b : β → Bool, f (Sum.elim a b) := by
  rw [← (Equiv.sumArrowEquivProdArrow α β Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem sum_split_with {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    [Fintype (α ⊕ β → Bool)] [Fintype (α → Bool)] [Fintype (β → Bool)]
    (f : (α ⊕ β → Bool) → R) :
    ∑ z, f z = ∑ a : α → Bool, ∑ b : β → Bool, f (Sum.elim a b) := by
  convert (sum_split f) using 1
  · apply Finset.sum_congr (Finset.ext fun z => by simp)
    intros; rfl
  · apply Finset.sum_congr (Finset.ext fun a => by simp)
    intro a _
    apply Finset.sum_congr (Finset.ext fun b => by simp)
    intros; rfl

variable (c : Circuit (X ⊕ W) s) (weighted : J → W)

/-- Each accepted original guess contributes its product of unary weights. -/
theorem value_eq {R : Type*} [CommSemiring R] (weight : J → Bool → R) (x : X → Bool) :
    (layout c weighted).network.value ((layout c weighted).tables (factor c weight))
        (fun i _ => x i) =
      ∑ w : W → Bool, if c.eval (Sum.elim x w) then ∏ j, weight j (w (weighted j)) else 0 := by
  refine ((layout c weighted).network_value (factor c weight) x).trans ?_
  trans ∑ h : Hidden W s → Bool, ∏ t, factor c weight t (Sum.elim x h ∘ args c weighted t)
  · unfold Layout.contract
    apply Finset.sum_congr (Finset.ext fun h => by simp)
    intro h _
    apply Finset.prod_congr (Finset.ext fun t => by simp)
    intro t _
    rfl
  let contribution (h : Hidden W s → Bool) := ∏ t, factor c weight t
    (Sum.elim x h ∘ args c weighted t)
  refine (sum_split_with (α := W) (β := Fin s ⊕ Bool) contribution).trans ?_
  apply Finset.sum_congr (Finset.ext fun w => by simp)
  intro w _
  refine (sum_split_with (α := Fin s) (β := Bool) (fun h => contribution (Sum.elim w h))).trans ?_
  change (∑ v : Fin s → Bool, ∑ k : Bool → Bool, ∏ t, factor c weight t
    (assignment x w v k ∘ args c weighted t)) = _
  simp only [factors_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split <;> simp_all

/-- All vertices in the physical network have at most three incident endpoints. -/
theorem degree_bound (v : (layout c weighted).Site) :
    (Finset.univ.filter (fun e : (layout c weighted).Endpoint =>
      (layout c weighted).incident e = v)).card ≤ 3 := by
  have ht (t : Tests J s) : (layout c weighted).arity t ≤ 3 := by
    rcases t with i | t
    · exact le_rfl
    · exact Nat.le_add_right 1 2
  convert (layout c weighted).degree_le_three ht v using 2
  ext e
  simp

/-- Vertices, wires and external pins together have linear size. -/
theorem volume_bound :
    Fintype.card (layout c weighted).Site + Fintype.card (layout c weighted).Edge + Fintype.card X ≤
      20 * (Fintype.card X + Fintype.card W + Fintype.card J + s + 1) := by
  rw [Layout.volume_eq, Layout.uses_eq]
  change Fintype.card (Tests J s) + 3 * (∑ t : Tests J s, arity t) +
    3 * Fintype.card (X ⊕ Hidden W s) + Fintype.card X ≤ _
  simp [Tests, Hidden, arity, Fintype.sum_sum_type]
  omega

omit [Fintype X] [Fintype W] [Fintype J] in
/-- Every original table except the specified unary weight tables has Boolean entries. -/
theorem factor_zero_one {R : Type*} [CommSemiring R] (weight : J → Bool → R) (t : Tests J s)
    (h : ∀ j : J, t ≠ .inr (.inr (.inr j))) (z : Fin (arity t) → Bool) :
    factor c weight t z = 0 ∨ factor c weight t z = 1 := by
  rcases t with i | (b | (u | j))
  · simp only [factor]; split <;> simp
  · simp only [factor]; split <;> simp
  · simp only [factor]; split <;> simp
  · exact (h j rfl).elim

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBooleanPhysical.lean
section

/-! # The physical degree and entry types of a Boolean verifier network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ} [Fintype X] [Fintype W] [Fintype J]
variable (c : Circuit (X ⊕ W) s) (weighted : J → W)

/-- Every wire carries a single bit and every physical site has degree at most three. -/
theorem trivalent : (layout c weighted).network.Trivalent := by
  refine ⟨fun _ => rfl, fun v => ?_⟩
  unfold Crossing.Network.bitDegree
  convert degree_bound c weighted v using 2
  ext e
  rcases e with i | ⟨e,b⟩
  · simp [Layout.incident]
  · cases b <;> simp [Layout.incident]

/-- There is one distinct physical site per designated weight. -/
def weightSite : J ↪ (layout c weighted).Site where
  toFun j := .inl (.inr (.inr (.inr j)))
  inj' := by intro i j h; simpa using h

/-- The unique occurrence wire at a unary weight site. -/
noncomputable def weightEdge (j : J) : (layout c weighted).Edge :=
  .inr ((layout c weighted).slots.symm ⟨.inr (.inr (.inr j)), (0 : Fin 1)⟩)

/-- The occurrence wire enters the weight site. -/
theorem weightEdge_dst (j : J) :
    (layout c weighted).network.dst (weightEdge c weighted j) = weightSite c weighted j := by
  simp [weightEdge, weightSite, Layout.network]
  rfl

variable {R : Type*} [CommSemiring R] (weight : J → Bool → R)

/-- The only value at a weighted site is its weight applied to its single incident bit. -/
theorem weight_table (j : J) (a p) :
    (layout c weighted).tables (factor c weight) (weightSite c weighted j) a p =
      weight j (a ⟨weightEdge c weighted j, Or.inr (weightEdge_dst c weighted j)⟩ 0) := rfl

/-- Every entry at every other physical vertex is zero or one. -/
theorem other_tables_zero_one (v : (layout c weighted).Site)
    (hv : ∀ j, v ≠ weightSite c weighted j) (a p) :
    (layout c weighted).tables (factor c weight) v a p = 0 ∨
      (layout c weighted).tables (factor c weight) v a p = 1 := by
  rcases v with t | (u | (i | u))
  · exact factor_zero_one c weight t (fun j h => hv j (congrArg Sum.inl h)) _
  · cases u with
    | inl x => simp only [Layout.tables]; split <;> simp
    | inr w => exact Or.inr rfl
  · rcases i with ⟨u,i⟩
    simp only [Layout.tables]
    split <;> simp
  · exact Or.inr rfl

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end
