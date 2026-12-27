-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.RAMTapeCeilLogCost
import OAI.Computability.VPVNP.LinearNormalizationTower
import OAI.Computability.VPVNP.QueryProgram
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

-- OAI/Computability/VPVNP/RAMTapeAddressLogControl.lean
section

/-!
# Finite bit-stack control for a private RAM write log

Parallel streams store the newest-first addresses, values, and one occupancy
bit per entry. The query stack itself sets the word width. Even width zero
therefore permits distinct entries. Bits visited during lookup are saved and
restored before return.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

/-- Stack labels for a private write-log lookup, including the address, result, three log
streams, and five restoration stacks. -/
inductive Port where
  | query | out | keys | values | occupied | keySave | valueSave | querySave | countSave | resultSave
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Contents of the lookup stacks, with parallel streams for addresses, written values, and
entry marks. -/
structure Bank where
  /-- Bits of the query address. Its length determines how many bits to read per log word. -/
  q : List Bool
  /-- Output stack onto which the lookup restores the selected value. -/
  o : List Bool
  /-- Address words of the private write log in newest-first order. -/
  ks : List Bool
  /-- Written values in the same entry order as the address stream. -/
  vs : List Bool
  /-- One occupancy mark per log entry, including entries with zero-width words. -/
  marks : List Bool
  /-- Address bits saved in reverse order during the lookup. -/
  sk : List Bool
  /-- Written-value bits saved for restoration after the scan. -/
  sv : List Bool
  /-- Query bits temporarily removed while comparing an address. -/
  sq : List Bool
  /-- Occupancy marks removed from entries already visited. -/
  sm : List Bool
  /-- Bits of the selected value staged for transfer to the output. -/
  so : List Bool

/-- Select the bit stack of a lookup bank by its port. -/
def Bank.stacks (s : Bank) : Stacks Port
  | .query => s.q
  | .out => s.o
  | .keys => s.ks
  | .values => s.vs
  | .occupied => s.marks
  | .keySave => s.sk
  | .valueSave => s.sv
  | .querySave => s.sq
  | .countSave => s.sm
  | .resultSave => s.so

/-- Replace the bit stack at one lookup port. -/
def Bank.set (s : Bank) (p : Port) (x : List Bool) : Bank :=
  match p with
  | .query => {s with q := x}
  | .out => {s with o := x}
  | .keys => {s with ks := x}
  | .values => {s with vs := x}
  | .occupied => {s with marks := x}
  | .keySave => {s with sk := x}
  | .valueSave => {s with sv := x}
  | .querySave => {s with sq := x}
  | .countSave => {s with sm := x}
  | .resultSave => {s with so := x}

@[simp] theorem Bank.update_stacks (s : Bank) (p : Port) (x : List Bool) :
    Function.update s.stacks p x = (s.set p x).stacks := by
  funext k
  cases p <;> cases k <;> rfl

variable {w : ℕ}

/-- Store every key in increasing order of bit significance. -/
def keys (log : WriteLog w) : List Bool := log.flatMap fun e => wordBits e.1

/-- Concatenate the bit encodings of the written values in log order. -/
def values (log : WriteLog w) : List Bool := log.flatMap fun e => wordBits e.2

/-- Initialize lookup with the query, output tail, encoded write log, one mark per entry, and
empty restoration stacks. -/
def bank (a : Word w) (out : List Bool) (log : WriteLog w) : Bank :=
  ⟨wordBits a, out, keys log, values log, List.replicate log.length true, [], [], [], [], []⟩

/-- The common rewind loop specializes to each saved stream. -/
inductive Rewind where
  | query | keys | values | marks | result
  deriving DecidableEq

instance : Fintype Rewind := derive_fintype% _

/-- Finite lookup control for comparing keys, selecting a value or zero, and restoring the
scanned stacks. -/
inductive State where
  | record | saveMark
  | key (eq : Bool) | saveQ (eq b : Bool) | getK (eq b : Bool) | saveK (eq bit : Bool)
  | value (hit : Bool) | putQ (hit b : Bool) | getV (hit : Bool) | saveV (hit bit : Bool)
  | copyV (bit : Bool)
  | zero | saveZeroQ (bit : Bool) | emitZero
  | rewind (phase : Rewind) | put (phase : Rewind) (bit : Bool)
  | done | reject
  deriving DecidableEq, Fintype

/-- Scratch port holding the reversed bits for the current restoration pass. -/
def Rewind.src : Rewind → Port
  | .query => .querySave | .keys => .keySave | .values => .valueSave
  | .marks => .countSave | .result => .resultSave

/-- Port that receives the bits restored in the current pass. -/
def Rewind.dst : Rewind → Port
  | .query => .query | .keys => .keys | .values => .values
  | .marks => .occupied | .result => .out

/-- Advance through restoration of the query, keys, values, occupancy marks, and result, then
finish. -/
def Rewind.next : Rewind → State
  | .query => .rewind .keys | .keys => .rewind .values | .values => .rewind .marks
  | .marks => .rewind .result | .result => .done

/-- A load stops at the first matching full word. The key and value scans
both have width determined by the query, independently of its numeric value. -/
def loadCode : StackCode Port State
  | .record => .pop .occupied fun | none => .zero | some true => .saveMark | some false => .reject
  | .saveMark => .push .countSave true (.key true)
  | .key eq => .pop .query fun | none => .value eq | some b => .saveQ eq b
  | .saveQ eq b => .push .querySave b (.getK eq b)
  | .getK eq b => .pop .keys fun | none => .reject | some d => .saveK (eq && (b == d)) d
  | .saveK eq d => .push .keySave d (.key eq)
  | .value hit => .pop .querySave fun
    | none => if hit then .rewind .keys else .record
    | some b => .putQ hit b
  | .putQ hit b => .push .query b (.getV hit)
  | .getV hit => .pop .values fun | none => .reject | some v => .saveV hit v
  | .saveV hit v => .push .valueSave v (if hit then .copyV v else .value false)
  | .copyV v => .push .resultSave v (.value true)
  | .zero => .pop .query fun | none => .rewind .query | some b => .saveZeroQ b
  | .saveZeroQ b => .push .querySave b .emitZero
  | .emitZero => .push .resultSave false .zero
  | .rewind phase => .pop phase.src fun | none => phase.next | some b => .put phase b
  | .put phase b => .push phase.dst b (.rewind phase)
  | .done => .halt true
  | .reject => .halt false

/-- Elementary instruction proofs can be stated directly in terms of a bank. -/
theorem stepPush {Q : Type*} {code : StackCode Port Q} (s : Bank) {u v p b}
    (h : code u = .push p b v) :
    StackStep code u s.stacks v (s.set p (b :: s.stacks p)).stacks := by
  simpa only [Bank.update_stacks] using StackStep.push (s := s.stacks) h

theorem stepPop {Q : Type*} {code : StackCode Port Q} (s : Bank) {u p f}
    (h : code u = .pop p f) :
    StackStep code u s.stacks (f (s.stacks p).head?) (s.set p (s.stacks p).tail).stacks := by
  simpa only [Bank.update_stacks] using StackStep.pop (s := s.stacks) h

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeAddressLogPhases.lean
section

/-!
# Exact runs for private-log comparison and restoration
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

/-- Compare exactly one complete key, saving both bit streams. -/
theorem keyRuns (eq : Bool) (qbits kbits tail : List Bool) (s : Bank)
    (hlen : qbits.length = kbits.length) :
    StackRuns loadCode (4 * qbits.length + 1) (.key eq)
      ({s with q := qbits, ks := kbits ++ tail} : Bank).stacks (.value (eq && (qbits == kbits)))
      ({s with q := [], ks := tail, sq := qbits.reverse ++ s.sq, sk := kbits.reverse ++ s.sk} : Bank).stacks := by
  induction qbits generalizing eq kbits s with
  | nil =>
    have hk : kbits = [] := List.length_eq_zero_iff.mp hlen.symm
    subst kbits
    simp only [List.nil_append, List.reverse_nil, List.length_nil, Nat.mul_zero, Nat.zero_add,
      beq_self_eq_true, Bool.and_true]
    exact .cons (stepPop _ (show loadCode (.key eq) = _ from rfl)) (.nil ..)
  | cons b bs ih =>
    cases kbits with
    | nil => simp at hlen
    | cons d ds =>
      let st : Bank := {s with sq := b :: s.sq, sk := d :: s.sk}
      have rest := ih (eq && (b == d)) ds st (Nat.succ.inj hlen)
      have first :
          StackRuns loadCode (4 * bs.length + 1 + 1 + 1 + 1 + 1) (.key eq)
            ({s with q := b :: bs, ks := d :: (ds ++ tail)} : Bank).stacks
            (.value ((eq && (b == d)) && (bs == ds)))
            ({st with q := [], ks := tail, sq := bs.reverse ++ st.sq, sk := ds.reverse ++ st.sk} : Bank).stacks :=
        .cons (stepPop _ (show loadCode (.key eq) = _ from rfl))
          (.cons (stepPush _ (show loadCode (.saveQ eq b) = _ from rfl))
            (.cons (stepPop _ (show loadCode (.getK eq b) = _ from rfl))
              (.cons (stepPush _ (show loadCode (.saveK (eq && (b == d)) d) = _ from rfl)) rest)))
      simpa [st, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_assoc,
        Bool.and_assoc, List.beq_cons_cons] using first

private def Rewind.pair (ph : Rewind) (s : Bank) (x y : List Bool) : Bank :=
  (s.set ph.src x).set ph.dst y

private theorem pair_src (ph : Rewind) (s : Bank) (x y : List Bool) :
    (ph.pair s x y).stacks ph.src = x := by cases ph <;> rfl

private theorem pair_dst (ph : Rewind) (s : Bank) (x y : List Bool) :
    (ph.pair s x y).stacks ph.dst = y := by cases ph <;> rfl

private theorem set_src (ph : Rewind) (s : Bank) (x y z : List Bool) :
    (ph.pair s x y).set ph.src z = ph.pair s z y := by cases ph <;> rfl

private theorem set_dst (ph : Rewind) (s : Bank) (x y z : List Bool) :
    (ph.pair s x y).set ph.dst z = ph.pair s x z := by cases ph <;> rfl

private theorem rewindPair (ph : Rewind) (s : Bank) (x y : List Bool) :
    StackRuns loadCode (2 * x.length + 1) (.rewind ph) (ph.pair s x y).stacks
      ph.next (ph.pair s [] (x.reverse ++ y)).stacks := by
  induction x generalizing y with
  | nil =>
    have h := stepPop (ph.pair s [] y) (show loadCode (.rewind ph) = _ from rfl)
    rw [pair_src, set_src] at h
    exact .cons h (.nil ..)
  | cons b bs ih =>
    have h := stepPop (ph.pair s (b :: bs) y) (show loadCode (.rewind ph) = _ from rfl)
    rw [pair_src, set_src] at h
    have hp := stepPush (ph.pair s bs y) (show loadCode (.put ph b) = _ from rfl)
    rw [pair_dst, set_dst] at hp
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, Nat.mul_succ, Nat.add_assoc] using StackRuns.cons h (.cons hp (ih (b :: y)))

/-- Consume a saved stream and prepend its reverse to the corresponding live stream. -/
theorem rewindRuns (ph : Rewind) (s : Bank) :
    StackRuns loadCode (2 * (s.stacks ph.src).length + 1) (.rewind ph) s.stacks
      ph.next ((s.set ph.src []).set ph.dst ((s.stacks ph.src).reverse ++ s.stacks ph.dst)).stacks := by
  have h := rewindPair ph s (s.stacks ph.src) (s.stacks ph.dst)
  have he : ph.pair s (s.stacks ph.src) (s.stacks ph.dst) = s := by cases ph <;> rfl
  rwa [he] at h

/-- Produce one zero bit per address bit on an unsuccessful search. -/
theorem zeroRuns (bits : List Bool) (s : Bank) :
    StackRuns loadCode (3 * bits.length + 1) .zero ({s with q := bits} : Bank).stacks
      (.rewind .query)
      ({s with q := [], sq := bits.reverse ++ s.sq, so := List.replicate bits.length false ++ s.so} : Bank).stacks := by
  induction bits generalizing s with
  | nil =>
    exact .cons (stepPop _ (show loadCode .zero = _ from rfl)) (.nil ..)
  | cons b bs ih =>
    let st : Bank := {s with sq := b :: s.sq, so := false :: s.so}
    have h : StackRuns loadCode (3 * bs.length + 1 + 1 + 1 + 1) .zero
        ({s with q := b :: bs} : Bank).stacks (.rewind .query)
        ({st with q := [], sq := bs.reverse ++ st.sq, so := List.replicate bs.length false ++ st.so} : Bank).stacks :=
      .cons (stepPop _ (show loadCode .zero = _ from rfl))
        (.cons (stepPush _ (show loadCode (.saveZeroQ b) = _ from rfl))
          (.cons (stepPush _ (show loadCode .emitZero = _ from rfl)) (ih st)))
    have rep : List.replicate bs.length false ++ false :: s.so =
        List.replicate (bs.length + 1) false ++ s.so := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    simpa only [st, rep, List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, Nat.mul_succ, Nat.add_assoc] using h

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeAddressLogRestore.lean
section

/-!
# Rewinding the private write log

A load returns the visited key bits, value bits, and occupancy markers to
three independent streams. The final pass transfers the saved result onto
the output stack. Each stream requires one empty test and two steps per bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

/-- The four final rewind passes restore the log and deliver the read result. -/
theorem restoreRuns (s : Bank) :
    StackRuns loadCode (2 * (s.sk.length + s.sv.length + s.sm.length + s.so.length) + 4)
      (.rewind .keys) s.stacks .done ({s with
        ks := s.sk.reverse ++ s.ks, vs := s.sv.reverse ++ s.vs,
        marks := s.sm.reverse ++ s.marks, o := s.so.reverse ++ s.o,
        sk := [], sv := [], sm := [], so := []} : Bank).stacks := by
  let k : Bank := {s with ks := s.sk.reverse ++ s.ks, sk := []}
  let v : Bank := {k with vs := s.sv.reverse ++ s.vs, sv := []}
  let m : Bank := {v with marks := s.sm.reverse ++ s.marks, sm := []}
  have run := (((rewindRuns .keys s).trans (rewindRuns .values k)).trans
    (rewindRuns .marks v)).trans (rewindRuns .result m)
  convert run using 1 <;> first | rfl | (dsimp [Rewind.src, Bank.stacks, k, v, m]; omega)

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeStackLift.lean
section

/-!
# Installing a stack routine in a larger machine

Stack labels may be renamed into any disjoint set of ports. Control labels
may name states of the caller. Deterministic executions can be installed even
when a terminal state of the subroutine is used as a continuation by the caller.
Only the installed stacks can change during such an execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q R : Type*}

/-- Relabel the stack and control references of an instruction, preserving its operation and
its halt verdict. -/
@[simp] def StackOp.rename (ports : K → L) (labels : Q → R) : StackOp K Q → StackOp L R
  | .push k b q => .push (ports k) b (labels q)
  | .pop k f => .pop (ports k) (labels ∘ f)
  | .goto q => .goto (labels q)
  | .choose a b => .choose (labels a) (labels b)
  | .halt b => .halt b

/-- A source `halt` can be a return boundary for the linked machine. -/
@[simp] def StackOp.returns : StackOp K Q → Bool
  | .halt _ => true
  | _ => false

/-- Replace the stacks at installed ports and retain the ambient values at all
other labels. The injection hypothesis is used in the restriction theorems. -/
noncomputable def installStacks (ports : K → L) (base : Stacks L) (small : Stacks K) : Stacks L :=
  fun l => open Classical in if h : ∃ k, ports k = l then small h.choose else base l

@[simp] theorem installStacks_at {ports : K → L} (hp : Function.Injective ports)
    (base : Stacks L) (small : Stacks K) (k : K) :
    installStacks ports base small (ports k) = small k := by
  unfold installStacks
  split
  · rename_i h
    rw [hp h.choose_spec]
  · rename_i h
    exact (h ⟨k, rfl⟩).elim

theorem installStacks_outside {ports : K → L} (base : Stacks L) (small : Stacks K) {l : L}
    (hl : ∀ k, ports k ≠ l) : installStacks ports base small l = base l := by
  simp [installStacks, not_exists.mpr hl]

theorem installStacks_eq {ports : K → L} (hp : Function.Injective ports) (base : Stacks L)
    (small : Stacks K) (he : ∀ k, base (ports k) = small k) :
    installStacks ports base small = base := by
  funext l
  by_cases hm : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := hm
    rw [installStacks_at hp, he]
  · exact installStacks_outside _ _ (not_exists.mp hm)

theorem installStacks_update [DecidableEq K] [DecidableEq L] {ports : K → L}
    (hp : Function.Injective ports) (base : Stacks L) (small : Stacks K) (k : K) (v : List Bool) :
    Function.update (installStacks ports base small) (ports k) v =
      installStacks ports base (Function.update small k v) := by
  funext l
  by_cases hm : ∃ j, ports j = l
  · obtain ⟨j, rfl⟩ := hm
    by_cases hj : j = k
    · subst j
      simp [installStacks_at hp]
    · simp [Function.update_of_ne (fun h => hj (hp h)), Function.update_of_ne hj, installStacks_at hp]
  · have hl := not_exists.mp hm
    rw [Function.update_of_ne (Ne.symm (hl k)), installStacks_outside _ _ hl,
      installStacks_outside _ _ hl]

variable [DecidableEq K] [DecidableEq L]

/-- Lift one deterministic source instruction with exactly the same cost. -/
theorem StackStep.lift {src : StackCode K Q} {target : StackCode L R} {q s q' s'}
    (run : StackStep src q s q' s') (ports : K → L) (hp : Function.Injective ports) (labels : Q → R)
    (base : Stacks L) (hc : ∀ u, (src u).returns = false → target (labels u) = (src u).rename ports labels) :
    StackStep target (labels q) (installStacks ports base s) (labels q') (installStacks ports base s') := by
  cases run with
  | push h =>
    have he := hc q (by simp [h])
    rw [h, StackOp.rename] at he
    simpa only [installStacks_at hp, installStacks_update hp] using
      (StackStep.push (s := installStacks ports base s) he)
  | pop h =>
    have he := hc q (by simp [h])
    rw [h, StackOp.rename] at he
    simpa only [Function.comp_apply, installStacks_at hp, installStacks_update hp] using
      (StackStep.pop (s := installStacks ports base s) he)
  | goto h => exact .goto ((hc _ (by simp [h])).trans (by simp [h]))

/-- Linking preserves each step and each ambient stack outside the routine.
No control equality is required at the final state if it returns. -/
theorem StackRuns.lift {src : StackCode K Q} {target : StackCode L R} {n q s q' s'}
    (run : StackRuns src n q s q' s') (ports : K → L) (hp : Function.Injective ports) (labels : Q → R)
    (base : Stacks L) (hc : ∀ u, (src u).returns = false → target (labels u) = (src u).rename ports labels) :
    StackRuns target n (labels q) (installStacks ports base s) (labels q') (installStacks ports base s') := by
  induction run with
  | nil => exact .nil ..
  | cons hs _ ih => exact .cons (hs.lift ports hp labels base hc) ih

/-- If all rows, including halts and choices, are renamed, the bounded path
counts agree on every installed stack. Control names need only agree on the
states used by the source. -/
theorem stackPaths_lift {src : StackCode K Q} {target : StackCode L R} (ports : K → L)
    (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (n : ℕ) (q : Q) (s : Stacks K) :
    stackPaths target n (labels q) (installStacks ports base s) = stackPaths src n q s := by
  induction n generalizing q s with
  | zero => rfl
  | succ n ih =>
    rw [stackPaths, hc, stackPaths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StructuredStacks.lean
section

/-!
# Structured finite-control programs for bit stacks

The local validator in §10 performs nested scans, branches and calls. Each routine
has one normal return and may also halt with acceptance or rejection. Linking a
return to the next instruction introduces no extra machine step. All constructions
on finite controls use only finite sums and individual new labels.

The continuation semantics counts accepting paths with a fixed remaining step budget.
It permits exact accounting through a call even when the callee makes binary choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A control label is local to this routine. `none` in an instruction's continuation
returns to the caller, while a halt ends the entire execution. -/
structure Routine (K Q : Type*) where
  /-- The local control label at which an invocation of the routine begins. -/
  entry : Q
  /-- The stack instruction at each local control label, using an absent successor to return to
  the caller. -/
  code : Q → StackOp K (Option Q)

namespace Routine

variable {K Q R M : Type*}

/-- Closed executable with an arbitrary halt outcome at the normal-return boundary. -/
def close (r : Routine K Q) (outcome : Bool) : StackCode K (Option Q)
  | none => .halt outcome
  | some q => r.code q

/-- Closes a routine as a stack program by installing a rejecting halt at its normal-return
boundary. -/
abbrev standalone (r : Routine K Q) := r.close false

/-- A deterministic execution from the routine entry to normal return in exactly the indicated
number of instructions, with the specified initial and final stack banks. -/
abbrev Runs [DecidableEq K] (r : Routine K Q) (t : ℕ) (s out : Stacks K) :=
  StackRuns r.standalone t (some r.entry) s none out

/-- Install a routine's control into its caller, redirecting normal returns. -/
def install (r : Routine K Q) (label : Q → R) (resume : Option R) (q : Q) :
    StackOp K (Option R) :=
  (r.code q).rename id (Option.elim · resume (some ∘ label))

/-- Returns normally in one instruction, preserving the stack bank. -/
def ret : Routine K Unit := ⟨(), fun _ => .goto none⟩

/-- Pushes one bit onto the specified stack and returns normally. -/
def push (k : K) (b : Bool) : Routine K Unit := ⟨(), fun _ => .push k b none⟩

/-- Halts the whole execution with the specified acceptance bit. -/
def halt (accept : Bool) : Routine K Unit := ⟨(), fun _ => .halt accept⟩

/-- Run both routines, returning normally only when the second does. -/
def followedBy (a : Routine K Q) (b : Routine K R) : Routine K (Q ⊕ R) :=
  ⟨.inl a.entry, Sum.elim (a.install Sum.inl (some (.inr b.entry))) (b.install Sum.inr none)⟩

/-- Two branch slots count separately, even for routines with identical effects. -/
def choose (a : Routine K Q) (b : Routine K R) : Routine K (Unit ⊕ (Q ⊕ R)) where
  entry := .inl ()
  code
    | .inl _ => .choose (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry)))
    | .inr (.inl q) => a.install (Sum.inr ∘ Sum.inl) none q
    | .inr (.inr q) => b.install (Sum.inr ∘ Sum.inr) none q

/-- Pop one bit, dispatching separately on an empty stack, zero, and one. -/
def popCase (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R) :
    Routine K (Unit ⊕ (M ⊕ (Q ⊕ R))) where
  entry := .inl ()
  code
    | .inl _ => .pop k fun
        | none => some (.inr (.inl missing.entry))
        | some false => some (.inr (.inr (.inl low.entry)))
        | some true => some (.inr (.inr (.inr high.entry)))
    | .inr (.inl q) => missing.install (Sum.inr ∘ Sum.inl) none q
    | .inr (.inr (.inl q)) => low.install (Sum.inr ∘ Sum.inr ∘ Sum.inl) none q
    | .inr (.inr (.inr q)) => high.install (Sum.inr ∘ Sum.inr ∘ Sum.inr) none q

/-- An empty stack ends the loop. On a present bit, first run the selected body.
When it returns, `repeatOn` decides whether to continue or to finish the scan. -/
def popLoop (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R) :
    Routine K (Unit ⊕ (Q ⊕ R)) where
  entry := .inl ()
  code
    | .inl _ => .pop k fun
        | none => none
        | some false => some (.inr (.inl low.entry))
        | some true => some (.inr (.inr high.entry))
    | .inr (.inl q) => low.install (Sum.inr ∘ Sum.inl) (if repeatOn false then some (.inl ()) else none) q
    | .inr (.inr q) => high.install (Sum.inr ∘ Sum.inr) (if repeatOn true then some (.inl ()) else none) q

variable [DecidableEq K]

/-- At a normal return the continuation receives the exact remaining fuel and stacks. -/
def countFrom (r : Routine K Q) (continuation : ℕ → Stacks K → ℕ) :
    ℕ → Option Q → Stacks K → ℕ
  | t, none, s => continuation t s
  | 0, some _, _ => 0
  | t + 1, some q, s =>
    match r.code q with
    | .push k b next => r.countFrom continuation t next (Function.update s k (b :: s k))
    | .pop k next => r.countFrom continuation t (next (s k).head?) (Function.update s k (s k).tail)
    | .goto next => r.countFrom continuation t next s
    | .choose a b => r.countFrom continuation t a s + r.countFrom continuation t b s
    | .halt accept => accept.toNat

/-- Counts accepting branches from the routine entry within the fuel budget, using the
continuation’s count at each normal return. -/
abbrev count (r : Routine K Q) (continuation : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :=
  r.countFrom continuation t (some r.entry) s

/-- A fixed closed machine realizes the continuation semantics for either return outcome. -/
theorem stackPaths_close (r : Routine K Q) (b : Bool) (t : ℕ) (q : Option Q) (s : Stacks K) :
    stackPaths (r.close b) t q s = r.countFrom (fun n _ => if n = 0 then 0 else b.toNat) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [stackPaths, close, countFrom]
      cases r.code q <;> simp only [ih]

/-- An installed control counts precisely the same paths as its original routine,
then resumes with the residual budget. -/
theorem countFrom_install (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (resume : Option R)
    (h : ∀ q, outer.code (label q) = inner.install label resume q)
    (continuation : ℕ → Stacks K → ℕ) (t : ℕ) (q : Option Q) (s : Stacks K) :
    outer.countFrom continuation t (q.elim resume (some ∘ label)) s =
      inner.countFrom (fun n st => outer.countFrom continuation n resume st) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Option.elim_some, Function.comp_apply, countFrom, h, install]
      cases inner.code q <;> simp only [StackOp.rename, Function.comp_apply, id_eq, ih]

@[simp] theorem countFrom_none (r : Routine K Q) (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    r.countFrom c t none s = c t s := by cases t <;> rfl

/-- Sequencing spends no instruction on transferring control from one routine to the next. -/
theorem count_followedBy (a : Routine K Q) (b : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (a.followedBy b).count c t s = a.count (b.count c) t s := by
  have second (n : ℕ) (st : Stacks K) :
      (a.followedBy b).countFrom c n (some (.inr b.entry)) st = b.count c n st := by
    simpa only [Option.elim_some, Function.comp_apply, countFrom_none] using
      countFrom_install (a.followedBy b) b Sum.inr none (fun _ => rfl) c n (some b.entry) st
  change (a.followedBy b).countFrom c t (some (.inl a.entry)) s =
    a.countFrom (fun n st => b.count c n st) t (some a.entry) s
  simpa only [Option.elim_some, Function.comp_apply, second] using
    countFrom_install (a.followedBy b) a Sum.inl (some (.inr b.entry)) (fun _ => rfl)
      c t (some a.entry) s

private theorem installed_normal (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (h : ∀ q, outer.code (label q) = inner.install label none q)
    (c : ℕ → Stacks K → ℕ) (n : ℕ) (s : Stacks K) :
    outer.countFrom c n (some (label inner.entry)) s = inner.count c n s := by
  simpa only [Option.elim_some, Function.comp_apply, countFrom_none] using
    countFrom_install outer inner label none h c n (some inner.entry) s

/-- A binary nondeterministic instruction contributes both of its branch counts. -/
theorem count_choose (a : Routine K Q) (b : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (choose a b).count c (t + 1) s = a.count c t s + b.count c t s := by
  change (choose a b).countFrom c t (some (.inr (.inl a.entry))) s +
    (choose a b).countFrom c t (some (.inr (.inr b.entry))) s = _
  exact congrArg₂ (· + ·)
    (installed_normal (choose a b) a (Sum.inr ∘ Sum.inl) (fun _ => rfl) c t s)
    (installed_normal (choose a b) b (Sum.inr ∘ Sum.inr) (fun _ => rfl) c t s)

/-- A case instruction consumes exactly one machine step and removes the head when present. -/
theorem count_popCase (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (popCase k missing low high).count c (t + 1) s =
      let st := Function.update s k (s k).tail
      match (s k).head? with
      | none => missing.count c t st
      | some false => low.count c t st
      | some true => high.count c t st := by
  let outer := popCase k missing low high
  unfold count
  rw [countFrom]
  cases hb : (s k).head? with
  | none =>
    simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer missing (Sum.inr ∘ Sum.inl)
      (fun _ => rfl) c t (Function.update s k (s k).tail)
  | some b =>
    cases b
    · simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer low (Sum.inr ∘ Sum.inr ∘ Sum.inl)
        (fun _ => rfl) c t (Function.update s k (s k).tail)
    · simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer high (Sum.inr ∘ Sum.inr ∘ Sum.inr)
        (fun _ => rfl) c t (Function.update s k (s k).tail)

/-- One test of the loop selects the body and links its normal return either to the next test
or to the caller. The body may make any number of binary choices before returning. -/
theorem count_popLoop (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (popLoop k repeatOn low high).count c (t + 1) s =
      let st := Function.update s k (s k).tail
      let resume (b : Bool) := if repeatOn b then (popLoop k repeatOn low high).count c else c
      match (s k).head? with
      | none => c t st
      | some false => low.count (resume false) t st
      | some true => high.count (resume true) t st := by
  let outer := popLoop k repeatOn low high
  have branch (b : Bool) :
      (fun n st => outer.countFrom c n (if repeatOn b then some (.inl ()) else none) st) =
        (if repeatOn b then outer.count c else c) := by
    cases repeatOn b <;> simp only [Bool.false_eq_true, ite_false, ite_true, countFrom_none]
    rfl
  unfold count
  rw [countFrom]
  cases hb : (s k).head? with
  | none => simp only [popLoop, hb, countFrom_none]
  | some b =>
    cases b
    · have h := countFrom_install outer low (Sum.inr ∘ Sum.inl)
        (if repeatOn false then some (.inl ()) else none) (fun _ => rfl)
        c t (some low.entry) (Function.update s k (s k).tail)
      rw [branch] at h
      simpa only [outer, popLoop, hb, Option.elim_some, Function.comp_apply, count] using h
    · have h := countFrom_install outer high (Sum.inr ∘ Sum.inr)
        (if repeatOn true then some (.inl ()) else none) (fun _ => rfl)
        c t (some high.entry) (Function.update s k (s k).tail)
      rw [branch] at h
      simpa only [outer, popLoop, hb, Option.elim_some, Function.comp_apply, count] using h

end Routine
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StructuredStackLink.lean
section

/-! # Executing a structured routine inside its caller

Installed instructions keep the same stack labels. The last ordinary
instruction returns directly to the caller's continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R : Type*} [DecidableEq K]

/-- A deterministic run transfers to its caller without changing its cost. -/
theorem Runs.link {inner : Routine K Q} {t : ℕ} {s out : Stacks K}
    (run : inner.Runs t s out) (outer : Routine K R) (label : Q → R) (resume : Option R)
    (h : ∀ q, outer.code (label q) = inner.install label resume q) :
    StackRuns outer.standalone t (some (label inner.entry)) s resume out := by
  let labels (q : Option Q) := q.elim resume (some ∘ label)
  have hc (q : Option Q) (hq : (inner.standalone q).returns = false) :
      outer.standalone (labels q) = (inner.standalone q).rename id labels := by
    cases q with
    | none => contradiction
    | some q => exact h q
  have hi (st : Stacks K) : installStacks id s st = st := by
    funext k
    exact installStacks_at Function.injective_id s st k
  simpa only [labels, Option.elim_none, Option.elim_some, Function.comp_apply, hi] using
    run.lift id Function.injective_id labels s hc

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StructuredStackRuns.lean
section

/-!
# Exact deterministic runs of stack routines

Sequencing adds the costs of its components. A dispatch on the top symbol
consumes one instruction in addition to the run of the selected branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R M : Type*} [DecidableEq K]

theorem Runs.followedBy {a : Routine K Q} {b : Routine K R} {n m : ℕ} {s u out : Stacks K}
    (ha : a.Runs n s u) (hb : b.Runs m u out) : (a.followedBy b).Runs (n + m) s out :=
  (ha.link (a.followedBy b) Sum.inl (some (.inr b.entry)) (fun _ => rfl)).trans
    (hb.link (a.followedBy b) Sum.inr none (fun _ => rfl))

theorem runs_ret (s : Stacks K) : (ret : Routine K Unit).Runs 1 s s :=
  .cons (.goto rfl) (.nil ..)

theorem runs_push (k : K) (b : Bool) (s : Stacks K) :
    (push k b).Runs 1 s (Function.update s k (b :: s k)) :=
  .cons (.push rfl) (.nil ..)

variable (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R)
    {s out : Stacks K} {t : ℕ}

theorem runs_popCase_empty (hs : s k = []) (hm : missing.Runs t s out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hm.link r (Sum.inr ∘ Sum.inl) none (fun _ => rfl)
  have hup : Function.update s k [] = s := by rw [← hs, Function.update_eq_self]
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inl missing.entry))) s := by
    simpa only [hs, List.head?_nil, List.tail_nil, hup] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

theorem runs_popCase_false {tail : List Bool} (hs : s k = false :: tail)
    (hl : low.Runs t (Function.update s k tail) out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hl.link r (Sum.inr ∘ Sum.inr ∘ Sum.inl) none (fun _ => rfl)
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inr (.inl low.entry))))
      (Function.update s k tail) := by
    simpa only [hs, List.head?_cons, List.tail_cons] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

theorem runs_popCase_true {tail : List Bool} (hs : s k = true :: tail)
    (hh : high.Runs t (Function.update s k tail) out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hh.link r (Sum.inr ∘ Sum.inr ∘ Sum.inr) none (fun _ => rfl)
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inr (.inr high.entry))))
      (Function.update s k tail) := by
    simpa only [hs, List.head?_cons, List.tail_cons] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeISAPorts.lean
section

/-!
# Stack bank and returning routines for fixed RAM instruction tables

The program counter is in finite control. Registers, the persistent word and
public words have distinct stack labels. The three stored private-log streams
share the address-log convention. Work ports 14 and 15 serve as scratch for
operand copies, independently of the arithmetic and address-log routines.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A finite control packaged with its entry, so separately typed opcode
routines can form a single fixed program by sequencing. -/
structure FiniteRoutine (K : Type) where
  /-- Finite control-state type of the returning stack routine. -/
  State : Type
  [finiteState : Fintype State]
  /-- Stack routine on the specified ports and finite control states. -/
  body : Routine K State

attribute [instance] FiniteRoutine.finiteState

namespace FiniteRoutine

variable {K L Q : Type}

/-- Package a returning stack routine with its finite control-state type. -/
def ofRoutine [Fintype Q] (r : Routine K Q) : FiniteRoutine K := ⟨Q, r⟩

/-- Sequence two finite routines so the return from the first enters the second. -/
def followedBy (a b : FiniteRoutine K) : FiniteRoutine K := ofRoutine (a.body.followedBy b.body)

/-- The finite routine that immediately returns. -/
def ret : FiniteRoutine K := ofRoutine Routine.ret

/-- Execution of the routine from the input bank to the output bank in the given number of
steps. -/
abbrev Runs [DecidableEq K] (a : FiniteRoutine K) (n : ℕ) (s t : Stacks K) := a.body.Runs n s t

theorem Runs.followedBy [DecidableEq K] {a b : FiniteRoutine K} {m n : ℕ} {s t u : Stacks K}
    (ha : a.Runs m s t) (hb : b.Runs n t u) : (a.followedBy b).Runs (m + n) s u :=
  Routine.Runs.followedBy ha hb

/-- Redirect the normal halts of a finite subprogram into the caller. Rejection
remains a rejecting halt. No extra step is charged for a normal return. -/
def ofStackCode [Fintype Q] (src : StackCode K Q) (ports : K → L) (entry : Q)
    (normal : Q → Bool) : FiniteRoutine L := ofRoutine {
  entry := entry
  code := fun q => if normal q then .goto none else
    (src q).rename ports (fun j => if normal j then none else some j) }

theorem runs_ofStackCode [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) (base : Stacks L)
    {t : ℕ} {s u : Stacks K} (h : StackRuns src t entry s exit u) :
    (ofStackCode src ports entry normal).Runs t (installStacks ports base s) (installStacks ports base u) := by
  let labels (q : Q) : Option Q := if normal q then none else some q
  let target := (ofStackCode src ports entry normal).body.standalone
  have hc (q : Q) (hn : (src q).returns = false) : target (labels q) = (src q).rename ports labels := by
    have hq : normal q = false := by
      cases h : normal q with
      | false => rfl
      | true => exact Bool.noConfusion ((hs q h).symm.trans hn)
    simp [target, labels, ofStackCode, ofRoutine, Routine.standalone, Routine.close, hq]
  have lifted := h.lift ports hp labels base hc
  simp only [labels, he, hx, Bool.false_eq_true, ite_false, ite_true] at lifted
  exact lifted

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

/-- Architectural, public, persistent, scratch, and private write-log stack labels for a fixed
instruction table. -/
inductive Port (r k : ℕ) where
  | reg (i : Fin r) | pub (i : Fin k) | persistent | work (i : Fin 16) | logPort (i : AddressLog.Port)
  deriving DecidableEq, Fintype

variable {r k w p : ℕ}

/-- Encode a private write log by its keys, values, and occupancy marks, with the other log
ports empty. -/
def logStacks (log : WriteLog w) : Stacks AddressLog.Port
  | .keys => AddressLog.keys log
  | .values => AddressLog.values log
  | .occupied => List.replicate log.length true
  | _ => []

/-- Between instructions, every work stack and address-log scratch stack is
empty. The architectural bank is independent of the program-counter label. -/
def bank (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    Stacks (Port r k)
  | .reg i => wordBits (reg i)
  | .pub i => wordBits (pub i)
  | .persistent => wordBits persistent
  | .work _ => []
  | .logPort i => logStacks log i

/-- Encode the public words, persistent state, registers, and writes of a RAM configuration as
a stack bank. -/
def configBank (pub : Fin k → Word w) (c : LogConfig w p r) := bank pub c.persistent c.reg c.writes

theorem bank_updateReg (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (i : Fin r) (v : Word w) :
    Function.update (bank pub persistent reg log) (.reg i) (wordBits v) =
      bank pub persistent (Function.update reg i v) log := by
  funext j
  cases j with
  | reg j => by_cases he : j = i <;> simp [bank, he]
  | pub | persistent | work | logPort => simp [bank]

end ISA
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeRoutinePorts.lean
section

/-! # Preserving the caller's other stacks when running a finite routine -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q : Type}

/-- Run an existing routine at the caller's physical port names. The control
states, including the normal return, are copied verbatim. -/
def FiniteRoutine.onPorts (r : FiniteRoutine K) (ports : K → L) : FiniteRoutine L :=
  .ofRoutine ⟨r.body.entry, fun q => (r.body.code q).rename ports id⟩

theorem FiniteRoutine.runs_onPorts [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) (base : Stacks L) {t : ℕ} {s out : Stacks K}
    (h : r.Runs t s out) :
    (r.onPorts ports).Runs t (installStacks ports base s) (installStacks ports base out) := by
  have hh (q : Option r.State) (_ : (r.body.standalone q).returns = false) :
      (r.onPorts ports).body.standalone (id q) = (r.body.standalone q).rename ports id := by
    cases q <;> rfl
  exact h.lift ports hp id base hh

theorem installStacks_frame {ports : K → L} (hp : Function.Injective ports)
    {base target : Stacks L} {small : Stacks K} (hin : ∀ k, target (ports k) = small k)
    (hout : ∀ l, (∀ k, ports k ≠ l) → target l = base l) : installStacks ports base small = target := by
  funext l
  by_cases h : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := h
    exact (installStacks_at hp base small k).trans (hin k).symm
  · exact (installStacks_outside base small (not_exists.mp h)).trans (hout l (not_exists.mp h)).symm

theorem FiniteRoutine.runs_onPorts_framed [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : r.Runs t small out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (r.onPorts ports).Runs t s u := by
  have hrun := r.runs_onPorts hp s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

theorem FiniteRoutine.runs_ofStackCode_framed [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : StackRuns src t entry small exit out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (ofStackCode src ports entry normal).Runs t s u := by
  have hrun := runs_ofStackCode hp he hx hs s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SliceArithmeticCallClear.lean
section

/-! # Reclaiming the finite workspace of a slice-field multiplication call -/

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceArithmetic.CallClear

open RAMTape

variable {K : Type} [DecidableEq K]

/-- Discard the bits on one port and return on the first empty pop. -/
def clear (k : K) : FiniteRoutine K := FiniteRoutine.ofRoutine {
  entry := ()
  code := fun _ => .pop k fun b => b.map fun _ => () }

theorem clear_runs (k : K) (s : Stacks K) :
    (clear k).Runs ((s k).length + 1) s (Function.update s k []) := by
  generalize h : s k = bits
  induction bits generalizing s with
  | nil =>
    have step := StackStep.pop (s := s) (code := (clear k).body.standalone)
      (q := some ()) (show (clear k).body.standalone (some ()) = .pop k (fun b => b.map fun _ => ()) from rfl)
    rw [h] at step
    exact .cons step (.nil ..)
  | cons b bs ih =>
    have step := StackStep.pop (s := s) (code := (clear k).body.standalone)
      (q := some ()) (show (clear k).body.standalone (some ()) = .pop k (fun x => x.map fun _ => ()) from rfl)
    rw [h] at step
    have run := ih (Function.update s k bs) (Function.update_self ..)
    rw [Function.update_idem] at run
    exact .cons step run

/-- A fixed table of ports to erase before a normal return. -/
def cleanup : List K → FiniteRoutine K
  | [] => .ret
  | i :: is => (clear i).followedBy (cleanup is)

/-- Stack bank obtained by emptying the specified ports and retaining all other contents. -/
def erased (ks : List K) (s : Stacks K) : Stacks K :=
  fun k => if k ∈ ks then [] else s k

theorem cleanup_runs (ks : List K) (s : Stacks K) (bound : ℕ)
    (h : ∀ i ∈ ks, (s i).length ≤ bound) :
    ∃ t ≤ ks.length * (bound + 1) + 1, (cleanup ks).Runs t s (erased ks s) := by
  induction ks generalizing s with
  | nil =>
    have he : erased [] s = s := by funext k; simp [erased]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    obtain ⟨n, hn, tail⟩ := ih (Function.update s k []) (by
      intro j hj
      by_cases he : j = k
      · simp [he]
      · simpa [Function.update_of_ne he] using h j (List.mem_cons_of_mem k hj))
    have he : erased ks (Function.update s k []) = erased (k :: ks) s := by
      funext j
      by_cases h₁ : j = k <;> by_cases h₂ : j ∈ ks <;> simp [erased, h₁, h₂]
    rw [he] at tail
    have hk := h k (List.mem_cons_self ..)
    refine ⟨_, ?_, (clear_runs k s).followedBy tail⟩
    rw [List.length_cons, Nat.succ_mul]
    omega

end SliceArithmetic.CallClear

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StructuredStackLoop.lean
section

/-!
# Exact instruction costs of a structured stack loop

An empty pop returns immediately. A nonempty pop spends one instruction before
entering its body, whose normal return either finishes the loop or resumes at
the next pop. The bodies may use any of the stacks, including the stack scanned.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine.Runs

variable {K Q R : Type*} [DecidableEq K]
variable (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R)
variable {s mid out : Stacks K} {tail : List Bool} {n m : ℕ}

private def nextState (bit : Option Bool) : Option (Unit ⊕ (Q ⊕ R)) :=
  match bit with
  | none => none
  | some false => some (.inr (.inl low.entry))
  | some true => some (.inr (.inr high.entry))

private theorem enter :
    StackStep (popLoop k repeatOn low high).standalone
      (some (popLoop k repeatOn low high).entry) s (nextState low high (s k).head?)
      (Function.update s k (s k).tail) :=
  StackStep.pop rfl

/-- The terminating empty pop preserves the stacks. -/
theorem popLoop_empty (hstack : s k = []) :
    (popLoop k repeatOn low high).Runs 1 s s := by
  have hs := enter k repeatOn low high (s := s)
  rw [hstack] at hs
  have hup : Function.update s k ([] : List Bool) = s := by
    rw [← hstack]
    exact Function.update_eq_self k s
  change StackStep _ _ s none (Function.update s k []) at hs
  rw [hup] at hs
  exact .cons hs (.nil ..)

private theorem popLoop_body {b : Bool} (hstack : s k = b :: tail)
    (hbody : if b then high.Runs n (Function.update s k tail) mid
      else low.Runs n (Function.update s k tail) mid) :
    StackRuns (popLoop k repeatOn low high).standalone (n + 1)
      (some (popLoop k repeatOn low high).entry) s
      (if repeatOn b then some (popLoop k repeatOn low high).entry else none) mid := by
  have hs := enter k repeatOn low high (s := s)
  rw [hstack] at hs
  cases b with
  | false =>
    have hb : low.Runs n (Function.update s k tail) mid := hbody
    exact .cons hs (hb.link _ (Sum.inr ∘ Sum.inl) _ (fun _ => rfl))
  | true =>
    have hb : high.Runs n (Function.update s k tail) mid := hbody
    exact .cons hs (hb.link _ (Sum.inr ∘ Sum.inr) _ (fun _ => rfl))

/-- A continuing iteration costs one pop plus the body and the remaining loop. -/
theorem popLoop_continue {b : Bool} (hstack : s k = b :: tail) (hrep : repeatOn b = true)
    (hbody : if b then high.Runs n (Function.update s k tail) mid
      else low.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out := by
  have h := popLoop_body k repeatOn low high hstack hbody
  rw [ite_eq_left hrep] at h
  simpa only [Nat.add_comm n 1] using h.trans hrest

/-- The final nonempty iteration costs one pop plus the body. -/
theorem popLoop_stop {b : Bool} (hstack : s k = b :: tail) (hrep : repeatOn b = false)
    (hbody : if b then high.Runs n (Function.update s k tail) out
      else low.Runs n (Function.update s k tail) out) :
    (popLoop k repeatOn low high).Runs (1 + n) s out := by
  simpa only [hrep, Bool.false_eq_true, ite_false, Nat.add_comm n 1] using
    popLoop_body k repeatOn low high hstack hbody

theorem popLoop_false_continue (hstack : s k = false :: tail) (hrep : repeatOn false = true)
    (hbody : low.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out :=
  popLoop_continue k repeatOn low high hstack hrep hbody hrest

theorem popLoop_true_continue (hstack : s k = true :: tail) (hrep : repeatOn true = true)
    (hbody : high.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out :=
  popLoop_continue k repeatOn low high hstack hrep hbody hrest

theorem popLoop_false_stop (hstack : s k = false :: tail) (hrep : repeatOn false = false)
    (hbody : low.Runs n (Function.update s k tail) out) :
    (popLoop k repeatOn low high).Runs (1 + n) s out :=
  popLoop_stop k repeatOn low high hstack hrep hbody

theorem popLoop_true_stop (hstack : s k = true :: tail) (hrep : repeatOn true = false)
    (hbody : high.Runs n (Function.update s k tail) out) :
    (popLoop k repeatOn low high).Runs (1 + n) s out :=
  popLoop_stop k repeatOn low high hstack hrep hbody

end RAMTape.Routine.Runs

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TallyStacks.lean
section

/-! # Unary registers in a fixed bit-stack program

The validator's input offsets are natural numbers. A stack of true marks stores
such a number without placing it in the control. The routines below transfer
or add registers with an exact stack-instruction cost.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

/-- A natural-number value for each tally register. -/
abbrev State (K : Type*) := K → ℕ

variable {K Q : Type*} [DecidableEq K]

/-- Represents each unary register by a stack containing one true bit per unit of its value. -/
def encode (s : State K) : Stacks K := fun k => List.replicate (s k) true

theorem encode_update (s : State K) (k : K) (v : ℕ) :
    Function.update (encode s) k (List.replicate v true) = encode (Function.update s k v) := by
  funext j
  by_cases hj : j = k <;> simp [encode, hj]

theorem increment (s : State K) (k : K) :
    (Routine.push k true).Runs 1 (encode s) (encode (Function.update s k (s k + 1))) := by
  rw [← encode_update, List.replicate_succ]
  exact Routine.runs_push k true _

/-- Loop from a unary count `n` to zero. A body runs once per mark, with its
actual cost and state allowed to vary between iterations. -/
theorem drainRuns (src : K) (body : Routine K Q) (states : ℕ → State K) (cost : ℕ → ℕ)
    (n : ℕ) (hs : ∀ i ≤ n, states i src = i)
    (hb : ∀ i < n, body.Runs (cost i) (encode (Function.update (states (i + 1)) src i))
      (encode (states i))) :
    (Routine.popLoop src (fun _ => true) body body).Runs
      (1 + ∑ i ∈ Finset.range n, (1 + cost i)) (encode (states n)) (encode (states 0)) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    exact Routine.Runs.popLoop_empty src (fun _ => true) body body (by simp [encode, hs])
  | succ n ih =>
    have rest := ih (fun i hi => hs i (by omega)) (fun i hi => hb i (by omega))
    have head : encode (states (n+1)) src = true :: List.replicate n true := by
      simp [encode, hs (n+1) le_rfl, List.replicate_succ]
    have one := hb n (Nat.lt_succ_self n)
    rw [← encode_update] at one
    simpa only [Finset.sum_range_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      Routine.Runs.popLoop_true_continue src (fun _ => true) body body head rfl one rest

/-- Transfers marks from a source stack to a distinct destination until the source is empty,
adding its tally to the destination. -/
abbrev move (src dst : K) :=
  Routine.popLoop src (fun _ => true) (Routine.push dst true) (Routine.push dst true)

theorem move_runs (src dst : K) (hne : src ≠ dst) (s : State K) :
    (move src dst).Runs (2 * s src + 1) (encode s)
      (encode (Function.update (Function.update s src 0) dst (s dst + s src))) := by
  let f (j : ℕ) := Function.update (Function.update s src j) dst (s dst + (s src - j))
  have h := drainRuns src (Routine.push dst true) f (fun _ => 1) (s src)
    (fun i _ => by simp [f, Function.update_of_ne hne]) (by
      intro i hi
      have hi' : s src - (i+1) + 1 = s src-i := by omega
      have hstate : Function.update (Function.update (f (i+1)) src i) dst
          (Function.update (f (i+1)) src i dst + 1) = f i := by
        ext a
        by_cases he : a = dst
        · subst a
          simp [f, Function.update_of_ne hne.symm, ← hi', Nat.add_assoc]
        · by_cases ha : a = src <;> simp [f, ha, he, hne]
      rw [← hstate]
      exact increment _ _)
  have hf : f (s src) = s := by simp [f, Function.update_eq_self]
  simpa [move, hf, f, Nat.mul_comm, Nat.add_comm] using h

private abbrev scatter (src a b : K) :=
  let body := (Routine.push a true).followedBy (Routine.push b true)
  Routine.popLoop src (fun _ => true) body body

private theorem scatter_runs (src a b : K) (hsa : src ≠ a) (hsb : src ≠ b) (hab : a ≠ b)
    (s : State K) : (scatter src a b).Runs (3*s src+1) (encode s)
    (encode (Function.update (Function.update (Function.update s src 0) a (s a+s src)) b (s b+s src))) := by
  let f (j : ℕ) := Function.update (Function.update (Function.update s src j)
    a (s a + (s src - j))) b (s b + (s src - j))
  let body := (Routine.push a true).followedBy (Routine.push b true)
  have h := drainRuns src body f (fun _ => 2) (s src)
    (fun i _ => by simp [f, hsa, hsb]) (by
      intro i hi
      let pre := Function.update (f (i+1)) src i
      let mid := Function.update pre a (pre a + 1)
      have step := (increment pre a).followedBy (increment mid b)
      have hstate : Function.update mid b (mid b + 1) = f i := by
        have hi' : s src - (i+1) + 1 = s src - i := by omega
        ext z
        by_cases hz : z = b
        · subst z
          simp [f, mid, pre, hab.symm, hsb.symm, ← hi', Nat.add_assoc]
        · by_cases ha : z = a
          · subst z
            simp [f, mid, pre, hz, hsa.symm, ← hi', Nat.add_assoc]
          · by_cases hs : z = src <;> simp [f, mid, pre, hz, ha, hs, hsa, hsb]
      rw [← hstate]
      exact step)
  have hf : f (s src) = s := by simp [f, Function.update_eq_self]
  simpa [scatter, body, hf, f, Nat.mul_comm, Nat.add_comm] using h

/-- Preserve the source while adding its contents to the destination. -/
abbrev copyAdd (src dst tmp : K) := (move src tmp).followedBy (scatter tmp src dst)

theorem copyAdd_runs (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (s : State K) (ht : s tmp = 0) : (copyAdd src dst tmp).Runs (5*s src+2)
      (encode s) (encode (Function.update s dst (s dst+s src))) := by
  let m := Function.update (Function.update s src 0) tmp (s tmp + s src)
  have first := move_runs src tmp hst s
  have second := scatter_runs tmp src dst hst.symm hdt.symm hsd m
  have hfinal : Function.update (Function.update (Function.update m tmp 0) src (m src+m tmp)) dst
      (m dst+m tmp) = Function.update s dst (s dst+s src) := by
    ext a
    by_cases ha : a = dst
    · subst a
      simp [m, ht, hdt, hsd.symm]
    · by_cases h₁ : a = src
      · subst a
        simp [m, ht, ha, hst]
      · by_cases h₂ : a = tmp <;> simp [m, ht, ha, h₁, h₂, hst.symm, hdt.symm]
  rw [hfinal] at second
  have hcost : 2*s src+1 + (3*m tmp+1) = 5*s src+2 := by simp [m, ht]; omega
  rw [← hcost]
  exact first.followedBy second

end RAMTape.Tally

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeInputParametersMultiply.lean
section

/-!
# Fixed unary multiplication for the live input parameters

Transfer the left factor to the outer scratch stack. For each of its tally marks,
restore one mark to the left input and add a copy of the right input to the accumulator.
The two inputs and both scratch stacks are restored at the normal return.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

open Routine

variable {K : Type*}

/-- Add the product of the two input tallies to `dst`. -/
def mulAdd (lhs rhs dst outer tmp : K) :=
  let body := (Routine.push lhs true).followedBy (copyAdd rhs dst tmp)
  (move lhs outer).followedBy (Routine.popLoop outer (fun _ => true) body body)

variable [DecidableEq K]

/-- Frame for the three stacks that change during the outer loop. -/
private def mulFrame (s : State K) (lhs dst outer : K) (a d n : ℕ) : State K :=
  fun i => if i = lhs then a else if i = dst then d else if i = outer then n else s i

theorem mulAdd_runs (lhs rhs dst outer tmp : K) (hd : [lhs, rhs, dst, outer, tmp].Nodup)
    (s : State K) (ho : s outer = 0) (ht : s tmp = 0) :
    (mulAdd lhs rhs dst outer tmp).Runs (s lhs * (5 * s rhs + 6) + 2)
      (encode s) (encode (Function.update s dst (s dst + s lhs * s rhs))) := by
  simp [List.nodup_cons] at hd
  obtain ⟨⟨hlr, hld, hlo, hlt⟩, ⟨hrd, hro, hrt⟩, ⟨hdo, hdt⟩, hot⟩ := hd
  let frame := mulFrame s lhs dst outer
  have setL (a d n v : ℕ) : Function.update (frame a d n) lhs v = frame v d n := by
    funext i
    by_cases h : i = lhs <;> simp [frame, mulFrame, h]
  have setD (a d n v : ℕ) : Function.update (frame a d n) dst v = frame a v n := by
    funext i
    by_cases h : i = dst <;> simp [frame, mulFrame, h, Ne.symm hld]
  have setO (a d n v : ℕ) : Function.update (frame a d n) outer v = frame a d v := by
    funext i
    by_cases h : i = outer <;> simp [frame, mulFrame, h, Ne.symm hlo, Ne.symm hdo]
  let states (i : ℕ) := frame (s lhs - i) (s dst + (s lhs - i) * s rhs) i
  let body := (Routine.push lhs true).followedBy (copyAdd rhs dst tmp)
  have hstates (i : ℕ) (_ : i ≤ s lhs) : states i outer = i := by
    simp [states, frame, mulFrame, Ne.symm hlo, Ne.symm hdo]
  have hbody (i : ℕ) (hi : i < s lhs) :
      body.Runs (1 + (5 * s rhs + 2)) (encode (Function.update (states (i+1)) outer i))
        (encode (states i)) := by
    let a := s lhs - (i + 1)
    let d := s dst + a * s rhs
    have hpop : Function.update (states (i+1)) outer i = frame a d i := setO _ _ _ _
    have hsucc : a + 1 = s lhs - i := by dsimp [a]; omega
    have hpush := increment (frame a d i) lhs
    have hval : (frame a d i) lhs = a := by simp [frame, mulFrame]
    rw [hval, setL] at hpush
    have htmp : (frame (a+1) d i) tmp = 0 := by
      simp [frame, mulFrame, Ne.symm hlt, Ne.symm hdt, Ne.symm hot, ht]
    have hcopy := copyAdd_runs rhs dst tmp hrd hrt hdt (frame (a+1) d i) htmp
    have hright : (frame (a+1) d i) rhs = s rhs := by
      simp [frame, mulFrame, Ne.symm hlr, hrd, hro]
    have hdst : (frame (a+1) d i) dst = d := by simp [frame, mulFrame, Ne.symm hld]
    rw [hright, hdst, setD] at hcopy
    have hout : frame (a+1) (d + s rhs) i = states i := by
      unfold states
      rw [← hsucc, Nat.succ_mul]
      simp [d, Nat.add_assoc]
    rw [hpop, ← hout]
    exact hpush.followedBy hcopy
  have hloop := drainRuns outer body states (fun _ => 1 + (5 * s rhs + 2)) (s lhs) hstates hbody
  have hmove := move_runs lhs outer hlo s
  have hstart : Function.update (Function.update s lhs 0) outer (s outer + s lhs) = states (s lhs) := by
    funext i
    by_cases he : i = lhs <;> by_cases he' : i = outer <;>
      simp_all [states, frame, mulFrame, Ne.symm hdo, Ne.symm hlo]
  have hend : states 0 = Function.update s dst (s dst + s lhs * s rhs) := by
    funext i
    by_cases he : i = dst <;> by_cases he' : i = lhs <;> by_cases he'' : i = outer <;>
      simp_all [states, frame, mulFrame, Ne.symm hdo, Ne.symm hlo, Ne.symm hld]
  rw [hstart] at hmove
  rw [hend] at hloop
  have h := hmove.followedBy hloop
  convert! h using 1
  simp
  ring

end RAMTape.Tally

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StructuredStackCall.lean
section

/-! # Using an existing finite stack program as a returning routine

The distinguished halt of a legacy program becomes a normal return to the caller.
A deterministic execution ending at that halt has exactly the same length after
installation, provided it starts outside the return state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q : Type*} [DecidableEq Q]

/-- Redirect transitions entering the normal completion state to the caller. -/
def ofCode (code : StackCode K Q) (entry done : Q) : Routine K Q where
  entry := entry
  code q := if q = done then .goto none else
    (code q).rename id (fun q' => if q' = done then none else some q')

theorem runs_ofCode [DecidableEq K] {code : StackCode K Q} {entry done : Q}
    {t : ℕ} {s out : Stacks K} (hentry : entry ≠ done) (hdone : (code done).returns = true)
    (run : StackRuns code t entry s done out) : (ofCode code entry done).Runs t s out := by
  let labels (q : Q) : Option Q := if q = done then none else some q
  let target := (ofCode code entry done).standalone
  have hc (q : Q) (hq : (code q).returns = false) : target (labels q) = (code q).rename id labels := by
    have hne : q ≠ done := fun h => by subst q; exact Bool.noConfusion (hdone.symm.trans hq)
    simp [target, standalone, close, ofCode, labels, hne]
  have hi (st : Stacks K) : installStacks id s st = st := by
    funext k
    exact installStacks_at Function.injective_id s st k
  change StackRuns target t (some entry) s none out
  simpa only [labels, ite_eq_right hentry, ite_eq_left rfl, hi] using
    run.lift id Function.injective_id labels s hc

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end
