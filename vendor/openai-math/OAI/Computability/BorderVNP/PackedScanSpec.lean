-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.TeamGuard
import OAI.Computability.VPVNP.LinearNormalizationTower
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.VPVNP.StructuredStackClock
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log

-- OAI/Computability/BorderVNP/TeamGuessWord.lean
section

/-! # Guessing one previous word on the signed processor

The finite stack program makes exactly one genuine binary choice for each bit of its width
template. It restores the complete template and pushes the guessed bits onto its result stack.
The contextual counting identity holds with any signed continuation after the guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuessWord

open VPVNP.RAMTape TeamStack

/-- The word-width template, its temporary copy, and the guessed old word. -/
inductive Port | width | saved | out
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- States for guessing each bit and restoring the width template. -/
inductive State | scan | save (b : Bool) | choose | write (b : Bool) | restore | put (b : Bool) | done
  deriving DecidableEq, Fintype

/-- The guessed bits are emitted in reverse temporal order. No guess is made for padding. -/
def code : StackCode Port State
  | .scan => .pop .width fun b => b.elim .restore .save
  | .save b => .push .saved b .choose
  | .choose => .choose (.write false) (.write true)
  | .write b => .push .out b .scan
  | .restore => .pop .saved fun b => b.elim .done .put
  | .put b => .push .width b .restore
  | .done => .halt true

/-- Stack contents during a word guess. -/
def bank (width saved out : List Bool) : Stacks Port
  | .width => width
  | .saved => saved
  | .out => out

private theorem update_bank (w s out bits : List Bool) (p : Port) :
    Function.update (bank w s out) p bits = match p with
      | .width => bank bits s out | .saved => bank w bits out | .out => bank w s bits := by
  funext i; cases p <;> cases i <;> rfl

/-- Restore the width template after guessing. -/
theorem restore_run (w saved out : List Bool) :
    StackRuns code (2*saved.length+1) .restore (bank w saved out) .done (bank (saved.reverse++w) [] out) := by
  induction saved generalizing w with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [update_bank, bank, List.head?_nil, List.tail_nil, Option.elim_none, List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero]
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, show 2*(bs.length+1)+1 = ((2*bs.length+1)+1)+1 by omega]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simp only [update_bank, bank, List.tail_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: w)

variable {K Q : Type*} [DecidableEq K]

/-- The entire physical choice tree, embedded into a larger validator. Every width-bit string
contributes the signed value of the caller's continuation exactly once. -/
theorem sum_guesses (target : StackCode K Q) (neg : Q → Bool) (ports : Port → K)
    (hp : Function.Injective ports) (labels : State → Q) (base : Stacks K)
    (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w saved out : List Bool) (fuel : ℕ) :
    TeamStack.paths target neg (fuel + (4*w.length+1 + (2*(w.length+saved.length)+1)))
      (labels .scan) (installStacks ports base (bank w saved out)) =
    ∑ bits : Fin w.length → Bool, TeamStack.paths target neg fuel (labels .done)
      (installStacks ports base (bank (saved.reverse ++ w) [] ((List.ofFn bits).reverse ++ out))) := by
  induction w generalizing saved out with
  | nil =>
    have hre := (restore_run [] saved out).lift ports hp labels base
      (fun q h => rows q (fun e => by subst q; contradiction))
    have hscan : target (labels .scan) = (code .scan).rename ports labels := rows _ (by decide)
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.append_nil,
      List.ofFn_zero, List.nil_append, Fintype.sum_unique]
    rw [show fuel+(1+(2*saved.length+1)) = (fuel+(2*saved.length+1))+1 by omega,
      TeamStack.paths, hscan]
    simp only [code, StackOp.rename, Function.comp_apply, installStacks_at hp, installStacks_update hp,
      bank, List.head?_nil, Option.elim_none, List.tail_nil, update_bank]
    simpa only [List.append_nil] using TeamGuard.runs_paths hre neg fuel
  | cons a w ih =>
    let t := fuel + (4*w.length+1 + (2*(w.length+(a::saved).length)+1))
    have time : fuel + (4*(a::w).length+1 + (2*((a::w).length+saved.length)+1)) = (((t+1)+1)+1)+1 := by
      dsimp [t]; omega
    rw [time]
    have hscan := rows .scan (by decide)
    have hsave := rows (.save a) (by simp)
    have hchoice := rows .choose (by decide)
    have hwrite (b : Bool) := rows (.write b) (by simp)
    simp only [TeamStack.paths, hscan, code, StackOp.rename, installStacks_at hp, installStacks_update hp,
      bank, update_bank, Function.comp_apply, List.head?_cons, List.tail_cons, Option.elim_some, hsave, hchoice, hwrite]
    change TeamStack.paths target neg t _ (installStacks ports base (bank w (a::saved) (false::out))) +
      TeamStack.paths target neg t _ (installStacks ports base (bank w (a::saved) (true::out))) = _
    rw [ih (a::saved) (false::out), ih (a::saved) (true::out)]
    simp only [List.length_cons]
    rw [← (Fin.consEquiv (fun _ : Fin (w.length+1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv, List.append_assoc]

end TeamGuessWord

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateFragment.lean
section

/-!
# Linking a private multitape call to the processor validator

The outer finite control designates a continuation for each of the three returned
weights. A native branch uses exactly one bit on its choice tape. Movement of
the bit planes and cleanup of every private work stack are deterministic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateFragment

open VPVNP.RAMTape TeamPrivateTape

variable {K R : Type} {Q : Type*} {d : ℕ}

/-- A path with its exact list of binary choices. Its natural index counts continuing
transitions, and the result records the sign on the terminal (or zero on rejection). -/
inductive Run (P : Table Q d) : ℕ → Q → (Fin d → Track) → List Bool → Option Bool →
    (Fin d → Track) → Prop
  | stop {q t accept neg} (h : P q (heads t) = .halt accept neg) :
    Run P 0 q t [] (if accept then some neg else none) t
  | one {q t c n bs out u} (h : P q (heads t) = .one c) (rest : Run P n c.next (c.apply t) bs out u) :
    Run P (n+1) q t bs out u
  | two {q t l r n bs out u} (b : Bool) (h : P q (heads t) = .two l r)
    (rest : let c := if b then r else l; Run P n c.next (c.apply t) bs out u) :
    Run P (n+1) q t (b :: bs) out u

/-- Space along a native path grows by at most one cell per track per transition. -/
theorem Run.cells_le {P : Table Q d} {n q t bs out u} (run : Run P n q t bs out u) :
    cells u ≤ cells t + n * d := by
  induction run with
  | stop => simp
  | @one q t c n bs out u _ _ ih =>
    have := cells_apply_le c t
    exact ih.trans (by rw [Nat.succ_mul]; omega)
  | @two q t l r n bs out u b _ _ ih =>
    have := cells_apply_le (if b then r else l) t
    exact ih.trans (by rw [Nat.succ_mul]; omega)

/-- An auxiliary deterministic replay of a stack code on a supplied list of choice bits.
Ordinary instructions preserve the entire list and a binary row consumes its head. -/
def replay (C : StackCode K R) : StackCode K (R × List Bool)
  | (q, bs) => match C q with
    | .choose l r => match bs with
      | [] => .halt false
      | b :: tail => .goto ((if b then r else l), tail)
    | op => op.rename id (fun q' => (q', bs))

/-- Lifting a deterministic stack segment to replay leaves all choice bits untouched. -/
theorem replay_segment [DecidableEq K] {C : StackCode K R} {n q s q' s'}
    (run : StackRuns C n q s q' s') (bs : List Bool) :
    StackRuns (replay C) n (q, bs) s (q', bs) s' := by
  induction run with
  | nil => exact .nil ..
  | cons step _ ih =>
    cases step with
    | push h => exact .cons (.push (by simp [replay, h])) ih
    | @pop k f h => exact .cons (.pop (k := k) (f := fun b => (f b, bs)) (by simp [replay, h, Function.comp_def])) ih
    | goto h => exact .cons (.goto (by simp [replay, h])) ih

/-- Named fragment labels, including separate cleanup controls for the three possible returns. -/
abbrev Label (Q : Type*) (d : ℕ) := State Q d ⊕ (Option Bool × (TeamPrivateCleanup.all (Port d)).State)

/-- Install the private code at caller labels. Every halt first jumps into cleanup and
resumes at the caller's continuation for that sign. -/
noncomputable def rows (P : Table Q d) (ports : Port d → K) (label : Label Q d → R)
    (resume : Option Bool → R) : Label Q d → StackOp K R
  | .inl q => match code P q with
    | .halt accept => .goto (label (.inr (if accept then some (negative P q) else none,
        (TeamPrivateCleanup.all (Port d)).body.entry)))
    | op => op.rename ports (label ∘ Sum.inl)
  | .inr (out, z) => ((TeamPrivateCleanup.all (Port d)).body.code z).rename ports
      (fun next => next.elim (resume out) (fun z' => label (.inr (out, z'))))

/-- Entry label of the installed routine with the prescribed initial scanned symbols. -/
def entry (label : Label Q d → R) (start : Q) (t : Fin d → Track) : R :=
  label (.inl (.ready start (heads t)))

private theorem install_twice (ports : Port d → K) (hp : Function.Injective ports)
    (base : Stacks K) (s u : Stacks (Port d)) :
    installStacks ports (installStacks ports base s) u = installStacks ports base u := by
  funext k
  by_cases hk : ∃ j, ports j = k
  · obtain ⟨j, rfl⟩ := hk; simp [installStacks_at hp]
  · simp [installStacks_outside (hl := not_exists.mp hk)]

private theorem linked_sweep [DecidableEq K] (P : Table Q d) (ports : Port d → K)
    (hp : Function.Injective ports) (label : Label Q d → R) (resume : Option Bool → R)
    (C : StackCode K R) (hr : ∀ z, C (label z) = rows P ports label resume z)
    (base : Stacks K) (c : Command Q d) (t : Fin d → Track) (bits : List Bool) :
    StackRuns (replay C) (2*d+1) (label (.inl (.sweep c 0 (heads t))), bits)
      (installStacks ports base (bank t)) (entry label c.next (c.apply t), bits)
      (installStacks ports base (bank (c.apply t))) := by
  apply replay_segment
  apply (sweep_run P c t).lift ports hp (label ∘ Sum.inl) base
  intro u hu
  rw [Function.comp_apply, hr]
  cases h : code P u <;> simp_all [rows]

/-- Replay of an actual native path enters the specified sign continuation with its exact
choices consumed, all private bit stacks empty, and every caller stack outside the bank
preserved. The exact cost includes clearing all occupied cells and checking each empty port. -/
theorem run_linked [DecidableEq K] {P : Table Q d} {n q t bs out u} (native : Run P n q t bs out u)
    (ports : Port d → K) (hp : Function.Injective ports) (label : Label Q d → R)
    (resume : Option Bool → R) (C : StackCode K R) (hr : ∀ z, C (label z) = rows P ports label resume z)
    (base : Stacks K) (suffix : List Bool) :
    StackRuns (replay C) (n * (2*d+2) + 1 + TeamPrivateCleanup.steps (bank u))
      (entry label q t, bs ++ suffix) (installStacks ports base (bank t))
      (resume out, suffix) (installStacks ports base (fun _ => [])) := by
  induction native with
  | @stop q t accept neg h =>
    let out := if accept then some neg else none
    have hc := TeamPrivateCleanup.all_linked C ports hp (fun z => label (.inr (out,z))) (resume out)
      (installStacks ports base (bank t)) (fun z => hr (.inr (out,z)))
    have hb : installStacks ports base (bank t) ∘ ports = bank t := funext (fun j => installStacks_at hp base (bank t) j)
    rw [hb, install_twice ports hp] at hc
    have he : C (entry label q t) =
        .goto (label (.inr (out, (TeamPrivateCleanup.all (Port d)).body.entry))) := by
      rw [entry, hr]; simp [rows, code, h, negative, out]
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_comm 1, List.nil_append] using
      (StackRuns.cons (StackStep.goto (by simp [replay, he])) (replay_segment hc suffix))
  | @one q t c n bs out u h _ ih =>
    have he : C (entry label q t) = .goto (label (.inl (.sweep c 0 (heads t)))) := by
      rw [entry, hr]; simp [rows, code, h]
    have sweep := linked_sweep P ports hp label resume C hr base c t (bs ++ suffix)
    rw [show (n+1)*(2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) =
      ((2*d+1) + (n*(2*d+2)+1+TeamPrivateCleanup.steps (bank u))) + 1 by ring]
    exact .cons (.goto (by simp [replay, he])) (sweep.trans ih)
  | @two q t l r n bs out u b h _ ih =>
    have he : C (entry label q t) = .choose (label (.inl (.sweep l 0 (heads t))))
        (label (.inl (.sweep r 0 (heads t)))) := by rw [entry, hr]; simp [rows, code, h]
    have sweep := linked_sweep P ports hp label resume C hr base (if b then r else l) t (bs ++ suffix)
    rw [show (n+1)*(2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) =
      ((2*d+1) + (n*(2*d+2)+1+TeamPrivateCleanup.steps (bank u))) + 1 by ring]
    exact .cons (.goto (by cases b <;> simp [replay, he])) (sweep.trans ih)

/-- The total elementary time, including cleanup, is linear in the private input space
and native transition bound for fixed track count. -/
theorem run_cost_le {P : Table Q d} {n q t bs out u} (native : Run P n q t bs out u) :
    n * (2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) ≤
      n * (3*d+2) + cells t + 2*d + 2 := by
  have h := native.cells_le
  rw [TeamPrivateCleanup.steps, bank_cells, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  calc
    _ ≤ n*(2*d+2)+1 + (cells t + n*d + d*2 + 1) := by omega
    _ = _ := by ring

end TeamPrivateFragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamGuessReplay.lean
section

/-! # Exact choice-bit consumption of a team word guess

A guessed previous word has one binary spelling. The spelling is consumed by the actual
named-stack rows, with all continuation choices left untouched. Its reverse is the order
in which bits were pushed on the result stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuessWord

open VPVNP.RAMTape TeamPrivateFragment

variable {K Q : Type} [DecidableEq K]

private theorem set_bank (w s out bits : List Bool) (p : Port) :
    Function.update (bank w s out) p bits = match p with
      | .width => bank bits s out | .saved => bank w bits out | .out => bank w s bits := by
  funext j; cases p <;> cases j <;> rfl

private theorem collect (target : StackCode K Q) (ports : Port → K) (hp : Function.Injective ports)
    (labels : State → Q) (base : Stacks K) (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w data saved out suffix : List Bool) (len : data.length = w.length) :
    StackRuns (replay target) (4*w.length+1) (labels .scan, data++suffix) (installStacks ports base (bank w saved out))
      (labels .restore, suffix) (installStacks ports base (bank [] (w.reverse++saved) (data.reverse++out))) := by
  induction w generalizing data saved out with
  | nil =>
    have he : data = [] := List.length_eq_zero_iff.mp len
    subst data
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.nil_append, List.reverse_nil]
    refine .cons (.pop (k := ports .width) (f := fun b => (labels (b.elim .restore .save), suffix)) ?_) ?_
    · simp [replay, rows .scan (by decide), code, Function.comp_def]
    · simp only [installStacks_at hp, bank, List.head?_nil, List.tail_nil, Option.elim_none, installStacks_update hp, set_bank]
      exact .nil ..
  | cons a w ih =>
    cases data with
    | nil => simp at len
    | cons b data =>
      have step := ih data (a::saved) (b::out) (by simpa using len)
      rw [List.length_cons, show 4*(w.length+1)+1 = ((((4*w.length+1)+1)+1)+1)+1 by omega]
      let rest := data++suffix
      change StackRuns (replay target) _ (labels .scan, b::rest) _ _ _
      refine .cons (.pop (k := ports .width) (f := fun z => (labels (z.elim .restore .save), b::rest)) ?_) ?_
      · simp [replay, rows .scan (by decide), code, Function.comp_def]
      simp only [installStacks_at hp, bank, List.head?_cons, List.tail_cons, Option.elim_some,
        installStacks_update hp, set_bank]
      refine .cons (.push (k := ports .saved) (b := a) (q' := (labels .choose, b::rest)) ?_) ?_
      · simp [replay, rows (.save a) (by simp), code]
      simp only [installStacks_at hp, bank, installStacks_update hp, set_bank]
      refine .cons (.goto (q' := (labels (.write b), rest)) ?_) ?_
      · cases b <;> simp [replay, rows .choose (by decide), code]
      refine .cons (.push (k := ports .out) (b := b) (q' := (labels .scan, rest)) ?_) ?_
      · simp [replay, rows (.write b) (by simp), code]
      simp only [installStacks_at hp, bank, installStacks_update hp, set_bank, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact step

/-- The real choice tape spells the old word in reverse push order. The template word is
restored and exactly those bits are consumed before the caller regains control. -/
theorem replay_runs (target : StackCode K Q) (ports : Port → K) (hp : Function.Injective ports)
    (labels : State → Q) (base : Stacks K) (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w value suffix : List Bool) (len : value.length = w.length) :
    StackRuns (replay target) (6*w.length+2) (labels .scan, value.reverse++suffix)
      (installStacks ports base (bank w [] [])) (labels .done, suffix)
      (installStacks ports base (bank w [] value)) := by
  have start := collect target ports hp labels base rows w value.reverse [] [] suffix (by simpa using len)
  have restore := (restore_run [] w.reverse value).lift ports hp labels base
    (fun q h => rows q (fun e => by subst q; contradiction))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at start restore
  have h := start.trans (replay_segment restore suffix)
  simpa only [show 4*w.length+1+(2*w.length+1) = 6*w.length+2 by omega] using h

end TeamGuessWord

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamLink.lean
section

/-! # Installing deterministic and choice-tracked stack fragments in the team validator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLink

open VPVNP.RAMTape TeamPrivateFragment

variable {K L Q R : Type} [DecidableEq K] [DecidableEq L]

/-- A normal return from an installed finite routine enters the caller's continuation at
the same clock tick. Ports outside the embedding retain their contents. -/
theorem routine {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (label : rt.State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename ports (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) (installStacks ports base s) resume (installStacks ports base out) := by
  have h := run.lift ports hp (fun q => q.elim resume label) base (by
    rintro (_ | q) hc
    · contradiction
    · exact rows q)
  exact h

/-- Link a same-port routine without changing its stack representation. -/
theorem routine_id {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode K R) (label : rt.State → R) (resume : R)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename id (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) s resume out := by
  have e (z : Stacks K) : installStacks id s z = z := funext fun i => installStacks_at Function.injective_id s z i
  simpa only [e] using routine run target id Function.injective_id label resume s rows

/-- A fragment replay can be embedded in a larger nondeterministic machine with precisely
the same consumed choice prefix, including when its normal halt becomes a continuation. -/
theorem replay_lift {src : StackCode K Q} {t q bs s q' rest out}
    (run : StackRuns (replay src) t (q,bs) s (q',rest) out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (rows : ∀ q, (src q).returns = false → target (labels q) = (src q).rename ports labels) :
    StackRuns (replay target) t (labels q,bs) (installStacks ports base s) (labels q',rest) (installStacks ports base out) := by
  let rename (p : Q × List Bool) := (labels p.1, p.2)
  apply run.lift ports hp rename base
  rintro ⟨q, bs⟩ h
  have hc : (src q).returns = false := by
    cases hs : src q <;> first | rfl | simp [replay, hs] at h
  rw [show rename (q,bs) = (labels q,bs) from rfl, replay, rows q hc, replay]
  cases hs : src q <;> simp only [StackOp.rename, Function.comp_def, rename, id_eq]
  cases bs <;> simp; split <;> rfl

end TeamLink

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateCall.lean
section

/-!
# Private tape calls in the signed team RAM

A private routine receives the concatenation of the fixed-width binary words it
read. At a signed halt it returns its weight to the outer RAM. The exact list
of branch choices is passed only to that routine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape TeamPrivateFragment VPVNP.RAMTape
open VPVNP.BurstRAM (Word)

variable {Q Γ S : Type*} {w m g d : ℕ}

/-- Replay an exact private choice tape for at most `fuel` native steps, counting
the final halt check. Running out of fuel or bits, or leaving surplus bits, rejects. -/
def evaluate (P : Table Q d) : ℕ → Q → (Fin d → Track) → List Bool → Option (Option Bool × (Fin d → Track))
  | 0, _, _, _ => none
  | f+1, q, t, bits => match P q (heads t) with
    | .halt accept neg => if bits = [] then some (if accept then some neg else none, t) else none
    | .one c => evaluate P f c.next (c.apply t) bits
    | .two l r => match bits with
      | [] => none
      | b :: tail => let c := if b then r else l; evaluate P f c.next (c.apply t) tail

/-- Successful native replay yields an exact bounded path with all private choices. -/
theorem evaluate_spec {P : Table Q d} {fuel q t bits out u}
    (h : evaluate P fuel q t bits = some (out,u)) :
    ∃ n < fuel, Run P n q t bits out u := by
  induction fuel generalizing q t bits with
  | zero => simp [evaluate] at h
  | succ f ih =>
    cases ht : P q (heads t) with
    | halt a s =>
      by_cases hb : bits = []
      · subst bits
        obtain ⟨rfl, rfl⟩ : (if a then some s else none) = out ∧ t = u := by simpa [evaluate, ht] using h
        exact ⟨0, Nat.zero_lt_succ _, .stop ht⟩
      · simp [evaluate, ht, hb] at h
    | one c =>
      obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
      exact ⟨n+1, Nat.succ_lt_succ hn, .one ht hr⟩
    | two l r =>
      cases bits with
      | nil => simp [evaluate, ht] at h
      | cons b bs =>
        obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
        exact ⟨n+1, Nat.succ_lt_succ hn, .two b ht hr⟩

/-- Every native path is accepted by the choice-tape decoder at all sufficient clocks. -/
theorem evaluate_of_run {P : Table Q d} {n q t bits out u} (r : Run P n q t bits out u)
    {fuel : ℕ} (hf : n < fuel) : evaluate P fuel q t bits = some (out,u) := by
  induction r generalizing fuel with
  | stop h => cases fuel <;> simp_all [evaluate]
  | one h _ ih => cases fuel <;> simp_all [evaluate]
  | two b h _ ih => cases fuel <;> simp_all [evaluate]

/-- Little-endian fixed-width encoding of the words supplied to one private call. -/
def inputBits (vs : List (Word w)) : List Bool :=
  vs.flatMap (fun x => List.ofFn (fun i : Fin w => x.val.testBit i.val))

/-- Input preparation uses exactly the advertised word width per probe. -/
theorem inputBits_length (vs : List (Word w)) : (inputBits vs).length = vs.length * w := by
  induction vs with
  | nil => simp [inputBits]
  | cons v vs ih =>
    change (List.ofFn (fun i : Fin w => v.val.testBit i.val) ++ inputBits vs).length = (vs.length+1)*w
    rw [List.length_append, List.length_ofFn, ih, Nat.succ_mul, Nat.add_comm]

/-- Decode the three possible terminal weights. -/
def sign : Option Bool → TeamRAM.Sign
  | none => .zero
  | some false => .plus
  | some true => .minus

/-- Actual finite-alphabet private routine as a RAM instruction. The original outer
register state fixes its address, read length and next state. Private tapes are
unavailable to the resumed RAM. -/
noncomputable def call (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (entry : Q) (fuel : ℕ) (address : Word w) (len : ℕ) (next : S) : TeamRAM.Instr w S :=
  .call address len (fun vs bits =>
    let t := tracks a (input a.blank digit i (inputBits vs))
    (evaluate (trackTable a P) fuel entry t bits).map (fun result => sign result.1)) next

/-- The RAM's private transition accepts precisely the signed native paths on the
read interval. The resulting outer state is its prescribed continuation. -/
theorem call_advance_iff (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (entry : Q) (fuel : ℕ) (address : Word w) (len : ℕ) (next : S) (vs : List (Word w))
    (bits : List Bool) (result : TeamRAM.Sign) :
    (call a digit i P entry fuel address len next).advance bits vs = some (next, result) ↔
      vs.length = len ∧ ∃ n < fuel, ∃ o u,
        Run (trackTable a P) n entry (tracks a (input a.blank digit i (inputBits vs))) bits o u ∧
          sign o = result := by
  simp only [call, TeamRAM.Instr.advance]
  split
  · rename_i hl
    rw [and_iff_right hl]
    cases he : evaluate (trackTable a P) fuel entry (tracks a (input a.blank digit i (inputBits vs))) bits with
    | none =>
      simp only [Option.map_none, reduceCtorEq, false_iff]
      rintro ⟨n, hn, o, u, hrun, _⟩
      rw [evaluate_of_run hrun hn] at he
      contradiction
    | some outcome =>
      obtain ⟨o, u⟩ := outcome
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro hs
        obtain ⟨n, hn, hrun⟩ := evaluate_spec he
        exact ⟨n, hn, o, u, hrun, hs⟩
      · rintro ⟨n, hn, o', u', hrun, hs⟩
        have heq := Option.some.inj (he.symm.trans (evaluate_of_run hrun hn))
        exact (congrArg sign (congrArg Prod.fst heq)).trans hs
  · rename_i hl; simp [hl]

end TeamPrivateCall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateCompiler.lean
section

/-!
# The complete private subroutine on raw binary data

The loader, the signed multitape interpreter and the cleanup controls form one
fixed bit-stack program. Its three terminal labels are reusable caller continuations.
The replay theorem starts from raw bits, preserves every private branch choice and
returns with an empty workspace within a linear bound in the input length and time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCompiler

open VPVNP.RAMTape TeamPrivateTape

variable {Q Γ : Type} {m g : ℕ}

/-- The complete private control, with disjoint loader, machine and signed return states. -/
inductive Control (Q : Type) (m g : ℕ) where
  | load (q : TeamPrivateInput.State g)
  | run (q : TeamPrivateFragment.Label Q (m*g))
  | result (sign : Option Bool)

noncomputable instance [Fintype Q] : Fintype (Control Q m g) := derive_fintype% _

private def launch (start : Q) (bits : Fin (m*g) → Bool) : Control Q m g :=
  .run (.inl (.ready start bits))

/-- A concrete fixed finite-control table for any private symbol-tape routine. -/
noncomputable def code (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m)
    (P : TapeTable Q Γ m) (start : Q) : StackCode (TeamPrivateInput.NativePort m g) (Control Q m g)
  | .load q => ((TeamPrivateInput.code (fun b => a.bits (digit b))) q).rename (TeamPrivateInput.ports i)
      (TeamPrivateInput.withHead a digit i Control.load (launch start))
  | .run q => TeamPrivateFragment.rows (trackTable a P) Sum.inr Control.run Control.result q
  | .result sign => .halt sign.isSome

/-- The terminal sign read by the universal signed stack processor. -/
def negative : Control Q m g → Bool
  | .result (some true) => true
  | _ => false

/-- An actual native signed path compiles all the way from a raw input stack to a
signed return label, with its exact list of binary choices consumed. -/
theorem run_input (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (bs : List Bool) {n choices sign u}
    (run : TeamPrivateFragment.Run (trackTable a P) n start (tracks a (input a.blank digit i bs))
      choices sign u) (suffix : List Bool) :
    StackRuns (TeamPrivateFragment.replay (code a digit i P start))
      (TeamPrivateInput.steps g bs + (n*(2*(m*g)+2)+1 + TeamPrivateCleanup.steps (bank u)))
      (Control.load .start, choices ++ suffix) (TeamPrivateInput.initial bs)
      (Control.result sign, suffix) (fun _ => []) := by
  let C := code a digit i P start
  have hload := TeamPrivateInput.native_runs a digit i bs C Control.load (launch start) (by
    intro q h
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  let t := tracks a (input a.blank digit i bs)
  have hbody := TeamPrivateFragment.run_linked run Sum.inr Sum.inr_injective Control.run Control.result C
    (fun _ => rfl) (TeamPrivateInput.loaded a digit i bs) suffix
  have hbank : installStacks Sum.inr (TeamPrivateInput.loaded a digit i bs) (bank t) =
      TeamPrivateInput.loaded a digit i bs := installStacks_eq Sum.inr_injective _ _ (fun _ => rfl)
  have hclear : installStacks Sum.inr (TeamPrivateInput.loaded a digit i bs) (fun _ => []) =
      fun _ => [] := by
    funext k
    cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rw [hbank, hclear] at hbody
  exact (TeamPrivateFragment.replay_segment hload (choices ++ suffix)).trans hbody

/-- The exact elementary time for a compiled accepting path is linear in the binary
input length and native transition count for fixed tape count and alphabet width. -/
theorem run_input_cost_le (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (bs : List Bool) {n choices sign u}
    (run : TeamPrivateFragment.Run (trackTable a P) n start (tracks a (input a.blank digit i bs))
      choices sign u) :
    TeamPrivateInput.steps g bs + (n*(2*(m*g)+2)+1 + TeamPrivateCleanup.steps (bank u)) ≤
      (2*g+4)*bs.length + n*(3*(m*g)+2) + 2*(m*g) + 5 := by
  have h := TeamPrivateFragment.run_cost_le run
  have hi := input_cells_le a digit i bs
  have hh : bs.tail.length ≤ bs.length := by simp
  calc
    _ ≤ ((g+4)*bs.length+3) + (n*(3*(m*g)+2) + bs.length*g + 2*(m*g)+2) := by
      apply Nat.add_le_add
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) 3
      · omega
    _ = _ := by ring

end TeamPrivateCompiler

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateValue.lean
section

/-!
# Signed path value of the complete private call

For a private routine whose branches stop within a common native clock, the fixed
stack code, including binary input loading and clearing all private stacks, stops
on every branch and returns exactly the native signed path sum. The single stack
clock is linear in the input size and native time for fixed alphabet and tape count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateValue

open TeamPrivateTape VPVNP.RAMTape

variable {Q Γ : Type} {m g d : ℕ}

/-- All branches, including rejecting ones, reach a native terminal by the given clock. -/
def Stops (P : Table Q d) : ℕ → Q → (Fin d → Track) → Prop
  | 0, _, _ => False
  | f+1, q, t => match P q (heads t) with
    | .halt .. => True
    | .one c => Stops P f c.next (c.apply t)
    | .two l r => Stops P f l.next (l.apply t) ∧ Stops P f r.next (r.apply t)

/-- The ordinary multitape stopping bound for all branches at the native symbol level. -/
def TapeStops (P : TapeTable Q Γ m) (blank : Γ) : ℕ → Q → (Fin m → SymbolTape Γ) → Prop
  | 0, _, _ => False
  | f+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt .. => True
    | .one c => TapeStops P blank f c.next (c.apply blank ts)
    | .two l r => TapeStops P blank f l.next (l.apply blank ts) ∧ TapeStops P blank f r.next (r.apply blank ts)

/-- Translating the finite alphabet into synchronized tracks preserves the native branch
time bound exactly. -/
theorem track_stops_iff (a : Alphabet Γ g) (P : TapeTable Q Γ m) (f : ℕ) (q : Q)
    (ts : Fin m → SymbolTape Γ) :
    Stops (trackTable a P) f q (tracks a ts) ↔ TapeStops P a.blank f q ts := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [Stops, TapeStops]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change Stops (trackTable a P) f c.next ((c.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, ih]
    | two l r =>
      change Stops (trackTable a P) f l.next ((l.tracks a).apply (tracks a ts)) ∧
        Stops (trackTable a P) f r.next ((r.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, tracks_apply, ih, ih]

/-- The compiler can spend this many elementary stack steps from a ready control, including
terminal cleanup. There are two private bit stacks per track. -/
def budget (f : ℕ) (t : Fin d → Track) : ℕ := f*(3*d+2) + cells t + 2*d + 3

private def ambient (t : Fin d → Track) : Stacks (Bool ⊕ Port d) :=
  Sum.elim (fun _ => []) (bank t)

variable (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m) (start : Q)

private theorem install_eq (t u : Fin (m*g) → Track) :
    installStacks Sum.inr (ambient t) (bank u) = ambient u := by
  funext k
  cases k with
  | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
  | inr p => exact installStacks_at Sum.inr_injective _ _ _

private theorem sweep (c : Command Q (m*g)) (t : Fin (m*g) → Track) :
    StackRuns (TeamPrivateCompiler.code a digit i P start) (2*(m*g)+1)
      (.run (.inl (.sweep c 0 (heads t)))) (ambient t)
      (.run (.inl (.ready c.next (heads (c.apply t))))) (ambient (c.apply t)) := by
  have r := (sweep_run (trackTable a P) c t).lift Sum.inr Sum.inr_injective
    (TeamPrivateCompiler.Control.run ∘ Sum.inl) (ambient t) (target := TeamPrivateCompiler.code a digit i P start) (by
      intro q h
      change TeamPrivateFragment.rows (trackTable a P) Sum.inr TeamPrivateCompiler.Control.run TeamPrivateCompiler.Control.result (.inl q) = _
      cases hc : TeamPrivateTape.code (trackTable a P) q <;> simp_all [TeamPrivateFragment.rows])
  simpa only [install_eq, Function.comp_apply] using r

private theorem cleanup (o : Option Bool) (t : Fin (m*g) → Track) :
    StackRuns (TeamPrivateCompiler.code a digit i P start) (TeamPrivateCleanup.steps (bank t))
      (.run (.inr (o, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) (ambient t)
      (.result o) (fun _ => []) := by
  have r := TeamPrivateCleanup.all_linked (TeamPrivateCompiler.code a digit i P start) Sum.inr Sum.inr_injective
    (fun z => .run (.inr (o,z))) (.result o) (ambient t) (fun _ => rfl)
  have he : installStacks Sum.inr (ambient t) (fun _ => []) = fun _ => [] := by
    funext k; cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rwa [he] at r

private theorem prepend_run {K R : Type*} [DecidableEq K] {C : StackCode K R} (neg : R → Bool)
    {n q s r u} (run : StackRuns C n q s r u) {fuel : ℕ} (hn : n ≤ fuel) {v : ℤ}
    (hv : StopsWithin C (fuel-n) r u ∧ TeamStack.paths C neg (fuel-n) r u = v) :
    StopsWithin C fuel q s ∧ TeamStack.paths C neg fuel q s = v := by
  obtain ⟨hs, hw⟩ := hv
  have he : fuel - n + n = fuel := Nat.sub_add_cancel hn
  exact ⟨he ▸ (run.stopsWithin_iff _).mpr hs, he ▸ (signedPaths_runs run _).trans hw⟩

/-- At a ready state, all branches stop and the returned path sum is the signed sum of
the multitape transition table. The cost includes the clearing of terminal workspace. -/
theorem ready_value (f : ℕ) (q : Q) (t : Fin (m*g) → Track)
    (stop : Stops (trackTable a P) f q t) (ticks : ℕ) (ht : budget f t ≤ ticks) :
    StopsWithin (TeamPrivateCompiler.code a digit i P start) ticks (.run (.inl (.ready q (heads t)))) (ambient t) ∧
      TeamStack.paths (TeamPrivateCompiler.code a digit i P start) TeamPrivateCompiler.negative ticks
        (.run (.inl (.ready q (heads t)))) (ambient t) = paths (trackTable a P) f q t := by
  induction f generalizing q t ticks with
  | zero => exact stop.elim
  | succ f ih =>
    let M := TeamPrivateCompiler.code a digit i P start
    have hh : 0 < ticks := by unfold budget at ht; omega
    obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have continuation (c : Command Q (m*g)) (hs : Stops (trackTable a P) f c.next (c.apply t)) :
        StopsWithin M ticks (.run (.inl (.sweep c 0 (heads t)))) (ambient t) ∧
          TeamStack.paths M TeamPrivateCompiler.negative ticks (.run (.inl (.sweep c 0 (heads t))))
            (ambient t) = paths (trackTable a P) f c.next (c.apply t) := by
      have hg := cells_apply_le c t
      have hleft : budget f (c.apply t) + (2*(m*g)+1) ≤ ticks := by
        unfold budget at ht ⊢
        rw [Nat.succ_mul] at ht
        omega
      exact prepend_run _ (sweep a digit i P start c t) (by omega) (ih _ _ hs _ (by omega))
    change StopsWithin M (ticks+1) (.run (.inl (.ready q (heads t)))) (ambient t) ∧
      TeamStack.paths M TeamPrivateCompiler.negative (ticks+1) (.run (.inl (.ready q (heads t))))
        (ambient t) = paths (trackTable a P) (f+1) q t
    cases h : (trackTable a P) q (heads t) with
    | halt accept sign =>
      let o : Option Bool := if accept then some sign else none
      have hrow : M (.run (.inl (.ready q (heads t)))) =
          .goto (.run (.inr (o, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code,
          TeamPrivateTape.negative, h, o]
      simp only [StopsWithin, TeamStack.paths, paths, hrow, h]
      have hfit : TeamPrivateCleanup.steps (bank t) < ticks := by
        unfold budget at ht
        rw [TeamPrivateCleanup.steps, bank_cells, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        omega
      apply prepend_run _ (cleanup a digit i P start o t) hfit.le
      obtain ⟨left, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hfit).ne'
      rw [hl]
      cases accept <;> cases sign <;>
        simp [o, StopsWithin, TeamStack.paths, TeamPrivateCompiler.code,
          TeamPrivateCompiler.negative, TeamTape.haltWeight]
    | one c =>
      have hrow : M (.run (.inl (.ready q (heads t)))) = .goto (.run (.inl (.sweep c 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, h]
      simp only [Stops, h] at stop
      simpa only [StopsWithin, TeamStack.paths, paths, hrow, h] using continuation c stop
    | two l r =>
      have hrow : M (.run (.inl (.ready q (heads t)))) = .choose
          (.run (.inl (.sweep l 0 (heads t)))) (.run (.inl (.sweep r 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, h]
      simp only [Stops, h] at stop
      have ⟨sl, vl⟩ := continuation l stop.1
      have ⟨sr, vr⟩ := continuation r stop.2
      simp only [StopsWithin, TeamStack.paths, paths, hrow, h]
      exact ⟨⟨sl, sr⟩, by rw [vl, vr]⟩

/-- On arbitrary binary input the concrete loader, interpreter and cleanup code return
the exact signed path sum of the ordinary finite-alphabet multitape machine. -/
theorem input_value (bs : List Bool) (f : ℕ)
    (stop : TapeStops P a.blank f start (input a.blank digit i bs)) (ticks : ℕ)
    (ht : TeamPrivateInput.steps g bs + budget f (tracks a (input a.blank digit i bs)) ≤ ticks) :
    StopsWithin (TeamPrivateCompiler.code a digit i P start) ticks (.load .start) (TeamPrivateInput.initial bs) ∧
      TeamStack.paths (TeamPrivateCompiler.code a digit i P start) TeamPrivateCompiler.negative ticks
        (.load .start) (TeamPrivateInput.initial bs) = tapePaths P a.blank f start (input a.blank digit i bs) := by
  let entry (bits : Fin (m*g) → Bool) : TeamPrivateCompiler.Control Q m g := .run (.inl (.ready start bits))
  have load := TeamPrivateInput.native_runs a digit i bs (TeamPrivateCompiler.code a digit i P start) .load entry (by
    intro q h
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  rw [← track_paths]
  apply prepend_run _ load (by omega)
  exact ready_value a digit i P start _ _ _ ((track_stops_iff ..).mpr stop) _ (by omega)

end TeamPrivateValue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteChoices.lean
section

/-! # Choice prefixes for complete physical processor paths

The source RAM and the validator take binary choices at different clock ticks. An
infinite supply of bits lets both machines consume exactly their own finite prefix.
A bounded private machine determines that prefix on every supply, including the
branches whose contribution is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteChoices

open TeamPrivateTape TeamPrivateFragment TeamPrivateValue

/-- An unlimited branch supply. Only a finite prefix contributes to a path. -/
abbrev Supply := ℕ → Bool

/-- First `n` choices, in consumption order. -/
def takeBits (s : Supply) (n : ℕ) := List.ofFn fun i : Fin n => s i.val

/-- Supply left to the continuation after a finite segment. -/
def drop (s : Supply) (n : ℕ) : Supply := fun i => s (n+i)

@[simp] theorem prefix_zero (s : Supply) : takeBits s 0 = [] := rfl

@[simp] theorem prefix_length (s : Supply) (n : ℕ) : (takeBits s n).length = n := List.length_ofFn

/-- Consume the first bit before running a continuation on the remaining stream. -/
theorem prefix_succ (s : Supply) (n : ℕ) : takeBits s (n+1) = s 0 :: takeBits (drop s 1) n := by
  rw [takeBits, List.ofFn_succ]
  congr 1
  simp only [takeBits, drop, Fin.val_succ, Nat.add_comm]

@[simp] theorem drop_zero (s : Supply) : drop s 0 = s := by funext i; simp [drop]

/-- Successive shifts of the choice stream add their offsets. -/
theorem drop_drop (s : Supply) (a b : ℕ) : drop (drop s a) b = drop s (a+b) := by
  funext i; simp only [drop, Nat.add_assoc]

/-- Consecutive portions of one stream concatenate in the order used by the processor. -/
theorem prefix_add (s : Supply) (a b : ℕ) : takeBits s (a+b) = takeBits s a ++ takeBits (drop s a) b := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, prefix_succ, prefix_succ, ih]
    simp only [List.cons_append, drop_drop, Nat.one_add]

variable {Q : Type} {d : ℕ}

/-- All bounded private tape paths, including rejecting halts, arise with their exact
finite choice prefix from an arbitrary supplied stream. -/
theorem private_prefix {P : Table Q d} {f q t} (halt : Stops P f q t) (s : Supply) :
    ∃ a n, a ≤ n ∧ n < f ∧ ∃ out u, Run P n q t (takeBits s a) out u := by
  induction f generalizing q t s with
  | zero => exact False.elim halt
  | succ f ih =>
    cases h : P q (heads t) with
    | halt accept neg =>
      exact ⟨0, 0, le_rfl, Nat.zero_lt_succ _, _, _, .stop h⟩
    | one c =>
      obtain ⟨a, n, ha, hn, out, u, run⟩ := ih (q := c.next) (t := c.apply t) (by simpa [Stops, h] using halt) s
      exact ⟨a, n+1, by omega, by omega, out, u, .one h run⟩
    | two l r =>
      let b := s 0
      let c := if b then r else l
      have both : Stops P f l.next (l.apply t) ∧ Stops P f r.next (r.apply t) := by simpa [Stops, h] using halt
      have hs : Stops P f c.next (c.apply t) := by cases hb : b <;> simp only [c, hb, Bool.false_eq_true, ↓reduceIte]; exacts [both.1, both.2]
      obtain ⟨a, n, ha, hn, out, u, run⟩ := ih hs (drop s 1)
      exact ⟨a+1, n+1, by omega, by omega, out, u, prefix_succ s a ▸ Run.two b h run⟩

/-- Extend any finite replay witness to a supply without changing its consumed bits. -/
def extend (bs : List Bool) : Supply := fun i => bs[i]?.getD false

/-- Reading the full original prefix from its extension returns exactly that witness. -/
theorem prefix_extend (bs : List Bool) : takeBits (extend bs) bs.length = bs := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [takeBits, extend]

end TeamSiteChoices

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionReplayRun.lean
section

/-! # Exact terminal witnesses for a deterministic replay table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Replay

open VPVNP.RAMTape

variable {K Q : Type*} [DecidableEq K]

private theorem step_unique {C : StackCode K Q} {q s q₁ s₁ q₂ s₂}
    (h₁ : StackStep C q s q₁ s₁) (h₂ : StackStep C q s q₂ s₂) : q₁ = q₂ ∧ s₁ = s₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- Two replay runs from the same tape contents to actual halting instructions have
identical elapsed time, terminal control (including the unread choice suffix), and stacks. -/
theorem terminal_unique {C : StackCode K Q} {q s q₁ s₁ q₂ s₂ m n a b}
    (r₁ : StackRuns C m q s q₁ s₁) (r₂ : StackRuns C n q s q₂ s₂)
    (h₁ : C q₁ = .halt a) (h₂ : C q₂ = .halt b) : m = n ∧ q₁ = q₂ ∧ s₁ = s₂ := by
  induction r₁ generalizing n with
  | nil =>
    cases r₂ with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons step _ => cases step <;> simp_all
  | cons step _ ih =>
    cases r₂ with
    | nil => cases step <;> simp_all
    | cons other tail =>
      obtain ⟨rfl,rfl⟩ := step_unique step other
      obtain ⟨he,hl,hs⟩ := ih tail h₁
      exact ⟨congrArg Nat.succ he,hl,hs⟩

/-- Read an accepting terminal label of a deterministic table within its physical clock.
An unresolved choice has no deterministic witness. -/
def observe (C : StackCode K Q) (label : Q → Option Bool) : ℕ → Q → Stacks K → Option Bool
  | 0, _, _ => none
  | n+1, q, s => match C q with
    | .push k b next => observe C label n next (Function.update s k (b :: s k))
    | .pop k f => observe C label n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto next => observe C label n next s
    | .choose .. => none
    | .halt a => if a then label q else none

private theorem observe_runs {C : StackCode K Q} {m q s q' s'} (r : StackRuns C m q s q' s')
    (label : Q → Option Bool) (t : ℕ) : observe C label (t+m) q s = observe C label t q' s' := by
  induction r with
  | nil => rfl
  | cons step _ ih => cases step <;> simp_all [observe]

/-- A nonzero observation requires an actual deterministic run to an accepting halt.
The halt itself consumes one clock tick. -/
theorem observe_iff (C : StackCode K Q) (label : Q → Option Bool) (t : ℕ) (q : Q) (s : Stacks K) (z : Bool) :
    observe C label t q s = some z ↔
      ∃ k < t, ∃ u out, StackRuns C k q s u out ∧ C u = .halt true ∧ label u = some z := by
  constructor
  · induction t generalizing q s with
    | zero => simp [observe]
    | succ t ih =>
      intro h
      have extend {u next} (step : StackStep C q s u next) (val : observe C label t u next = some z) :
          ∃ k < t+1, ∃ v out, StackRuns C k q s v out ∧ C v = .halt true ∧ label v = some z := by
        obtain ⟨k,hk,v,out,run,halt,hlabel⟩ := ih u next val
        exact ⟨k+1,by omega,v,out,.cons step run,halt,hlabel⟩
      cases hc : C q with
      | push i b u => exact extend (.push hc) (by simpa [observe,hc] using h)
      | pop i f => exact extend (.pop hc) (by simpa [observe,hc] using h)
      | goto u => exact extend (.goto hc) (by simpa [observe,hc] using h)
      | choose low high => simp [observe,hc] at h
      | halt a =>
        cases a
        · simp [observe,hc] at h
        · exact ⟨0,Nat.zero_lt_succ _,q,s,.nil ..,hc,by simpa [observe,hc] using h⟩
  · rintro ⟨k,hk,u,out,run,halt,hlabel⟩
    have he : t = (t-(k+1)+1)+k := by omega
    rw [he,observe_runs run,observe,halt]
    exact hlabel

end TeamContraction.Replay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionReplay.lean
section

/-! # Finite dictionary of signed accepting stack witnesses

The dictionary contains only the exact consumed bits of a branch, with its actual terminal
sign. Distinct children of the same binary instruction keep different leading bits even
when their destinations and all subsequent tape contents agree. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Replay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K]

private def prepend (b : Bool) : (List Bool × Bool) ↪ List Bool × Bool where
  toFun p := (b :: p.1,p.2)
  inj' := by rintro ⟨x,s⟩ ⟨y,t⟩ h; simpa using h

private theorem branches_disjoint (l h : Finset (List Bool × Bool)) :
    Disjoint (l.map (prepend false)) (h.map (prepend true)) := by
  rw [Finset.disjoint_left]
  rintro _ hl hh
  obtain ⟨⟨xs,s⟩,_,rfl⟩ := Finset.mem_map.mp hl
  obtain ⟨⟨ys,t⟩,_,eq⟩ := Finset.mem_map.mp hh
  change (true::ys,t) = (false::xs,s) at eq
  simp at eq

private theorem mem_branch (b c : Bool) (bs : List Bool) (z : Bool) (l : Finset (List Bool × Bool)) :
    (c::bs,z) ∈ l.map (prepend b) ↔ b = c ∧ (bs,z) ∈ l := by
  constructor
  · intro h; obtain ⟨⟨x,y⟩,hm,eq⟩ := Finset.mem_map.mp h
    simp [prepend] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact ⟨rfl,hm⟩
  · rintro ⟨rfl,h⟩; exact Finset.mem_map.mpr ⟨(bs,z),h,rfl⟩

private theorem nil_not_branch (b z : Bool) (l : Finset (List Bool × Bool)) :
    ([],z) ∉ l.map (prepend b) := by
  intro h; obtain ⟨⟨xs,s⟩,_,eq⟩ := Finset.mem_map.mp h
  change (b :: xs,s) = ([],z) at eq
  simp at eq

/-- All actual accepting leaves at this clock, retaining each branch's consumed bit list
and the negative flag of its terminal control state. -/
def leaves (C : StackCode K Q) (negative : Q → Bool) : ℕ → Q → Stacks K → Finset (List Bool × Bool)
  | 0, _, _ => ∅
  | n+1, q, s => match C q with
    | .push i b u => leaves C negative n u (Function.update s i (b::s i))
    | .pop i f => leaves C negative n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto u => leaves C negative n u s
    | .choose low high => (leaves C negative n low s).map (prepend false) ∪
        (leaves C negative n high s).map (prepend true)
    | .halt ok => if ok then {([],negative q)} else ∅

/-- Signed stack value is exactly the integer sum over this finite dictionary. -/
theorem paths_eq_sum (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q) (s : Stacks K) :
    TeamStack.paths C negative t q s = ∑ x ∈ leaves C negative t q s, TeamTape.haltWeight true x.2 := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths,leaves]
  | succ n ih =>
    cases op : C q with
    | choose low high =>
      simp only [TeamStack.paths,leaves,op,ih]
      rw [Finset.sum_union (branches_disjoint _ _), Finset.sum_map, Finset.sum_map]
      rfl
    | halt b => cases b <;> simp [TeamStack.paths,leaves,op,TeamTape.haltWeight]
    | _ => simp [TeamStack.paths,leaves,op,ih]

private def signAt (negative : Q → Bool) (q : Q × List Bool) : Option Bool :=
  if q.2.isEmpty then some (negative q.1) else none

private theorem mem_iff_observe (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q) (s : Stacks K)
    (bs : List Bool) (z : Bool) :
    (bs,z) ∈ leaves C negative t q s ↔ observe (replay C) (signAt negative) t (q,bs) s = some z := by
  induction t generalizing q s bs with
  | zero => simp [leaves,observe]
  | succ n ih =>
    cases op : C q with
    | choose low high =>
      cases bs with
      | nil =>
        simp only [leaves,op,Finset.mem_union,nil_not_branch,false_or,observe,replay]
        simp
      | cons b bs =>
        simp only [leaves,op,Finset.mem_union,mem_branch,observe,replay]
        cases b <;> simp [ih]
    | halt ok => cases ok <;> cases bs <;> simp [leaves,op,observe,replay,signAt,eq_comm]
    | _ => simp [leaves,op,observe,replay,Function.comp_def,ih]

/-- Membership is equivalent to a literal deterministic replay consuming exactly this
choice string and reaching the indicated sign at an accepting control, before timeout. -/
theorem mem_leaves_iff (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) (z : Bool) :
    (bs,z) ∈ leaves C negative t q s ↔ ∃ m < t, ∃ u out,
      StackRuns (replay C) m (q,bs) s (u,[]) out ∧ C u = .halt true ∧ negative u = z := by
  rw [mem_iff_observe,observe_iff]
  constructor
  · rintro ⟨m,hm,⟨u,tail⟩,out,run,hr,hz⟩
    cases tail with
    | cons b bs => simp [signAt] at hz
    | nil =>
      have hneg : negative u = z := by simpa [signAt] using hz
      have hsrc : C u = .halt true := by
        cases h : C u <;> simp [replay,h] at hr ⊢
        exact hr
      exact ⟨m,hm,u,out,run,hsrc,hneg⟩
  · rintro ⟨m,hm,u,out,run,hr,hz⟩
    exact ⟨m,hm,(u,[]),out,run,by simp [replay,hr],by simp [signAt,hz]⟩

/-- No consumed tape has two accepting terminal signs. -/
theorem sign_unique (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) {x y : Bool} (hx : (bs,x) ∈ leaves C negative t q s)
    (hy : (bs,y) ∈ leaves C negative t q s) : x = y :=
  Option.some.inj (((mem_iff_observe ..).mp hx).symm.trans ((mem_iff_observe ..).mp hy))

end TeamContraction.Replay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateTimeout.lean
section

/-! # A fixed native timer for every private branch

One extra two-sided tape stores a unary budget. Each continuing native
transition consumes one mark in parallel with the original tape moves. At
the boundary an original halt keeps its sign and an attempted continuation
returns zero. The table is independent of the budget and of all private data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTimeout

open TeamPrivateTape TeamPrivateValue
open scoped Classical

variable {Q Γ : Type} {m : ℕ} (blank mark : Γ)

/-- Initial timer with its next mark under the head. The left stack records
visited positions and can have any contents. -/
def meter (left : List Γ) : ℕ → SymbolTape Γ
  | 0 => ⟨left,blank,[]⟩
  | n+1 => ⟨left,mark,List.replicate n mark⟩

/-- Add the separate clock tape to an arbitrary native configuration. -/
def timedTapes (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) : Fin (m+1) → SymbolTape Γ :=
  Fin.cons (meter blank mark left n) ts

/-- Consume one clock mark in the very step that applies the old command. -/
def command (c : TapeCommand Q Γ m) : TapeCommand Q Γ (m+1) :=
  ⟨c.next, Fin.cons blank c.write, Fin.cons (some true) c.direction⟩

private theorem command_next (c : TapeCommand Q Γ m) : (command blank c).next = c.next := rfl

private theorem step_meter (left : List Γ) (n : ℕ) :
    (meter blank mark left (n+1)).move blank blank (some true) =
      meter blank mark (blank :: left) n := by
  cases n <;> simp [meter,SymbolTape.move,List.replicate_succ]

/-- Simultaneous tape motion consumes exactly one mark and performs exactly
the prescribed operation on every original tape. -/
theorem command_apply (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) (c : TapeCommand Q Γ m) :
    (command blank c).apply blank (timedTapes blank mark left (n+1) ts) =
      timedTapes blank mark (blank :: left) n (c.apply blank ts) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [command,TapeCommand.apply,timedTapes] using step_meter blank mark left n
  · simp [command,TapeCommand.apply,timedTapes]

/-- Fixed finite native table. A halted computation can use its last clock
check even when all marks have been consumed. -/
noncomputable def table (P : TapeTable Q Γ m) : TapeTable Q Γ (m+1) := fun q h =>
  match P q (fun i => h i.succ) with
  | .halt a s => .halt a s
  | .one c => if h 0 = mark then .one (command blank c) else .halt false false
  | .two l r => if h 0 = mark then .two (command blank l) (command blank r) else .halt false false

variable (P : TapeTable Q Γ m) (hmark : blank ≠ mark)

private theorem old_heads (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) :
    (fun i => (timedTapes blank mark left n ts i.succ).head) = fun i => (ts i).head := by
  funext i
  simp [timedTapes]

include hmark in
/-- Uniform timeout on every branch, including malformed contents of the
original tapes and arbitrarily chosen fresh branch bits. -/
theorem stops (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ) :
    TapeStops (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) := by
  induction n generalizing q left ts with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      simp [TapeStops,table,h,timedTapes,meter,hmark]
  | succ n ih =>
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [TapeStops]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => simp [table,old_heads,h]
    | one c =>
      simpa only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next]
        using (show TapeStops (table blank mark P) blank (n+1) c.next
          (timedTapes blank mark (blank::left) n (c.apply blank ts)) from
          ih c.next (blank::left) (c.apply blank ts))
    | two l r =>
      simp only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next]
      exact ⟨ih l.next (blank::left) (l.apply blank ts),ih r.next (blank::left) (r.apply blank ts)⟩

include hmark in
/-- A clocked table implements exactly the original truncated integer signed
path sum on any supplied data. A timeout contributes zero. -/
theorem value (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ) :
    tapePaths (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) =
      tapePaths P blank (n+1) q ts := by
  induction n generalizing q left ts with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      simp [tapePaths,table,h,timedTapes,meter,hmark,TeamTape.haltWeight]
  | succ n ih =>
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [tapePaths.eq_2,tapePaths.eq_2]
    cases h : P q (fun i => (ts i).head) <;>
      simp only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next,ih]

end TeamPrivateTimeout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateTimeoutReplay.lean
section

/-! # Exact branch choices of the native timeout

The timer uses no choice bits. On bounded data it preserves each separate
signed or zero return and the exact spelling of the private path. On other
data its extra terminal represents a zero at the clock boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTimeout

open TeamPrivateTape TeamPrivateValue TeamPrivateCall
open scoped Classical

variable {Q Γ : Type} {m g : ℕ}

/-- Replay on symbol tapes, retaining the precise sign (including zero) and
rejecting a noncanonical surplus or shortage of private choice bits. -/
def symbolEval (P : TapeTable Q Γ m) (blank : Γ) :
    ℕ → Q → (Fin m → SymbolTape Γ) → List Bool → Option (Option Bool)
  | 0, _, _, _ => none
  | f+1, q, ts, bits =>
    match P q (fun i => (ts i).head) with
    | .halt a s => if bits = [] then some (if a then some s else none) else none
    | .one c => symbolEval P blank f c.next (c.apply blank ts) bits
    | .two l r => match bits with
      | [] => none
      | b :: tail => let c := if b then r else l
                     symbolEval P blank f c.next (c.apply blank ts) tail

/-- The bit-track interpreter and the symbol interpreter recognize exactly
the same path spellings and signed returns. -/
theorem symbolEval_tracks (a : Alphabet Γ g) (P : TapeTable Q Γ m) (f : ℕ)
    (q : Q) (ts : Fin m → SymbolTape Γ) (bits : List Bool) :
    (evaluate (trackTable a P) f q (tracks a ts) bits).map Prod.fst = symbolEval P a.blank f q ts bits := by
  induction f generalizing q ts bits with
  | zero => rfl
  | succ f ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        fun i => (ts i).head := by
      funext i
      simpa only [heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using a.read_bits (ts i).head
    rw [evaluate,symbolEval]
    unfold trackTable
    rw [he]
    cases h : P q (fun i => (ts i).head) with
    | halt accept sign => by_cases hb : bits = [] <;> simp [hb]
    | one c =>
      change (evaluate (trackTable a P) f c.next ((c.tracks a).apply (tracks a ts)) bits).map Prod.fst = _
      rw [tracks_apply,ih]
    | two l r =>
      cases bits with
      | nil => rfl
      | cons b tail =>
        cases b with
        | false =>
          change (evaluate (trackTable a P) f l.next ((l.tracks a).apply (tracks a ts)) tail).map Prod.fst =
            symbolEval P a.blank f l.next (l.apply a.blank ts) tail
          rw [tracks_apply,ih]
        | true =>
          change (evaluate (trackTable a P) f r.next ((r.tracks a).apply (tracks a ts)) tail).map Prod.fst =
            symbolEval P a.blank f r.next (r.apply a.blank ts) tail
          rw [tracks_apply,ih]

variable (blank mark : Γ) (P : TapeTable Q Γ m)

/-- No timeout occurs along a bounded original call. All zero returns, signed
returns and exact private bit strings coincide path by path. -/
theorem symbolEval_at_stops (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ)
    (bits : List Bool) (bounded : TapeStops P blank (n+1) q ts) :
    symbolEval (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) bits =
      symbolEval P blank (n+1) q ts bits := by
  induction n generalizing q left ts bits with
  | zero =>
    rw [TapeStops] at bounded
    cases h : P q (fun i => (ts i).head) with
    | halt a s => simp [symbolEval,table,timedTapes,h]
    | one c => simp [h,TapeStops] at bounded
    | two l r => simp [h,TapeStops] at bounded
  | succ n ih =>
    have head_eq : (fun i => (timedTapes blank mark left (n+1) ts i.succ).head) =
        fun i => (ts i).head := by funext i; simp [timedTapes]
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [TapeStops] at bounded
    rw [symbolEval.eq_2,symbolEval.eq_2]
    simp only [table,head_eq,hm]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => rfl
    | one c =>
      simp only [h] at bounded
      simp only [↓reduceIte,command_apply]
      exact ih c.next _ _ bits bounded
    | two l r =>
      simp only [h] at bounded
      cases bits with
      | nil => rfl
      | cons b bs =>
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte,command_apply]
        · exact ih l.next _ _ bs bounded.1
        · exact ih r.next _ _ bs bounded.2

/-- Even on malformed inputs, the finite timer introduces no new positive
or negative returns. A newly reached timeout returns zero. -/
theorem symbolEval_signed (hmark : blank ≠ mark) (n : ℕ) (q : Q) (left : List Γ)
    (ts : Fin m → SymbolTape Γ) (bits : List Bool) :
    (symbolEval (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) bits).join =
      (symbolEval P blank (n+1) q ts bits).join := by
  induction n generalizing q left ts bits with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      cases bits <;> simp [symbolEval,table,timedTapes,meter,h,hmark]
  | succ n ih =>
    have heads_eq : (fun i => (timedTapes blank mark left (n+1) ts i.succ).head) =
      fun i => (ts i).head := by funext i; simp [timedTapes]
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [symbolEval.eq_2,symbolEval.eq_2]
    simp only [table,heads_eq,hm]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => rfl
    | one c =>
      simp only [↓reduceIte,command_apply]
      exact ih c.next _ _ bits
    | two l r =>
      cases bits with
      | nil => rfl
      | cons b bs =>
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte,command_apply]
        · exact ih l.next _ _ bs
        · exact ih r.next _ _ bs

end TeamPrivateTimeout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedScanSpec.lean
section

/-! # Offsets in a table of wire bundles grouped by key

The inclusive total resets exactly at a change of key. In a sorted table it
sums the widths of the preceding and current records with that key.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

/-- Inclusive width of the current contiguous run of equal keys. -/
def segmentTotal (key width : ℕ → ℕ) : ℕ → ℕ
  | 0 => width 0
  | j+1 => width (j+1) + if key (j+1) = key j then segmentTotal key width j else 0

/-- The width of the current row is included in the run total. -/
theorem width_le_total (key width : ℕ → ℕ) (j : ℕ) : width j ≤ segmentTotal key width j := by
  cases j with
  | zero => rfl
  | succ j => exact Nat.le_add_right _ _

/-- A prefix of at most `j+1` records of width at most `M` occupies at most `(j+1)*M` wires. -/
theorem total_le (key width : ℕ → ℕ) (M j : ℕ) (h : ∀ i ≤ j, width i ≤ M) :
    segmentTotal key width j ≤ (j+1)*M := by
  induction j with
  | zero => simpa [segmentTotal] using h 0 le_rfl
  | succ j ih =>
    have hp := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    have hn := h (j+1) le_rfl
    rw [segmentTotal, Nat.succ_mul (j+1)]
    split <;> omega

/-- A sufficient binary working width for all run totals in the table. -/
def sumBits (rows M : ℕ) : ℕ := Nat.log2 (rows*M) + 1

/-- All segment totals fit the stated working width, including the all-zero case. -/
theorem total_fits (key width : ℕ → ℕ) (rows M : ℕ) (h : ∀ i < rows, width i ≤ M)
    (j : Fin rows) : segmentTotal key width j.val < 2 ^ sumBits rows M := by
  have ht := total_le key width M j (fun i hi => h i (lt_of_le_of_lt hi j.isLt))
  have hs : j.val+1 ≤ rows := j.isLt
  exact lt_of_le_of_lt (ht.trans (Nat.mul_le_mul_right M hs)) Nat.lt_log2_self

/-- On sorted keys the run total is the sum over all earlier rows with the current key,
including the current row. Sorting is required only on the prefix being inspected. -/
theorem total_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j = ∑ i ∈ Finset.range (j+1), if key i = key j then width i else 0 := by
  induction j with
  | zero => simp [segmentTotal]
  | succ j ih =>
    rw [segmentTotal, Finset.sum_range_succ, ite_eq_left rfl]
    by_cases he : key (j+1) = key j
    · rw [ite_eq_left he, he, ih (fun i l hil hlj => sorted i l hil (by omega)), Nat.add_comm]
    · rw [ite_eq_right he, Nat.add_zero, Finset.sum_eq_zero, Nat.zero_add]
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs := sorted i j hi' (Nat.le_succ _)
      have ht := sorted j (j+1) (Nat.le_succ _) le_rfl
      exact ite_eq_right (by omega)

/-- Exclusive offset of a row inside the sorted bucket with its key. -/
theorem total_sub_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j - width j = ∑ i ∈ Finset.range j, if key i = key j then width i else 0 := by
  rw [total_eq_sum key width j sorted, Finset.sum_range_succ, ite_eq_left rfl, Nat.add_sub_cancel]

end PackedScan

end BorderVNP
end Computability
end OAI

end
