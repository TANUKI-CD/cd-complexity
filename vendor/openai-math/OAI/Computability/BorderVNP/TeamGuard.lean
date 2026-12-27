-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.VPVNP.FlatteningKronecker
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Sum
import OAI.Computability.BorderVNP.ParseBatchRecordsValid
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Computability.VPVNP.StructuredStackCall

-- OAI/Computability/BorderVNP/TeamBurstProbeEntry.lean
section

/-! # Validating a burst and initializing its physical countdown

The guard decides the two bounds before expanding the binary length. On a legal
interval the entry routine copies and decodes the length into one marker per probe.
An illegal interval reaches an explicit rejecting halt after one additional pop.
The cursor, requested length, public cap and empty private input remain available.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstEntry

open VPVNP BurstRAM RAMTape

/-- Physical operands of the guard, the loop countdown, the decoder reversal scratch
and the private input stack that the loop will populate. -/
inductive Port
  | guard (p : TeamBurstGuard.Port)
  | marks
  | high
  | privateInput
  deriving DecidableEq, Fintype

/-- The guard scratch and the three additional ports are clean at callback entry. -/
structure Ready {w : ℕ} (a q c : Word w) (s : Stacks Port) : Prop where
  /-- Little-endian operands and empty comparison scratch. -/
  operands : TeamBurstGuard.Ready a q c (s ∘ Port.guard)
  /-- The old countdown has been consumed. -/
  marks : s .marks = []
  /-- The decoder starts with empty reversal scratch. -/
  high : s .high = []
  /-- The private submachine receives a fresh input buffer. -/
  input : s .privateInput = []

private def check := TeamBurstGuard.program.onPorts Port.guard
private abbrev flag := Port.guard .flag

private def marked (s : Stacks Port) (b : Bool) := Function.update s flag (b :: s flag)

private theorem check_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s) :
    check.Runs (18*w+8) s (marked s (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w))) := by
  refine TeamBurstGuard.program.runs_onPorts_framed (ports := Port.guard) (fun _ _ he => Port.guard.inj he) (TeamBurstGuard.runs a q c _
    h.operands) (fun _ => rfl) ?_ ?_
  · intro k
    by_cases hk : k = .flag <;> simp [marked, flag, hk]
  · intro k hk
    exact Function.update_of_ne (Ne.symm (hk .flag)) ..

private def decodePorts : AffinePin.Index.Port → Port
  | .bits => .guard .lengthCopy
  | .high => .high
  | .index => .marks
  | .tmp => .guard .temp

private def load : FiniteRoutine Port :=
  (SuccessorFields.prependCopy (.guard .length) (.guard .lengthCopy) (.guard .temp)).followedBy
    (AffinePin.Index.decode.onPorts decodePorts)

/-- A single fixed physical entry, independent of word width, cap and burst length. -/
def program : FiniteRoutine Port :=
  check.followedBy (.ofRoutine (Routine.popCase flag (.halt false) (.halt false) load.body))

/-- Post-entry bank. The sole change is the installation of the unary countdown. -/
def prepared (s : Stacks Port) (q : ℕ) := Function.update s .marks (List.replicate q true)

private theorem load_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s) :
    ∃ t ≤ 7*q.val+11*w+4, load.Runs t s (prepared s q.val) := by
  let mid := Function.update s (.guard .lengthCopy) (wordBits q)
  have hq : s (.guard .length) = wordBits q := h.operands.length
  have hcopy : s (.guard .lengthCopy) = [] := h.operands.lengthCopy
  have ht : s (.guard .temp) = [] := h.operands.temp
  have copy := SuccessorFields.prependCopy_runs (.guard .length) (.guard .lengthCopy) (.guard .temp)
    (by decide) (by decide) (by decide) s ht
  rw [hq, length_wordBits, hcopy, List.append_nil] at copy
  obtain ⟨k,hk,run⟩ := AffinePin.Index.decode_runs (wordBits q)
  rw [length_wordBits, TapeWord.value_wordBits] at hk
  rw [TapeWord.value_wordBits] at run
  have decode : (AffinePin.Index.decode.onPorts decodePorts).Runs k mid (prepared s q.val) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by decide) run
    · intro i
      cases i <;> simp [mid, decodePorts, AffinePin.Index.bank, h.marks, h.high, ht]
    · intro i
      cases i <;> simp [prepared, decodePorts, AffinePin.Index.bank, hcopy, h.high, ht]
    · intro i hi
      exact (Function.update_of_ne (Ne.symm (hi .index)) ..).trans
        (Function.update_of_ne (Ne.symm (hi .bits)) ..).symm
  exact ⟨_, by omega, copy.followedBy decode⟩

private theorem pop_marked (s : Stacks Port) (b : Bool) :
    Function.update (marked s b) flag (s flag) = s := by
  simp [marked, Function.update_idem, Function.update_eq_self]

/-- A valid interval passes its bounds check and decodes its length in linear time
in the width and the number of requested words. -/
theorem runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s)
    (legal : q.val ≤ c.val ∧ a.val + q.val ≤ 2^w) :
    ∃ t ≤ 7*q.val+29*w+13, program.Runs t s (prepared s q.val) := by
  obtain ⟨k,hk,run⟩ := load_runs h
  have guard := check_runs h
  rw [decide_eq_true legal] at guard
  have branch := Routine.runs_popCase_true flag (.halt false) (.halt false) load.body
    (s := marked s true) (tail := s flag) (Function.update_self ..)
    (pop_marked s true ▸ run)
  rw [pop_marked] at branch
  exact ⟨_, by omega, guard.followedBy (b := .ofRoutine (Routine.popCase flag (.halt false) (.halt false) load.body)) branch⟩

/-- The invalid branch of the finite table contains a literal rejecting halt. -/
def rejection : program.State := .inr (.inr (.inr (.inl ())))

/-- The rejection occurs inside the routine and survives linking its normal return
to an arbitrary continuation. -/
theorem rejection_code : program.body.code rejection = .halt false := rfl

/-- For an over-cap or out-of-range interval, the guard reaches the rejecting label
after exactly the comparison and one flag pop. No unary expansion is performed. -/
theorem invalid_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s)
    (bad : ¬ (q.val ≤ c.val ∧ a.val + q.val ≤ 2^w)) :
    StackRuns program.body.standalone (18*w+9) (some program.body.entry) s (some rejection) s := by
  have guard := check_runs h
  rw [decide_eq_false bad] at guard
  let branch := Routine.popCase flag (.halt false) (.halt false) load.body
  have lead := guard.link program.body Sum.inl (some (.inr branch.entry)) (fun _ => rfl)
  let dest : Option Bool → Option program.State
    | none => some (.inr (.inr (.inl ())))
    | some false => some rejection
    | some true => some (.inr (.inr (.inr (.inr load.body.entry))))
  have row : program.body.standalone (some (.inr branch.entry)) = .pop flag dest := by
    change StackOp.pop flag _ = StackOp.pop flag dest
    congr 1
    funext b
    rcases b with _ | (_ | _) <;> rfl
  have step : StackStep program.body.standalone (some (.inr branch.entry)) (marked s false)
      (some rejection) s := by
    simpa only [marked, Function.update_self, List.head?_cons, List.tail_cons, Function.update_idem,
      Function.update_eq_self, dest] using (StackStep.pop (s := marked s false) row)
  exact lead.trans (.cons step (.nil ..))

/-- Invalid inputs halt with no obligation on a subsequent routine. The clock includes
the rejecting instruction as well as the comparison and pop. -/
theorem invalid_allStops {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s)
    (bad : ¬ (q.val ≤ c.val ∧ a.val + q.val ≤ 2^w)) (cont : ℕ → Stacks Port → Prop) (fuel : ℕ) :
    program.body.AllStops cont (fuel+(18*w+10)) s := by
  have guard := check_runs h
  rw [decide_eq_false bad] at guard
  change (check.body.followedBy _).AllStops _ _ _
  rw [Routine.allStops_followedBy, show fuel+(18*w+10) = (fuel+2)+(18*w+8) by omega,
    guard.allStops_iff]
  change (Routine.popCase flag (.halt false) (.halt false) load.body).AllStops cont (fuel+2) (marked s false)
  simp [Routine.AllStops, Routine.AllStopsFrom, Routine.popCase, marked, Routine.halt,
    Routine.install, StackOp.rename]

end TeamBurstEntry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseFanout.lean
section

/-! # Splitting shared Boolean variables into bit wires

A constraint can refer to the same Boolean variable as many other constraints.
For each variable make a chain of ternary equality tensors, one for each use.
An external variable is pinned at its first endpoint. The first bit of a private
chain is summed freely. Every choice of private variables extends uniquely to
an assignment of nonzero equality factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open scoped BigOperators Classical
open Crossing

/-- Incidence list of local factors on visible and private variables.
The slots of the factors are listed exactly once among the uses of their variables. -/
structure Layout (X W T : Type) where
  /-- Number of bit arguments to each local factor. -/
  arity : T → ℕ
  /-- Number of occurrences of each variable, possibly zero. -/
  fanout : X ⊕ W → ℕ
  /-- Assignment of variable occurrences to the slots of factors. -/
  slots : (Σ u, Fin (fanout u)) ≃ (Σ t, Fin (arity t))

namespace Layout

variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T]
variable (L : Layout X W T)

/-- A junction that distributes a variable to one occurrence in a local factor. -/
abbrev Use := Σ u, Fin (L.fanout u)

/-- Successive wires that carry a variable past its junctions. -/
abbrev Spine := Σ u, Fin (L.fanout u + 1)

/-- The factor vertices, initial endpoints, junctions and final endpoints. -/
abbrev Site := T ⊕ ((X ⊕ W) ⊕ (L.Use ⊕ (X ⊕ W)))

/-- The chain wires and the separate wires from junctions to factor occurrences. -/
abbrev Edge := L.Spine ⊕ L.Use

private abbrev start (u : X ⊕ W) : L.Site := .inr (.inl u)
private abbrev junction (j : L.Use) : L.Site := .inr (.inr (.inl j))
private abbrev finish (u : X ⊕ W) : L.Site := .inr (.inr (.inr u))

/-- The graph with one bit per internal wire and per external port. -/
noncomputable abbrev network : Crossing.Network 0 X (fun _ => 1) where
  Site := L.Site
  Edge := L.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (fun j => Fin.cases (L.start j.1) (fun i => L.junction ⟨j.1, i⟩) j.2) L.junction
  dst := Sum.elim (fun j => Fin.lastCases (L.finish j.1) (fun i => L.junction ⟨j.1, i⟩) j.2)
    (fun j => .inl (L.slots j).1)
  width _ := 1
  attach x := L.start (.inl x)
  position _ := 0
  in_ball _ := by simp

variable {R : Type*} [CommSemiring R]

/-- Original factor values before splitting variables into wire occurrences. -/
abbrev Factors (R : Type*) := (t : T) → (Fin (L.arity t) → Bool) → R

/-- The original contraction, summed over the private variables only. -/
noncomputable def contract (f : L.Factors R) (x : X → Bool) : R :=
  ∑ w : W → Bool, ∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1

private theorem wire_dst_factor (t : T) (i : Fin (L.arity t)) :
    L.network.dst (.inr (L.slots.symm ⟨t,i⟩)) = .inl t := by simp [network]

/-- Tables for the original factors and the new unary, binary and ternary copy sites. -/
noncomputable def tables (f : L.Factors R) : L.network.Tables R
  | .inl t => fun a _ => f t fun i =>
    a ⟨.inr (L.slots.symm ⟨t,i⟩), Or.inr (L.wire_dst_factor t i)⟩ 0
  | .inr (.inl (.inl x)) => fun a ports =>
    if a ⟨.inl ⟨.inl x,0⟩, Or.inl (by simp [network])⟩ 0 = ports ⟨x,rfl⟩ 0 then 1 else 0
  | .inr (.inl (.inr _)) => fun _ _ => 1
  | .inr (.inr (.inl ⟨u,i⟩)) => fun a _ =>
    let prev := a ⟨.inl ⟨u,i.castSucc⟩, Or.inr (by simp [network])⟩ 0
    let next := a ⟨.inl ⟨u,i.succ⟩, Or.inl (by simp [network])⟩ 0
    let leaf := a ⟨.inr ⟨u,i⟩, Or.inl rfl⟩ 0
    if prev = next ∧ prev = leaf then 1 else 0
  | .inr (.inr (.inr _)) => fun _ _ => 1

/-- The unique wire assignment induced by the original variable values. -/
def wires (x : X → Bool) (w : W → Bool) : L.network.Assignment :=
  fun e _ => Sum.elim (fun j : L.Spine => Sum.elim x w j.1)
    (fun j : L.Use => Sum.elim x w j.1) e

private noncomputable def extract (a : L.network.Assignment) (j : W) : Bool :=
  a (.inl ⟨.inr j, 0⟩) 0

private def Consistent (x : X → Bool) (a : L.network.Assignment) : Prop :=
  (∀ i : X, a (.inl ⟨.inl i,0⟩) 0 = x i) ∧ ∀ j : L.Use,
    a (.inl ⟨j.1,j.2.castSucc⟩) 0 = a (.inl ⟨j.1,j.2.succ⟩) 0 ∧
    a (.inl ⟨j.1,j.2.castSucc⟩) 0 = a (.inr j) 0

private theorem consistent_wires (x : X → Bool) (w : W → Bool) :
    L.Consistent x (L.wires x w) := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem wires_extract (x : X → Bool) (a : L.network.Assignment)
    (h : L.Consistent x a) : L.wires x (L.extract a) = a := by
  have hc (u : X ⊕ W) (i : Fin (L.fanout u + 1)) :
      Sum.elim x (L.extract a) u = a (.inl ⟨u,i⟩) 0 := by
    induction i using Fin.induction with
    | zero => cases u with
      | inl j => exact (h.1 j).symm
      | inr j => rfl
    | succ i ih => exact ih.trans (h.2 ⟨u,i⟩).1
  funext e b
  have hb : b = 0 := Subsingleton.elim ..
  subst b
  cases e with
  | inl j => exact hc j.1 j.2
  | inr j => exact (hc j.1 j.2.castSucc).trans (h.2 j).2

private theorem product_read (f : L.Factors R) (x : X → Bool) (a : L.network.Assignment) :
    (∏ v, L.network.read (L.tables f) a (fun i _ => x i) v) =
      if L.Consistent x a then ∏ t, f t (fun i => a (.inr (L.slots.symm ⟨t,i⟩)) 0) else 0 := by
  classical
  simp only [network, Network.read, Fintype.prod_sum_type, tables, Finset.prod_const_one,
    mul_one, Consistent]
  simp [Finset.prod_boole, ← ite_and, mul_ite]
  congr 1
  exact propext and_comm

/-- Summing the network wires gives exactly the original contraction, over any commutative
semiring. Copying a variable adds no multiplicity. -/
theorem network_value (f : L.Factors R) (x : X → Bool) :
    L.network.value (L.tables f) (fun i _ => x i) = L.contract f x := by
  classical
  trans ∑ a : L.network.Assignment, if L.Consistent x a then
    ∏ t, f t (fun i => a (.inr (L.slots.symm ⟨t,i⟩)) 0) else 0
  · unfold Network.value
    apply Finset.sum_congr _ fun a _ => L.product_read f x a
    ext
    simp
  unfold contract
  rw [← Finset.sum_filter]
  apply Finset.sum_bij' (fun a _ => L.extract a) (fun w _ => L.wires x w)
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.consistent_wires ..⟩
  · intro a h; exact L.wires_extract x a (Finset.mem_filter.mp h).2
  · intro _ _; rfl
  · intro a h
    have hw := L.wires_extract x a (Finset.mem_filter.mp h).2
    apply Finset.prod_congr rfl
    intro t _
    apply congrArg (f t)
    funext i
    exact (congrFun (congrFun hw (.inr (L.slots.symm ⟨t,i⟩))) 0).symm

/-- If the original factor tests force one private assignment, splitting all occurrences
preserves its coefficient and forces the corresponding internal wire assignment. This
identity also applies when the distinguished coefficient is zero. -/
theorem product_read_of_unique (f : L.Factors R) (x : X → Bool) (w₀ : W → Bool) (c : R)
    (hf : ∀ w : W → Bool,
      (∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1) = if w = w₀ then c else 0)
    (a : L.network.Assignment) :
    (∏ v, L.network.read (L.tables f) a (fun i _ => x i) v) =
      if a = L.wires x w₀ then c else 0 := by
  classical
  rw [L.product_read]
  by_cases ha : L.Consistent x a
  · rw [ite_eq_left ha]
    let w := L.extract a
    have hw : L.wires x w = a := L.wires_extract x a ha
    rw [← hw]
    change (∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1) = _
    rw [hf]
    by_cases he : w = w₀
    · simp [he]
    · have hne : L.wires x w ≠ L.wires x w₀ := fun h => he (congrArg L.extract h)
      simp [he, hne]
  · have hne : a ≠ L.wires x w₀ := fun h => ha (h ▸ L.consistent_wires x w₀)
    simp [ha, hne]

end Layout
end ParseBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseFanoutBounds.lean
section

/-! # Degree and volume of the equality-chain network

Each argument of a factor contributes one junction and one leaf wire. The
description covers variables with zero uses and counts both ends of a cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Layout

open scoped Classical

variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T]

/-- Enumerate occurrences of each variable from a factor's explicit argument list. -/
noncomputable def ofArguments (arity : T → ℕ) (arg : (t : T) → Fin (arity t) → X ⊕ W) :
    Layout X W T where
  arity := arity
  fanout u := Fintype.card {j : Σ t, Fin (arity t) // arg j.1 j.2 = u}
  slots := (Equiv.sigmaCongrRight (fun u => (Fintype.equivFin
    {j : Σ t, Fin (arity t) // arg j.1 j.2 = u}).symm)).trans
      (Equiv.sigmaFiberEquiv (fun j : Σ t, Fin (arity t) => arg j.1 j.2))

omit [Fintype X] [Fintype W] in
/-- Each slot in the enumeration refers to the originally supplied variable. -/
theorem ofArguments_wire (arity : T → ℕ) (arg : (t : T) → Fin (arity t) → X ⊕ W)
    (t : T) (i : Fin (arity t)) : ((ofArguments arity arg).slots.symm ⟨t,i⟩).1 = arg t i := rfl

variable (L : Layout X W T)

/-- An external pin or one of the two ends of an internal edge. -/
abbrev Endpoint := X ⊕ (L.Edge × Bool)

/-- Vertex incident to an endpoint; `true` denotes the destination. -/
noncomputable def incident : L.Endpoint → L.Site
  | .inl x => .inr (.inl (.inl x))
  | .inr (e,b) => if b then L.network.dst e else L.network.src e

/-- The candidate endpoints of a site, including the first and last link of each chain. -/
noncomputable def sitePorts : L.Site → Finset L.Endpoint
  | .inl t => Finset.univ.image (fun i : Fin (L.arity t) => .inr (.inr (L.slots.symm ⟨t,i⟩), true))
  | .inr (.inl (.inl x)) => {.inl x, .inr (.inl ⟨.inl x, 0⟩, false)}
  | .inr (.inl (.inr w)) => {.inr (.inl ⟨.inr w, 0⟩, false)}
  | .inr (.inr (.inl ⟨u,i⟩)) => {
      .inr (.inl ⟨u,i.castSucc⟩,true), .inr (.inl ⟨u,i.succ⟩,false), .inr (.inr ⟨u,i⟩,false)}
  | .inr (.inr (.inr u)) => {.inr (.inl ⟨u,Fin.last (L.fanout u)⟩,true)}

private theorem mem_sitePorts (e : L.Endpoint) : e ∈ L.sitePorts (L.incident e) := by
  rcases e with x | ⟨e,b⟩
  · simp [incident, sitePorts]
  rcases e with ⟨u,i⟩ | j
  · cases b
    · induction i using Fin.cases with
      | zero => cases u <;> simp [incident, sitePorts]
      | succ i => simp [incident, sitePorts]
    · induction i using Fin.lastCases with
      | last => simp [incident, sitePorts]
      | cast i => simp [incident, sitePorts]
  · cases b
    · obtain ⟨u,i⟩ := j
      simp [incident, sitePorts]
    · change Sum.inr (Sum.inr j, true) ∈ L.sitePorts (.inl (L.slots j).1)
      apply Finset.mem_image.mpr
      exact ⟨(L.slots j).2, Finset.mem_univ _, by rw [Sigma.eta, L.slots.symm_apply_apply]⟩

/-- Every vertex has degree at most three when every original factor has at most three slots. -/
theorem degree_le_three (harity : ∀ t, L.arity t ≤ 3) (v : L.Site) :
    (Finset.univ.filter (fun e : L.Endpoint => L.incident e = v)).card ≤ 3 := by
  classical
  apply (Finset.card_le_card (t := L.sitePorts v) _).trans
  · rcases v with t | (u | (j | u))
    · exact (Finset.card_image_le.trans (by simpa using harity t))
    · cases u with
      | inl x => exact Finset.card_insert_le .. |>.trans (by simp)
      | inr w => simp [sitePorts]
    · rcases j with ⟨u,i⟩
      apply (Finset.card_insert_le ..).trans
      apply Nat.succ_le_succ
      exact (Finset.card_insert_le ..).trans (by simp)
    · simp [sitePorts]
  · intro e he
    exact (Finset.mem_filter.mp he).2 ▸ L.mem_sitePorts e

/-- The number of vertices plus all internal wires and external ports grows linearly in the
numbers of factors, variables and argument occurrences. -/
theorem volume_eq :
    Fintype.card L.Site + Fintype.card L.Edge + Fintype.card X =
      Fintype.card T + 3 * Fintype.card L.Use + 3 * Fintype.card (X ⊕ W) + Fintype.card X := by
  simp only [Site, Edge, Use, Spine, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

/-- The number of uses is the sum of the original factor arities. -/
theorem uses_eq : Fintype.card L.Use = ∑ t, L.arity t := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr L.slots

end ParseBatch.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSignedStack.lean
section

/-! # Realizing signed finite-stack validators inside the universal processor

The signed path count of a fixed stack machine is realized by a single literal two-tape
program. A halt in a designated negative state writes the sign symbol. The quadratic physical
overhead is explicit, so the `n^25` private calls and polynomial local work of Lemma 7.1
fit the signed universal clock whenever their elementary stack steps meet its local bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {k : ℕ} {Q : Type*}

/-- Signed leaves of a stack program. A control label fixes the sign on an accepting halt. -/
def paths {K : Type*} [DecidableEq K] (code : StackCode K Q) (neg : Q → Bool) : ℕ → Q → Stacks K → ℤ
  | 0, _, _ => 0
  | n + 1, q, s => match code q with
    | .push i b r => paths code neg n r (Function.update s i (b :: s i))
    | .pop i f => paths code neg n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto r => paths code neg n r s
    | .choose low high => paths code neg n low s + paths code neg n high s
    | .halt accept => TeamTape.haltWeight accept (neg q)

/-- Only ready phases of the stack interpreter can reach a halt instruction. -/
def phaseNegative (neg : Q → Bool) : Phase k Q → Bool
  | .ready q => neg q
  | _ => false

variable [Fintype Q]

/-- The actual signed two-tape table for a finite stack machine. -/
noncomputable abbrev machine (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q) : Program :=
  TeamTape.table (.ready start) (rows code) (phaseNegative neg)

private noncomputable abbrev physical (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q)
    (ticks : ℕ) (q : Q) (s : Stacks (Fin k)) : ℤ :=
  TeamTape.value (.ready start) (rows code) (phaseNegative neg) ticks (.ready q)
    (tapeList (packed s)) (tapeList [])

private theorem physical_step (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q)
    {t B ticks : ℕ} {q s r s'} (step : StackStep code q s r s') (size : (packed s).length+t+1 ≤ B)
    (clock : (t+1)*(6*B+4) ≤ ticks)
    (ih : ∀ left, (packed s').length+t ≤ B → t*(6*B+4) ≤ left →
      physical code neg start left r s' = paths code neg t r s') :
    physical code neg start ticks q s = paths code neg t r s' := by
  obtain ⟨d, hd, run⟩ := step_run code step
  have grow := step_size code step
  have bound : d ≤ 6*B+4 := by omega
  rw [Nat.succ_mul] at clock
  have he : ticks - d + d = ticks := by omega
  have hr := TeamTape.runs_value run (.ready start) (phaseNegative neg) (ticks-d)
  rw [he] at hr
  exact hr.trans (ih _ (by omega) (by omega))

/-- Every elementary stack path has its signed weight in the compiled machine, with the
same quadratic tape overhead as the unsigned compiler. -/
theorem physical_eq (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q)
    (t : ℕ) (q : Q) (s : Stacks (Fin k)) (B ticks : ℕ)
    (stops : StopsWithin code t q s) (size : (packed s).length+t ≤ B) (clock : t*(6*B+4) ≤ ticks) :
    TeamTape.value (.ready start) (rows code) (phaseNegative neg) ticks (.ready q)
      (tapeList (packed s)) (tapeList []) = paths code neg t q s := by
  induction t generalizing q s ticks with
  | zero => exact stops.elim
  | succ t ih =>
    cases h : code q with
    | push i b r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code neg start (.push h) (by omega) clock (fun _ => ih _ _ _ stops)
    | pop i f =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code neg start (.pop h) (by omega) clock (fun _ => ih _ _ _ stops)
    | goto r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code neg start (.goto h) (by omega) clock (fun _ => ih _ _ _ stops)
    | choose low high =>
      simp only [StopsWithin, h] at stops
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [TeamTape.value_step]
      simp only [rows, h, TeamTape.after, update_stay, paths]
      exact congrArg₂ Int.add (ih low s ticks stops.1 (by omega) (by omega))
        (ih high s ticks stops.2 (by omega) (by omega))
    | halt b =>
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [TeamTape.value_step]
      simp only [rows, h, TeamTape.after, phaseNegative, paths]

/-- On its own prefix and arbitrary payload the signed table contributes exactly its signed
stack path sum to the coefficient in (2.1). -/
theorem prefix_value (code : StackCode (Fin (k+1)) Q) (neg : Q → Bool) (start : Q)
    (payload : Word) (T : ℕ) :
    let P := machine code neg start
    let raw := programPrefix P ++ payload
    StopsWithin code T start (inputStacks raw) →
    T * (6 * (raw.length + (k+1) + T) + 4) ≤ raw.length^100 →
    signedCount raw.get = paths code neg T start (inputStacks raw) := by
  intro P raw stops clock
  simp only [signedCount, List.ofFn_get, raw, decode_programPrefix]
  change signedPaths P (raw.length^100) (initial (program code start) raw) = _
  rw [physical_initial]
  exact physical_eq code neg start T start (inputStacks raw) (raw.length+(k+1)+T) _ stops
    (by simp [packed_input]) clock

/-- The published local bound allows `n` private routines of `O(n^25)` elementary steps
and `O(n²)` record operations of `O(n⁴)` steps. Even after physical compilation, a single
length threshold for the fixed program puts every such path inside `n^100`. -/
theorem eventually_physical_clock (c ports : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, T ≤ c * (n * n^25 + n^2 * n^4) →
      T * (6 * (n + ports + T) + 4) ≤ n^100 := by
  filter_upwards [eventually_ge_atTop (max 28 (max (2*c) ports))] with n hn
  have hn28 := (le_max_left ..).trans hn
  have hco := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hp := (le_max_right ..).trans ((le_max_right ..).trans hn)
  have hn1 : 1 ≤ n := by omega
  have hn27 : n ≤ n^27 := Nat.le_self_pow (by decide) _
  have six : n^6 ≤ n^26 := Nat.pow_le_pow_right hn1 (by decide)
  intro T hT
  rw [← Nat.pow_succ', ← pow_add] at hT
  have hb : T ≤ n^27 := calc
    _ ≤ c * (n^26 + n^26) := hT.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left six _))
    _ = (2*c)*n^26 := by ring
    _ ≤ n*n^26 := Nat.mul_le_mul_right _ hco
    _ = n^27 := (Nat.pow_succ' ..).symm
  calc
    _ ≤ n^27 * (28*n^27) := Nat.mul_le_mul hb (by omega)
    _ = 28 * n^54 := by ring
    _ ≤ n * n^54 := Nat.mul_le_mul_right _ hn28
    _ = n^55 := (Nat.pow_succ' ..).symm
    _ ≤ n^100 := Nat.pow_le_pow_right hn1 (by decide)

end TeamStack

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateTape.lean
section

/-!
# Fixed finite-control simulation of a private multitape computation

A bit track has two stacks and a head bit in the control. A transition fetches
all heads simultaneously, then sweeps the fixed set of tracks to update them.
The sweep takes exactly two stack instructions per track and creates no choices.
Only the original binary branch creates two children.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

open VPVNP.RAMTape

/-- A binary track of a two-sided tape. The nearest neighbor is first in each list.
Unoccupied cells beyond either end are blank (zero). -/
structure Track where
  /-- Cells to the left in nearest-first order. -/
  left : List Bool
  /-- The scanned bit. -/
  head : Bool
  /-- Cells to the right in nearest-first order. -/
  right : List Bool

/-- Write the scanned cell and either stay, move left (`some false`) or move right
(`some true`). -/
def Track.move (t : Track) (write : Bool) : Option Bool → Track
  | none => { t with head := write }
  | some false => ⟨t.left.tail, t.left.head?.getD false, write :: t.right⟩
  | some true => ⟨write :: t.left, t.right.head?.getD false, t.right.tail⟩

/-- Finite table entry, with the head symbols already decoded by the current control. -/
structure Command (Q : Type*) (d : ℕ) where
  /-- Continuing native control state. -/
  next : Q
  /-- Bit written at each scanned position. -/
  write : Fin d → Bool
  /-- Direction of each track, shared by all tracks of a single tape. -/
  direction : Fin d → Option Bool
  deriving Fintype

/-- Signed accepting/rejecting halts, deterministic transitions and binary choices. -/
inductive Choice (Q : Type*) (d : ℕ)
  | halt (accept negative : Bool)
  | one (cmd : Command Q d)
  | two (low high : Command Q d)

/-- A fixed private machine with `d` binary tracks. -/
abbrev Table (Q : Type*) (d : ℕ) := Q → (Fin d → Bool) → Choice Q d

variable {Q : Type*} {d : ℕ}

/-- The complete simultaneous write and motion of one native transition. -/
def Command.apply (cmd : Command Q d) (t : Fin d → Track) : Fin d → Track :=
  fun j => (t j).move (cmd.write j) (cmd.direction j)

/-- Left and right bit-stack indices. -/
abbrev Port (d : ℕ) := Fin d × Bool

/-- The unbounded private tape memory represented by bit stacks. -/
def bank (t : Fin d → Track) : Stacks (Port d)
  | (i, false) => (t i).left
  | (i, true) => (t i).right

/-- The finitely many scanned bits kept in the simulation's control. -/
def heads (t : Fin d → Track) : Fin d → Bool := fun i => (t i).head

/-- Finite simulation phases. A sweep cursor equal to `d` finishes the transition. -/
inductive State (Q : Type*) (d : ℕ) where
  | ready (q : Q) (bits : Fin d → Bool)
  | sweep (cmd : Command Q d) (cursor : Fin (d + 1)) (bits : Fin d → Bool)
  | popSide (cmd : Command Q d) (cursor : Fin d) (side : Bool) (bits : Fin d → Bool)
  | stay (cmd : Command Q d) (cursor : Fin d) (bits : Fin d → Bool)
  deriving Fintype

/-- Elementary bit-stack instructions for one fixed private routine. The state table
and named stacks depend on the machine and alphabet, independently of the time bound. -/
def code (P : Table Q d) : StackCode (Port d) (State Q d)
  | .ready q bs =>
    match P q bs with
    | .halt accept _ => .halt accept
    | .one cmd => .goto (.sweep cmd 0 bs)
    | .two low high => .choose (.sweep low 0 bs) (.sweep high 0 bs)
  | .sweep cmd i bs =>
    if hi : i.val < d then
      let j : Fin d := ⟨i, hi⟩
      match cmd.direction j with
      | none => .goto (.stay cmd j bs)
      | some side => .push (j, !side) (cmd.write j) (.popSide cmd j side bs)
    else .goto (.ready cmd.next bs)
  | .stay cmd j bs => .goto (.sweep cmd j.succ (Function.update bs j (cmd.write j)))
  | .popSide cmd j side bs => .pop (j, side) fun b =>
    .sweep cmd j.succ (Function.update bs j (b.getD false))

/-- The sign of a compiled terminal state. -/
def negative (P : Table Q d) : State Q d → Bool
  | .ready q bs => match P q bs with | .halt _ sign => sign | _ => false
  | _ => false

private def updateLane (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) : Fin d → Track :=
  Function.update t i ((cmd.apply t) i)

private theorem heads_update (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    heads (updateLane cmd t i) = Function.update (heads t) i ((cmd.apply t i).head) := by
  funext j
  by_cases h : j = i <;> simp [h, updateLane, heads]

private theorem bank_stay (cmd : Command Q d) (t : Fin d → Track) (i : Fin d)
    (h : cmd.direction i = none) : bank (updateLane cmd t i) = bank t := by
  funext j
  obtain ⟨j, side⟩ := j
  by_cases hj : j = i <;> cases side <;> simp [bank, updateLane, hj, Command.apply, h, Track.move]

private theorem bank_move (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) (side : Bool)
    (h : cmd.direction i = some side) :
    Function.update (Function.update (bank t) (i, !side) (cmd.write i :: bank t (i, !side)))
      (i, side) ((bank t (i, side)).tail) = bank (updateLane cmd t i) := by
  funext j
  obtain ⟨j, k⟩ := j
  by_cases hj : j = i <;> cases side <;> cases k <;>
    simp [Function.update, bank, updateLane, hj, Command.apply, h, Track.move]

private theorem sweep_lane (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    StackRuns (code P) 2 (.sweep cmd i.castSucc (heads t)) (bank t)
      (.sweep cmd i.succ (heads (updateLane cmd t i))) (bank (updateLane cmd t i)) := by
  cases h : cmd.direction i with
  | none =>
    have step : code P (.sweep cmd i.castSucc (heads t)) = .goto (.stay cmd i (heads t)) := by
      simp [code, i.isLt, h]
    rw [bank_stay cmd t i h, heads_update]
    simp only [Command.apply, h, Track.move]
    exact .cons (.goto step) (.cons (.goto rfl) (.nil ..))
  | some side =>
    have step : code P (.sweep cmd i.castSucc (heads t)) =
        .push (i, !side) (cmd.write i) (.popSide cmd i side (heads t)) := by simp [code, i.isLt, h]
    have hdiff : (i, side) ≠ (i, !side) := by cases side <;> simp
    rw [heads_update, ← bank_move cmd t i side h]
    have hhead : (cmd.apply t i).head = (bank t (i, side)).head?.getD false := by
      cases side <;> simp [Command.apply, h, Track.move, bank]
    rw [hhead]
    refine .cons (.push step) (.cons (.pop rfl) ?_)
    rw [Function.update_of_ne hdiff]
    exact .nil ..

private def partialTape (cmd : Command Q d) (t : Fin d → Track) (p : ℕ) : Fin d → Track :=
  fun j => if j.val < p then cmd.apply t j else t j

private theorem partial_succ (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    partialTape cmd t (i.val + 1) = updateLane cmd (partialTape cmd t i.val) i := by
  funext j
  by_cases he : j = i
  · subst j
    simp [updateLane, partialTape, Command.apply]
  · have hn : j.val ≠ i.val := fun e => he (Fin.ext e)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [partialTape, updateLane, he, hlt]

private theorem sweep_suffix (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track)
    (remaining : ℕ) (i : Fin (d+1)) (h : i.val + remaining = d) :
    StackRuns (code P) (2 * remaining + 1) (.sweep cmd i (heads (partialTape cmd t i.val)))
      (bank (partialTape cmd t i.val)) (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) := by
  induction remaining generalizing i with
  | zero =>
    have hi : i.val = d := by omega
    have he : partialTape cmd t i.val = cmd.apply t := by
      funext j; simp [partialTape, hi, j.isLt]
    rw [he]
    exact .cons (.goto (by simp [code, hi])) (.nil ..)
  | succ n ih =>
    let j : Fin d := ⟨i, by omega⟩
    have he : i = j.castSucc := Fin.ext rfl
    have run := (sweep_lane P cmd (partialTape cmd t i.val) j).trans
      (show StackRuns (code P) (2*n+1)
        (.sweep cmd j.succ (heads (updateLane cmd (partialTape cmd t i.val) j)))
        (bank (updateLane cmd (partialTape cmd t i.val) j))
        (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) by
          rw [← partial_succ cmd t j]
          exact ih j.succ (by dsimp [j]; omega))
    rw [show 2 * (n+1) + 1 = 2 + (2*n+1) by omega, he]
    exact run

/-- The entire deterministic sweep between native steps. It includes a final jump to
the ready state and has an exact linear-in-tracks cost. -/
theorem sweep_run (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track) :
    StackRuns (code P) (2 * d + 1) (.sweep cmd 0 (heads t)) (bank t)
      (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) := by
  have hz : partialTape cmd t 0 = t := by funext j; simp [partialTape]
  simpa only [Fin.val_zero, hz] using sweep_suffix P cmd t d 0 (by simp)

/-- The signed path sum of the native multitape table at a given transition bound. -/
def paths (P : Table Q d) : ℕ → Q → (Fin d → Track) → ℤ
  | 0, _, _ => 0
  | fuel + 1, q, t => match P q (heads t) with
    | .halt accept sign => TeamTape.haltWeight accept sign
    | .one c => paths P fuel c.next (c.apply t)
    | .two low high => paths P fuel low.next (low.apply t) + paths P fuel high.next (high.apply t)

/-- A deterministic sequence of stack moves preserves all remaining signed paths. -/
theorem signedPaths_runs {K R : Type*} [DecidableEq K] {C : StackCode K R} {neg : R → Bool}
    {n : ℕ} {q s q' s'} (h : StackRuns C n q s q' s') (fuel : ℕ) :
    TeamStack.paths C neg (fuel+n) q s = TeamStack.paths C neg fuel q' s' := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [TeamStack.paths]

/-- The compiled machine has the same signed multiplicity for every native bound,
even if a binary choice has two equal transition slots. -/
theorem compiled_paths (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track) :
    TeamStack.paths (code P) (negative P) (fuel * (2 * d + 2)) (.ready q (heads t)) (bank t) =
      paths P fuel q t := by
  induction fuel generalizing q t with
  | zero => simp [TeamStack.paths, paths]
  | succ f ih =>
    rw [Nat.succ_mul, show f * (2*d+2) + (2*d+2) = (f * (2*d+2) + (2*d+1)) + 1 by omega]
    cases h : P q (heads t) with
    | halt accept sign => simp [TeamStack.paths, code, h, negative, paths]
    | one c =>
      simp only [TeamStack.paths, code, h, paths]
      exact (signedPaths_runs (sweep_run P c t) _).trans (ih _ _)
    | two low high =>
      simp only [TeamStack.paths, code, h, paths]
      exact congrArg₂ Int.add ((signedPaths_runs (sweep_run P low t) _).trans (ih _ _))
        ((signedPaths_runs (sweep_run P high t) _).trans (ih _ _))

end TeamPrivateTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateRepresentation.lean
section

/-!
# Ordinary finite-alphabet multitapes in the private stack interpreter

All bit tracks of a tape share its head movement. Every finite alphabet admits
a fixed-width encoding whose blank is all zero. The width and number of tapes
are constants of a private routine, independent of its input and clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

variable {Q Γ : Type*} {m g d : ℕ}

/-- Finite-width symbol encoding with the correct implicit symbol past either end. -/
structure Alphabet (Γ : Type*) (g : ℕ) where
  /-- Blank symbol beyond the visited cells. -/
  blank : Γ
  /-- Injective fixed-width representation. -/
  bits : Γ ↪ (Fin g → Bool)
  /-- Empty bit stacks give the native blank symbol. -/
  blank_bits : bits blank = fun _ => false

/-- A one-hot track encoding with the blank assigned the all-zero word. -/
noncomputable def Alphabet.ofFintype [Fintype Γ] (blank : Γ) : Alphabet Γ (Fintype.card Γ) := by
  classical
  let e := Fintype.equivFin Γ
  let f (x : Γ) (i : Fin (Fintype.card Γ)) := decide (x ≠ blank ∧ e x = i)
  refine ⟨blank, ⟨f, ?_⟩, ?_⟩
  · intro x y h
    by_contra hxy
    by_cases hx : x = blank
    · have hy : y ≠ blank := by rintro rfl; exact hxy hx
      have h' := congrFun h (e y)
      simp [f, hx, hy] at h'
    · have h' := congrFun h (e x)
      have hyx : e y ≠ e x := fun he => hxy (e.injective he).symm
      simp [f, hx, hyx] at h'
  · funext i; simp [f]

/-- Decode a symbol in the fixed control, treating an unused bit pattern as blank. -/
noncomputable def Alphabet.read (a : Alphabet Γ g) (b : Fin g → Bool) : Γ :=
  open Classical in if h : ∃ x, a.bits x = b then h.choose else a.blank

/-- The decoded head of an encoded tape has exactly the original symbol. -/
theorem Alphabet.read_bits (a : Alphabet Γ g) (x : Γ) : a.read (a.bits x) = x := by
  unfold Alphabet.read
  split
  · rename_i h; exact a.bits.injective h.choose_spec
  · rename_i h; exact (h ⟨x, rfl⟩).elim

/-- Ordinary two-sided tape with an arbitrary symbol type. -/
structure SymbolTape (Γ : Type*) where
  /-- Nearest left neighbor first. -/
  left : List Γ
  /-- The scanned symbol. -/
  head : Γ
  /-- Nearest right neighbor first. -/
  right : List Γ

/-- Simultaneous write and stay/left/right transition at a native tape. -/
def SymbolTape.move (t : SymbolTape Γ) (blank write : Γ) : Option Bool → SymbolTape Γ
  | none => { t with head := write }
  | some false => ⟨t.left.tail, t.left.head?.getD blank, write :: t.right⟩
  | some true => ⟨write :: t.left, t.right.head?.getD blank, t.right.tail⟩

/-- One bit plane of a symbol tape. -/
def SymbolTape.track (t : SymbolTape Γ) (a : Alphabet Γ g) (j : Fin g) : Track :=
  ⟨t.left.map (fun x => a.bits x j), a.bits t.head j, t.right.map (fun x => a.bits x j)⟩

/-- Each synchronized bit-track move implements the exact symbol-tape move, including
when the first step enters previously unvisited blank cells. -/
theorem SymbolTape.track_move (t : SymbolTape Γ) (a : Alphabet Γ g) (j : Fin g)
    (write : Γ) (dir : Option Bool) :
    (t.move a.blank write dir).track a j = (t.track a j).move (a.bits write j) dir := by
  rcases t with ⟨l, x, r⟩
  cases dir with
  | none => rfl
  | some dir =>
    cases dir <;> cases l <;> cases r <;> simp [SymbolTape.move, SymbolTape.track, Track.move, a.blank_bits]

/-- A finite native transition on `m` symbol tapes. -/
structure TapeCommand (Q Γ : Type*) (m : ℕ) where
  /-- Next machine state. -/
  next : Q
  /-- Symbols written in parallel. -/
  write : Fin m → Γ
  /-- Directions assigned to the tapes. -/
  direction : Fin m → Option Bool

/-- One native simultaneous multitape step. -/
def TapeCommand.apply (cmd : TapeCommand Q Γ m) (blank : Γ) (ts : Fin m → SymbolTape Γ) :
    Fin m → SymbolTape Γ := fun i => (ts i).move blank (cmd.write i) (cmd.direction i)

/-- Synchronize all bit tracks of each tape while writing its new symbol. -/
def TapeCommand.tracks (c : TapeCommand Q Γ m) (a : Alphabet Γ g) : Command Q (m*g) :=
  ⟨c.next, fun j => a.bits (c.write (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2,
    fun j => c.direction (finProdFinEquiv.symm j).1⟩

/-- Flatten tape and bit coordinates into the interpreter's fixed finite track set. -/
def tracks (a : Alphabet Γ g) (ts : Fin m → SymbolTape Γ) : Fin (m*g) → Track :=
  fun j => (ts (finProdFinEquiv.symm j).1).track a (finProdFinEquiv.symm j).2

/-- Applying the compiled parallel movement commutes with encoding. -/
theorem tracks_apply (a : Alphabet Γ g) (c : TapeCommand Q Γ m) (ts : Fin m → SymbolTape Γ) :
    (c.tracks a).apply (tracks a ts) = tracks a (c.apply a.blank ts) := by
  funext j
  exact (SymbolTape.track_move ..).symm

/-- Native table choices on the entire tuple of scanned symbols. -/
inductive TapeChoice (Q Γ : Type*) (m : ℕ) where
  | halt (accept negative : Bool)
  | one (cmd : TapeCommand Q Γ m)
  | two (low high : TapeCommand Q Γ m)

/-- Fixed finite-state, finite-alphabet multitape transition table. -/
abbrev TapeTable (Q Γ : Type*) (m : ℕ) := Q → (Fin m → Γ) → TapeChoice Q Γ m

/-- The table after compiling symbols into fixed bit tracks. -/
noncomputable def trackTable (a : Alphabet Γ g) (P : TapeTable Q Γ m) : Table Q (m*g) := fun q h =>
  match P q (fun i => a.read (fun j => h (finProdFinEquiv (i,j)))) with
  | .halt accept sign => .halt accept sign
  | .one c => .one (c.tracks a)
  | .two l r => .two (l.tracks a) (r.tracks a)

/-- Signed multiplicity of the finite-alphabet native paths. -/
def tapePaths (P : TapeTable Q Γ m) (blank : Γ) : ℕ → Q → (Fin m → SymbolTape Γ) → ℤ
  | 0, _, _ => 0
  | t+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt accept sign => TeamTape.haltWeight accept sign
    | .one c => tapePaths P blank t c.next (c.apply blank ts)
    | .two l r => tapePaths P blank t l.next (l.apply blank ts) +
        tapePaths P blank t r.next (r.apply blank ts)

/-- The bit-track simulation preserves every signed accepting multiplicity and its clock. -/
theorem track_paths (a : Alphabet Γ g) (P : TapeTable Q Γ m) (fuel : ℕ)
    (q : Q) (ts : Fin m → SymbolTape Γ) :
    paths (trackTable a P) fuel q (tracks a ts) = tapePaths P a.blank fuel q ts := by
  induction fuel generalizing q ts with
  | zero => rfl
  | succ n ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [paths, tapePaths]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change paths (trackTable a P) n c.next ((c.tracks a).apply (tracks a ts)) = _
      rw [tracks_apply, ih]
    | two l r =>
      change paths (trackTable a P) n l.next ((l.tracks a).apply (tracks a ts)) +
        paths (trackTable a P) n r.next ((r.tracks a).apply (tracks a ts)) = _
      rw [tracks_apply, tracks_apply, ih, ih]

/-- Arbitrary binary input is placed on the selected tape, with its first cell scanned.
All other tapes start blank. -/
def input (blank : Γ) (digit : Bool → Γ) (inputTape : Fin m) (bs : List Bool) : Fin m → SymbolTape Γ :=
  fun i => if i = inputTape then ⟨[], (bs.map digit).head?.getD blank, (bs.map digit).tail⟩
    else ⟨[], blank, []⟩

/-- Total number of occupied unbounded bit-stack cells. -/
def cells (t : Fin d → Track) : ℕ := ∑ j, ((t j).left.length + (t j).right.length)

/-- The total length of all private bit stacks is exactly the occupied-cell count. -/
theorem bank_cells (t : Fin d → Track) : (∑ i : Port d, (bank t i).length) = cells t := by
  rw [Fintype.sum_prod_type]
  simp [cells, bank, Nat.add_comm]

/-- One native transition adds at most one occupied cell on each track. -/
theorem cells_apply_le (c : Command Q d) (t : Fin d → Track) : cells (c.apply t) ≤ cells t + d := by
  calc
    _ ≤ ∑ j, (((t j).left.length + (t j).right.length) + 1) := by
      apply Finset.sum_le_sum
      intro j _
      cases h : c.direction j with
      | none => simp [Command.apply, h, Track.move]
      | some dir =>
        cases dir <;> simp [Command.apply, h, Track.move] <;> omega
    _ = _ := by simp [cells, Finset.sum_add_distrib]

/-- The binary input occupies at most its length times the fixed symbol width. -/
theorem input_cells_le (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    cells (tracks a (input a.blank digit i bs)) ≤ bs.length * g := by
  unfold cells tracks
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun z : Fin m × Fin g =>
    ((input a.blank digit i bs z.1).track a z.2).left.length +
      ((input a.blank digit i bs z.1).track a z.2).right.length) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j : Fin m, ∑ _ : Fin g, if j = i then bs.length else 0 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      by_cases he : j = i <;> simp [input, SymbolTape.track, he]
    _ = _ := by simp [Nat.mul_comm]

end TeamPrivateTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateInput.lean
section

/-! # Loading a binary string onto the input tape of a private machine

The first pop supplies the scanned symbol. The loader reverses the remaining bits onto
scratch, then pops them in reverse order and pushes each digit onto the input tape's right
bit stacks. The two passes restore the original order and empty the scratch stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateInput

open VPVNP.RAMTape TeamPrivateTape

variable {g m : ℕ} {Γ R : Type*}

/-- Ports touched by the input loader. Each lane is one right-neighbor stack. -/
inductive Port (g : ℕ)
  /-- Unconsumed binary input, first bit at the top. -/
  | raw
  /-- Holds the reversed tail while the loader fills the output lanes. -/
  | scratch
  /-- Right-neighbor bits of one symbol track of the selected input tape. -/
  | lane (j : Fin g)
  deriving DecidableEq, Fintype

/-- The first digit, the digit being distributed, and the bounded lane cursor are finite. -/
inductive State (g : ℕ)
  /-- Pop the initial scanned digit, including the empty-input case. -/
  | start
  /-- Read the next bit of the tail. -/
  | reverse (head : Option Bool)
  /-- Save one tail bit on the reversal stack. -/
  | stash (head : Option Bool) (b : Bool)
  /-- Read the next bit from the reversed tail. -/
  | take (head : Option Bool)
  /-- Push the encoded digit onto the remaining symbol tracks. -/
  | spread (head : Option Bool) (b : Bool) (j : Fin (g+1))
  /-- Return the original first digit to the simulator. -/
  | done (head : Option Bool)
  deriving Fintype

/-- Fixed elementary instructions for any binary-to-symbol encoding. -/
def code (enc : Bool → Fin g → Bool) : StackCode (Port g) (State g)
  | .start => .pop .raw .reverse
  | .reverse h => .pop .raw fun b => b.elim (.take h) (.stash h)
  | .stash h b => .push .scratch b (.reverse h)
  | .take h => .pop .scratch fun b => b.elim (.done h) (fun x => .spread h x 0)
  | .spread h b j => if hj : j.val < g then
      .push (.lane ⟨j.val, hj⟩) (enc b ⟨j.val, hj⟩) (.spread h b (⟨j.val, hj⟩ : Fin g).succ)
    else .goto (.take h)
  | .done _ => .halt false

/-- Raw stack, reversal scratch, and the right neighbors in each bit plane. -/
def store (raw scratch : List Bool) (lanes : Fin g → List Bool) : Stacks (Port g)
  | .raw => raw
  | .scratch => scratch
  | .lane j => lanes j

private theorem setRaw (x y : List Bool) (z : Fin g → List Bool) (w : List Bool) :
    Function.update (store x y z) .raw w = store w y z := by
  funext j; cases j <;> simp [store]

private theorem setScratch (x y : List Bool) (z : Fin g → List Bool) (w : List Bool) :
    Function.update (store x y z) .scratch w = store x w z := by
  funext j; cases j <;> simp [store]

private theorem setLane (x y : List Bool) (z : Fin g → List Bool) (i : Fin g) (w : List Bool) :
    Function.update (store x y z) (.lane i) w = store x y (Function.update z i w) := by
  funext j
  cases j with
  | raw | scratch => simp [store]
  | lane j => by_cases he : j = i <;> simp [store, he]

variable (enc : Bool → Fin g → Bool) (h : Option Bool)

private theorem reverse_run (xs acc : List Bool) (z : Fin g → List Bool) :
    StackRuns (code enc) (2*xs.length+1) (.reverse h) (store xs acc z)
      (.take h) (store [] (xs.reverse ++ acc) z) := by
  induction xs generalizing acc with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, Option.elim_none, List.tail_nil, List.reverse_nil,
      List.nil_append, setRaw]
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*xs.length+2+1 = (2*xs.length+1)+1+1 by omega]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_cons, Option.elim_some, List.tail_cons, setRaw]
    refine .cons (.push rfl) ?_
    simpa only [store, setScratch, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (b :: acc)

private def filledLanes (b : Bool) (z : Fin g → List Bool) (n : ℕ) (j : Fin g) : List Bool :=
  if j.val < n then enc b j :: z j else z j

private theorem spread_run (b : Bool) (scratch : List Bool) (z : Fin g → List Bool)
    (n : ℕ) (i : Fin (g+1)) (hn : i.val + n = g) :
    StackRuns (code enc) (n+1) (.spread h b i) (store [] scratch (filledLanes enc b z i.val))
      (.take h) (store [] scratch (fun j => enc b j :: z j)) := by
  induction n generalizing i with
  | zero =>
    have hi : i.val = g := by omega
    have hz : filledLanes enc b z i.val = fun j => enc b j :: z j := by
      funext j; simp [filledLanes, hi, j.isLt]
    rw [hz]
    exact .cons (.goto (by simp [code, hi])) (.nil ..)
  | succ n ih =>
    let j : Fin g := ⟨i.val, by omega⟩
    have hc : code enc (.spread h b i) = .push (.lane j) (enc b j) (.spread h b j.succ) := by
      simp [code, j.isLt, j]
    have hz : Function.update (filledLanes enc b z i.val) j (enc b j :: filledLanes enc b z i.val j) =
        filledLanes enc b z j.succ.val := by
      funext l
      by_cases hl : l = j
      · subst l; simp [filledLanes, j]
      · have hd : l.val ≠ i.val := fun he => hl (Fin.ext he)
        have he : l.val < i.val+1 ↔ l.val < i.val := by omega
        simp [filledLanes, hl, j, he]
    refine .cons (.push hc) ?_
    rw [setLane]
    simp only [store]
    rw [hz]
    exact ih j.succ (by dsimp [j]; omega)

private theorem take_run (xs : List Bool) (z : Fin g → List Bool) :
    StackRuns (code enc) ((g+2)*xs.length+1) (.take h) (store [] xs z)
      (.done h) (store [] [] (fun j => (xs.map (fun b => enc b j)).reverse ++ z j)) := by
  induction xs generalizing z with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, List.tail_nil, Option.elim_none, setScratch,
      List.map_nil, List.reverse_nil, List.nil_append]
    exact .nil ..
  | cons b xs ih =>
    have hs := spread_run enc h b xs z g 0 (by simp)
    have hz : filledLanes enc b z 0 = z := by funext j; simp [filledLanes]
    rw [Fin.val_zero, hz] at hs
    have hr := hs.trans (ih (fun j => enc b j :: z j))
    rw [List.length_cons, Nat.mul_succ, show (g+2)*xs.length+(g+2)+1 =
      (g+1 + ((g+2)*xs.length+1))+1 by omega]
    refine .cons (.pop rfl) ?_
    simpa only [store, List.head?_cons, List.tail_cons, Option.elim_some, setScratch,
      List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using hr

/-- Exact loading time, valid also for an empty input or zero symbol tracks. -/
def steps (g : ℕ) (bs : List Bool) : ℕ := (g+4)*bs.tail.length+3

/-- The first bit is retained in control and all remaining bits occur in their original order
in every lane. Both unbounded auxiliary stacks are empty on return. -/
theorem runs (bs : List Bool) :
    StackRuns (code enc) (steps g bs) .start (store bs [] (fun _ => []))
      (.done bs.head?) (store [] [] (fun j => bs.tail.map (fun b => enc b j))) := by
  have r := reverse_run enc bs.head? bs.tail [] (fun _ => [])
  have t := take_run enc bs.head? bs.tail.reverse (fun _ => [])
  simp only [List.append_nil, List.length_reverse, List.map_reverse, List.reverse_reverse] at r t
  have he : steps g bs = ((2*bs.tail.length+1)+((g+2)*bs.tail.length+1))+1 := by
    unfold steps; ring
  rw [he]
  refine .cons (.pop rfl) ?_
  simpa only [store, setRaw] using r.trans t

/-- Raw and scratch stacks alongside the full bank of native tape bit tracks. -/
abbrev NativePort (m g : ℕ) := Bool ⊕ TeamPrivateTape.Port (m*g)

/-- Install the loader's output lanes as the selected tape's right-neighbor stacks. -/
def ports (i : Fin m) : Port g → NativePort m g
  | .raw => .inl false
  | .scratch => .inl true
  | .lane j => .inr (finProdFinEquiv (i,j), true)

/-- Every stack used by the loader has a distinct physical port. -/
theorem ports_injective (i : Fin m) : Function.Injective (ports (g := g) i) := by
  intro p q h
  cases p <;> cases q <;> simp_all [ports]

/-- Before loading, only the raw binary input port is occupied. -/
def initial (bs : List Bool) : Stacks (NativePort m g) :=
  Sum.elim (fun b => if b then [] else bs) (fun _ => [])

/-- The native simulator sees its prescribed tape bank, with both loader auxiliaries empty. -/
def loaded (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    Stacks (NativePort m g) := Sum.elim (fun _ => []) (bank (tracks a (input a.blank digit i bs)))

/-- Fixed lookup of the initial scanned bits from the first pop of the input stack. -/
def headBits (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (b : Option Bool) :
    Fin (m*g) → Bool := fun j =>
  let p := finProdFinEquiv.symm j
  if p.1 = i then a.bits ((b.map digit).getD a.blank) p.2 else false

/-- Initial head bits agree with the native tape input, including its empty case. -/
theorem headBits_eq (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    headBits a digit i bs.head? = heads (tracks a (input a.blank digit i bs)) := by
  funext j
  obtain ⟨⟨t, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  by_cases he : t = i <;>
    simp [headBits, heads, tracks, input, SymbolTape.track, he, a.blank_bits, List.head?_map]

/-- Replace the return for each possible first pop by the caller's simulator entry for
the corresponding native tuple of scanned bits. -/
def withHead (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (label : State g → R)
    (entry : (Fin (m*g) → Bool) → R) : State g → R
  | .done h => entry (headBits a digit i h)
  | q => label q

private theorem loaded_at (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (j : Port g) :
    loaded a digit i bs (ports i j) =
      store [] [] (fun k => bs.tail.map (fun b => a.bits (digit b) k)) j := by
  cases j with
  | raw | scratch => rfl
  | lane k =>
    cases bs <;> simp [loaded, ports, store, bank, tracks, input, SymbolTape.track, List.map_map,
      Function.comp_def]

private theorem loaded_outside (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (p : NativePort m g) (hp : ∀ j, ports i j ≠ p) :
    loaded a digit i bs p = initial bs p := by
  rcases p with (b | ⟨k, side⟩)
  · cases b
    · exact (hp .raw rfl).elim
    · rfl
  · obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    by_cases ht : t = i
    · subst t
      cases side
      · simp [loaded, initial, bank, tracks, input, SymbolTape.track]
      · exact (hp (.lane j) rfl).elim
    · cases side <;> simp [loaded, initial, bank, tracks, input, SymbolTape.track, ht]

/-- Link the loader to an arbitrary native simulator entry. On every raw binary string its
deterministic run prepares exactly the native input tapes and scanned bits in linear time. -/
theorem native_runs (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (target : StackCode (NativePort m g) R) (label : State g → R)
    (entry : (Fin (m*g) → Bool) → R)
    (rows : ∀ q, ((code (fun b => a.bits (digit b))) q).returns = false →
      target (withHead a digit i label entry q) =
        ((code (fun b => a.bits (digit b))) q).rename (ports i) (withHead a digit i label entry)) :
    StackRuns target (steps g bs) (label .start) (initial bs)
      (entry (heads (tracks a (input a.blank digit i bs)))) (loaded a digit i bs) := by
  have r := (runs (fun b => a.bits (digit b)) bs).lift (ports i) (ports_injective i)
    (withHead a digit i label entry) (initial bs) rows
  have hin (p : Port g) : initial bs (ports i p) = store bs [] (fun _ => []) p := by
    cases p <;> rfl
  rw [installStacks_eq (ports_injective i) _ _ hin, installStacks_frame (ports_injective i)
    (loaded_at a digit i bs) (loaded_outside a digit i bs)] at r
  simpa only [withHead, headBits_eq] using r

end TeamPrivateInput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamGuard.lean
section

/-! # A total signed validator with a unary stack clock

A timeout rejects canonically before the next instruction. One stack holds one bit per
remaining instruction. All other stacks and all genuine nondeterministic choices agree with
the original machine. The stopping bound applies on arbitrary stack contents and controls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuard

open VPVNP.RAMTape TeamStack VPVNP.UniversalMachine StackCompiler

variable {K L Q R : Type*} [DecidableEq K] [DecidableEq L]

/-- Signed counts are preserved by relabeling the registers and finite control. -/
theorem paths_lift {src : StackCode K Q} {target : StackCode L R} {neg : Q → Bool} {neg' : R → Bool}
    (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hs : ∀ q, neg' (labels q) = neg q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    TeamStack.paths target neg' t (labels q) (installStacks ports base s) = TeamStack.paths src neg t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [TeamStack.paths, hc, TeamStack.paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hs]

/-- Deterministic preparatory steps preserve the entire signed count at the remaining clock. -/
theorem runs_paths {src : StackCode K Q} {t q s q' s'} (run : StackRuns src t q s q' s')
    (neg : Q → Bool) (fuel : ℕ) :
    TeamStack.paths src neg (fuel+t) q s = TeamStack.paths src neg fuel q' s' := by
  induction run with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [TeamStack.paths]

/-- Signed version of the named-port compiler, with the program's literal prefix on input. -/
theorem prefix_named [Fintype K] [Fintype Q] (input : K) (code : StackCode K Q)
    (neg : Q → Bool) (start : Q) (payload : Word) (T : ℕ) :
    let P := machine (labeledCode input code) neg start
    let raw := programPrefix P ++ payload
    StopsWithin code T start (labeledInput input raw) →
    T * (6 * (raw.length + (Fintype.card K+1) + T) + 4) ≤ raw.length^100 →
    signedCount raw.get = TeamStack.paths code neg T start (labeledInput input raw) := by
  intro P raw stops clock
  have h := (stopsWithin_lift (target := labeledCode input code) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) T start _).2 stops
  have hp := paths_lift (target := labeledCode input code) (neg := neg) (neg' := neg) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) (fun _ => rfl) T start (labeledInput input raw)
  rw [installedInput] at h hp
  exact (prefix_value (labeledCode input code) neg start payload T h clock).trans hp

/-- Before each instruction, a fresh state pops a single tick from the budget. -/
inductive Phase (Q : Type*) where
  | check (q : Q)
  | execute (q : Q)
  | timeout
  deriving Fintype

/-- The validator can only access its own ports, independently of the dedicated fuel stack. -/
def code (src : StackCode K Q) : StackCode (K ⊕ Unit) (Phase Q)
  | .check q => .pop (.inr ()) fun b => if b.isSome then .execute q else .timeout
  | .execute q => (src q).rename Sum.inl Phase.check
  | .timeout => .halt false

/-- Timeouts and clock checks have zero sign bit. -/
def negative (neg : Q → Bool) : Phase Q → Bool
  | .execute q => neg q
  | _ => false

/-- The clock stack is disjoint from the original data, including the input. -/
def bank (s : Stacks K) (fuel : ℕ) : Stacks (K ⊕ Unit) :=
  Sum.elim s fun _ => List.replicate fuel true

private theorem consume (s : Stacks K) (t : ℕ) :
    Function.update (bank s (t+1)) (.inr ()) ((bank s (t+1) (.inr ())).tail) = bank s t := by
  funext i
  cases i with
  | inl => simp [bank]
  | inr u => cases u; simp [bank, List.replicate_succ]

omit [DecidableEq K] in
@[simp] private theorem bank_inl (s : Stacks K) (t : ℕ) (k : K) : bank s t (.inl k) = s k := rfl

private theorem modify (s : Stacks K) (t : ℕ) (k : K) (v : List Bool) :
    Function.update (bank s t) (.inl k) v = bank (Function.update s k v) t := by
  funext i
  cases i with
  | inl j => by_cases h : j = k <;> simp [bank, h]
  | inr u => simp [bank]

/-- On every initial bank, malformed or otherwise, the guarded validator stops and returns
precisely the signed path sum of its source at the fuel limit. -/
theorem executes (src : StackCode K Q) (neg : Q → Bool) (q : Q) (s : Stacks K) (fuel : ℕ) :
    StopsWithin (code src) (2*fuel+2) (.check q) (bank s fuel) ∧
    TeamStack.paths (code src) (negative neg) (2*fuel+2) (.check q) (bank s fuel) =
      TeamStack.paths src neg fuel q s := by
  induction fuel generalizing q s with
  | zero => simp [StopsWithin, TeamStack.paths, code, bank, TeamTape.haltWeight]
  | succ t ih =>
    rw [show 2*(t+1)+2 = ((2*t+2)+1)+1 by omega]
    generalize he : 2*t+2 = left at ih ⊢
    have hp : (bank s (t+1) (.inr ())).head?.isSome = true := by simp [bank, List.replicate_succ]
    simp only [StopsWithin, code, hp, ↓reduceIte, consume, TeamStack.paths]
    cases h : src q with
    | push k b r => simpa only [StackOp.rename, bank_inl, modify] using ih r (Function.update s k (b :: s k))
    | pop k f => simpa only [StackOp.rename, Function.comp_apply, bank_inl, modify] using ih (f (s k).head?) (Function.update s k (s k).tail)
    | goto r => exact ih r s
    | choose l r => exact ⟨⟨(ih l s).1, (ih r s).1⟩, congrArg₂ (· + ·) (ih l s).2 (ih r s).2⟩
    | halt b => simp [negative]

end TeamGuard

end BorderVNP
end Computability
end OAI

end
