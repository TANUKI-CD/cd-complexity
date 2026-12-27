-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import Mathlib.Tactic.FinCases
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Logic.Function.Basic

-- OAI/Computability/BorderVNP/TeamProbeStage.lean
section

/-! # Staging and appending one physical half of a team memory probe -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM RAMTape RAMSerialization

/-- The four words carried by a logical memory probe. -/
inductive Operand where
  | address | tick | before | after
  deriving DecidableEq

instance : Fintype Operand where
  elems := {.address, .tick, .before, .after}
  complete k := by cases k <;> decide

/-- Original inputs, widened copies, the record buffer and a scratch port. -/
inductive Port where
  | operand (k : Operand)
  | lifted (k : Operand)
  | buffer (p : RecordBuffer.Port)
  | temp
  deriving DecidableEq, Fintype

/-- A single read or write half of the probe in the sorting word format. -/
def half {W : ℕ} (z : Operand → Word W) (phase : Bool) : WordRecord W :=
  ⟨if phase then .write else .read, z .address, if phase then z .after else z .before,
   z .tick, Fin.ofNat (2^W) (2*(z .address).val+phase.toNat)⟩

/-- The staged fields have bounded widths, and the widened operands remain available. -/
structure Ready {W : ℕ} (hw : 2 ≤ W) (H : ℕ) (z : Operand → Word W)
    (rs : List (WordRecord W)) (s : Stacks Port) : Prop where
  lifted : ∀ k, s (.lifted k) = BurstRAM.wordBits (z k)
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ W

private def source (phase : Bool) : Fin 5 → Operand :=
  ![.address, .address, if phase then .after else .before, .tick, .address]

private def operation (phase : Bool) : Fin 5 → TeamTapeInputEmit.Op :=
  ![.literal (if phase then 3 else 2), .copy, .copy, .copy, .double phase]

private def ports (k : Operand) : TeamTapeInputEmit.Port → Port
  | .bits => .temp
  | .cursor => .lifted k
  | .buffer p => .buffer p

private theorem ports_inj (k : Operand) : Function.Injective (ports k) := by
  intro a b he
  cases a <;> cases b <;> simp_all [ports]

variable {W H : ℕ} {hw : 2 ≤ W} {z : Operand → Word W}
variable {rs : List (WordRecord W)} {s : Stacks Port} {phase : Bool}

private theorem field_value (ha : 2*(z .address).val+phase.toNat < 2^W) (j : Fin 5) :
    Fin.ofNat (2^W) ((operation phase j).eval (z (source phase j)).val) =
      (recordFormat hw).words (some (half z phase)) j := by
  have small : 4 ≤ 2^W := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have hz (k : Operand) : (z k).val < 2^W := (z k).isLt
  have haddr : (z .address).val < 2^W := by omega
  fin_cases j <;> cases phase <;> apply Fin.ext <;>
    first | rfl | (change (_ % (2^W)) = _; simp [operation, source, TeamTapeInputEmit.Op.eval,
      half, recordFormat, Nat.mod_eq_of_lt (show 2 < 2^W by omega),
      Nat.mod_eq_of_lt (show 3 < 2^W by omega)]; first | rfl | exact Nat.mod_eq_of_lt haddr | exact Nat.mod_eq_of_lt (hz _))

private def load (phase : Bool) (j : Fin 5) : FiniteRoutine Port :=
  (TeamTapeInputEmit.load (.stage j) (operation phase j)).onPorts (ports (source phase j))

private theorem load_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (j : Fin 5) :
    (load phase j).Runs ((s (.buffer (.field j))).length+7*W+3) s
      (Function.update s (.buffer (.field j)) (BurstRAM.wordBits ((recordFormat hw).words (some (half z phase)) j))) := by
  let p := ports (source phase j)
  have h := TeamTapeInputEmit.load_runs (.stage j) (operation phase j) (s ∘ p)
    (z (source phase j)) (ready.lifted _) ready.buffer.scratch ready.buffer.output
  simp only [TeamTapeInputEmit.Move.dst] at h
  rw [field_value (hw := hw) ha j] at h
  apply FiniteRoutine.runs_onPorts_framed _ (ports_inj _) h (fun _ => rfl)
  · intro k
    cases k with
    | bits | cursor => simp [ports, p]
    | buffer i =>
      by_cases hi : i = .field j <;> simp [ports, p, hi]
  · intro k hk
    exact Function.update_of_ne (Ne.symm (hk (.buffer (.field j)))) ..

private theorem updateField (ready : Ready hw H z rs s) (j : Fin 5) (v : Word W) :
    Ready hw H z rs (Function.update s (.buffer (.field j)) (BurstRAM.wordBits v)) := by
  refine ⟨fun k => by simpa using ready.lifted k, ?_, ?_⟩
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ready.buffer
    exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6⟩
  · intro i
    by_cases hij : i = j
    · subst i; simp
    · simpa [hij] using ready.fields i

private def stage (phase : Bool) : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (load phase j).followedBy (stage phase js)

private theorem stage_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (js : List (Fin 5)) :
    ∃ t out, t ≤ js.length*(8*W+3)+1 ∧ (stage phase js).Runs t s out ∧
      Ready hw H z rs out ∧ (∀ k, out (.operand k) = s (.operand k)) ∧ out .temp = s .temp ∧
      ∀ j, out (.buffer (.field j)) =
        if j ∈ js then BurstRAM.wordBits ((recordFormat hw).words (some (half z phase)) j)
        else s (.buffer (.field j)) := by
  induction js generalizing s with
  | nil => exact ⟨1,s,by simp,Routine.runs_ret s,ready,fun _ => rfl,rfl,by simp⟩
  | cons j js ih =>
    let v := (recordFormat hw).words (some (half z phase)) j
    let mid := Function.update s (.buffer (.field j)) (BurstRAM.wordBits v)
    obtain ⟨t,out,ht,hr,hs,hk,htmp,hf⟩ := ih (s := mid) (updateField ready j v)
    refine ⟨_,out,?_,(load_runs ready ha j).followedBy hr, hs,
      fun k => by simpa [mid] using hk k, by simpa [mid] using htmp, ?_⟩
    · rw [List.length_cons, Nat.succ_mul js.length (8*W+3)]; have := ready.fields j; omega
    · intro i
      rw [hf]
      by_cases hi : i ∈ js <;> by_cases hj : i = j <;> simp_all [mid, v]

/-- Stage the five fields of one probe half and append their serialized slot. -/
def emitHalf (phase : Bool) : FiniteRoutine Port :=
  (stage phase (List.finRange 5)).followedBy (RecordBuffer.appendRecord.onPorts Port.buffer)

/-- Emitting a physical probe half uses one free slot and preserves the input operands
and scratch port. The tick and phase ordinal are the ones used by the physical sorter. -/
theorem emitHalf_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (free : rs.length < 4*H) :
    ∃ t out, t ≤ 65*W+28 ∧ (emitHalf phase).Runs t s out ∧
      Ready hw H z (rs ++ [half z phase]) out ∧
      (∀ k, out (.operand k) = s (.operand k)) ∧ out .temp = s .temp := by
  obtain ⟨t,mid,ht,hr,hm,hk,htmp,hfields⟩ := stage_runs ready ha (List.finRange 5)
  let r := half z phase
  have hf (j : Fin 5) : mid (.buffer (.field j)) = BurstRAM.wordBits ((recordFormat hw).words (some r) j) :=
    by simpa only [List.mem_finRange, ite_true] using hfields j
  obtain ⟨em, holds⟩ := hm.buffer.emit free r hf
  let small := RecordBuffer.emitted (mid ∘ Port.buffer) (List.replicate (4*H-(rs.length+1)) true)
    (List.ofFn ((recordFormat hw).encode (some r)))
  let out := installStacks Port.buffer mid small
  have hu (k : RecordBuffer.Port) : out (.buffer k) = small k :=
    installStacks_at (fun _ _ he => Port.buffer.inj he) ..
  have ho {k : Port} (hk' : ∀ p, Port.buffer p ≠ k) : out k = mid k := installStacks_outside _ _ hk'
  have he : (RecordBuffer.appendRecord.onPorts Port.buffer).Runs (25*W+12) mid out :=
    RecordBuffer.appendRecord.runs_onPorts_framed (fun _ _ hh => Port.buffer.inj hh) em
      (fun _ => rfl) hu (fun _ h => ho h)
  refine ⟨_,out,?_,hr.followedBy he,?_,fun k => (ho (by simp)).trans (hk k), (ho (by simp)).trans htmp⟩
  · rw [List.length_finRange] at ht; omega
  · refine ⟨fun k => (ho (by simp)).trans (hm.lifted k), ?_, ?_⟩
    · have eq : out ∘ Port.buffer = small := funext hu
      rw [eq]; exact holds
    · intro j
      rw [hu]
      simpa [small, RecordBuffer.emitted] using hm.fields j

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCells.lean
section

/-! # Contracting site boxes on a public grid

Proposition 7.2 retains every connection inside one cell in its private box. The only cable
records visible at other cells are the original edges joining distinct cells. This construction
realizes that operation for arbitrary bit widths and over any commutative semiring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell)
variable (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Cross-cell cables have both of their ends in the public directory. -/
abbrev CrossingEdge := {e : N.Edge // cell (N.src e) ≠ cell (N.dst e)}

/-- A private cable lives in exactly one local box. -/
abbrev InsideEdge (c : Cell) := {e : N.Edge // cell (N.src e) = c ∧ cell (N.dst e) = c}

/-- Replace the fine sites by their cells, leaving just cross-cell cables exposed. -/
abbrev cellNetwork : Network D P bits where
  Site := Cell
  Edge := N.CrossingEdge cell
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := cell (N.src e.val)
  dst e := cell (N.dst e.val)
  width e := N.width e.val
  attach p := cell (N.attach p)
  position c := (position c).val
  in_ball c := (position c).property

/-- The bit assignments private to a particular cell. -/
abbrev InsideAssignment (c : Cell) := ∀ e : N.InsideEdge cell c, Fin (N.width e.val) → Bool

omit [Fintype Cell] [DecidableEq Cell] in
private theorem bothEnds {v : N.Site} {e : N.Edge} (c : Cell) (hv : cell v = c)
    (he : N.src e = v ∨ N.dst e = v) (same : cell (N.src e) = cell (N.dst e)) :
    cell (N.src e) = c ∧ cell (N.dst e) = c := by
  cases he with
  | inl h => exact ⟨h ▸ hv, same.symm.trans (h ▸ hv)⟩
  | inr h => exact ⟨same.trans (h ▸ hv), h ▸ hv⟩

variable {R : Type*} [CommSemiring R]

/-- Inside a cell, sum all its private cable words once and read all exposed words at their
public endpoints. Only the tables of the fine vertices lying in this cell are used. -/
noncomputable def cellTables (table : N.Tables R) : (N.cellNetwork cell position).Tables R :=
  fun c boundary x =>
    ∑ localBits : N.InsideAssignment cell c,
    ∏ v : {v : N.Site // cell v = c},
      table v.val (fun e =>
        if same : cell (N.src e.val) = cell (N.dst e.val) then
          localBits ⟨e.val, N.bothEnds cell c v.property e.property same⟩
        else
          boundary ⟨⟨e.val, same⟩, by
            rcases e.property with h | h
            · exact Or.inl ((congrArg cell h).trans v.property)
            · exact Or.inr ((congrArg cell h).trans v.property)⟩)
        (fun p => x ⟨p.val, (congrArg cell p.property).trans v.property⟩)

/-- Assignments on the wires that remain exposed in the cell network. -/
abbrev CrossingAssignment := ∀ e : N.CrossingEdge cell, Fin (N.width e.val) → Bool

/-- Splitting all cable assignments into the public cables and the private cables of each
cell is a bijection, including loops and zero-width cables. -/
noncomputable def cellAssignmentEquiv :
    N.Assignment ≃ N.CrossingAssignment cell × (∀ c, N.InsideAssignment cell c) where
  toFun a := (fun e => a e.val, fun _ e => a e.val)
  invFun pair e :=
    if h : cell (N.src e) = cell (N.dst e) then pair.2 _ ⟨e, rfl, h.symm⟩ else pair.1 ⟨e,h⟩
  left_inv a := by
    funext e
    dsimp only
    split <;> rfl
  right_inv pair := by
    apply Prod.ext
    · funext e; simp only [dite_eq_right e.property]
    · funext c e
      have he := e.property.1.trans e.property.2.symm
      dsimp only
      rw [dite_eq_left he]
      obtain ⟨e, hsrc, hdst⟩ := e
      subst c
      rfl

private theorem univ_same {α : Type*} (f g : Fintype α) :
    @Finset.univ α f = @Finset.univ α g := congrArg (@Finset.univ α) (Subsingleton.elim f g)

omit [Fintype Cell] [DecidableEq Cell] in
private theorem read_private_eq (localBits : ∀ c, N.InsideAssignment cell c)
    (edge : N.Edge) {c d : Cell} (h : c = d)
    (hc : cell (N.src edge) = c ∧ cell (N.dst edge) = c)
    (hd : cell (N.src edge) = d ∧ cell (N.dst edge) = d) :
    localBits c ⟨edge, hc⟩ = localBits d ⟨edge, hd⟩ := by subst d; rfl

set_option maxHeartbeats 1000000 in
/-- Grouping the actual local tensors by cells leaves the entire contraction equal for each
setting of its external ports, including when the entries are polynomials in parameters. -/
theorem value_cellNetwork (table : N.Tables R) (x : Ports bits) :
    (N.cellNetwork cell position).value (N.cellTables cell position table) x = N.value table x := by
  classical
  symm
  let e := N.cellAssignmentEquiv cell
  let block (pair : N.CrossingAssignment cell × (∀ c, N.InsideAssignment cell c)) :=
    ∏ c : Cell, ∏ v : {v : N.Site // cell v = c}, N.read table (e.symm pair) x v.val
  calc
    _ = ∑ pair, block pair := by
      apply Fintype.sum_equiv e
      intro a
      simp only [block, Equiv.symm_apply_apply]
      exact (Fintype.prod_fiberwise cell (fun v => N.read table a x v)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold value
      apply Finset.sum_congr
      · exact univ_same _ _
      intro boundary _
      dsimp only [read, cellTables]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr
      · exact univ_same _ _
      intro localBits _
      apply Finset.prod_congr
      · exact univ_same _ _
      intro c _
      apply Finset.prod_congr
      · exact univ_same _ _
      intro v _
      apply congrArg (fun s => table v.val s (fun p => x p.val))
      funext j
      by_cases hj : cell (N.src j.val) = cell (N.dst j.val)
      · dsimp only [e, cellAssignmentEquiv, Equiv.coe_fn_symm_mk]
        rw [dite_eq_left hj, dite_eq_left hj]
        exact N.read_private_eq cell localBits j.val (N.bothEnds cell c v.property j.property hj).1
          ⟨rfl, hj.symm⟩ (N.bothEnds cell c v.property j.property hj)
      · dsimp only [e, cellAssignmentEquiv, Equiv.coe_fn_symm_mk]
        rw [dite_eq_right hj, dite_eq_right hj]

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCellEntries.lean
section

/-!
# Counting private factors without evaluating boundary parameters

The cell macro rejects a failed Boolean check. A passing assignment records
an exponent for each parameter and a multiplicity for each gadget position.
A zero-valued gadget position is still recorded. Its value is used only
when the aggregate residue matrix entry is read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

/-- A rejected local assignment or two additive counter vectors. Multiplication
combines independently computed records and propagates failure. -/
abbrev Entry (Param Gadget : Type*) :=
  WithZero (Multiplicative ((Param →₀ ℕ) × (Gadget →₀ ℕ)))

variable {Param Gadget E : Type*} [CommSemiring E]

/-- Encode one passing local tally. -/
def passed (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) : Entry Param Gadget :=
  (Multiplicative.ofAdd (μ, δ) : Multiplicative ((Param →₀ ℕ) × (Gadget →₀ ℕ)))

/-- Each used gadget position contributes one to its own counter, even if
the entry at that position is zero in the chosen field. -/
noncomputable def gadget (g : Gadget) : Entry Param Gadget := passed 0 (Finsupp.single g 1)

/-- Entry of the unary polynomial table on its supplied input bit. -/
noncomputable def unary (p : Param) (j : ℕ) (b : Bool) : Entry Param Gadget :=
  if b then passed (Finsupp.single p (2 ^ j)) 0 else 1

/-- Multiply entries after reconstructing the gadget coefficient. No
parameter need have a value in the field at the boundary. -/
noncomputable def interpret (value : Gadget → E) : Entry Param Gadget →*₀ MvPolynomial Param E :=
  WithZero.lift' {
    toFun := fun z => monomial z.toAdd.1 (z.toAdd.2.prod (fun g n => value g ^ n))
    map_one' := by change monomial 0 _ = _; simp
    map_mul' := by
      intro a b
      change monomial (a.toAdd.1 + b.toAdd.1)
        ((a.toAdd.2 + b.toAdd.2).prod (fun g n => value g ^ n)) = _
      rw [monomial_mul_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
        (fun _ _ _ => pow_add ..)] }

/-- Reading a passing tag recovers exactly the reconstructed formal monomial. -/
theorem interpret_passed (value : Gadget → E) (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    interpret value (passed μ δ) = monomial μ (δ.prod fun g n => value g ^ n) := rfl

/-- The tagged version of an original gadget table position. -/
theorem interpret_gadget (value : Gadget → E) (g : Gadget) :
    interpret (Param := Param) value (gadget g) = C (value g) := by
  rw [gadget, interpret_passed]
  simp

/-- The tagged version of an original polynomial unary table. -/
theorem interpret_unary (value : Gadget → E) (p : Param) (j : ℕ) (b : Bool) :
    interpret value (unary p j b) = if b then X p ^ (2 ^ j) else 1 := by
  cases b <;> simp [unary, interpret_passed, X_pow_eq_monomial]

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

/-- Read and multiply all local tagged factors at their actual incidences. -/
noncomputable def assignmentEntry (tags : N.Tables (Entry Param Gadget))
    (inside : N.Assignment) (outside : Ports bits) : Entry Param Gadget :=
  ∏ v, N.read tags inside outside v

/-- The ordinary parameter-ring contraction is the sum of the interpreted
counter records of its complete bit assignments. -/
theorem value_eq_tag_sum (tags : N.Tables (Entry Param Gadget))
    (value : Gadget → E) (outside : Ports bits) :
    N.value (fun v a x => interpret value (tags v a x)) outside =
      ∑ z, interpret value (assignmentEntry N tags z outside) := by
  simp [Network.value, assignmentEntry, Network.read]

/-- Select the passing assignments by their Boolean tests. Rejected
assignments contribute zero, while a recorded scalar that evaluates to
zero still has a passing assignment with its full multiplicities. -/
theorem value_eq_passing_sum (tags : N.Tables (Entry Param Gadget))
    (value : Gadget → E) (outside : Ports bits) :
    N.value (fun v a x => interpret value (tags v a x)) outside =
      ∑ z ∈ Finset.univ.filter (fun z => assignmentEntry N tags z outside ≠ 0),
        interpret value (assignmentEntry N tags z outside) := by
  rw [value_eq_tag_sum]
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro z _ hz
  have hzero : assignmentEntry N tags z outside = 0 := by simpa using hz
  rw [hzero, map_zero]

variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]

/-- The tagged product read by one cell, with local wire variables supplied
once via the split of its private and public edge names. -/
noncomputable def cellEntry (cell : N.Site → Cell) (tags : N.Tables (Entry Param Gadget))
    (exterior : N.CrossingAssignment cell) (interior : ∀ c, N.InsideAssignment cell c)
    (x : Ports bits) (c : Cell) : Entry Param Gadget :=
  ∏ v : {v : N.Site // cell v = c},
    N.read tags ((N.cellAssignmentEquiv cell).symm (exterior, interior)) x v.val

/-- Multiplying the per-cell counter records recovers the complete assignment
record. No bit on an edge internal to one cell is counted in another. -/
theorem prod_cellEntry (cell : N.Site → Cell) (tags : N.Tables (Entry Param Gadget))
    (exterior : N.CrossingAssignment cell) (interior : ∀ c, N.InsideAssignment cell c)
    (x : Ports bits) :
    (∏ c, cellEntry N cell tags exterior interior x c) =
      assignmentEntry N tags ((N.cellAssignmentEquiv cell).symm (exterior, interior)) x := by
  exact Fintype.prod_fiberwise cell _

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGrid.lean
section

/-! # Uniform directed neighbor cables in Proposition 7.2

On each allowed directed neighbor pair a single public cable carries a word of width
`H`. The local tables read the private subwords and pin every unused bit to zero at
both endpoints. Thus the directory and the public cable widths depend only on the host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Q : Type} [Fintype Q] (source target : Q → N.Site) (H : ℕ)

/-- The public directory has one equal-width cable for each directed host channel.
External ports and site positions keep the numbering of the cell network. -/
abbrev uniformGrid : Network D P bits where
  Site := N.Site
  Edge := Q
  finiteSite := N.finiteSite
  finiteEdge := inferInstance
  src := source
  dst := target
  width := fun _ => H
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- A private assignment of fine wires to public channels. Each fine wire uses a
channel with precisely its endpoints, and the full bit load fits on the public cable. -/
structure ChannelPacking where
  /-- Which public cable carries a fine wire. -/
  channel : N.Edge → Q
  /-- The fine source is the initial public endpoint. -/
  src_eq : ∀ e, source (channel e) = N.src e
  /-- The fine target is the terminal public endpoint. -/
  dst_eq : ∀ e, target (channel e) = N.dst e
  /-- A channel can accommodate all its bits, counting every wire at its own width. -/
  load_le : ∀ q, (∑ e : {e : N.Edge // channel e = q}, N.width e.val) ≤ H

variable {N source target H}

namespace ChannelPacking

variable (c : N.ChannelPacking source target H)

private abbrev WireBit := (e : N.Edge) × Fin (N.width e)
private abbrev FiberBit (q : Q) := {p : WireBit (N := N) // c.channel p.1 = q}

private def bitsEquiv (q : Q) : c.FiberBit q ≃
    ((e : {e : N.Edge // c.channel e = q}) × Fin (N.width e.val)) where
  toFun p := ⟨⟨p.val.1, p.property⟩, p.val.2⟩
  invFun p := ⟨⟨p.1.val, p.2⟩, p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def slot (q : Q) : c.FiberBit q ↪ Fin H :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    rw [Fintype.card_congr (c.bitsEquiv q), Fintype.card_sigma]
    simpa using c.load_le q))

/-- Each original bit receives a distinct public address on its own directed channel. -/
noncomputable def address : ((e : N.Edge) × Fin (N.width e)) ↪ Q × Fin H :=
  ((Equiv.sigmaFiberEquiv (fun p : WireBit (N := N) => c.channel p.1)).symm.toEmbedding.trans
    (Function.Embedding.sigmaMap (Function.Embedding.refl Q) c.slot)).trans
      (Equiv.sigmaEquivProd Q (Fin H)).toEmbedding

/-- Fill used addresses from the private assignment, and all other addresses with zero. -/
noncomputable def pack (a : N.Assignment) : (N.uniformGrid source target H).Assignment :=
  fun q i => Function.extend c.address (fun p => a p.1 p.2) (fun _ => false) (q,i)

/-- Read every private wire word at its address on the assigned public cable. -/
noncomputable def unpack (z : (N.uniformGrid source target H).Assignment) : N.Assignment :=
  fun e i => z (c.channel e) (c.address ⟨e,i⟩).2

/-- Packing and then reading a private wire recovers its entire word. -/
theorem unpack_pack (a : N.Assignment) : c.unpack (c.pack a) = a := by
  funext e i
  exact c.address.injective.extend_apply (fun p => a p.1 p.2) (fun _ => false) ⟨e,i⟩

/-- The unused positions of this channel must carry zero. -/
def ZeroPad (q : Q) (word : Fin H → Bool) : Prop :=
  ∀ i, (q,i) ∉ Set.range c.address → word i = false

/-- A padded global assignment is precisely the packed version of its private words. -/
theorem zeroPad_iff (z : (N.uniformGrid source target H).Assignment) :
    (∀ q, c.ZeroPad q (z q)) ↔ z = c.pack (c.unpack z) := by
  constructor
  · intro hz
    funext q i
    by_cases h : (q,i) ∈ Set.range c.address
    · obtain ⟨p, hp⟩ := h
      change Function.uncurry z (q,i) = Function.extend c.address _ _ (q,i)
      rw [← hp, c.address.injective.extend_apply]
      rfl
    · exact (hz q i h).trans (Function.extend_apply' (f := c.address) (fun p => c.unpack z p.1 p.2) (fun _ => false) (q,i) h).symm
  · intro hz q i hi
    rw [show z q i = c.pack (c.unpack z) q i from congrFun (congrFun hz q) i]
    exact Function.extend_apply' (f := c.address) (fun p => c.unpack z p.1 p.2) (fun _ => false) (q,i) hi

variable {R : Type*} [CommSemiring R]

/-- At a cell each incident cable is checked for zero padding. The cell then evaluates
its original table on its incident subwords and its own external ports. -/
noncomputable def tables (table : N.Tables R) : (N.uniformGrid source target H).Tables R :=
  fun v a x =>
    if ∀ q : {q : Q // source q = v ∨ target q = v}, c.ZeroPad q.val (a q) then
      table v (fun e i => a ⟨c.channel e.val,
        e.property.imp ((c.src_eq e.val).trans) ((c.dst_eq e.val).trans)⟩ (c.address ⟨e.val,i⟩).2) x
    else 0

private theorem prod_tables (table : N.Tables R) (z : (N.uniformGrid source target H).Assignment)
    (x : Ports bits) :
    (∏ v, (N.uniformGrid source target H).read (c.tables table) z x v) =
      if ∀ q, c.ZeroPad q (z q) then ∏ v, N.read table (c.unpack z) x v else 0 := by
  classical
  by_cases h : ∀ q, c.ZeroPad q (z q)
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro v _
    exact ite_eq_left (fun q : {q : Q // source q = v ∨ target q = v} => h q.val)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨q,hq⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ (source q))
    exact ite_eq_right (fun hall => hq (hall ⟨q, Or.inl rfl⟩))

/-- Bundling parallel fine wires into one padded cable per allowed directed neighbor
preserves every tensor entry, in particular over any polynomial semiring of private entries. -/
theorem value_uniformGrid (table : N.Tables R) (x : Ports bits) :
    (N.uniformGrid source target H).value (c.tables table) x = N.value table x := by
  classical
  unfold value
  simp_rw [c.prod_tables]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (fun z => ∀ q, c.ZeroPad q (z q)) =
      Finset.univ.image c.pack := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨c.unpack z, ((c.zeroPad_iff z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact (c.zeroPad_iff _).mpr (congrArg c.pack (c.unpack_pack a).symm)
  have inj : Function.Injective c.pack := fun a b hab =>
    (c.unpack_pack a).symm.trans ((congrArg c.unpack hab).trans (c.unpack_pack b))
  rw [himg, Finset.sum_image inj.injOn]
  simp_rw [c.unpack_pack]

end ChannelPacking

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCellSlabs.lean
section

/-! # Compact bit intervals in sparse public row order

The used rows of a cell may have arbitrary public IDs and widths, including zero.
The consecutive intervals in increasing ID order fill a vector of exactly the
sum of their widths. This makes guessing that vector equivalent to guessing
each live wire once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellSlabs

open scoped Classical BigOperators

variable {A : Type*} [Fintype A] (row : A ↪ ℕ) (width : A → ℕ)

/-- Bit address at which a row starts in its owning cell's slab. -/
noncomputable def start (a : A) : ℕ := ∑ t, if row t < row a then width t else 0

private theorem end_eq (a : A) :
    start row width a + width a = ∑ t, if row t ≤ row a then width t else 0 := by
  rw [start, ← show (∑ t : A, if t = a then width t else 0) = width a by simp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t = a
  · subst t
    simp
  · have hn := row.injective.ne h
    rcases lt_or_gt_of_ne hn with hlt | hgt <;> simp [*,lt_asymm,le_of_lt,not_le_of_gt]

/-- The closed upper endpoint of every row fits, even when the row is empty. -/
theorem end_le_capacity (a : A) : start row width a + width a ≤ ∑ t, width t := by
  rw [end_eq]
  exact Finset.sum_le_sum fun t _ => by split <;> simp

private theorem end_le_start {a b : A} (h : row a < row b) :
    start row width a + width a ≤ start row width b := by
  rw [end_eq, start]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : row t ≤ row a
  · simp [ht,ht.trans_lt h]
  · simp [ht]

/-- Row-major interval packing is bijective on all and only the live bits. -/
noncomputable def ordinal : (Σ a, Fin (width a)) ≃ Fin (∑ t, width t) :=
  let f (x : Σ a, Fin (width a)) : Fin (∑ t, width t) :=
    ⟨start row width x.1 + x.2.val,
      (Nat.add_lt_add_left x.2.isLt _).trans_le (end_le_capacity row width x.1)⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨by
    rintro ⟨a,i⟩ ⟨b,j⟩ eqn
    have he : start row width a + i.val = start row width b + j.val := congrArg Fin.val eqn
    rcases lt_trichotomy (row a) (row b) with h | h | h
    · have := end_le_start row width h
      have := i.isLt
      omega
    · obtain rfl := row.injective h
      obtain rfl := Fin.ext (Nat.add_left_cancel he)
      rfl
    · have := end_le_start row width h
      have := j.isLt
      omega, by simp⟩)

/-- Packed addresses retain the lane order within every cable or site. -/
theorem ordinal_val (a : A) (i : Fin (width a)) :
    (ordinal row width ⟨a,i⟩).val = start row width a + i.val := rfl

/-- Read a compact vector as the tuple of words stored in its physical rows. -/
noncomputable def words : (Fin (∑ t, width t) → Bool) ≃ (∀ t, Fin (width t) → Bool) :=
  ((Equiv.arrowCongr (ordinal row width).symm (Equiv.refl Bool)).trans (Equiv.piCurry (fun _ _ => Bool)))

/-- Reads use precisely the publicly determined base and the lane ordinal. -/
theorem words_apply (x : Fin (∑ t, width t) → Bool) (a : A) (i : Fin (width a)) :
    words row width x a i = x (ordinal row width ⟨a,i⟩) := rfl

end Packing.CellSlabs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCellAddresses.lean
section

/-! # Internal wire and supplied argument addresses of a contracted cell

Internal cables occupy one consecutive guessed word per cable in physical row order.
Supplied words are ordered by crossing source endpoint, crossing destination endpoint,
then external port. Both fine endpoints of a cell-internal cable read the same address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Function
open scoped Classical BigOperators

variable {D m n s : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

/-- Cross-cell wires having an endpoint in this cell. -/
abbrev Boundary := {e : N.CrossingEdge cell // cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}

/-- Supplied words consist of crossing cables and attached argument ports. -/
abbrev Supplied := Boundary N cell c ⊕ {p : P // cell (N.attach p) = c}

/-- Live width of each supplied word. -/
def suppliedWidth : Supplied N cell c → ℕ := Sum.elim (fun e => N.width e.val.val) (fun p => bits p.val)

/-- Compact size of the guessed wire block. Each loop is counted once. -/
noncomputable def guessedSize : ℕ := ∑ e : N.InsideEdge cell c, N.width e.val

/-- Compact size of the supplied argument block. -/
noncomputable def suppliedSize [Fintype P] : ℕ := ∑ u : Supplied N cell c, suppliedWidth N cell c u

/-- Compact size of the private per-site staging storage for this cell. -/
noncomputable def siteSize (aux : N.Site → ℕ) : ℕ := ∑ v : {v : N.Site // cell v = c}, aux v.val

variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Internal cables use their original sparse public cable number. -/
def guessedRow : N.InsideEdge cell c ↪ ℕ :=
  ((Embedding.subtype _).trans edgeID).trans Fin.valEmbedding

private noncomputable def endRow : Boundary N cell c ↪ Fin m ⊕ Fin m where
  toFun e := if cell (N.src e.val.val) = c then .inl (edgeID e.val.val) else .inr (edgeID e.val.val)
  inj' := by
    intro e f eqn
    apply Subtype.ext
    apply Subtype.ext
    apply edgeID.injective
    have h := congrArg (Sum.elim id id) eqn
    dsimp only at h
    split at h <;> split at h <;> exact h

/-- Supplied rows reserve both endpoint columns and the port column, skipping empty slots. -/
noncomputable def suppliedRow : Supplied N cell c ↪ ℕ :=
  ((((endRow N cell c edgeID).trans finSumFinEquiv.toEmbedding).sumMap
    ((Embedding.subtype _).trans portID)).trans finSumFinEquiv.toEmbedding).trans Fin.valEmbedding

/-- An auxiliary site slab follows the canonical internal words and earlier sites of the cell. -/
noncomputable def siteBase (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) : ℕ :=
  guessedSize N cell c + CellSlabs.start (((Embedding.subtype _).trans siteID).trans Fin.valEmbedding)
    (fun w => aux w.val) v

/-- Site slab bounds in the complete private part of the assignment stack. -/
theorem siteBase_fits (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) :
    siteBase N cell c siteID aux v + aux v.val ≤ guessedSize N cell c + siteSize N cell c aux := by
  rw [siteBase, Nat.add_assoc]
  exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- The private bit vector is equivalent to all the cell's internal cable words. -/
noncomputable def guessedWords : (Fin (guessedSize N cell c) → Bool) ≃ N.InsideAssignment cell c :=
  CellSlabs.words (guessedRow N cell c edgeID) (fun e => N.width e.val)

/-- The supplied bit vector is equivalent to all crossing endpoints and argument ports. -/
noncomputable def suppliedWords [Fintype P] :
    (Fin (suppliedSize N cell c) → Bool) ≃ (∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool) :=
  CellSlabs.words (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)

/-- Bijection used to guess one copy of every private site staging slab. -/
noncomputable def siteWords (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ) :
    (Fin (siteSize N cell c aux) → Bool) ≃ (∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool) :=
  CellSlabs.words (((Embedding.subtype _).trans siteID).trans Fin.valEmbedding) (fun v => aux v.val)

private theorem ends {v : N.Site} (hv : cell v = c) {e : N.Edge} (he : N.src e = v ∨ N.dst e = v)
    (same : cell (N.src e) = cell (N.dst e)) : cell (N.src e) = c ∧ cell (N.dst e) = c := by
  rcases he with h | h
  · exact ⟨h ▸ hv, same.symm.trans (h ▸ hv)⟩
  · exact ⟨same.trans (h ▸ hv), h ▸ hv⟩

private theorem incidence {v : N.Site} (hv : cell v = c) {e : N.Edge} (he : N.src e = v ∨ N.dst e = v) :
    cell (N.src e) = c ∨ cell (N.dst e) = c := by
  rcases he with h | h
  · exact Or.inl (h ▸ hv)
  · exact Or.inr (h ▸ hv)

variable [Fintype P]

/-- The position of a supplied bit within the compact external vector. -/
noncomputable def suppliedOrdinal (u : Supplied N cell c) (k : Fin (suppliedWidth N cell c u)) :
    Fin (suppliedSize N cell c) := CellSlabs.ordinal (suppliedRow N cell c edgeID portID) _ ⟨u,k⟩

/-- Address of the same shared wire bit as seen by a fine site inside the cell. -/
noncomputable def wire (v : {v : N.Site // cell v = c})
    (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val}) (k : Fin (N.width e.val)) :
    Fin (guessedSize N cell c) ⊕ Fin (suppliedSize N cell c) :=
  if h : cell (N.src e.val) = cell (N.dst e.val) then
    .inl (CellSlabs.ordinal (guessedRow N cell c edgeID) _ ⟨⟨e.val, ends N cell c v.property e.property h⟩, k⟩)
  else .inr (suppliedOrdinal N cell c edgeID portID
    (.inl ⟨⟨e.val,h⟩, incidence N cell c v.property e.property⟩) k)

/-- The external port word is supplied only to its attached fine site's cell. -/
noncomputable def port (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val})
    (k : Fin (bits p.val)) : Fin (suppliedSize N cell c) :=
  suppliedOrdinal N cell c edgeID portID (.inr ⟨p.val, (congrArg cell p.property).trans v.property⟩) k

variable {R : Type*} [CommSemiring R]

/-- The product read from two physical bit vectors. -/
noncomputable def factor (table : N.Tables R) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : R :=
  ∏ v : {v : N.Site // cell v = c}, table v.val
    (fun e k => (wire N cell c edgeID portID v e k).elim g x)
    (fun p k => x (port N cell c edgeID portID v p k))

/-- Summing compact internal guesses computes the contracted tensor's actual cell entry. -/
theorem sum_factor [Fintype C] [DecidableEq C]
    (pos : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : N.Tables R) (w : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (args : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) :
    let values : ∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool := fun u =>
      match u with | .inl e => w e | .inr p => args p
    let x := (suppliedWords N cell c edgeID portID).symm values
    (∑ g, factor N cell c edgeID portID table g x) = N.cellTables cell pos table c w args := by
  intro values x
  have read (u : Supplied N cell c) (i : Fin (suppliedWidth N cell c u)) :
      x (suppliedOrdinal N cell c edgeID portID u i) = values u i :=
    congrFun (congrFun ((suppliedWords N cell c edgeID portID).apply_symm_apply values) u) i
  unfold Network.cellTables
  apply Fintype.sum_equiv (guessedWords N cell c edgeID)
  intro g
  unfold factor
  apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
  intro v _
  congr 1
  · funext e k
    by_cases h : cell (N.src e.val) = cell (N.dst e.val)
    · simp only [wire,h,dite_true]
      rfl
    · simp only [wire,h,dite_false,Sum.elim_inr]
      apply read
  · funext p k
    apply read

omit [Fintype P] in
/-- A site staging area forced to specified values has exactly one valid assignment,
for each setting of the internal wires. -/
theorem sum_staged (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (expected : (Fin (guessedSize N cell c) → Bool) → ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool)
    (f : (Fin (guessedSize N cell c) → Bool) → R) :
    (∑ g, ∑ y : Fin (siteSize N cell c aux) → Bool,
      if siteWords N cell c siteID aux y = expected g then f g else 0) = ∑ g, f g := by
  apply Finset.sum_congr rfl
  intro g _
  simp only [← Equiv.eq_symm_apply]
  simp

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingRebundle.lean
section

/-!
# Combining the external bit strings of a parallel network

At each terminal, a local table reads the combined external port and forwards each block to
its original site. Every feeder has length zero when the copies share the terminal placement.
The sum over its words introduces no multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators

variable {D t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable (N : Network D (Fin t × P) (fun ip => bits ip.2))

/-- Add one terminal site per port and one internal feeder from it to each old port.
The reference copy supplies the terminal's position in the unit ball. -/
def rebundle (base : Fin t) : Network D P (fun p => t * bits p) where
  Site := N.Site ⊕ P
  Edge := N.Edge ⊕ (Fin t × P)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (Sum.inl ∘ N.src) (Sum.inr ∘ Prod.snd)
  dst := Sum.elim (Sum.inl ∘ N.dst) (Sum.inl ∘ N.attach)
  width := Sum.elim N.width (fun ip => bits ip.2)
  attach := Sum.inr
  position := Sum.elim N.position (fun p => N.position (N.attach (base, p)))
  in_ball := by rintro (v | p); exact N.in_ball v; exact N.in_ball (N.attach (base, p))

/-- The input to each of the old ports is its contiguous slice of the terminal word. -/
def portSlices (x : Ports (fun p => t * bits p)) : Ports (fun ip : Fin t × P => bits ip.2) :=
  fun ip k => x ip.2 (finProdFinEquiv (ip.1, k))

/-- The original sites read their old external input from their new feeders. Each new terminal
checks that all its feeder words agree with the respective slices of its external word. -/
noncomputable def rebundleTables {K : Type*} [Zero K] [One K] (base : Fin t)
    (table : N.Tables K) : (N.rebundle base).Tables K := by
  classical
  intro v
  cases v with
  | inl v =>
    exact fun e _ => table v
      (fun f => e ⟨Sum.inl f.val, f.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩)
      (fun p => e ⟨Sum.inr p.val, Or.inr (congrArg Sum.inl p.property)⟩)
  | inr p =>
    exact fun e x => if ∀ i : Fin t, e ⟨Sum.inr (i, p), Or.inl rfl⟩ =
        fun k => x ⟨p, rfl⟩ (finProdFinEquiv (i, k)) then 1 else 0

/-- The rebundled network is attached to the same terminals. -/
theorem rebundle_placedAt (base : Fin t) {place : P → EuclideanSpace ℝ (Fin D)}
    (hp : N.PlacedAt (fun ip => place ip.2)) : (N.rebundle base).PlacedAt place :=
  fun p => hp (base, p)

/-- Feeder cables have coincident endpoints and contribute zero total length. -/
theorem rebundle_cost (base : Fin t) {place : P → EuclideanSpace ℝ (Fin D)}
    (hp : N.PlacedAt (fun ip => place ip.2)) : (N.rebundle base).cost = N.cost := by
  classical
  rw [cost]
  change (∑ e : N.Edge ⊕ (Fin t × P), _) = N.cost
  rw [Fintype.sum_sum_type]
  have h (ip) : N.position (N.attach ip) = place ip.2 := hp ip
  simp [rebundle, h, cost]

private def assignmentEquiv (base : Fin t) :
    (N.rebundle base).Assignment ≃ N.Assignment × Ports (fun ip : Fin t × P => bits ip.2) :=
  Equiv.sumPiEquivProdPi (fun e => Fin ((N.rebundle base).width e) → Bool)

private theorem rebundle_product {K : Type*} [CommSemiring K] (base : Fin t) (table : N.Tables K)
    (x : Ports (fun p => t * bits p)) (a : N.Assignment) (z : Ports (fun ip : Fin t × P => bits ip.2)) :
    (∏ v, (N.rebundle base).read (N.rebundleTables base table)
      ((assignmentEquiv N base).symm (a, z)) x v) =
      if z = portSlices x then ∏ v, N.read table a z v else 0 := by
  classical
  change (∏ v : N.Site ⊕ P, _) = _
  erw [Fintype.prod_sum_type]
  have hin (v : N.Site) :
      (N.rebundle base).read (N.rebundleTables base table)
        ((N.assignmentEquiv base).symm (a, z)) x (.inl v) = N.read table a z v := rfl
  have hout (p : P) :
      (N.rebundle base).read (N.rebundleTables base table)
        ((N.assignmentEquiv base).symm (a, z)) x (.inr p) =
          if ∀ i : Fin t, z (i, p) = portSlices x (i, p) then (1 : K) else 0 := by
    unfold read rebundleTables
    dsimp only
    split <;> split <;> first | rfl | contradiction
  simp_rw [hin, hout]
  rw [Fintype.prod_boole]
  have h : (∀ p, ∀ i : Fin t, z (i, p) = portSlices x (i, p)) ↔ z = portSlices x :=
    ⟨fun hall => funext (fun ip => hall ip.2 ip.1), fun he _ _ => congrFun he _⟩
  by_cases he : z = portSlices x
  · simp [he]
  · simp [he, h.not.mpr he]

/-- Summing all feeder assignments forces the unique assignment of terminal slices,
so the contraction computes exactly the original tensor on those slices. -/
theorem rebundle_value {K : Type*} [CommSemiring K] (base : Fin t) (table : N.Tables K)
    (x : Ports (fun p => t * bits p)) :
    (N.rebundle base).value (N.rebundleTables base table) x = N.value table (portSlices x) := by
  classical
  unfold value
  rw [← (assignmentEquiv N base).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [rebundle_product]
  simp

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingGeometry.lean
section

/-!
# Displacing a junction on one side of a crossing

Section 4.4 moves a junction in the direction of the sum of its signed, orthogonal
terminals. The unchanged wires have unit length. Each bridge leaving the moved
junction, including the cut rank, now has length equal to the displacement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped RealInnerProductSpace

variable {s D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Picking either antipode on each of a set of distinct coordinate axes gives orthonormal terminals. -/
theorem orthonormal_signed_terminals (axis : Fin s ↪ Fin D) (negative : Fin s → Bool) :
    Orthonormal ℝ fun i ↦ if negative i then -EuclideanSpace.single (axis i) (1 : ℝ)
      else EuclideanSpace.single (axis i) (1 : ℝ) := by
  have hbase : Orthonormal ℝ (fun i : Fin D ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  apply (hbase.comp axis axis.injective).orthonormal_of_forall_eq_or_eq_neg
  intro i
  cases negative i <;> simp

/-- Unit direction from the origin toward the selected terminals. -/
noncomputable def junctionDirection (u : Fin s → E) : E :=
  (Real.sqrt s)⁻¹ • ∑ i, u i

private theorem terminal_inner_sum (u : Fin s → E) (hu : Orthonormal ℝ u) (i : Fin s) :
    ⟪u i, ∑ j, u j⟫ = 1 := by
  simpa only [one_smul] using hu.inner_right_fintype (fun _ ↦ (1 : ℝ)) i

/-- Each selected terminal has the same projection onto the displacement direction. -/
theorem terminal_inner_junctionDirection (u : Fin s → E) (hu : Orthonormal ℝ u) (i : Fin s) :
    ⟪u i, junctionDirection u⟫ = (Real.sqrt s)⁻¹ := by
  rw [junctionDirection, real_inner_smul_right, terminal_inner_sum u hu, mul_one]

/-- The orthonormality of the chosen terminals normalizes their sum by the square root of their count. -/
theorem norm_junctionDirection (u : Fin s → E) (hu : Orthonormal ℝ u) (hs : 0 < s) :
    ‖junctionDirection u‖ = 1 := by
  have hsq : ‖∑ i, u i‖ ^ 2 = (s : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp [terminal_inner_sum u hu]
  have hnorm : ‖∑ i, u i‖ = Real.sqrt s :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsq.trans (Real.sq_sqrt (Nat.cast_nonneg s)).symm)
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  rw [junctionDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hroot), hnorm,
    inv_mul_cancel₀ hroot.ne']

/-- Squared length of the wire from a terminal to the displaced junction. -/
theorem terminal_dist_displaced_sq (u : Fin s → E) (hu : Orthonormal ℝ u) (t : ℝ) (i : Fin s) :
    dist (u i) (t • junctionDirection u) ^ 2 = 1 - 2 * t / Real.sqrt s + t ^ 2 := by
  have hs : 0 < s := Fin.pos i
  rw [dist_eq_norm, norm_sub_sq_real, hu.1, real_inner_smul_right, terminal_inner_junctionDirection u hu,
    norm_smul, norm_junctionDirection u hu hs, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Total wire length after the selected junction moves. The first term counts the unchanged
terminal wires. The last term counts the moved bridges and the single rank index. -/
noncomputable def displacedCost (D : ℕ) (u : Fin s → E) (m b rankWidth t : ℝ) : ℝ :=
  ((2 * (D : ℝ) - s) * m) + m * ∑ i, dist (u i) (t • junctionDirection u) +
    (m * b + rankWidth) * dist (t • junctionDirection u) 0

/-- With the favorable choice of side from (4.4), moving its junction by
`0.04 / √D` saves at least `0.002 m` even after the rounded rank width is charged. -/
theorem displacedCost_le (u : Fin s → E) (hu : Orthonormal ℝ u) (hs : 0 < s)
    (hsD : s ≤ D) {m b rankWidth : ℝ} (hm : 0 ≤ m)
    (hgap : Real.sqrt D / 10 ≤ Real.sqrt s - b)
    (hrank : rankWidth ≤ 3 / 100 * m * Real.sqrt D) :
    displacedCost D u m b rankWidth (1 / (25 * Real.sqrt D)) ≤ 2 * D * m - m / 500 := by
  let t : ℝ := 1 / (25 * Real.sqrt D)
  have hD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hs.trans_le hsD)
  have hS : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  have ht : 0 < t := by dsimp [t]; positivity
  have hunit : t * Real.sqrt D = 1 / 25 := by dsimp [t]; field_simp
  have hsqrt : (s : ℝ) / Real.sqrt s = Real.sqrt s :=
    (div_eq_iff hS.ne').mpr (by rw [← sq, Real.sq_sqrt (Nat.cast_nonneg s)])
  have hsq : t ^ 2 * (D : ℝ) = (1 / 25 : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg D), ← mul_pow, hunit]
  have hlen (i : Fin s) : dist (u i) (t • junctionDirection u) ≤
      1 - t / Real.sqrt s + t ^ 2 / 2 := by
    have he := terminal_dist_displaced_sq u hu t i
    rw [mul_div_assoc] at he
    nlinarith only [he, sq_nonneg (dist (u i) (t • junctionDirection u) - 1)]
  have htotal : ∑ i, dist (u i) (t • junctionDirection u) ≤
      (s : ℝ) * (1 - t / Real.sqrt s + t ^ 2 / 2) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_sum (fun (i : Fin s) (_ : i ∈ Finset.univ) ↦ hlen i)
  have hquad : t ^ 2 * (s : ℝ) ≤ (1 / 25 : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hsD) (sq_nonneg t)).trans_eq hsq
  have hcost : (m * b + rankWidth) * t ≤ m * (Real.sqrt s - 7 / 100 * Real.sqrt D) * t := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    nlinarith only [hrank, mul_le_mul_of_nonneg_left hgap hm]
  have hmain : (s : ℝ) * (t / Real.sqrt s) = t * Real.sqrt s := by
    calc
      _ = t * ((s : ℝ) / Real.sqrt s) := by ring
      _ = _ := by rw [hsqrt]
  rw [displacedCost, show 1 / (25 * Real.sqrt D) = t from rfl, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, norm_junctionDirection u hu hs, mul_one]
  nlinarith only [mul_le_mul_of_nonneg_left htotal hm, hcost,
    mul_le_mul_of_nonneg_left hquad hm, congrArg (m * ·) hmain, congrArg (m * ·) hunit]

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchSpecializationNumberField.lean
section

/-!
# Good reduction of the fixed tensor constants

For a fixed tuple in a number field and a finite list of polynomial
nonvanishings, one integer clears denominators of the tuple and of the
reciprocals of the nonvanishings. At every prime away from this integer,
reducing the localized ring of integers preserves every polynomial identity
and every specified nonvanishing. The residue field has degree at most that
of the original number field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open NumberField MvPolynomial
open scoped NumberField

universe u

/-- A prime of the ring of integers over `p` supplies a finite residue
field of cardinality at most `p^[K:ℚ]`. -/
theorem exists_residue_field (K : Type u) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) :
    ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E),
      Nat.card E ≤ p ^ Module.finrank ℚ K ∧ Nonempty (𝓞 K →+* E) := by
  have hz := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hz.ne_zero).mpr hz).isMaximal (by simpa using hz.ne_zero)
  obtain ⟨P, hmax, hP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]
      exact bot_le)
  let E := 𝓞 K ⧸ P
  let : Field E := Ideal.Quotient.field P
  have hmem : (p : 𝓞 K) ∈ P := by
    have h : (p : ℤ) ∈ P.under ℤ := hP ▸ Ideal.mem_span_singleton_self (p : ℤ)
    simpa only [Ideal.under, Ideal.mem_comap, map_natCast] using h
  have hzero : (p : E) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  refine ⟨E, inferInstance, (CharP.charP_iff_prime_eq_zero hp).mpr hzero, inferInstance, ?_,
    ⟨Ideal.Quotient.mk P⟩⟩
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hdiv
  simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply, E] using
    Nat.le_of_dvd (pow_pos hp.pos _) hdiv

/-- Integral polynomial evaluations commute with reduction of their arguments. -/
private theorem map_eval_int {ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : ι → R) (q : MvPolynomial ι ℤ) :
    f (eval₂Hom (Int.castRingHom R) x q) = eval₂Hom (Int.castRingHom S) (f ∘ x) q := by
  rw [map_eval₂Hom]
  congr 2
  exact Subsingleton.elim _ _

private theorem localize_constants {K : Type u} [Field K] [NumberField K] (s : Finset K) :
    ∃ (d : ℤ) (_ : d ≠ 0)
      (emb : Localization.Away (d : 𝓞 K) →+* K), Function.Injective emb ∧
        ∀ x ∈ s, x ∈ Set.range emb := by
  obtain ⟨d, hd, hds⟩ := exists_integral_multiples ℤ ℚ s
  let L := Localization.Away (d : 𝓞 K)
  let j := algebraMap (𝓞 K) K
  have hunit : IsUnit (j (d : 𝓞 K)) := by
    rw [map_intCast]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd)
  let emb : L →+* K := IsLocalization.Away.lift _ hunit
  have hbase (z : 𝓞 K) : emb (algebraMap (𝓞 K) L z) = j z := IsLocalization.Away.lift_eq _ _ _
  have hinj : Function.Injective emb := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (d : 𝓞 K)) emb).mpr
    intro x y
    constructor
    · exact congrArg emb
    · intro h
      rw [hbase, hbase] at h
      exact congrArg (algebraMap (𝓞 K) L) (Subtype.val_injective h)
  refine ⟨d, hd, emb, hinj, ?_⟩
  intro x hx
  let z : 𝓞 K := ⟨d • x, hds x hx⟩
  let inv : L := IsLocalization.Away.invSelf (d : 𝓞 K)
  have he : (d : K) * emb inv = 1 := by
    have h := congrArg emb (IsLocalization.Away.mul_invSelf (S := L) (d : 𝓞 K))
    simpa only [map_mul, hbase, map_intCast, map_one] using h
  refine ⟨algebraMap (𝓞 K) L z * inv, ?_⟩
  rw [map_mul, hbase]
  change (d • x) * emb inv = x
  rw [zsmul_eq_mul, mul_comm (d : K) x, mul_assoc, he, mul_one]

/-- Lemma 9.1 for fixed number-field constants. Outside the divisors of one
nonzero integer there is a common reduction of the tuple preserving all its
integral polynomial relations and the prescribed finite list of nonvanishings. -/
theorem exists_good_reduction {ι : Type*} [Fintype ι]
    (K : Type u) [Field K] [NumberField K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (¬ (p : ℤ) ∣ d) →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E) (x' : ι → E),
        Nat.card E ≤ p ^ Module.finrank ℚ K ∧
        (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
          eval₂Hom (Int.castRingHom E) x' q = 0) ∧
        ∀ q ∈ tests, eval₂Hom (Int.castRingHom E) x' q ≠ 0 := by
  classical
  let invTest := fun q => (eval₂Hom (Int.castRingHom K) x q)⁻¹
  let s := Finset.univ.image x ∪ tests.image invTest
  obtain ⟨d, hd, emb, hinj, hrange⟩ := localize_constants s
  let L := Localization.Away (d : 𝓞 K)
  choose y hy using fun i => hrange (x i) (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))
  have htuple : emb ∘ y = x := funext hy
  have hval (q : MvPolynomial ι ℤ) :
      emb (eval₂Hom (Int.castRingHom L) y q) = eval₂Hom (Int.castRingHom K) x q := by
    rw [map_eval_int, htuple]
  refine ⟨d, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, fE, cE, finE, hcard, ⟨g⟩⟩ := exists_residue_field K p hp
  have hg : IsUnit (g (d : 𝓞 K)) := by
    rw [map_intCast, isUnit_iff_ne_zero]
    exact fun h => hpd ((CharP.intCast_eq_zero_iff E p d).mp h)
  let red : L →+* E := IsLocalization.Away.lift _ hg
  refine ⟨E, fE, cE, finE, red ∘ y, hcard, ?_, ?_⟩
  · intro q hq
    have hz : eval₂Hom (Int.castRingHom L) y q = 0 := hinj ((hval q).trans (hq.trans (map_zero emb).symm))
    rw [← map_eval_int, hz, map_zero]
  · intro q hq
    obtain ⟨w, hw⟩ := hrange (invTest q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    have hunit : eval₂Hom (Int.castRingHom L) y q * w = 1 := by
      apply hinj
      rw [map_mul, map_one, hval, hw]
      exact mul_inv_cancel₀ (htests q hq)
    have h := congrArg red hunit
    rw [map_mul, map_one, map_eval_int] at h
    exact left_ne_zero_of_mul (h ▸ one_ne_zero)

end Specialization

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchSpecializationConstants.lean
section

/-!
# Descending the fixed identities to a number field

A tuple in an arbitrary characteristic-zero field may have transcendental
entries. Its polynomial identities and finitely many required nonvanishings
can first be realized in a number field. This permits the good reduction used
in Lemma 9.1 without an algebraicity assumption on the original constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open MvPolynomial

universe u v

/-- Over any base field, a tuple with a finite list of required inequations
specializes into a finite extension, preserving all its integral equations. -/
theorem exists_finiteExtension_realization {ι : Type u} [Fintype ι]
    (F : Type v) [Field F] (K : Type*) [Field K] [Algebra F K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type (max u v)) (_ : Field L) (_ : Algebra F L) (_ : Module.Finite F L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  classical
  let T := ι ⊕ ↥tests
  let A := MvPolynomial T F
  let vars : ι → A := X ∘ Sum.inl
  let lift := eval₂Hom (Int.castRingHom A) vars
  let f : A →+* K := eval₂Hom (algebraMap F K) (Sum.elim x (fun q => (eval₂Hom (Int.castRingHom K) x q.val)⁻¹))
  have hf (q : MvPolynomial ι ℤ) : f (lift q) = eval₂Hom (Int.castRingHom K) x q := by
    rw [show lift q = eval₂Hom _ vars q from rfl, map_eval₂Hom]
    congr 2
    · exact Subsingleton.elim _ _
    · funext i
      exact eval₂Hom_X' _ _ _
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (RingHom.ker f) (RingHom.ker_ne_top _)
  let L := A ⧸ P
  let : Field L := Ideal.Quotient.field P
  have : Algebra.IsIntegral F L := by
    rw [← algebraMap_isIntegral_iff]
    exact comp_C_integral_of_surjective_of_isJacobsonRing (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : Module.Finite F L := Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance, inferInstance⟩
  let g : A →+* L := Ideal.Quotient.mk P
  let y := g ∘ vars
  have hg (q : MvPolynomial ι ℤ) : g (lift q) = eval₂Hom (Int.castRingHom L) y q := by
    rw [show lift q = eval₂Hom _ vars q from rfl, map_eval₂Hom]
    congr 2
  have desc (a : A) (ha : f a = 0) : g a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha)
  refine ⟨L, inferInstance, inferInstance, inferInstance, y, fun q hq => (hg q).symm.trans (desc _ ((hf q).trans hq)), ?_⟩
  intro q hq
  let v : A := X (Sum.inr (⟨q, hq⟩ : ↥tests))
  have h : f (lift q * v - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hf]
    change _ * (eval₂Hom (algebraMap F K) _ (X (Sum.inr (⟨q, hq⟩ : ↥tests)))) - 1 = 0
    rw [eval₂Hom_X']
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (htests q hq))
  have h' := desc _ h
  rw [map_sub, map_mul, map_one, hg, sub_eq_zero] at h'
  exact left_ne_zero_of_mul (h' ▸ one_ne_zero)

/-- Specialization to a number field keeps every integral identity and the
prescribed nonvanishings of an arbitrary characteristic-zero tuple. -/
theorem exists_numberField_realization {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] [CharZero K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  obtain ⟨L, fL, _, _, y, hy, ht⟩ := exists_finiteExtension_realization ℚ K x tests htests
  exact ⟨L, fL, NumberField.of_module_finite ℚ L, y, hy, ht⟩

/-- In fixed positive characteristic, the tuple of tensor constants can be
realized over one finite field of that characteristic. -/
theorem exists_finiteField_realization {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] (p : ℕ) [CharP K p] (hp : p.Prime) (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : CharP L p) (_ : Finite L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  obtain ⟨L, fL, aL, _, y, hy, ht⟩ := exists_finiteExtension_realization (ZMod p) K x tests htests
  have hc : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  exact ⟨L, fL, hc, Module.finite_of_finite (ZMod p), y, hy, ht⟩

/-- For constants from any characteristic-zero field, both the exclusion
integer and the extension degree bound can be chosen before the prime. -/
theorem exists_fixed_constants_reduction {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] [CharZero K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (d : ℤ) (k : ℕ), d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (¬ (p : ℤ) ∣ d) →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E) (x' : ι → E),
        Nat.card E ≤ p ^ k ∧
        (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
          eval₂Hom (Int.castRingHom E) x' q = 0) ∧
        ∀ q ∈ tests, eval₂Hom (Int.castRingHom E) x' q ≠ 0 := by
  obtain ⟨L, _, _, y, hy, hytests⟩ := exists_numberField_realization K x tests htests
  obtain ⟨d, hd, hred⟩ := exists_good_reduction L y tests hytests
  refine ⟨d, Module.finrank ℚ L, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, fE, cE, finE, x', hsize, heq, ht⟩ := hred p hp hpd
  exact ⟨E, fE, cE, finE, x', hsize, fun q hq => heq q (hy q hq), ht⟩

end Specialization

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BitVolume.lean
section

/-!
# Degree and volume of bit networks

A bit wire has one binary index. A loop supplies two local ports at its
site, and an open wire supplies one local port at its attachment site.
The volume counts vertices and wires, including the external wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Volume of a network with one bit on every cable and every external port. -/
def bitVolume (N : Network D P bits) : ℕ :=
  Fintype.card N.Site + Fintype.card N.Edge + Fintype.card P

open scoped Classical in
/-- Degree counts incidences, even if the two ends of a cable have the same site. -/
noncomputable def bitDegree (N : Network D P bits) (v : N.Site) : ℕ :=
  (Finset.univ.filter (fun e : P ⊕ N.Edge × Bool =>
    Sum.elim N.attach (fun eb => if eb.2 then N.dst eb.1 else N.src eb.1) e = v)).card

/-- Each index carries a single bit, and no site has more than three ports. -/
def Trivalent (N : Network D P (fun _ => 1)) : Prop :=
  (∀ e, N.width e = 1) ∧ ∀ v, N.bitDegree v ≤ 3

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPostInputMap.lean
section

/-! # Keeping the inputs of a dependent post-call procedure -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe v i e c

variable {Op : Prop} {Values : Type v} {Pin : Type i} {Entries : Values → Type e}
    {Checks : (values : Values) → Pin → Entries values → Type c}
    {Post Charge : (values : Values) → (pin : Pin) → (entries : Entries values) →
      Checks values pin entries → Prop}

/-- The original operational condition and post-call inputs, with the
specified conclusion at the original pin. The operand fixes all the input
types even when they contain previously selected physical return data. -/
def PostInputTarget
    (_ : Op → ∀ values pin entries checks, Post values pin entries checks → Charge values pin entries checks)
    (atPin : Pin → Prop) : Prop :=
  Op → ∀ values pin entries checks, Post values pin entries checks → atPin pin

/-- First read the earned charge and then apply it to the chosen conclusion,
keeping the same operational witness, route data, and pin. -/
theorem PostInputTarget.map {atPin : Pin → Prop}
    (receive : Op → ∀ values pin entries checks, Post values pin entries checks → Charge values pin entries checks)
    (finish : Op → ∀ values pin entries checks, Charge values pin entries checks → atPin pin) :
    PostInputTarget receive atPin :=
  fun op values pin entries checks post => finish op values pin entries checks (receive op values pin entries checks post)

end Diagonal

end BorderVNP
end Computability
end OAI

end
