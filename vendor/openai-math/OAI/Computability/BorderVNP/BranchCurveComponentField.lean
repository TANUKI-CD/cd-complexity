-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedCellAddressRead
import OAI.Computability.BorderVNP.CellProfileWeaken
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import OAI.Computability.BorderVNP.CubeFirstMinimum
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Lagrange
import OAI.Computability.BorderVNP.GeneratorNormalization
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

-- OAI/Computability/BorderVNP/CellRecordGuardsBudget.lean
section

/-! # Private instruction budget for a sparse directory's public guards

The bound covers selector ranges, actual prefix-counter rows, compact route
comparisons, zero pins, equalities, box-presence tests, and the allocation and
disposal of local auxiliary bits. The dimension parameter bounds the public
record fields and number of records before expansion into private bytecode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Numeric fields affecting work in one public record. A box presence test
only checks its directory index, independently of its eventual contents. -/
def Record.GuardBound (M : ℕ) : Record → Prop
  | .zero c l p => c ≤ M ∧ l ≤ M ∧ Profile.PortBound M p
  | .equal c l p q => c ≤ M ∧ l ≤ M ∧ Profile.PortBound M p ∧ Profile.PortBound M q
  | .box .. => True
  | .profile c s w h rs => c ≤ M ∧ w ≤ M ∧ h.length ≤ M ∧ rs.length ≤ M ∧ Profile.PortBound M s ∧
      ∀ r ∈ rs, r.term ≤ M ∧ r.lanes ≤ M ∧ Profile.PortBound M r.original ∧ Profile.PortBound M r.compact

private theorem port_read_le {M i k : ℕ} {p : CellSparse.Port} (hp : Profile.PortBound M p)
    (hi : i ≤ M) (hk : k ≤ M) : p.atBit i k ≤ M + M*M + M*M := by
  obtain ⟨_,_,_⟩ := hp
  unfold Port.atBit
  gcongr

/-- The length of the working binary stream is bounded by the physical
instruction clock, including every unary offset. -/
theorem work_le_budget (s : Stmt) (env : List ℕ) : work s env ≤ budget (s.expand env) := by
  have h (ops : List Op) : (stream ops).length ≤ (ops.map Op.ticks).sum := by
    induction ops with
    | nil => rfl
    | cons o ops ih =>
      have ho : o.bits.length ≤ o.ticks := by
        cases o <;> simp [Op.bits, Op.ticks]
        omega
      change (o.bits ++ stream ops).length ≤ o.ticks + (ops.map Op.ticks).sum
      rw [List.length_append]
      exact Nat.add_le_add ho ih
  exact (h _).trans (Nat.le_add_right _ _)

private theorem range_cost {M c l : ℕ} (hc : c ≤ M) (hl : l ≤ M) (t : Term) (env : List ℕ)
    (ht : t.nodes ≤ 9) (hread : ∀ i < c, ∀ k < l, t.Bounded (k::i::env) (M+M*M+M*M)) :
    work (.loop (.lit c) (.loop (.lit l) t.guard)) env ≤ 16000*(M+2)^9 := by
  let cost := 9*(M+M*M+M*M+9+20)+5
  have h := work_loop_le (.lit c) _ env (l*cost) (fun i hi =>
    work_loop_le (.lit l) _ (i::env) cost (fun k hk => Term.work_guard_le _ _ (hread i hi k hk) ht))
  change work _ env ≤ c*(l*cost) at h
  apply h.trans
  calc
    _ ≤ M*(M*cost) := by gcongr
    _ ≤ _ := by
      dsimp [cost]
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8), Nat.zero_le (M^9)]

/-- A single bounded record uses at most degree-nine expanded bytecode length. -/
theorem recordGuard_work_le {M : ℕ} (boxes : List (List Factor)) (r : Record) (env : List ℕ)
    (hr : r.GuardBound M) : work (recordGuard boxes r) env ≤ 16000*(M+2)^9 := by
  cases r with
  | zero c l p =>
    obtain ⟨hc,hl,hp⟩ := hr
    apply range_cost hc hl _ env (by simp [Term.nodes])
    intro i hi k hk
    exact port_read_le hp (hi.le.trans hc) (hk.le.trans hl)
  | equal c l p q =>
    obtain ⟨hc,hl,hp,hq⟩ := hr
    apply range_cost hc hl _ env (by simp [Term.nodes])
    intro i hi k hk
    apply (Term.bounded_equal ..).mpr
    exact ⟨port_read_le hp (hi.le.trans hc) (hk.le.trans hl),
      port_read_le hq (hi.le.trans hc) (hk.le.trans hl)⟩
  | box id base c stride =>
    have h : work (recordGuard boxes (.box id base c stride)) env = 7 := rfl
    rw [h]
    have := Nat.one_le_pow 9 (M+2) (by omega)
    omega
  | profile c s w hist routes =>
    obtain ⟨hc, hw, hh, hr, hs, hroutes⟩ := hr
    let len := Profile.auxSize c hist.length
    have hlen : len ≤ (M+1)^3 := by
      change hist.length * ((c+1)*(c+1)) ≤ _
      calc
        _ ≤ (M+1)*((M+1)*(M+1)) := by gcongr; omega
        _ = _ := by ring
    have hb := Profile.budget_polynomial (base := 0) (off := len) env (Nat.zero_le _) hlen
      hc hw hh hr hs hroutes
    have hc' := (work_le_budget _ _).trans hb
    have hpow : (M+1)^3 ≤ (M+2)^9 :=
      (Nat.pow_le_pow_left (by omega : M+1 ≤ M+2) 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
    change work (localFlags len _) env ≤ _
    rw [work_localFlags]
    change work (Profile.profileGen 0 len c s w hist routes) env + 13*len ≤ _
    omega

/-- The sum of the expanded binary lengths of all public record guards. -/
theorem Directory.recordGuards_work_le (D : Directory) (env : List ℕ) (M : ℕ)
    (h : ∀ r ∈ D.records, r.GuardBound M) :
    work D.recordGuards env ≤ D.records.length * (16000*(M+2)^9) := by
  rw [Directory.recordGuards, work_sequence, List.map_map]
  exact sum_map_le D.records _ _ (fun r hr => recordGuard_work_le D.boxes r env (h r hr))

/-- The physical stack decoder's clock for all public record checks is polynomial
of degree ten in the bound on record count and fields. -/
theorem Directory.recordGuards_budget (D : Directory) (env : List ℕ) (M : ℕ) (hn : D.records.length ≤ M)
    (h : ∀ r ∈ D.records, r.GuardBound M) :
    budget (D.recordGuards.expand env) ≤ 80000*(M+2)^10 + 2 := by
  calc
    _ ≤ 5 * work D.recordGuards env + 2 := budget_le _
    _ ≤ 5 * ((M+2) * (16000*(M+2)^9)) + 2 := by
      have he := D.recordGuards_work_le env M h
      gcongr
      apply he.trans
      gcongr; omega
    _ = _ := by ring

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellGadgetAux.lean
section

/-!
# Exact private counts of selected gadget positions

The cell counts every selected gadget ID over all physical factor occurrences.
The tally uses one flag for every prefix and candidate count and checks the
reported binary count against the active final flag. All slots in the guessed
square are forced by the original factor assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Gadget

/-- The indicator of selecting this ID at an actual occurrence. -/
def matchAt (D : Directory) (id : ℕ) (bank : ℕ → Bool) (i : ℕ) : Bool :=
  (D.occurrences[i]?).any (selected id bank)

/-- A prefix of the tally is exactly the number of selected occurrences in the list prefix. -/
theorem count_prefix (D : Directory) (id : ℕ) (bank : ℕ → Bool) {n : ℕ} (hn : n ≤ D.occurrences.length) :
    Prefix.count (matchAt D id bank) n =
      ((D.occurrences.take n).map (selected id bank)).count true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < D.occurrences.length := hn
    rw [Prefix.count, ih hn'.le, ← List.take_concat_get' D.occurrences n hn']
    simp only [List.map_append, List.map_singleton, List.count_append, matchAt, List.getElem?_eq_getElem hn',
      Option.any_some]
    cases selected id bank D.occurrences[n] <;> simp

/-- The final counter is the count in the original ordered occurrence scan. -/
theorem count_matches (D : Directory) (id : ℕ) (bank : ℕ → Bool) :
    Prefix.count (matchAt D id bank) D.occurrences.length =
      (D.occurrences.map (selected id bank)).count true := by
  simpa using count_prefix D id bank le_rfl

/-- Initialization, prefix transitions, and the reported multiplicity at the sole active final
flag. The data bank begins at `off` behind the allocated flags. -/
def Accept (cap off : ℕ) (bits : List ℕ) (id : ℕ) (D : Directory) (b : ℕ → Bool) : Prop :=
  Prefix.Valid cap cap (matchAt D id (Profile.data off b)) (fun i k => b (Prefix.address 0 cap i k)) ∧
    ∀ k ≤ cap, b (Prefix.address 0 cap cap k) = true → word (Profile.data off b) bits = k

/-- The tally checker fixes every flag and compares the supplied count to its true value. -/
theorem accept_iff (cap off : ℕ) (bits : List ℕ) (id : ℕ) (D : Directory) (b : ℕ → Bool) :
    Accept cap off bits id D b ↔
      word (Profile.data off b) bits = Prefix.count (matchAt D id (Profile.data off b)) cap ∧
      ∀ i ≤ cap, ∀ k ≤ cap, b (Prefix.address 0 cap i k) =
        decide (Prefix.count (matchAt D id (Profile.data off b)) i = k) := by
  let m := matchAt D id (Profile.data off b)
  rw [Accept, Prefix.valid_iff]
  constructor
  · rintro ⟨h, final⟩
    have hc := Prefix.count_le m cap
    exact ⟨final (Prefix.count m cap) hc (by rw [h cap le_rfl _ hc]; simp [m]), h⟩
  · rintro ⟨h, flags⟩
    refine ⟨flags, fun k hk hf => ?_⟩
    rw [flags cap le_rfl k hk, decide_eq_true_eq] at hf
    exact h.trans hf

/-- Physical row-major index of each flag in the square. -/
theorem flagAddress (cap : ℕ) (i k : Fin (cap+1)) :
    Prefix.address 0 cap i k = (finProdFinEquiv (i,k)).val := by
  change 0 + i.val * (cap+1) + k.val = k.val + (cap+1) * i.val
  ring

/-- The unique exhaustive physical bit vector of gadget-prefix flags. -/
def canonicalAux (D : Directory) (id : ℕ) (bank : ℕ → Bool)
    (q : Fin ((D.occurrences.length+1)*(D.occurrences.length+1))) : Bool :=
  let cap := D.occurrences.length
  let z := (finProdFinEquiv (m := cap+1) (n := cap+1)).symm q
  decide (Prefix.count (matchAt D id bank) z.1.val = z.2.val)

private theorem canonicalAux_at (D : Directory) (id : ℕ) (bank : ℕ → Bool)
    (i k : Fin (D.occurrences.length + 1)) :
    canonicalAux D id bank (finProdFinEquiv (i,k)) = decide (Prefix.count (matchAt D id bank) i = k) := by
  exact congrArg (fun z : Fin (D.occurrences.length+1) × Fin (D.occurrences.length+1) =>
    decide (Prefix.count (matchAt D id bank) z.1.val = z.2.val)) (finProdFinEquiv.symm_apply_apply (i,k))

/-- Reading the prepended square agrees with the original wire assignment after it.
The report passes precisely when it is the selected count, with exactly one full
auxiliary vector. -/
theorem accept_stack_iff (D : Directory) (id : ℕ) (bits : List ℕ) (v : List Bool)
    (x : Fin ((D.occurrences.length+1)*(D.occurrences.length+1)) → Bool) :
    let cap := D.occurrences.length
    Accept cap ((cap+1)*(cap+1)) bits id D (lookup (List.ofFn x ++ v)) ↔
      word (lookup v) bits = (D.occurrences.map (selected id (lookup v))).count true ∧
        x = canonicalAux D id (lookup v) := by
  let cap := D.occurrences.length
  let b := lookup (List.ofFn x ++ v)
  have hd : Profile.data ((cap+1)*(cap+1)) b = lookup v := funext (lookup_after_prefix x v)
  have hg (i k : Fin (cap+1)) : b (Prefix.address 0 cap i k) = x (finProdFinEquiv (i,k)) := by
    rw [flagAddress]
    exact lookup_prefix x v _
  change Accept cap ((cap+1)*(cap+1)) bits id D b ↔ _
  rw [accept_iff, hd, count_matches]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext q
    obtain ⟨⟨i,k⟩, rfl⟩ := (finProdFinEquiv (m := cap+1) (n := cap+1)).surjective q
    rw [canonicalAux_at, ← hg]
    exact h i (Nat.le_of_lt_succ i.isLt) k (Nat.le_of_lt_succ k.isLt)
  · rintro rfl i hi k hk
    let i' : Fin (cap+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let k' : Fin (cap+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hg i' k').trans (canonicalAux_at ..)

end CellSparse.Gadget

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellGadgetRows.lean
section

/-! # Exact multiplicity-one compilation of announced gadget subtotals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open scoped Classical

namespace Gadget

/-- Check a whole one-hot prefix table followed by the announced binary count. -/
def checker (D : Directory) (id : ℕ) (bits : List ℕ) : Stmt :=
  let cap := D.visitCount
  let aux := (cap+1)*(cap+1)
  .seq (Prefix.initGen 0 cap) (.seq (sweep (stepBody cap aux id) D.blocks 0) (finishCount 0 aux cap bits))

/-- The actual repeated-box traversal and binary comparison implement the auxiliary relation. -/
theorem checker_tests (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) :
    let cap := D.occurrences.length
    Profile.Tests (checker D id bits) e (Accept cap ((cap+1)*(cap+1)) bits id D) := by
  unfold checker
  rw [D.visitCount_eq]
  apply Prefix.checks_congr (Prefix.seq_checks (Prefix.initGen_checks 0 _ e)
    (Prefix.seq_checks (steps_checks D _ _ id e) (finishCount_checks 0 _ _ bits e)))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Accept, Prefix.Valid, matchAt, and_assoc]

/-- The guessed scratch rectangle is local to one subtotal check. -/
def row (D : Directory) (id : ℕ) (bits : List ℕ) : Stmt :=
  localFlags ((D.visitCount+1)*(D.visitCount+1)) (checker D id bits)

/-- No multiplicative factor is introduced by the auxiliary flags, even in a
sum with arbitrary following guards, signs, and guesses. -/
theorem row_checks (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) :
    Profile.Tests (row D id bits) e (fun b => word b bits = (D.occurrences.map (selected id b)).count true) := by
  unfold row
  rw [D.visitCount_eq]
  apply localFlags_checks _ _ _ _ _ (checker_tests D id bits e)
  · intro v x h
    exact ((accept_stack_iff D id bits v x).mp h).1
  · intro v h
    refine ⟨canonicalAux D id (lookup v), (accept_stack_iff D id bits v _).mpr ⟨h,rfl⟩, ?_⟩
    intro x hx
    exact ((accept_stack_iff D id bits v x).mp hx).2

end Gadget

/-- Reuse the original wire assignment for every reported gadget position. -/
def Directory.subtotalGuards (D : Directory) : Stmt :=
  sequence (D.reportedCounts.zipIdx.map fun z => Gadget.row D z.2 z.1)

private theorem map_count_true {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.map p).count true = xs.countP p := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> simp [h, ih]

/-- Every announced count equals the number of actually selected positions. -/
theorem Directory.subtotalGuards_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.subtotalGuards e (fun b => ∀ a : Fin D.reportedCounts.length,
      D.occurrences.countP (selected a.val b) = word b D.reportedCounts[a]) := by
  apply Prefix.checks_congr (sequence_checks D.reportedCounts.zipIdx
    (fun z => Gadget.row D z.2 z.1) e (fun z b => decide (word b z.1 = (D.occurrences.map (selected z.2 b)).count true))
    (fun z _ => Prefix.checks_congr (Gadget.row_checks D z.2 z.1 e) (fun _ => by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq])))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq, map_count_true]
  constructor
  · intro h a
    have hm : (D.reportedCounts[a],a.val) ∈ D.reportedCounts.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem a.isLt)
    exact (h _ hm).symm
  · intro h z hz
    have he := List.mem_zipIdx_iff_getElem?.mp hz
    have hi : z.2 < D.reportedCounts.length := by
      by_contra! hf
      simp [List.getElem?_eq_none_iff.mpr hf] at he
    have hfield := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans he)
    simpa [← hfield] using (h ⟨z.2,hi⟩).symm

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseCompiled.lean
section

/-! # Compiling a sparse private cell validator

The generated program guesses the private wire bank once. It checks each copy
of each site box, validates the advertised subtotals in binary, and returns
the signed sum of the passing assignments. Temporary one-hot banks contribute
exactly one extension of each passing assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open scoped Classical

/-- Both conditions on the list of advertised gadget counts. -/
def Directory.countGuards (D : Directory) : Stmt := .seq D.rangeGuard D.subtotalGuards

/-- The combined count check rejects unrecognized identifiers and verifies every announced subtotal. -/
theorem Directory.countGuards_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.countGuards e (fun b =>
      D.occurrences.all (selectedInRange D.reportedCounts.length b) = true ∧
        ∀ id : Fin D.reportedCounts.length, D.occurrences.countP (selected id.val b) = word b D.reportedCounts[id]) := by
  apply Prefix.checks_congr (Prefix.seq_checks (D.rangeGuard_checks e) (D.subtotalGuards_checks e))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, selectedInRange]

/-- Check an assignment to the cell's private and external wires. -/
def Directory.checkAssignment (D : Directory) : Stmt :=
  .seq D.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards)

/-- For an arbitrary physical wire assignment and incoming sign and guard, the
compiled sparse checker evaluates to the exact signed weight of the cell. -/
theorem Directory.value_checkAssignment (D : Directory) (e : List ℕ) (f : Flags) (v : List Bool) :
    value (D.checkAssignment.expand e) f v = TeamTape.haltWeight f.ok f.minus * D.weight (lookup v) := by
  let wires := @decide (∀ r ∈ D.records, r.Valid D.boxes (lookup v)) (Classical.propDecidable _)
  let counts := @decide (D.occurrences.all (selectedInRange D.reportedCounts.length (lookup v)) = true ∧
    ∀ id : Fin D.reportedCounts.length,
      D.occurrences.countP (selected id.val (lookup v)) = word (lookup v) D.reportedCounts[id]) (Classical.propDecidable _)
  let g := D.factorFlags (lookup v) ⟨f.ok && wires, f.minus⟩
  have hdata : Profile.data 0 (lookup v) = lookup v := funext fun i => by simp [Profile.data]
  calc
    value (D.checkAssignment.expand e) f v =
        value ((sweep (factorBody 0) D.blocks 0).expand e ++ D.countGuards.expand e)
          ⟨f.ok && wires, f.minus⟩ v := by
      simpa only [checkAssignment, Stmt.expand, wires] using D.recordGuards_checks e
        ((sweep (factorBody 0) D.blocks 0).expand e ++ D.countGuards.expand e) f v
    _ = value (D.countGuards.expand e) g v := by
      simpa only [hdata, g, factorFlags] using factor_sweep D 0 e (D.countGuards.expand e) ⟨f.ok && wires,f.minus⟩ v
    _ = TeamTape.haltWeight (g.ok && counts) g.minus := by
      simpa only [List.append_nil, value, counts] using D.countGuards_checks e [] g v
    _ = TeamTape.haltWeight f.ok f.minus * D.weight (lookup v) :=
      D.weight_eq_signedGuards (lookup v) f wires counts (by simp [wires]) (by simp [counts])

/-- The sole private-wire guessing block followed by the complete sparse validator. -/
def Directory.program (D : Directory) (privateWires : ℕ) : Stmt :=
  .seq (.loop (.lit privateWires) (.fixed .guess)) D.checkAssignment

/-- Complete signed cell multiplicity, including every private wire exactly once. -/
theorem Directory.value_program (D : Directory) (privateWires : ℕ) (e : List ℕ) (external : List Bool) :
    value ((D.program privateWires).expand e) ⟨true,false⟩ external =
      ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  have h : ((D.program privateWires).expand e) =
      List.replicate privateWires .guess ++ D.checkAssignment.expand e := by
    simp [program, Stmt.expand, NatExpr.eval, List.flatMap_def, List.map_const']
  rw [h, value_guessBlock]
  apply Finset.sum_congr rfl
  intro x _
  simp [D.value_checkAssignment, TeamTape.haltWeight]

/-- The finite stack instruction interpreter gives the same signed count when
supplied with the privately expanded stream and its verified execution budget. -/
theorem Directory.execute_program (D : Directory) (privateWires : ℕ) (external : List Bool) (t : ℕ)
    (h : budget ((D.program privateWires).expand []) ≤ t) :
    let ops := (D.program privateWires).expand []
    let start := ((⟨true,false⟩ : Flags), (.fetch : CellMacro.Phase))
    let input := bank (stream ops) external []
    VPVNP.RAMTape.StopsWithin code t start input ∧
      TeamStack.paths code negative t start input =
        ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  obtain ⟨hs,hv⟩ := execute ((D.program privateWires).expand []) ⟨true,false⟩ external t h
  exact ⟨hs,hv.trans (D.value_program privateWires [] external)⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellGadgetBudget.lean
section

/-! # Native bytecode clocks for announced gadget subtotals

A separate local flag square checks each announced count against the full
occurrence scan. These bounds charge its allocation and disposal, every prefix
candidate, all digit checks, and the unary offsets of reads into the physical bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem all_nodes (ts : List Term) : (Term.all ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.all,Term.nodes] at ih ⊢; omega

private theorem all_bounded (ts : List Term) (e : List ℕ) (A : ℕ) (h : ∀ t ∈ ts, t.Bounded e A) :
    (Term.all ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun t ht => h _ (.tail _ ht))⟩

/-- Each binary digit requires nine nodes in an equality and one conjunction. -/
theorem digitChecks_nodes (off : ℕ) (bits : List ℕ) (k : NatExpr) :
    (digitChecks off bits k).nodes = 10*bits.length+1 := by
  simp [digitChecks,all_nodes,List.map_map,Function.comp_def,Term.nodes,List.map_const']
  omega

/-- The digit comparisons read exactly the reported bit addresses behind the scratch bank. -/
theorem digitChecks_bounded (off : ℕ) (bits : List ℕ) (k : NatExpr) (e : List ℕ) {A : ℕ}
    (hb : ∀ b ∈ bits, off+b ≤ A) : (digitChecks off bits k).Bounded e A := by
  apply all_bounded
  intro t ht
  obtain ⟨bi,hbi,rfl⟩ := List.mem_map.mp ht
  exact (Term.bounded_equal ..).mpr ⟨hb _ (List.fst_mem_of_mem_zipIdx hbi),trivial⟩

/-- Charge the final announced-word comparison once per possible subtotal. -/
theorem finishCount_work_le (base off cap : ℕ) (bits : List ℕ) (e : List ℕ) {A N : ℕ}
    (hN : 10*bits.length+4 ≤ N) (hb : ∀ b ∈ bits, off+b ≤ A)
    (hf : ∀ k ≤ cap, Prefix.address base cap cap k ≤ A) :
    work (finishCount base off cap bits) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if _ = _ then _ else _)).length ≤ _
  have hflag := hf k (by omega)
  split <;> apply Term.work_guard_le
  · exact ⟨hflag,digitChecks_bounded off bits _ (k::e) hb⟩
  · simp only [Term.implies,Term.nodes,Prefix.nodes_flagTerm,digitChecks_nodes]; omega
  · exact hflag
  · simp [Term.nodes]; omega

private theorem cost_mono {A N N' : ℕ} (h : N ≤ N') : guardCost A N ≤ guardCost A N' := by
  unfold guardCost; gcongr

namespace Gadget

/-- A node cap covering both the occurrence transition test and final reported digits. -/
def nodeCap (M B : ℕ) := 4*factorNodeBound M+19 + (10*B+4)

/-- The scratch square contains every row/candidate address from zero to the final prefix. -/
theorem address_le_square {cap i k : ℕ} (hi : i ≤ cap) (hk : k ≤ cap) :
    Prefix.address 0 cap i k ≤ (cap+1)*(cap+1) := by
  calc
    _ ≤ cap*(cap+1)+cap := by unfold Prefix.address; rw [Nat.zero_add]; gcongr
    _ ≤ _ := by rw [Nat.succ_mul]; omega

/-- All initialization, occurrence transition and final-report guards for one ID. -/
theorem checker_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    let c := D.visitCount
    let s := (c+1)*(c+1)
    work (checker D id bits) e ≤ (c+2)*((c+1)*guardCost (s+A) (nodeCap M B)) := by
  let c := D.visitCount
  let s := (c+1)*(c+1)
  let n := nodeCap M B
  have hf (i k : ℕ) (hi : i ≤ c) (hk : k ≤ c) : Prefix.address 0 c i k ≤ s+A :=
    (address_le_square hi hk).trans (Nat.le_add_right _ _)
  have h₀ := Prefix.initGen_work_le 0 c (s+A) n e (by dsimp [n,nodeCap]; omega) (fun k hk => hf 0 k (by omega) hk)
  have hs := steps_work_le D c s id e h (fun i hi k hk => hf i k hi hk)
  have hn : 4*factorNodeBound M+19 ≤ n := Nat.le_add_right _ _
  have h₁ := hs.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_left (c+1) (cost_mono hn)))
  have h₂ := finishCount_work_le 0 s c bits e (N := n) (A := s+A)
    (by dsimp [n,nodeCap]; omega) (fun b hb => Nat.add_le_add_left (hbits _ hb) _) (fun k hk => hf c k le_rfl hk)
  simp only [checker,work_seq]
  apply (Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂)).trans
  change _ ≤ (c+2)*((c+1)*guardCost (s+A) n)
  rw [Nat.add_mul c 2, Nat.two_mul]
  omega

/-- Cost per ID, including both loops that allocate and discard the scratch flags. -/
def rowWork (cap M A B : ℕ) :=
  let s := (cap+1)*(cap+1)
  (cap+2)*((cap+1)*guardCost (s+A) (nodeCap M B))+13*s

theorem row_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    work (row D id bits) e ≤ rowWork D.visitCount M A B := by
  rw [row,work_localFlags]
  exact Nat.add_le_add_right (checker_work_le D id bits e h hlen hbits) _

end Gadget

/-- Sum every reported gadget ID, charging the actual static list and the maximal digit width. -/
theorem Directory.subtotalGuards_work_le (D : Directory) (e : List ℕ) {M A B : ℕ} (h : D.BoxBounds M A)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ B ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ D.reportedCounts.length*Gadget.rowWork D.visitCount M A B := by
  rw [subtotalGuards,work_sequence,List.map_map]
  apply (sum_map_le D.reportedCounts.zipIdx _ _ ?_).trans_eq (by rw [List.length_zipIdx])
  intro z hz
  obtain ⟨hl,ha⟩ := hbits z.1 (List.fst_mem_of_mem_zipIdx hz)
  exact Gadget.row_work_le D z.2 z.1 e h hl ha

/-- A fixed degree-eight work bound allowing cubic physical bank addresses. -/
theorem Directory.subtotalGuards_work_polynomial (D : Directory) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A) (hc : D.visitCount ≤ M) (hr : D.reportedCounts.length ≤ M) (ha : A ≤ 4*(M+1)^3)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ 5000*(M+2)^8 := by
  apply (D.subtotalGuards_work_le e h hbits).trans
  calc
    _ ≤ M*Gadget.rowWork M M (4*(M+1)^3) M := by dsimp [Gadget.rowWork,guardCost]; gcongr
    _ ≤ _ := by
      unfold Gadget.rowWork Gadget.nodeCap guardCost factorNodeBound
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8)]

/-- Private bytecode interpreter clock for every announced gadget subtotal combined. -/
theorem Directory.subtotalGuards_budget_polynomial (D : Directory) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A) (hc : D.visitCount ≤ M) (hr : D.reportedCounts.length ≤ M) (ha : A ≤ 4*(M+1)^3)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ b ∈ bits, b ≤ A) :
    budget (D.subtotalGuards.expand e) ≤ 25000*(M+2)^8+2 := by
  apply (budget_le _).trans
  change 5*work D.subtotalGuards e+2 ≤ _
  rw [show 25000 = 5*5000 by decide, Nat.mul_assoc]
  gcongr
  exact D.subtotalGuards_work_polynomial e h hc hr ha hbits

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCellAddressExecution.lean
section

/-! # Private wire guessing with uniquely forced site staging words

The actual sparse bytecode guesses one flat vector. Splitting that vector at
the private wire end realizes a pair of compact vectors. Whenever all the
staging checks force one word at each site, the bytecode therefore sums the
original local table product once for each wire assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing CellSparse CellMacro
open scoped Classical

private def splitGuess (m n : ℕ) : (Fin m → Bool) × (Fin n → Bool) ≃ (Fin (m+n) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i => f (Fin.castAdd n i),fun i => f (Fin.natAdd m i))
  left_inv p := by ext i <;> simp
  right_inv f := by
    funext i
    cases i using Fin.addCases <;> simp

variable {D m n s : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (aux : N.Site → ℕ)

/-- Local sparse bytecode sums precisely the product on the true shared wires, provided
its records check the site staging values and evaluate the constituent site tables. -/
theorem program_factor (dir : Directory) (table : N.Tables ℤ)
    (x : Fin (suppliedSize N cell c) → Bool)
    (expected : (Fin (guessedSize N cell c) → Bool) → ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool)
    (check : ∀ g a, dir.weight (lookup (bank N cell c aux g a x)) =
      if siteWords N cell c siteID aux a = expected g then factor N cell c edgeID portID table g x else 0)
    (env : List ℕ) :
    value ((dir.program (externalBase N cell c aux)).expand env) ⟨true,false⟩ (List.ofFn x) =
      ∑ g, factor N cell c edgeID portID table g x := by
  rw [Directory.value_program,externalBase,
    ← (splitGuess (guessedSize N cell c) (siteSize N cell c aux)).sum_comp,
    Fintype.sum_prod_type]
  change (∑ g, ∑ a, dir.weight (lookup (List.ofFn (Fin.append g a) ++ List.ofFn x))) = _
  simp only [List.ofFn_fin_append,List.append_assoc]
  change (∑ g, ∑ a, dir.weight (lookup (bank N cell c aux g a x))) = _
  simp only [check]
  exact sum_staged N cell c siteID aux expected _

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCellWireView.lean
section

/-! # Viewing one cell's physical wire inputs as a network assignment

Every incident edge has one unambiguous word, supplied at a crossing or
guessed at an internal wire. Extending these words by zero away from the
cell provides a full network assignment with exactly the local checker reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing
open scoped Classical

variable {D m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Complete the physical cable words at this cell to an assignment on the full layout. -/
noncomputable def assignment (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : N.Assignment := fun e k =>
  if hi : cell (N.src e) = c ∧ cell (N.dst e) = c then
    guessedWords N cell c edgeID g ⟨e,hi⟩ k
  else if ho : cell (N.src e) = c ∨ cell (N.dst e) = c then
    let cross : cell (N.src e) ≠ cell (N.dst e) := fun h => hi (by rcases ho with h'|h' <;> simp_all)
    suppliedWords N cell c edgeID portID x (.inl ⟨⟨e,cross⟩,ho⟩) k
  else false

/-- Every original site in the cell sees the completed assignment at every incident bit. -/
theorem assignment_wire (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val})
    (k : Fin (N.width e.val)) :
    (wire N cell c edgeID portID v e k).elim g x = assignment N cell c edgeID portID g x e.val k := by
  have hv : cell (N.src e.val) = c ∨ cell (N.dst e.val) = c := e.property.imp
    (fun h => (congrArg cell h).trans v.property) (fun h => (congrArg cell h).trans v.property)
  by_cases hs : cell (N.src e.val) = cell (N.dst e.val)
  · have hi : cell (N.src e.val) = c ∧ cell (N.dst e.val) = c := by rcases hv with h|h <;> simp_all
    simp only [assignment,dite_eq_left hi,wire,dite_eq_left hs]
    rfl
  · have hi : ¬ (cell (N.src e.val) = c ∧ cell (N.dst e.val) = c) := fun h => hs (h.1.trans h.2.symm)
    simp only [assignment,dite_eq_right hi,dite_eq_left hv,wire,dite_eq_right hs,Sum.elim_inr]
    rfl

/-- A local bank lookup at the canonical cable base reads this full assignment. -/
theorem assignment_at (aux : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val})
    (k : Fin (N.width e.val)) :
    CellSparse.lookup (bank N cell c aux g a x) (wireBase N cell c edgeID portID aux v e + k.val) =
      assignment N cell c edgeID portID g x e.val k :=
  (wire_at N cell c edgeID portID aux g a x v e k).trans (assignment_wire N cell c edgeID portID g x v e k)

/-- Complete the actual external port inputs of a cell by zero at other cells. -/
noncomputable def external (x : Fin (suppliedSize N cell c) → Bool) : Ports bits := fun p k =>
  if h : cell (N.attach p) = c then suppliedWords N cell c edgeID portID x (.inr ⟨p,h⟩) k else false

/-- The exterior word read at an attached argument port agrees with its physical
address in the supplied bit block. -/
theorem external_port (x : Fin (suppliedSize N cell c) → Bool) (v : {v : N.Site // cell v = c})
    (p : {p : P // N.attach p = v.val}) (k : Fin (bits p.val)) :
    x (port N cell c edgeID portID v p k) = external N cell c edgeID portID x p.val k := by
  have h := (congrArg cell p.property).trans v.property
  rw [external,dite_eq_left h]
  rfl

/-- Lookup at the external base yields the completed external-port assignment. -/
theorem external_at (aux : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val}) (k : Fin (bits p.val)) :
    CellSparse.lookup (bank N cell c aux g a x) (portBase N cell c edgeID portID aux v p + k.val) =
      external N cell c edgeID portID x p.val k :=
  (port_at N cell c edgeID portID aux g a x v p k).trans (external_port N cell c edgeID portID x v p k)

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/HittingSetHybrid.lean
section

/-! # The first vanishing generator substitution

Section 14 specializes the seed positions outside a design row and the later
target variables. It produces a nonzero polynomial in one distinguished
variable with the generator coordinate as a formal root, and retains the
individual degree bound in that variable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace HittingSet

open MvPolynomial

variable {K α β : Type*} [Field K] {s : ℕ}

/-- The point after the first `k` target coordinates have been replaced by generator outputs. -/
def hybridPoint (g : Fin s → MvPolynomial β K) (k : ℕ)
    (t : β → K) (x : Fin s → K) (j : Fin s) : K :=
  if j.val < k then eval t (g j) else x j

/-- The generator substitution followed by evaluation is the composite point evaluation. -/
theorem eval_substitute (g : α → MvPolynomial β K) (t : β → K) (p : MvPolynomial α K) :
    eval t (aeval g p) = eval (fun j => eval t (g j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

/-- If full substitution kills the target, a first step kills it at every point. -/
theorem first_vanishing [Infinite K] {p : MvPolynomial (Fin s) K} (hp : p ≠ 0)
    {g : Fin s → MvPolynomial β K} (hg : aeval g p = 0) :
    ∃ i : Fin s, (∃ t x, eval (hybridPoint g i.val t x) p ≠ 0) ∧
      ∀ t x, eval (hybridPoint g (i.val + 1) t x) p = 0 := by
  classical
  let dead (k : ℕ) := ∀ t x, eval (hybridPoint g k t x) p = 0
  have hs : dead s := by
    intro t x
    have h : hybridPoint g s t x = fun j => eval t (g j) := by funext j; simp [hybridPoint]
    rw [h, ← eval_substitute, hg, map_zero]
  have h0 : ¬ dead 0 := by
    intro h
    apply hp
    apply MvPolynomial.funext
    intro x
    have hx : hybridPoint g 0 0 x = x := by funext j; simp [hybridPoint]
    rw [map_zero, ← hx]
    exact h 0 x
  have hex : ∃ k, dead k := ⟨s, hs⟩
  have hl := Nat.find_min' hex hs
  have hn := Nat.find_spec hex
  generalize he : Nat.find hex = k at hl hn
  cases k with
  | zero => exact (h0 hn).elim
  | succ i =>
    have hi : ¬ dead i := Nat.find_min hex (by omega)
    unfold dead at hi
    push Not at hi
    exact ⟨⟨i, by omega⟩, by simpa [dead] using hi, hn⟩

/-- Retain the variables of a row as indeterminates and fix every other seed coordinate. -/
noncomputable def seedOnRow (row : α ↪ β) (t : β → K) : β → MvPolynomial α K :=
  Function.extend row X (fun j => C (t j))

/-- Each retained position keeps its original variable. -/
theorem seedOnRow_row (row : α ↪ β) (t : β → K) (a : α) :
    seedOnRow row t (row a) = X a := row.injective.extend_apply ..

/-- Specializing the surviving row to its original values recovers the full seed point. -/
theorem eval_seedOnRow (row : α ↪ β) (t : β → K) (j : β) :
    eval (t ∘ row) (seedOnRow row t j) = t j := by
  classical
  by_cases h : ∃ a, row a = j
  · obtain ⟨a, rfl⟩ := h
    simp [seedOnRow_row]
  · rw [seedOnRow, Function.extend_apply' _ _ _ h, eval_C]

/-- One distinguished target variable stays free while earlier generator outputs are
inserted and later variables are set to constants. -/
noncomputable def hybridCoordinate (i j : Fin s) (v : Fin s → MvPolynomial α K)
    (x : Fin s → K) : Polynomial (MvPolynomial α K) :=
  if j < i then Polynomial.C (v j) else if j = i then Polynomial.X
  else Polynomial.C (C (x j))

/-- The univariate formal polynomial `B(X,Z)` before the first vanishing step. -/
noncomputable def hybridPolynomial (p : MvPolynomial (Fin s) K) (i : Fin s)
    (v : Fin s → MvPolynomial α K) (x : Fin s → K) : Polynomial (MvPolynomial α K) :=
  eval₂ (Polynomial.C.comp C) (fun j => hybridCoordinate i j v x) p

private theorem eval_hybridPolynomial (p : MvPolynomial (Fin s) K) (i : Fin s)
    (v : Fin s → MvPolynomial α K) (x : Fin s → K) (a : α → K) (z : K) :
    Polynomial.eval₂ (eval a) z (hybridPolynomial p i v x) =
      eval (fun j => if j < i then eval a (v j) else if j = i then z else x j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [hybridPolynomial]
  | add p q hp hq => simpa [hybridPolynomial] using congrArg₂ (· + ·) hp hq
  | mul_X p j hp =>
    simp only [hybridPolynomial, eval₂_mul, eval₂_X, Polynomial.eval₂_mul, map_mul, eval_X] at *
    rw [hp]
    by_cases hji : j < i <;> by_cases hje : j = i <;> simp [hybridCoordinate, hji, hje]

/-- Specialization preserves the individual degree bound in the distinguished variable. -/
theorem hybridPolynomial_natDegree_le (p : MvPolynomial (Fin s) K) (i : Fin s)
    (v : Fin s → MvPolynomial α K) (x : Fin s → K) :
    (hybridPolynomial p i v x).natDegree ≤ p.degreeOf i := by
  classical
  unfold hybridPolynomial
  conv_lhs => rw [p.as_sum]
  simp only [eval₂_sum, eval₂_monomial]
  simp_rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  apply (Polynomial.natDegree_C_mul_le ..).trans
  apply (Polynomial.natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ j, m j * (hybridCoordinate i j v x).natDegree :=
      Finset.sum_le_sum fun _ _ => Polynomial.natDegree_pow_le
    _ = m i := by
      rw [Finset.sum_eq_single i]
      · simp [hybridCoordinate]
      · intro j _ hji
        by_cases hj : j < i <;> simp [hybridCoordinate, hj, hji]
      · simp
    _ ≤ p.degreeOf i := monomial_le_degreeOf i hm

/-- For a row-indexed generator, the specialized polynomial has the original hard
polynomial as a root. The polynomial is nonzero and its degree in the distinguished
variable is at most the corresponding individual degree of the target. -/
theorem hybrid_root [Infinite K] (row : Fin s → α ↪ β) (f : MvPolynomial α K)
    {p : MvPolynomial (Fin s) K} (hp : p ≠ 0)
    (hzero : aeval (fun j => rename (row j) f) p = 0) :
    ∃ (i : Fin s) (t : β → K) (x : Fin s → K),
      let g := fun j => aeval (seedOnRow (row i) t) (rename (row j) f)
      let B := hybridPolynomial p i g x
      B ≠ 0 ∧ Polynomial.eval f B = 0 ∧ B.natDegree ≤ p.degreeOf i := by
  classical
  let G := fun j => rename (row j) f
  obtain ⟨i, ⟨t, x, hbefore⟩, hafter⟩ := first_vanishing hp hzero
  refine ⟨i, t, x, ?_⟩
  let e := seedOnRow (row i) t
  let v := fun j => aeval e (G j)
  let B := hybridPolynomial p i v x
  have vself : v i = f := by
    change aeval e (rename (row i) f) = _
    rw [aeval_rename]
    have he : e ∘ row i = X := funext (seedOnRow_row (row i) t)
    rw [he, aeval_X_left_apply]
  have hv (a : α → K) (j : Fin s) : eval a (v j) = eval (fun l => eval a (e l)) (G j) :=
    eval_substitute ..
  refine ⟨?_, ?_, hybridPolynomial_natDegree_le ..⟩
  · intro hz
    change B = 0 at hz
    have h := eval_hybridPolynomial p i v x (t ∘ row i) (x i)
    change Polynomial.eval₂ _ _ B = _ at h
    rw [hz, Polynomial.eval₂_zero] at h
    apply hbefore
    convert h.symm using 3
    funext j
    rw [hv]
    simp only [e, eval_seedOnRow, hybridPoint, G]
    split_ifs with h1 h2 h3 <;> first | rfl | subst_vars; rfl | exfalso; omega
  · apply MvPolynomial.funext
    intro a
    have h := eval_hybridPolynomial p i v x a (eval a f)
    change Polynomial.eval₂ _ _ B = _ at h
    change (eval a) (Polynomial.eval f B) = (eval a) 0
    rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, h]
    have hz := hafter (fun l => eval a (e l)) x
    convert hz using 3
    funext j
    change (if j < i then eval a (v j) else if j = i then eval a f else x j) =
      (if j.val < i.val + 1 then eval (fun l => eval a (e l)) (G j) else x j)
    rw [← hv, ← vself]
    split_ifs with h1 h2 h3 <;> first | rfl | subst_vars; rfl | exfalso; omega

end HittingSet

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/HittingSetHasseCircuit.lean
section

/-! # Hasse coefficient extraction on circuits

Interpolation in one scalar variable bounds the circuit size of a Hasse
derivative without dividing by a factorial. This works in every characteristic
over the infinite ambient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace HittingSet

open MvPolynomial VPVNP
open scoped Classical

variable {K σ : Type*} [Field K]

/-- Summing finitely many circuit outputs costs at most one addition per summand. -/
theorem circuitSize_finsetSum_le {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ K)
    (T : ℕ) (h : ∀ i ∈ S, circuitSize (f i) ≤ T) :
    circuitSize (∑ i ∈ S, f i) ≤ S.card * (T+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (circuitSize_C (σ := σ) (0 : K)).le
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    exact (circuitSize_binOp_le .add (f i) _).trans (by
      have h1 := h i (Finset.mem_insert_self ..)
      have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      omega)

/-- The designated free variable `none` is shifted by a field scalar. -/
noncomputable def shiftZ (a : K) (p : MvPolynomial (Option σ) K) : MvPolynomial (Option σ) K :=
  aeval (fun j => j.elim (X none + C a) (fun i => X (some i))) p

/-- A single additional shared gate implements the scalar shift in the distinguished variable. -/
theorem circuitSize_shiftZ (a : K) (p : MvPolynomial (Option σ) K) :
    circuitSize (shiftZ a p) ≤ 1 + circuitSize p := by
  let P : Program K (Option σ) 1 := Program.snoc .nil .add (.var none) (.const a)
  let r : Option σ → Ref K (Option σ) 1 := fun j => j.elim (.gate 0) (fun i => .var (some i))
  have hr : (fun j => (⟨P, r j⟩ : Circuit K (Option σ) 1).polynomial) =
      fun j => j.elim (X none + C a) (fun i => X (some i)) := by
    funext j
    cases j <;> rfl
  simpa only [shiftZ, hr] using circuitSize_aeval_shared P r p

private theorem eval_shiftZ (a z : K) (y : σ → K) (p : MvPolynomial (Option σ) K) :
    eval (fun j => j.elim z y) (shiftZ a p) = eval (fun j => j.elim (z+a) y) p := by
  rw [shiftZ, eval_substitute]
  congr 2
  funext j
  cases j <;> simp

/-- A Hasse derivative of a polynomial of individual degree below the number of nodes is
a fixed scalar linear combination of translates, including in positive characteristic. -/
theorem hasse_eq_sum_shiftZ [Infinite K] (S : Finset K) (k : ℕ)
    (B : Polynomial (MvPolynomial σ K)) (hdeg : B.natDegree < S.card) :
    (optionEquivLeft K σ).symm (B.hasseDeriv k) =
      ∑ a ∈ S, shiftZ a ((optionEquivLeft K σ).symm B) *
        C ((Lagrange.basis S id a).coeff k) := by
  classical
  apply MvPolynomial.funext
  intro x
  let y : σ → K := x ∘ some
  let z := x none
  have hx : x = fun j => j.elim z y := by funext j; cases j <;> rfl
  rw [hx, optionEquivLeft_elim_eval, AlgEquiv.apply_symm_apply, ← Polynomial.hasseDeriv_map,
    ← Polynomial.taylor_coeff]
  let T := Polynomial.taylor z (B.map (eval y))
  have hd : T.degree < S.card := by
    refine T.degree_le_natDegree.trans_lt ?_
    exact_mod_cast ((Polynomial.natDegree_taylor ..).trans_le (Polynomial.natDegree_map_le ..)).trans_lt hdeg
  have hI := Lagrange.eq_interpolate (v := id) (s := S) Function.injective_id.injOn hd
  change T.coeff k = _
  conv_lhs => rw [hI, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  simp only [map_sum, map_mul, eval_C, Polynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [eval_shiftZ, optionEquivLeft_elim_eval, AlgEquiv.apply_symm_apply]
  simp [T, Polynomial.taylor_apply, Polynomial.eval_comp, add_comm]

/-- With `D+1` scalar nodes and a size-`m` input, extraction costs at most
`(D+1)*(m+3)` binary gates, independently of the characteristic or derivative order. -/
theorem circuitSize_hasse_le [Infinite K] (D k : ℕ) (B : Polynomial (MvPolynomial σ K))
    (hD : B.natDegree ≤ D) :
    circuitSize ((optionEquivLeft K σ).symm (B.hasseDeriv k)) ≤
      (D+1) * (circuitSize ((optionEquivLeft K σ).symm B) + 3) := by
  classical
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq K (D+1)
  rw [hasse_eq_sum_shiftZ S k B (by omega)]
  let m := circuitSize ((optionEquivLeft K σ).symm B)
  refine (circuitSize_finsetSum_le S _ (m+2) ?_).trans_eq ?_
  · intro a _
    apply (circuitSize_binOp_le .mul ..).trans
    simp only [circuitSize_C, add_zero]
    have h := circuitSize_shiftZ a ((optionEquivLeft K σ).symm B)
    omega
  · rw [hS]

end HittingSet

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DecisionDeformationIncidence.lean
section

/-! # Generic finite fibers of an affine map in equal dimensions

For a domain of transcendence degree at most `d`, every coordinate satisfies
a nonzero polynomial over the formal ring in the `d` outputs. Keep one
nonzero coefficient from each such relation. A nonzero function on the domain
also divides the image of a nonzero polynomial in the outputs. Thus a single
choice of output values avoids that function's zero set and gives finite
fibers, even after field extension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open MvPolynomial

variable {E A : Type*} [Field E] [CommRing A] [IsDomain A] [Algebra E A] {d : ℕ}

omit [IsDomain A] in
private theorem coordinate_relation (g : Fin d → A)
    (dimension : Algebra.trdeg E A ≤ d) (x : A) :
    ∃ p : Polynomial (MvPolynomial (Fin d) E), p ≠ 0 ∧ p.eval₂ (aeval g).toRingHom x = 0 := by
  let v : Fin (d+1) → A := Fin.cons (α := fun _ => A) x g
  have dep : ¬ AlgebraicIndependent E v := by
    intro ind
    have h := ind.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr dimension)
    simp at h
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨f, hf, hne⟩ := dep
  let e := finSuccEquiv E d
  let ev := (Polynomial.eval₂RingHom (aeval g).toRingHom x).comp e.toRingHom
  have hev : ev = (aeval v).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ev, e, finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ev, e, v, finSuccEquiv_X_zero]
      · simp [ev, e, v, finSuccEquiv_X_succ]
  exact ⟨e f, fun h => hne (e.injective (h.trans (map_zero e).symm)),
    (RingHom.congr_fun hev f).trans hf⟩

/-- A nonzero test in the target coordinates whose nonvanishing makes every
geometric fiber finite on the recorded coordinates and disjoint from the zero
set of the given function. -/
theorem generic_finite_fiber_test (g : Fin d → A) (dimension : Algebra.trdeg E A ≤ d)
    {m : ℕ} (coords : Fin m → A) (avoid : A) (hn : avoid ≠ 0) :
    ∃ test : MvPolynomial (Fin d) E, test ≠ 0 ∧ ∀ (L : Type*) [Field L] [Algebra E L]
      (b : Fin d → L), aeval b test ≠ 0 →
      (Set.range fun h : {h : A →ₐ[E] L // ∀ i, h (g i) = b i} =>
        fun j => h.val (coords j)).Finite ∧
      ∀ h : A →ₐ[E] L, (∀ i, h (g i) = b i) → h avoid ≠ 0 := by
  classical
  let φ := aeval (R := E) g
  let := φ.toRingHom.toAlgebra
  have algebraic (x : A) : IsAlgebraic (MvPolynomial (Fin d) E) x := coordinate_relation g dimension x
  obtain ⟨f, hf, a, ha⟩ := (algebraic avoid).exists_nonzero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
  choose p hp hroot using fun j => algebraic (coords j)
  have coeff (j : Fin m) : ∃ k, (p j).coeff k ≠ 0 := by
    by_contra! hall
    exact hp j (Polynomial.ext (by simpa using hall))
  choose k hk using coeff
  let test := f * ∏ j, (p j).coeff (k j)
  refine ⟨test, mul_ne_zero hf (Finset.prod_ne_zero_iff.mpr fun j _ => hk j), fun L _ _ b ht => ?_⟩
  let ev := aeval (R := E) b
  have good : ev f ≠ 0 ∧ ∀ j, ev ((p j).coeff (k j)) ≠ 0 := by
    simpa [test, Finset.prod_ne_zero_iff, ev] using ht
  have cmp (h : A →ₐ[E] L) (he : ∀ i, h (g i) = b i) : h.comp φ = ev := by
    ext i
    simpa [φ, ev] using he i
  have nz (j : Fin m) : (p j).map ev.toRingHom ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : Polynomial L => p.coeff (k j)) h
    exact good.2 j (by simpa using h0)
  constructor
  · apply (Set.Finite.pi' fun j => Polynomial.finite_setOfPred_isRoot (nz j)).subset
    rintro _ ⟨⟨h, he⟩, rfl⟩ j
    have root := congrArg h (hroot j)
    change h.toRingHom ((p j).eval₂ φ.toRingHom (coords j)) = h.toRingHom 0 at root
    rw [Polynomial.hom_eval₂, map_zero, show h.toRingHom.comp φ.toRingHom = ev.toRingHom from
      congrArg AlgHom.toRingHom (cmp h he)] at root
    exact (Polynomial.eval_map ..).trans root
  · intro h he hz
    apply good.1
    rw [← cmp h he]
    change h (φ f) = 0
    change φ f = avoid * a at ha
    rw [ha, map_mul, hz, zero_mul]

private theorem eval_along_line {L : Type*} [Field L] [Algebra E L] (u : Fin d → E)
    (t : L) (test : MvPolynomial (Fin (d+1)) E) :
    Polynomial.aeval t (aeval (Fin.cons (α := fun _ => Polynomial E) Polynomial.X
      (fun i => Polynomial.X * Polynomial.C (u i))) test) =
      aeval (Fin.cons (α := fun _ => L) t (fun i => t * algebraMap E L (u i))) test := by
  let slopes := Fin.cons (α := fun _ => Polynomial E) Polynomial.X
    (fun i => Polynomial.X * Polynomial.C (u i))
  let b := Fin.cons (α := fun _ => L) t (fun i => t * algebraMap E L (u i))
  have comp : (Polynomial.aeval (R := E) t).comp (aeval slopes) = aeval (R := E) b := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slopes, b]
    · simpa [slopes, b] using mul_comm (algebraMap E L (u j)) t
  exact DFunLike.congr_fun comp test

/-- Choose a line of ground-field slopes through the origin avoiding the
test at its generic point, over every extension containing a transcendental
value of the line parameter. -/
theorem generic_line_avoids (K : Type*) [Field K] [Infinite K] [Algebra K E]
    {test : MvPolynomial (Fin (d+1)) E} (htest : test ≠ 0) :
    ∃ c : Fin d → K, ∀ (L : Type*) [Field L] [Algebra E L] (t : L),
      Transcendental E t →
      aeval (Fin.cons (α := fun _ => L) t (fun i => t * algebraMap E L (algebraMap K E (c i)))) test ≠ 0 := by
  obtain ⟨a, ha⟩ := Generator.exists_base_nonzero K (p := test * X 0) (mul_ne_zero htest (X_ne_zero _))
  have hn : eval (algebraMap K E ∘ a) test ≠ 0 ∧ algebraMap K E (a 0) ≠ 0 := by simpa using ha
  let c (i : Fin d) := a i.succ / a 0
  let slopes := Fin.cons (α := fun _ => Polynomial E) Polynomial.X
    (fun i => Polynomial.X * Polynomial.C (algebraMap K E (c i)))
  let P := aeval slopes test
  have p_ne : P ≠ 0 := by
    intro hz
    have he := eval_along_line (fun i => algebraMap K E (c i)) (algebraMap K E (a 0)) test
    change Polynomial.aeval (algebraMap K E (a 0)) P = _ at he
    rw [hz, map_zero] at he
    have b : Fin.cons (α := fun _ => E) (algebraMap K E (a 0))
        (fun i => algebraMap K E (a 0) * algebraMap E E (algebraMap K E (c i))) = algebraMap K E ∘ a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · change algebraMap K E (a 0) * algebraMap K E (a j.succ / a 0) = algebraMap K E (a j.succ)
        rw [map_div₀, mul_div_cancel₀ _ hn.2]
    rw [b] at he
    exact hn.1 he.symm
  refine ⟨c, fun L _ _ t htrans => ?_⟩
  rw [← eval_along_line (fun i => algebraMap K E (c i)) t test]
  exact fun he => p_ne (transcendental_iff_injective.mp htrans (he.trans (map_zero _).symm))

end Decision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DecisionDeformationMotion.lean
section

/-! # Moving the isolated zero into a dense open

In the coordinate ring of the variety times the parameter line, test the map
`(t, G₁+tℓ₁, …, G_d+tℓ_d)` against a general line `(t,tc₁,…,tc_d)`.
The fiber over a transcendental parameter is finite on all affine coordinates
and avoids the specified hypersurface. The special fiber still contains the
chosen isolated point, through which a horizontal curve passes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open Polynomial
variable {K E A : Type*} [Field K] [Infinite K] [Field E] [Algebra K E]
  [CommRing A] [IsDomain A] [Algebra E A] [Algebra.FiniteType E A]

/-- Transcendence degree of an affine domain is the height of a closed
point. This identifies the algebraic dependence count in the incidence
argument with the number of equations in the local cut. -/
theorem trdeg_at_closed_point {d : ℕ} (m : Ideal A) [m.IsMaximal] (height : m.height = d) :
    Algebra.trdeg E A = d := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg E A
  obtain ⟨he, hdim⟩ := Branch.dimension_of_normalization m n g hinj hint
  have nd : n = d := by exact_mod_cast (hdim.symm.trans (he.symm.trans (congrArg _ height)))
  let R := MvPolynomial (Fin n) E
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsScalarTower E R A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin n) E).algebraMap_comp (A := A)
  simpa [nd] using hb.lift_cardinalMk_eq_trdeg.symm

/-- The tuple of deformed equations, with constant perturbations chosen over
the ground field. -/
noncomputable def movingEquations {d : ℕ} (G ℓ : Fin d → A) (c : Fin d → K) :
    Fin d → Polynomial A :=
  fun i => perturbEquation (G i) (ℓ i - algebraMap E A (algebraMap K E (c i)))

/-- Values of the affine coordinates on the geometric fiber at `t`. -/
def movingFiber {d n : ℕ} {L : Type*} [Field L] [Algebra E L] (t : L)
    (coords : Fin n → A) (Q : Fin d → Polynomial A) : Set (Fin n → L) :=
  Set.range fun h : {h : Polynomial A →ₐ[E] L // h X = t ∧ ∀ i, h (Q i) = 0} =>
    fun j => h.val (C (coords j))

/-- Ground-field perturbations give finite generic fibers entirely in the
chosen dense open and a horizontal irreducible curve through the chosen
special zero. The open is specified by any nonzero polynomial function
on the total space, so it may include a Jacobian condition. -/
theorem move_isolated_zero (K : Type*) [Field K] [Infinite K] [Algebra K E] {d n : ℕ}
    (m : Ideal A) [m.IsMaximal] (height : m.height = d) (G ℓ : Fin d → A)
    (isolated : m ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (coords : Fin n → A) (avoid : Polynomial A) (hn : avoid ≠ 0) :
    ∃ c : Fin d → K, let Q := movingEquations (E := E) G ℓ c
      (∃ P ∈ (Ideal.span (Set.range Q)).minimalPrimes, P < m.comap constantCoeff ∧
        ringKrullDim (Polynomial A ⧸ P) = 1 ∧
        Function.Injective (Polynomial.aeval (R := E) (Ideal.Quotient.mk P X))) ∧
      ∀ (L : Type*) [Field L] [Algebra E L] (t : L), Transcendental E t →
        (movingFiber (E := E) t coords Q).Finite ∧
        ∀ h : Polynomial A →ₐ[E] L, h X = t → (∀ i, h (Q i) = 0) → h avoid ≠ 0 := by
  let outs := Fin.cons (α := fun _ => Polynomial A) X (fun i => perturbEquation (G i) (ℓ i))
  have dim : Algebra.trdeg E (Polynomial A) = ↑(d+1) := by
    rw [← trdeg_add_eq E A, trdeg_at_closed_point (E := E) m height, Polynomial.trdeg_of_isDomain,
      Nat.cast_succ]
  obtain ⟨test, htest, fiber⟩ := generic_finite_fiber_test (E := E) outs dim.le
    (fun j => C (coords j)) avoid hn
  obtain ⟨c, line⟩ := generic_line_avoids K htest
  let Q := movingEquations (E := E) G ℓ c
  refine ⟨c, deformation_curve (E := E) G (fun i => ℓ i - algebraMap E A (algebraMap K E (c i)))
    m height isolated, ?_⟩
  intro L _ _ t ht
  let b := Fin.cons (α := fun _ => L) t (fun i => t * algebraMap E L (algebraMap K E (c i)))
  obtain ⟨fin, good⟩ := fiber L b (line L t ht)
  have values (h : Polynomial A →ₐ[E] L) (hX : h X = t) (hQ : ∀ i, h (Q i) = 0) :
      ∀ i, h (outs i) = b i := by
    intro i
    refine Fin.cases hX (fun j => ?_) i
    have hs := hQ j
    change h (C (G j) + X * C (ℓ j - algebraMap E A (algebraMap K E (c j)))) = 0 at hs
    rw [map_add, map_mul, map_sub, map_sub, hX, mul_sub, ← add_sub_assoc, sub_eq_zero] at hs
    have hc : h (C (algebraMap E A (algebraMap K E (c j)))) = algebraMap E L (algebraMap K E (c j)) :=
      h.commutes _
    simpa only [outs, b, Fin.cons_succ, perturbEquation, map_add, map_mul, hX, hc] using hs
  refine ⟨fin.subset ?_, fun h hX hQ => good h (values h hX hQ)⟩
  rintro _ ⟨⟨h, hX, hQ⟩, rfl⟩
  exact ⟨⟨h, values h hX hQ⟩, rfl⟩

end Decision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DecisionDeformationFractionField.lean
section

/-! # The function field of the deformation curve

A dominant parameter on a one-dimensional affine domain gives a finite extension
of the rational function field. The two explicit homomorphisms below evaluate
polynomials and rational functions at that same parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open scoped nonZeroDivisors

variable (E : Type*) {A : Type*} [Field E] [CommRing A] [IsDomain A] [Algebra E A]

/-- Evaluate a parameter polynomial in the coordinate ring and include its value
in the curve's fraction field. -/
noncomputable def parameterPolynomialMap (t : A) : Polynomial E →+* FractionRing A :=
  (algebraMap A (FractionRing A)).comp (Polynomial.aeval (R := E) t).toRingHom

/-- The rational-function embedding induced by a dominant parameter. -/
noncomputable def parameterFractionMap (t : A) (ht : Function.Injective (Polynomial.aeval (R := E) t)) :
    FractionRing (Polynomial E) →+* FractionRing A :=
  IsFractionRing.lift (g := parameterPolynomialMap E t) ((IsFractionRing.injective A _).comp ht)

/-- The rational-function embedding extends polynomial evaluation. -/
theorem parameterFractionMap_polynomial (t : A) (ht : Function.Injective (Polynomial.aeval (R := E) t))
    (p : Polynomial E) :
    parameterFractionMap E t ht (algebraMap _ (FractionRing (Polynomial E)) p) =
      parameterPolynomialMap E t p :=
  IsFractionRing.lift_algebraMap _ _

private theorem fraction_trdeg_one [Algebra.FiniteType E A] (hd : ringKrullDim A = 1) :
    Algebra.trdeg E (FractionRing A) = 1 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := A)
  have hh : (m.height : WithBot ℕ∞) = 1 :=
    (Branch.affineDomain_point_height (K := E) m).trans hd
  have h1 := trdeg_at_closed_point (E := E) (d := 1) m (by exact_mod_cast hh)
  have : Algebra.IsAlgebraic A (FractionRing A) := IsLocalization.isAlgebraic _ A⁰
  rw [← trdeg_add_eq E A, trdeg_eq_zero (R := A), add_zero, h1, Nat.cast_one]

/-- A compatible embedding of the rational parameter field has finite degree
in the function field of an affine integral curve. -/
theorem affineCurveFraction_finite [Algebra.FiniteType E A] (hd : ringKrullDim A = 1)
    [Algebra (FractionRing (Polynomial E)) (FractionRing A)]
    [IsScalarTower E (FractionRing (Polynomial E)) (FractionRing A)] :
    FiniteDimensional (FractionRing (Polynomial E)) (FractionRing A) := by
  let K := FractionRing (Polynomial E)
  let L := FractionRing A
  have : Algebra.IsAlgebraic (Polynomial E) K := IsLocalization.isAlgebraic _ (Polynomial E)⁰
  have hK : Algebra.trdeg E K = 1 := by
    rw [← trdeg_add_eq E (Polynomial E), trdeg_eq_zero (R := Polynomial E), add_zero, Polynomial.trdeg_of_isDomain]
  have hL : Algebra.trdeg E L = 1 := fraction_trdeg_one E hd
  have h := lift_trdeg_add_eq E K L
  rw [hK, hL, Cardinal.lift_one, Cardinal.lift_one] at h
  have : Algebra.IsAlgebraic K L := trdeg_eq_zero_iff.mp (by
    by_contra hne
    have hpos := Cardinal.lift_le.mpr (Cardinal.one_le_iff_ne_zero.mpr hne)
    rw [Cardinal.lift_one] at hpos
    have hbad := (add_le_add_right hpos 1).trans h.le
    norm_num at hbad)
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization _ A⁰
  have : Algebra.EssFiniteType E L := Algebra.EssFiniteType.comp E A L
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp E K L
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- The maps evaluating the parameter determine the two scalar towers needed for
places of the function field, and make the function field a finite extension. -/
theorem affineCurveParameter [Algebra.FiniteType E A] (t : A)
    (ht : Function.Injective (Polynomial.aeval (R := E) t)) (hd : ringKrullDim A = 1) :
    letI := (parameterPolynomialMap E t).toAlgebra
    letI := (parameterFractionMap E t ht).toAlgebra
    IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) (FractionRing A) ∧
      IsScalarTower E (FractionRing (Polynomial E)) (FractionRing A) ∧
      FiniteDimensional (FractionRing (Polynomial E)) (FractionRing A) := by
  let := (parameterPolynomialMap E t).toAlgebra
  let := (parameterFractionMap E t ht).toAlgebra
  have hpoly : IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) (FractionRing A) :=
    .of_algebraMap_eq (fun p => (parameterFractionMap_polynomial E t ht p).symm)
  have : IsScalarTower E (Polynomial E) (FractionRing A) := .of_algebraMap_eq (fun x => by
    change algebraMap E (FractionRing A) x = algebraMap A (FractionRing A)
      (Polynomial.aeval t (Polynomial.C x))
    rw [Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply])
  have hE : IsScalarTower E (FractionRing (Polynomial E)) (FractionRing A) :=
    IsScalarTower.to₁₃₄ E (Polynomial E) _ _
  exact ⟨hpoly, hE, affineCurveFraction_finite E hd⟩

end Decision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveComponentField.lean
section

/-!
# The rational parameter field on a prime component

For the quotient domain `A` of the deformation component, evaluate the
parameter polynomial at the image of `t`, then pass to `Frac(A)`. Dominance
makes this map injective and gives the embedding of `K(t)` into the same
fraction field. The towers below let the graph, point and valuation-ring maps
all act on this one field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Decision

/-- The scalar towers on the component and its fraction field, including the
identity of the deformation parameter in the component ring. -/
theorem component_scalar_towers (K : Type*) {A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] (a : A) (ha : Function.Injective (Polynomial.aeval (R := K) a)) :
    letI := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
    letI := (parameterFractionMap K a ha).toAlgebra
    IsScalarTower (Polynomial K) A (FractionRing A) ∧
      IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) (FractionRing A) ∧
      IsScalarTower K (FractionRing (Polynomial K)) (FractionRing A) ∧
      IsScalarTower K (Polynomial K) A ∧ a = algebraMap (Polynomial K) A Polynomial.X := by
  let := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
  let := (parameterFractionMap K a ha).toAlgebra
  have hA : IsScalarTower (Polynomial K) A (FractionRing A) := inferInstance
  have hT : IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) (FractionRing A) :=
    .of_algebraMap_eq fun p => (parameterFractionMap_polynomial K a ha p).symm
  have hKA : IsScalarTower K (Polynomial K) A := .of_algebraMap_eq fun z => (Polynomial.aeval_C a z).symm
  have : IsScalarTower K (Polynomial K) (FractionRing A) :=
    IsScalarTower.to₁₂₄ K (Polynomial K) A (FractionRing A)
  exact ⟨hA, hT, IsScalarTower.to₁₃₄ K (Polynomial K) _ _, hKA, (Polynomial.aeval_X a).symm⟩

end Branch

end BorderVNP
end Computability
end OAI

end
