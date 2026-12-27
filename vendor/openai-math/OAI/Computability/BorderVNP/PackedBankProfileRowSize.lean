-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISATypedBudget
import OAI.Computability.BorderVNP.CellPacketPhysical
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.VPVNP.ProjectionDegree
import OAI.Computability.BorderVNP.PackedBankBoxOrdinal
import OAI.Computability.QuantumFactoring.BitStackIncrement
import OAI.Computability.BorderVNP.CellTypedRecordSize
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
import OAI.Computability.BorderVNP.PackedBankProfileWidths

-- OAI/Computability/BorderVNP/RoutingISATypedHistoryBounds.lean
section

/-! # Resource bounds for every chronological prepared cell path

All branch choices are made inside a private clocked table. Each owned row probes
its own published length. Preparing the table adds only ordinary RAM instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellDispatch CellMacro.Generator CompactMachine

private theorem choice_length {Q : Type*} {d : ℕ} {P : TeamPrivateTape.Table Q d}
    {n q t bs out u} (run : TeamPrivateFragment.Run P n q t bs out u) : bs.length ≤ n := by
  induction run with
  | stop => exact le_rfl
  | one _ _ ih => exact Nat.le_succ_of_le ih
  | two _ _ _ ih => exact Nat.succ_le_succ ih

private theorem scan_bounds {w n : ℕ} (gen : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (f : Frame) (m : Memory w) (cap : ∀ i < f.count, (m (f.address i)).val=f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2)) (i : ℕ) (xs : List (Option Outcome))
    (span : i+xs.length ≤ f.count) (ad : f.Admitted m (install gen n routines) i xs) :
    ∀ e ∈ f.scanTrace m i xs, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
  induction xs generalizing i with
  | nil => simp [Frame.scanTrace,tick,TeamTranscript.Action.extra]
  | cons x xs ih =>
    obtain ⟨valid,rest⟩ := ad
    have hi : i < f.count := by simp at span; omega
    have tail := ih (i+1) (by simp at span; omega) rest
    have head : ∀ e ∈ f.rowTrace m i x, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
      by_cases own : (m (f.address i)).val = f.team
      · rw [Frame.Valid,ite_eq_left own] at valid
        obtain ⟨o,rfl,_,ok⟩ := valid
        rw [install,Function.update_self] at ok
        obtain ⟨p,hp,_⟩ := (execute_iff_unique_path ..).mp ok
        have b : o.1.length ≤ n^25 := by
          rw [← hp.choices]
          exact (choice_length p.run).trans (time_le_of_lt_nativeClock hp.within)
        simp [Frame.rowTrace,tick,loadEvent,Frame.callEvent,Frame.burst,TeamTranscript.Action.extra,b]
        simpa using cap i hi own
      · have empty : x = none := by simpa [Frame.Valid,own] using valid
        subst x
        simp [Frame.rowTrace,tick,loadEvent,TeamTranscript.Action.extra]
    exact fun e he => (List.mem_append.mp he).elim (head e) (tail e)

/-- The full three-word row scan respects the paper's private clock and per-burst cap.
Its charged ticks depend on the true emitted lengths of this team's tasks. -/
theorem directory_within {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (gen : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ i < count, (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∀ es ∈ f.histories pub mt (choices gen n),
      TeamContraction.Within (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length) (TeamScales.width n (1/2)) (n^25) es := by
  classical
  intro f mt es he
  obtain ⟨xs,hx,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨len,ad⟩ := (Frame.mem_rowProducts (mem_choices gen n routines) ..).mp hx
  have costs := f.directory_charge pub mt (install gen n routines) xs ad
  have all : ∀ e ∈ setupTrace pub mt ++ f.scanTrace mt 0 xs,
      e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    have start : ∀ e ∈ setupTrace pub mt,
        e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
      simp [setupTrace,tick,loadEvent,TeamTranscript.Action.extra]
    have scan := scan_bounds gen routines f mt (placed.final_cap layout room control) 0 xs (by omega) ad
    exact fun e he => (List.mem_append.mp he).elim (start e) (scan e)
  refine ⟨?_,fun e he => (all e he).1,fun e he => (all e he).2⟩
  change traceCost _ ≤ _
  rw [costs,len]
  exact Nat.add_le_add_left (placed.total_burst_le layout room control) _

/-- Combining the deterministic typed preparation with every accepted cell history
adds precisely its ordinary-prefix cost to the directory tick allowance. -/
theorem prepared_within {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (gen : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ i < count, (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) {s t : Bank w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub (install gen n routines) entry s m pre t (written m tasks count)) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∀ es ∈ CompactBatch.preparedHistories pre f pub mt (choices gen n),
      TeamContraction.Within (traceCost pre + (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length)) (TeamScales.width n (1/2)) (n^25) es := by
  intro f mt es he
  obtain ⟨tail,ht,rfl⟩ := Finset.mem_map.mp he
  have bounded := directory_within gen routines placed layout room control tail ht
  have prefixBound (e : TeamRAM.Event w) (he : e ∈ pre) :
      e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    have p := prep.deterministic_extra (by decide) e he
    have bits := (prep.unsigned_events (by decide) e he).1
    rw [bits]
    exact ⟨by omega,Nat.zero_le _⟩
  change TeamContraction.Within _ _ _ (pre++tail)
  refine ⟨?_,fun e he => (List.mem_append.mp he).elim (fun hp => (prefixBound e hp).1) (bounded.length e),
    fun e he => (List.mem_append.mp he).elim (fun hp => (prefixBound e hp).2) (bounded.choices e)⟩
  rw [VPVNP.RAMBuckets.cost_append]
  exact Nat.add_le_add_left bounded.cost _

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativePhaseLimits.lean
section

/-! # Charged resource bounds of the signed evaluator's real phases -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Within

variable {w : ℕ} {es fs : List (TeamRAM.Event w)} {t u b c : ℕ}

/-- Concatenating actual histories adds their tick allowances and preserves the maximum burst
and private-choice bounds. -/
theorem append (h : Within t b c es) (k : Within u b c fs) : Within (t+u) b c (es++fs) :=
  ⟨(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add h.cost k.cost),
    fun e he => (List.mem_append.mp he).elim (h.length e) (k.length e),
    fun e he => (List.mem_append.mp he).elim (h.choices e) (k.choices e)⟩

/-- Enlarge any of the three chronological resource cutoffs. -/
theorem mono {t' b' c' : ℕ} (h : Within t b c es) (ht : t ≤ t') (hb : b ≤ b') (hc : c ≤ c') :
    Within t' b' c' es := ⟨h.cost.trans ht,fun e he => (h.length e he).trans hb,fun e he => (h.choices e he).trans hc⟩

end TeamContraction.Within

namespace RoutingISA

open VPVNP.BurstRAM TeamContraction
variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem ordinaryBounds {S : Type} {i : TeamRAM.Instr w S} {a bits vs t sign}
    (ordinary : DiagonalResidueRAM.ordinary i = true) (ha : i.action = some a)
    (hb : i.advance bits vs = some (t,sign)) : a.extra = 0 ∧ bits.length ≤ 1 := by
  cases i with
  | accept | reject | call => contradiction
  | localStep | choose | load | store =>
    cases ha
    refine ⟨rfl,?_⟩
    cases bits with
    | nil => decide
    | cons b xs =>
      cases xs with
      | nil => simp
      | cons x xs => cases vs <;> simp [TeamRAM.Instr.advance] at hb

/-- Native-only assembly can guess a single bit at each event. It never reads a private burst. -/
theorem Runs.nativeOnly_limits {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt)
    (h : c.nativeOnly = true) : Within (traceCost es) 0 1 es := by
  have all : ∀ e ∈ es, e.action.extra = 0 ∧ e.choices.length ≤ 1 := by
    have pre := DiagonalResidueRAM.at_last run
    have ord (s) : DiagonalResidueRAM.ordinary (c.program.fetch pub mac s) = true := by
      simp only [TeamOpcode.Program.fetch,c.program_tag_native h]
      split
      · cases ((c.program.base.code s.pc).resize w).runLogged pub s.logged <;> try rfl
        rename_i out
        cases out <;> rfl
      · rfl
    clear run
    generalize eq : (⟨0,s⟩ : TeamOpcode.State w (c.slots+1) 64) = first at pre
    generalize eq' : (⟨Fin.last c.slots,t⟩ : TeamOpcode.State w (c.slots+1) 64) = final at pre
    clear eq eq'
    induction pre with
    | nil => simp
    | cons ha step _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ordinaryBounds (ord _) ha step
      · exact ih _ he
  exact ⟨le_rfl,fun e he => (all e he).1.le,fun e he => (all e he).2⟩

end RoutingISA

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator
open OAI.Computability.BorderVNP.RoutingISA.TypedBatch (scan_bounds)
open scoped BigOperators Classical
variable {w : ℕ}

/-- The actual cost of traversing the cell directory, with the real burst length in each owned row. -/
def privateDirectoryTicks (pub : Arg → Word w) (m : Memory w) : ℕ :=
  let f := Frame.ofMemory pub m
  let owned := f.ownedRows m 0 f.count
  17+7*f.count+4*owned.length+(owned.map fun j => (m (f.address j+2)).val).sum

/-- The real accepted private choices, including zero-returning ones, satisfy all three
paper bounds using the actual packed input words and inclusive native clock. -/
theorem GeneratedCells.within {gen : Fragment IO} {n : ℕ} {pub : Arg → Word w} {s : Bank w} {m : Memory w}
    (C : GeneratedCells gen n pub m) (routines : TeamOpcode.Macros w 8)
    (hf : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (z : Returns callOwnedCells pub (install gen n routines) s m) :
    Within (privateDirectoryTicks pub m) (TeamScales.width n (1/2)) (n^25) z.val.1 := by
  let f := Frame.ofMemory pub m
  have mem := (cellHistoriesEquiv pub (install gen n routines) s m (mem_choices gen n routines) hf room z).property
  obtain ⟨xs,hx,ev⟩ := Finset.mem_image.mp mem
  obtain ⟨len,ad⟩ := (Frame.mem_rowProducts (mem_choices gen n routines) ..).mp hx
  change setupTrace pub m ++ f.scanTrace m 0 xs = z.val.1 at ev
  rw [← ev]
  have cost := f.directory_charge pub m (install gen n routines) xs ad
  rw [len] at cost
  have head : ∀ e ∈ setupTrace pub m, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    simp [setupTrace,tick,loadEvent,TeamTranscript.Action.extra]
  have tail := scan_bounds gen routines f m C.packed.cap 0 xs (by simpa only [Nat.zero_add] using len.le) ad
  have all := fun e (he : e ∈ setupTrace pub m ++ f.scanTrace m 0 xs) =>
    (List.mem_append.mp he).elim (head e) (tail e)
  exact ⟨cost.le,fun e he => (all e he).1,fun e he => (all e he).2⟩

/-- A cost and finite per-instruction spelling bound suffice for finite enumeration even if
other parts of the evaluator later reject. -/
theorem finiteReturns_of_within (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (t b k : ℕ) (h : ∀ z : Returns c pub mac s m, Within t b k z.val.1) :
    Finite (Returns c pub mac s m) :=
  Finite.of_injective (fun z => (⟨z,h z⟩ : BoundedReturns c pub mac s m t b k)) (fun _ _ eq => Subtype.mk.inj eq)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryTableReservation.lean
section

/-! # Reserving a fixed gate count for a geometry program

The packet circuit may encode absolute addresses derived from the very
allocation containing its gates. Choose a public gate ceiling first, compile
at the resulting addresses, and append unused false AND gates up to that
ceiling. All original gate indices, output addresses and Boolean values
remain available at their genuine positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding.Table

open VPVNP BooleanTranscript VPVNP.BurstRAM DiagonalResidueRAM
open private read_reindex from OAI.Computability.VPVNP.ProjectionDegree
open private refChunks from OAI.Computability.BorderVNP.ResidueEntryReaderExtension

variable {σ : Type*} {o b n : ℕ}

private def appendFalse (p : BooleanTranscript.Program σ n) : (extra : ℕ) → BooleanTranscript.Program σ (n+extra)
  | 0 => p
  | k+1 => (appendFalse p k).snoc (.and (.const false) (.const false))

private theorem appendFalse_run (p : BooleanTranscript.Program σ n) (x : σ → Bool) (extra : ℕ) :
    (appendFalse p extra).run x ∘ Fin.castAdd extra = p.run x := by
  funext i
  induction extra with
  | zero => rfl
  | succ k ih =>
    simpa only [Function.comp_apply,appendFalse,BooleanTranscript.Program.run,← Fin.castSucc_castAdd,Fin.snoc_castSucc] using ih

/-- Pad only the physical AND/NOT table. The selected references keep their
original numerical gate indices. -/
def reserve (t : Table σ o b) (ceiling : ℕ) : Table σ o b :=
  let extra := ceiling-t.size
  ⟨t.size+extra,appendFalse t.program extra,t.valid.reindex (Fin.castAdd extra),
    fun i j => (t.bit i j).reindex (Fin.castAdd extra)⟩

/-- The reserved count equals the exact numerical ceiling whenever the
proved compilation bound fits that ceiling. -/
theorem reserve_size (t : Table σ o b) (ceiling : ℕ) (fit : t.size≤ceiling) :
    (t.reserve ceiling).size=ceiling := by change t.size+(ceiling-t.size)=_; omega

/-- The returning guard agrees on every input, including rejecting branches. -/
theorem reserve_valid (t : Table σ o b) (ceiling : ℕ) (x : σ → Bool) :
    GeometryOutput.validBit (t.reserve ceiling) x=GeometryOutput.validBit t x := by
  change (t.valid.reindex _).read id x ((appendFalse t.program _).run x) = t.valid.read id x (t.program.run x)
  rw [read_reindex,appendFalse_run]

/-- Every projected bit retains the value of its original reference. -/
theorem reserve_bit (t : Table σ o b) (ceiling : ℕ) (x : σ → Bool) (i : Fin o) (j : Fin b) :
    ((t.reserve ceiling).bit i j).read id x ((t.reserve ceiling).program.run x) =
      (t.bit i j).read id x (t.program.run x) := by
  change ((t.bit i j).reindex _).read id x ((appendFalse t.program _).run x) = _
  rw [read_reindex,appendFalse_run]

/-- Reserving additional gates does not shift any actual output's absolute
address in the native valuation bank. -/
theorem reserve_address {u v : ℕ} (t : Table (Fin u ⊕ Fin v) o b) (ceiling base : ℕ) :
    address base (t.reserve ceiling).valid = address base t.valid ∧
      ∀ i j, address base ((t.reserve ceiling).bit i j) = address base (t.bit i j) := by
  have addr {n : ℕ} (r : Ref Bool (Fin u ⊕ Fin v) n) (d : ℕ) :
      address base (r.reindex (Fin.castAdd d)) = address base r := by
    cases r with
    | var i => cases i <;> rfl
    | const | gate => rfl
  exact ⟨addr _ _,fun i j => addr _ _⟩

/-- The entire serialized output-address suffix is the original row-major
gather directory, including the guard word, at the new fixed packet end. -/
theorem reserve_referenceWords {u v : ℕ} (t : Table (Fin u ⊕ Fin v) o b) (ceiling W base : ℕ) :
    GeometryOutput.referenceWords W base (t.reserve ceiling) = GeometryOutput.referenceWords W base t := by
  obtain ⟨guard,ports⟩ := t.reserve_address ceiling base
  simp only [GeometryOutput.referenceWords,guard,List.map_flatten,refChunks,List.map_ofFn,Function.comp_def,List.map_reverse]
  simp only [ports]

end GeometryFrameEncoding.Table

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellCQFMeter.lean
section

/-! # Actual input, output, and running costs of a cell compiler subroutine

A composition only moves the intermediate word produced on this input. Charging
its length beside the operational time lets fixed command constructors add these
quantities without evaluating a worst-case clock at another worst-case clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f f' : A → B} {g : B → C}

/-- Input-specific operational cost together with the lengths of the two words
physically handled by the caller. -/
noncomputable def meter (p : Procedure ea eb f) (a : A) :=
  p.cost a + (ea a).length + (eb (f a)).length + 1

/-- The measured clean run fits in the charge for the procedure on that input. -/
theorem cost_le_meter (p : Procedure ea eb f) (a : A) : p.cost a ≤ meter p a := by
  unfold meter; omega

/-- The input and output words, with one separator, fit in the charge. -/
theorem words_le_meter (p : Procedure ea eb f) (a : A) :
    (ea a).length + (eb (f a)).length + 1 ≤ meter p a := by unfold meter; omega

/-- Changing the mathematical presentation of the same output changes no cost. -/
@[simp] theorem meter_congrFun (p : Procedure ea eb f) (h : ∀ a, f a = f' a) (a : A) :
    meter (p.congrFun h) a = meter p a := by
  simp only [meter,cost_congrFun,h]

/-- A sequential call pays the two actual child charges and a linear copy of the
particular intermediate word. -/
theorem meter_comp (q : Procedure eb ec g) (p : Procedure ea eb f) (a : A) :
    meter (q.comp p) a ≤ 6*(meter p a + meter q (f a)) := by
  have h := cost_comp q p a
  simp only [meter,Function.comp_apply]
  omega

/-- The identity program already has a single native step. -/
theorem meter_identity (ea : A → List Bool) (a : A) :
    meter (identity ea) a ≤ 2*((ea a).length+1) := by
  have h := (identity ea).cost_le_bound a
  change _ ≤ (1 : Polynomial ℕ).eval _ at h
  simp only [Polynomial.eval_one] at h
  simp only [meter,id_eq]
  omega

/-- Printing a constant clears the actual input and writes its fixed output. -/
theorem meter_constant (ea : A → List Bool) (eb : B → List Bool) (b : B) (a : A) :
    meter (constant ea eb b) a ≤ 3*((ea a).length+(eb b).length+1) := by
  have h := (constant ea eb b).cost_le_bound a
  change _ ≤ (Polynomial.C 2*Polynomial.X+Polynomial.C ((eb b).length+2)).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at h
  simp only [meter]; omega

/-- Projection parses the first quoted field and clears the trailing field. -/
theorem meter_first (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (first ea eb) x ≤ 10*((prodCode ea eb x).length+1) := by
  have h := (first ea eb).cost_le_bound x
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 7).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length] at h
  simp only [meter,prodCode,pairBits_length]
  omega

/-- Swapping a pair only parses and requotes its component words. -/
theorem meter_swap (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (swap ea eb) x ≤ 20*((prodCode ea eb x).length+1) := by
  have h := (swap ea eb).cost_le_bound x
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 11).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length] at h
  simp only [meter,prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap]
  omega

/-- The second projection is the installed swap followed by the first projection. -/
theorem meter_second (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (second ea eb) x ≤ 300*((prodCode ea eb x).length+1) := by
  unfold second
  rw [meter_congrFun]
  apply (meter_comp _ _ x).trans
  have h := meter_first eb ea x.swap
  have s := meter_swap ea eb x
  simp only [prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap] at h s ⊢
  omega

/-- Concatenating two raw words has linear operational and framing cost. -/
theorem meter_append (x : List Bool × List Bool) :
    meter append x ≤ 16*((prodCode id id x).length+1) := by
  have h := append.cost_le_bound x
  change _ ≤ (Polynomial.C 11*Polynomial.X+Polynomial.C 8).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length,id_eq] at h
  simp only [meter,prodCode,pairBits_length,id_eq,List.length_append]
  omega

/-- Viewing the source through a fixed function preserves the original bit-level program. -/
@[simp] theorem meter_precompose {D : Type} (p : Procedure ea eb f) (q : D → A) (a : D) :
    meter (p.precompose q) a = meter p (q a) := by
  have h : (p.precompose q).cost a = p.cost (q a) := by
    exact le_antisymm ((p.precompose q).cost_le_of_ticks (p.ticks_cost (q a)))
      (p.cost_le_of_ticks ((p.precompose q).ticks_cost a))
  simp only [meter,h]

/-- Changing the mathematical result while retaining the exact same encoded word
preserves the actual charge. -/
@[simp] theorem meter_result {u : A → C} (p : Procedure ea eb f)
    (h : ∀ a, eb (f a) = ec (u a)) (a : A) :
    meter (p.result h) a = meter p a := by
  have hk : (p.result h).cost a = p.cost a := by
    apply le_antisymm
    · apply cost_le_of_ticks
      change Runs p.program _ (singletonStore p.output (ec (u a))) _
      rw [← h a]
      exact p.ticks_cost a
    · apply cost_le_of_ticks
      have hp := (p.result h).ticks_cost a
      change Runs p.program _ (singletonStore p.output (ec (u a))) _ at hp
      rwa [← h a] at hp
  simp only [meter,hk,h]

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter
  cost_le_meter
  words_le_meter
  meter_congrFun
  meter_comp
  meter_identity
  meter_constant
  meter_first
  meter_swap
  meter_second
  meter_append
  meter_precompose
  meter_result)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI/Computability/BorderVNP/CellCQFPairCost.lean
section

/-! # Actual costs of fixed Boolean-stack pairing and projections

Repricing a subprocedure on one input leaves its finite program identical. The installed
pair compiler consequently has an affine bound in the input length and the two real
subroutine times. Composition copies only the actual intermediate word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
  {f : A → B} {g : A → C}

/-- An actual clean execution bounds the number of bits appearing on its output port. -/
theorem output_length_le_cost (p : Procedure ea eb f) (a : A) :
    (eb (f a)).length ≤ (ea a).length + p.cost a := by
  have h := (p.ticks_cost a).length_le p.output
  simp only [singletonStore,Function.update_self] at h
  by_cases same : p.output = p.input
  · simpa only [same,Function.update_self] using h
  · simp only [Function.update_of_ne same,List.length_nil,Nat.zero_add] at h
    omega

/-- Calling the first component of a pair while the second word is retained in place
charges the original runtime, the decoded input and the returned word. -/
theorem cost_left (p : Procedure ea eb f) (ec : C → List Bool) (x : A × C) :
    (p.left ec).cost x ≤ 14*(prodCode ea ec x).length+8*p.cost x.1+11 := by
  obtain ⟨t,ht,run⟩ := ((p.atInput x.1).left (fun _ : Unit => ec x.2)).runs ((),())
  apply ((p.left ec).cost_le_of_ticks run).trans
  change t ≤ (Polynomial.C 14*Polynomial.X + Polynomial.C 8*Polynomial.C (p.cost x.1)+Polynomial.C 11).eval
    (prodCode ea ec x).length at ht
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using ht

private theorem cost_swap (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (swap ea eb).cost x ≤ 7*(prodCode ea eb x).length+11 := by
  apply ((swap ea eb).cost_le_bound x).trans
  change (Polynomial.C 7*Polynomial.X+Polynomial.C 11).eval _ ≤ _
  simp

/-- Acting separately on two words by the native split, swap, and join routines pays an
affine amount in the original word lengths and the two particular executions. -/
theorem cost_parallel {D : Type} {ed : D → List Bool} {h : C → D}
    (p : Procedure ea eb f) (q : Procedure ec ed h) (a : A) (c : C) :
    (p.parallel q).cost (a,c) ≤ 1000*((ea a).length+(ec c).length+p.cost a+q.cost c+1) := by
  unfold parallel
  rw [cost_congrFun]
  have hl := cost_left p ec (a,c)
  have hm := cost_comp (swap eb ec) (p.left ec) (a,c)
  have hr := cost_comp (q.left eb) ((swap eb ec).comp (p.left ec)) (a,c)
  have hs := cost_comp (swap ed eb) ((q.left eb).comp ((swap eb ec).comp (p.left ec))) (a,c)
  have hsl := cost_swap eb ec (f a,c)
  have hsr := cost_swap ed eb (h c,f a)
  have hrl := cost_left q eb (c,f a)
  have ha := output_length_le_cost p a
  have hc := output_length_le_cost q c
  simp only [prodCode,pairBits_length,Function.comp_apply,Prod.swap_prod_mk] at *
  omega

/-- The two real invocations plus the finite pairing wrapper have linear total cost. -/
theorem cost_pair (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (p.pair q).cost a ≤ 10^9*(p.cost a+q.cost a+(ea a).length+1) := by
  unfold pair
  apply (cost_comp _ _ a).trans
  have hp := cost_parallel p q a a
  have hd := (duplicate ea).cost_le_bound a
  change _ ≤ (Polynomial.C 14*Polynomial.X+Polynomial.C 8).eval _ at hd
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at hd
  simp only [prodCode,pairBits_length]
  omega

/-- Identity returns its input immediately. -/
theorem cost_identity (ea : A → List Bool) (a : A) : (identity ea).cost a ≤ 1 := by
  simpa [identity] using (identity ea).cost_le_bound a

/-- Copying out the first component and clearing the second costs linearly many transitions. -/
theorem cost_first (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (first ea eb).cost x ≤ 16*((prodCode ea eb x).length+1) := by
  apply ( (first ea eb).cost_le_bound x).trans
  simp only [first,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- A second-component projection swaps the actual pair and copies its actual swapped encoding. -/
theorem cost_second (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (second ea eb).cost x ≤ 64*((prodCode ea eb x).length+1) := by
  unfold second
  rw [cost_congrFun]
  apply (cost_comp _ _ x).trans
  have hf := cost_first eb ea x.swap
  have hs := (swap ea eb).cost_le_bound x
  simp only [swap,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap] at *
  omega

/-- A constant word is printed after clearing the actual argument word. -/
theorem cost_constant (ea : A → List Bool) (eb : B → List Bool) (b : B) (a : A) :
    (constant ea eb b).cost a ≤ 16*((ea a).length+(eb b).length+1) := by
  apply ( (constant ea eb b).cost_le_bound a).trans
  simp only [constant,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Concatenating the two encoded words costs linearly many transitions. -/
theorem cost_append (x : List Bool × List Bool) :
    append.cost x ≤ 16*((prodCode id id x).length+1) := by
  apply ( append.cost_le_bound x).trans
  simp only [append,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Reinterpreting the domain of a procedure preserves each individual running time. -/
@[simp] theorem cost_precompose (p : Procedure ea eb f) (h : C → A) (c : C) :
    (p.precompose h).cost c = p.cost (h c) := by
  apply le_antisymm
  · exact cost_le_of_ticks _ (p.ticks_cost (h c))
  · exact cost_le_of_ticks _ ((p.precompose h).ticks_cost c)

/-- Changing only the proof of the input and output encodings has no operational charge. -/
@[simp] theorem cost_congrEncoding (p : Procedure ea eb f) {ea' : A → List Bool} {eb' : B → List Bool}
    (ha : ∀ a, ea a = ea' a) (hb : ∀ b, eb b = eb' b) (a : A) :
    (p.congrEncoding ha hb).cost a = p.cost a := by
  have iff (t : ℕ) : (p.congrEncoding ha hb).Ticks a t ↔ p.Ticks a t := by
    change Runs p.program (singletonStore p.input (ea' a)) (singletonStore p.output (eb' (f a))) t ↔ _
    rw [← ha a,← hb (f a)]
  exact le_antisymm (cost_le_of_ticks _ ((iff _).mpr (p.ticks_cost a)))
    (cost_le_of_ticks _ ((iff _).mp ((p.congrEncoding ha hb).ticks_cost a)))

/-- Reinterpreting a mathematical result with the same exact output word costs nothing. -/
@[simp] theorem cost_result (p : Procedure ea eb f) (h : ∀ a, eb (f a) = ec (g a)) (a : A) :
    (p.result h).cost a = p.cost a := by
  have iff (t : ℕ) : (p.result h).Ticks a t ↔ p.Ticks a t := by
    change Runs p.program _ (singletonStore p.output (ec (g a))) t ↔ _
    rw [← h a]
    rfl
  exact le_antisymm (cost_le_of_ticks _ ((iff _).mpr (p.ticks_cost a)))
    (cost_le_of_ticks _ ((iff _).mp ((p.result h).ticks_cost a)))

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  output_length_le_cost
  cost_left
  cost_parallel
  cost_pair
  cost_identity
  cost_first
  cost_second
  cost_constant
  cost_append
  cost_precompose
  cost_congrEncoding
  cost_result)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI/Computability/BorderVNP/CellCQFMeterPair.lean
section

/-! # Charging a quoted pair at its actual component words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f : A → B} {g : A → C}

/-- Pairing subroutine results only changes the constant in their summed charge. -/
theorem meter_pair (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (p.pair q).meter a ≤ 2*10^9*(p.meter a + q.meter a) := by
  have h := cost_pair p q a
  simp only [meter,prodCode,pairBits_length]
  omega

/-- The code of a pair fits within twice the two source charges. -/
theorem pair_words_le (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (prodCode eb ec (f a,g a)).length+1 ≤ 2*(p.meter a+q.meter a) := by
  simp only [prodCode,pairBits_length,meter]
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter_pair
  pair_words_le)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitWordCost.lean
section

/-! # Input-specific physical clock for the private word emitters -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → List Bool}

/-- The framing table uses seven source steps per payload bit and fixed overhead. -/
theorem meter_codeWordP (xs : List Bool) : codeWordP.meter xs ≤ 10*xs.length+7 := by
  have h := codeWordP.cost_le_bound xs
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 5).eval xs.length at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at h
  simp only [Procedure.meter,id_eq,RationalHitting.StackLanguage.codeWord_length]
  omega

/-- The physical concatenation program has linear overhead in both of its child
executions and the words copied through its registers. -/
theorem meter_wordAppend (p : Word ea a) (q : Word ea b) (x : α) :
    (wordAppend p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have h := Procedure.meter_comp Procedure.append (p.pair q) x
  have hp := Procedure.meter_pair p q x
  have ha := Procedure.meter_append (a x,b x)
  have hw := p.words_le_meter x
  have hz := q.words_le_meter x
  simp only [id_eq] at hw hz
  simp only [prodCode,pairBits_length,id_eq] at ha
  unfold wordAppend
  omega

/-- Prepending a fixed prefix charges its actual length in addition to the
child's clean execution. -/
theorem meter_wordPrepend (tag : List Bool) (p : Word ea a) (x : α) :
    (wordPrepend tag p).meter x ≤ 32*(p.meter x+tag.length+1) := by
  let q := Procedure.prepend id tag
  have h := Procedure.meter_comp q p x
  have hp := q.cost_le_bound (a x)
  change q.cost (a x) ≤ (Polynomial.C (tag.length+1)).eval _ at hp
  rw [Polynomial.eval_C] at hp
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  have hq : q.meter (a x) ≤ 2*((a x).length+tag.length+1) := by
    simp only [Procedure.meter,id_eq,List.length_append]
    omega
  simpa only [wordPrepend,Procedure.meter_result] using (h.trans (by omega))

/-- A constant emitter clears its actual input and prints the fixed result. -/
theorem meter_constWord (ea : α → List Bool) (w : List Bool) (x : α) :
    (constWord (ea:=ea) w).meter x ≤ 3*((ea x).length+w.length+1) :=
  Procedure.meter_constant ea id w x

/-- Framing a computed payload is linear in its own measured execution. -/
theorem meter_framed (p : Word ea a) (x : α) : (framed p).meter x ≤ 120*p.meter x := by
  have h := Procedure.meter_comp codeWordP p x
  have hq := meter_codeWordP (a x)
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  exact h.trans (by omega)

/-- One complete native instruction record uses a marker and one framed payload. -/
theorem meter_singleRecord (p : Word ea a) (x : α) : (singleRecord p).meter x ≤ 4000*p.meter x := by
  have h := meter_wordPrepend [true] (framed p) x
  have hf := meter_framed p x
  have hw := p.words_le_meter x
  simp only [List.length_singleton] at h
  simpa only [singleRecord,Procedure.meter_congrFun] using h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitAddressCost.lean
section

/-! # Sharp clocks for construction of private arithmetic-address templates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (exprBits)
open RationalHitting.StackLanguage (codeWord)
open private binAddr litHead from OAI.Computability.BorderVNP.CellTypedRecordSize

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {n : α → ℕ}

/-- Largest actual charge among the nine address layouts used by the fixed
depth-eight generator. -/
noncomputable def addrMeter (p : Address ea a) (x : α) : ℕ :=
  (Finset.range 9).sup (fun d => (p d).meter x)

/-- Every layout read by the native generator lies in this common maximum. -/
theorem meter_le_addrMeter (p : Address ea a) (x : α) {d : ℕ} (hd : d ≤ 8) :
    (p d).meter x ≤ addrMeter p x := by
  unfold addrMeter
  exact Finset.le_sup (f := fun k => (p k).meter x) (Finset.mem_range.mpr (by omega))

/-- Size of a fixed address template at every possible arithmetic depth. -/
def layoutSize (e : NatExpr) : ℕ := (Finset.range 9).sup (fun d => (exprBits d e).length)

private theorem layout_le (e : NatExpr) {d : ℕ} (h : d ≤ 8) : (exprBits d e).length ≤ layoutSize e :=
  Finset.le_sup (f := fun k => (exprBits k e).length) (Finset.mem_range.mpr (by omega))

/-- A fixed address layout charges its stored bits and the source argument once. -/
theorem meter_constAddr (ea : α → List Bool) (e : NatExpr) (x : α) :
    addrMeter (constAddr ea e) x ≤ 3*((ea x).length+layoutSize e+1) := by
  apply Finset.sup_le
  intro d hd
  exact (meter_constWord ea (exprBits d e) x).trans (by
    have := layout_le e (show d ≤ 8 by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hd)
    omega)

private theorem meter_litHead (p : Procedure ea Nat.bits n) (x : α) :
    (litAddr p 0).meter x ≤ 5000*p.meter x := by
  let raw : Word ea (fun z => (n z).bits) := p.result (fun _ => rfl)
  let tag := codeWord [false] ++ codeWord [false] ++ codeWord [false]
  have h := meter_wordPrepend tag (framed raw) x
  have hf := meter_framed raw x
  have hw := p.words_le_meter x
  have hraw : raw.meter x = p.meter x := Procedure.meter_result ..
  have ht : tag.length = 9 := rfl
  rw [ht] at h
  simp only [litAddr,litHead,Procedure.meter_congrFun]
  change (wordPrepend tag (framed raw)).meter x ≤ _
  omega

/-- Even a padded dynamic literal is printed with only linear overhead in the
input-specific numeric procedure and the fixed padding word. -/
theorem meter_litAddr (p : Procedure ea Nat.bits n) (x : α) :
    addrMeter (litAddr p) x ≤ 10^19*(p.meter x+layoutSize (.lit 0)+1) := by
  apply Finset.sup_le
  intro d hd
  have h₀ := meter_litHead p x
  cases d with
  | zero => omega
  | succ d =>
    let pad := codeWord (exprBits d (.lit 0)) ++ exprBits d (.lit 0)
    have ha := meter_wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad) x
    have hf := meter_framed (litAddr p 0) x
    have hc := meter_constWord ea pad x
    have hw := p.words_le_meter x
    have hl := layout_le (.lit 0) (d:=d) (by simp only [Finset.mem_range] at hd; omega)
    have hpad : pad.length = 3*(exprBits d (.lit 0)).length+1 := by
      simp only [pad,List.length_append,RationalHitting.StackLanguage.codeWord_length]; omega
    rw [hpad] at hc
    simp only [litAddr]
    change (wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad)).meter x ≤ _
    omega

private theorem meter_binAddr (op : NatExpr → NatExpr → NatExpr) (h0 hs) (p : Address ea a)
    (q : Address ea b) (x : α) :
    addrMeter (binAddr op h0 hs p q) x ≤
      10^17*(addrMeter p x+addrMeter q x+(exprBits 0 (op (.lit 0) (.lit 0))).length+1) := by
  apply Finset.sup_le
  intro d hd
  let head := exprBits 0 (op (.lit 0) (.lit 0))
  cases d with
  | zero =>
    have hw := (p 0).words_le_meter x
    have hp := meter_le_addrMeter p x (d:=0) (by decide)
    have hc := meter_constWord ea head x
    simp only [binAddr,Procedure.meter_congrFun]
    change (constWord (ea:=ea) head).meter x ≤ 10^17*(addrMeter p x+addrMeter q x+head.length+1)
    omega
  | succ d =>
    have hle : d ≤ 8 := by simp only [Finset.mem_range] at hd; omega
    have hp := meter_le_addrMeter p x hle
    have hq := meter_le_addrMeter q x hle
    have hf := meter_framed (p d) x
    have ha := meter_wordAppend (framed (p d)) (q d) x
    have hh := meter_wordPrepend (codeWord head) (wordAppend (framed (p d)) (q d)) x
    rw [RationalHitting.StackLanguage.codeWord_length] at hh
    simp only [binAddr,Procedure.meter_congrFun]
    change (wordPrepend (codeWord head) (wordAppend (framed (p d)) (q d))).meter x ≤ 10^17*(addrMeter p x+addrMeter q x+head.length+1)
    omega

/-- Printing an addition layout has linear input-specific charge in the child printers. -/
theorem meter_addAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (addAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.add (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.add (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

/-- Multiplication layouts have the same charge. -/
theorem meter_mulAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (mulAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.mul (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.mul (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

/-- Truncated subtraction layouts have the same charge. -/
theorem meter_subAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (subAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.sub (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.sub (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitStatementCost.lean
section

/-! # Sharp native printing clocks for compact control statements -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {s t : α → Stmt}

/-- Printing a constant statement charges its actual sparse serialization. -/
theorem meter_constStmt (ea : α → List Bool) (s : Stmt) (x : α) :
    (constStmt ea s).meter x ≤ 3*((ea x).length+(serialized 8 s).length+1) :=
  meter_constWord ea _ x

/-- Sequential composition concatenates the actual two outputs. -/
theorem meter_seqStmt (p : Statement ea s) (q : Statement ea t) (x : α) :
    (seqStmt p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have he (z : α) : serialized 8 (s z) ++ serialized 8 (t z) = serialized 8 (.seq (s z) (t z)) := by
    simp [serialized,CellMacro.Generator.wire,records_append]
  change ((wordAppend p q).congrFun he).meter x ≤ _
  rw [Procedure.meter_congrFun (wordAppend p q) he x]
  exact meter_wordAppend p q x

/-- Read records have only constant framing overhead in addition to their address. -/
theorem meter_readStmt (p : Address ea a) (x : α) :
    (readStmt p).meter x ≤ 10^7*(addrMeter p x+1) := by
  have h := meter_singleRecord (wordPrepend [false,false,true] (p 8)) x
  have h₁ := meter_wordPrepend [false,false,true] (p 8) x
  have h₂ := meter_le_addrMeter p x (d:=8) (by decide)
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- Binary extraction prints its two address operands with linear overhead. -/
theorem meter_bitStmt (p : Address ea a) (q : Address ea b) (x : α) :
    (bitStmt p q).meter x ≤ 10^20*(addrMeter p x+addrMeter q x+1) := by
  let payload := wordAppend (framed (p 8)) (q 8)
  have h := meter_singleRecord (wordPrepend [false,true] payload) x
  have h₁ := meter_wordPrepend [false,true] payload x
  have h₂ := meter_wordAppend (framed (p 8)) (q 8) x
  have h₃ := meter_framed (p 8) x
  have h₄ := meter_le_addrMeter p x (d:=8) (by decide)
  have h₅ := meter_le_addrMeter q x (d:=8) (by decide)
  change payload.meter x ≤ _ at h₂
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- A dynamic loop prints its compact body just once. -/
theorem meter_loopStmt (p : Address ea a) (q : Statement ea s) (x : α) :
    (loopStmt p q).meter x ≤ 10^20*(addrMeter p x+q.meter x+1) := by
  let payload := wordAppend (framed (p 8)) q
  have h := meter_singleRecord (wordPrepend [true,false] payload) x
  have h₁ := meter_wordPrepend [true,false] payload x
  have h₂ := meter_wordAppend (framed (p 8)) q x
  have h₃ := meter_framed (p 8) x
  have h₄ := meter_le_addrMeter p x (d:=8) (by decide)
  change payload.meter x ≤ _ at h₂
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- Printing both alternatives, the difference address and their framing adds
only a fixed linear factor to the input-specific charges. -/
theorem meter_ifEqStmt (p : Address ea a) (q : Address ea b) (yes : Statement ea s)
    (no : Statement ea t) (x : α) :
    (ifEqStmt p q yes no).meter x ≤
      10^90*(addrMeter p x+addrMeter q x+yes.meter x+no.meter x+1) := by
  let delta := addAddr (subAddr p q) (subAddr q p)
  let arms := wordAppend (framed yes) no
  let payload := wordAppend (framed (delta 8)) arms
  have hd₀ := meter_addAddr (subAddr p q) (subAddr q p) x
  have hd₁ := meter_subAddr p q x
  have hd₂ := meter_subAddr q p x
  have h₀ := meter_le_addrMeter delta x (d:=8) (by decide)
  have h₁ := meter_framed (delta 8) x
  have h₂ := meter_framed yes x
  have h₃ := meter_wordAppend (framed yes) no x
  have h₄ := meter_wordAppend (framed (delta 8)) arms x
  have h₅ := meter_wordPrepend [true,true] payload x
  have h := meter_singleRecord (wordPrepend [true,true] payload) x
  change addrMeter delta x ≤ _ at hd₀
  simp only [List.length_cons,List.length_nil] at h₅
  change arms.meter x ≤ _ at h₃
  change payload.meter x ≤ _ at h₄
  exact h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockMergeSource.lean
section

/-! # The source sections used before exterior compression

The supplemental writer reads the original counts and patches four chunk
descriptors. Its successor reads the chunk sources together with the true
occupied exterior spans. The possibly vacant logical exterior lanes need
no physical content for the descriptor and chunk readback proved here.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellPacket CellSparse CellSparse.Packet CellPacket.Supplement CellPacket.Supplement.Batch

/-- View of the original placement restricted to the geometric and private
chunk sections, before the exterior writer publishes its separate encoding. -/
def chunkPlacement {Site : Type} (p : Placed Site) : Placed Site := {p with external := []}

/-- The actual seven-word task, four control words, geometry section and
returned sidecar counts give every scalar read by the supplemental writer. -/
theorem merge_stored {Site : Type} {w table controls i : ℕ} (o : Owned Site) (m : Memory w)
    (task : o.typed.Stored m table i)
    (control : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords])
    (tailBase : readings m (o.layout.tail+1)=o.geometry)
    (tailLength : readings m (o.layout.tail+2)=1+(o.placed.rows.flatMap record).length+o.layout.reportWords)
    (privateCount : readings m o.layout.counters=o.extra.length)
    (privateWords : readings m (o.layout.counters+1)=(o.extra.flatMap record).length)
    (endPrefix : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail)
    (geometry : WordsAt (readings m) o.geometry (fieldList record o.placed.rows++fieldList vector o.placed.reports)) :
    Stored o.cell table controls i m := by
  have h := geometry ⟨0,by simp [fieldList]⟩
  refine ⟨tailEnd_of_taskRow m o.placed o.layout o.geometry o.callRow o.extra endPrefix task,
    control ⟨0,by simp⟩,control ⟨1,by simp⟩,control ⟨2,by simp⟩,control ⟨3,by simp⟩,
    tailBase,tailLength,?_,privateCount,privateWords⟩
  simpa [fieldList,Owned.cell,measured] using h

/-- Original scalar and section words at one actual owned supplemental row. -/
structure MergeFields {w : ℕ} {Site : Type} (o : Owned Site) (table controls i : ℕ) (m : Memory w) : Prop where
  /-- The original seven-word task header as published by the owner scan. -/
  task : o.typed.Stored m table i
  /-- Four indirect controls of this same original row. -/
  control : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords]
  /-- Base of the original record and report geometry. -/
  tailBase : readings m (o.layout.tail+1)=o.geometry
  /-- Length of the original unmerged geometric tail section. -/
  tailLength : readings m (o.layout.tail+2)=1+(o.placed.rows.flatMap record).length+o.layout.reportWords
  /-- Sidecar scanner's actual record count. -/
  privateCount : readings m o.layout.counters=o.extra.length
  /-- Sidecar scanner's actual scalar-word count. -/
  privateWords : readings m (o.layout.counters+1)=(o.extra.flatMap record).length
  /-- The control's report word count comes from its geometric report fields. -/
  reports : o.layout.reportWords=(fieldList vector o.placed.reports).length
  /-- The first supplemental descriptor follows the original opaque chunks. -/
  prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail
  /-- All four original chunk-source sections, including the real private boxes. -/
  original : Original (chunkPlacement o.placed) o.layout o.geometry o.extra m
  /-- Scalar arithmetic of the fixed merge row fits. -/
  room : Room o.cell w
  /-- This cell's merged count lives outside its four rewritten descriptors. -/
  separate : o.layout.merged<o.layout.tail ∨ o.layout.tail+12≤o.layout.merged

/-- Chronological separation of the actual original and patched sections and
the seven-word task table. Only descriptor and chunk addresses occur. -/
structure MergeRanges {Site : Type} (owned : ℕ → Owned Site) (count table controls : ℕ) : Prop where
  /-- The ten scalar operands of each later merge row survive earlier patches. -/
  scanReads : ∀ i < count, ∀ j < i, ∀ a ∈ (owned i).cell.sources table controls i, (owned j).cell.Outside a
  /-- The original chunks stay readable through their own merge iteration. -/
  originals : ∀ i < count, ∀ k ≤ i, ∀ a, originalSource (chunkPlacement (owned i).placed)
    (owned i).layout (owned i).geometry (owned i).extra a → (owned k).cell.Outside a
  /-- Once the four descriptors are patched, later rows leave the initializer's
  descriptors and actual chunks intact. -/
  patched : ∀ i < count, ∀ k, i<k → k<count → ∀ a,
    (⟨Supplement.task (owned i).layout (chunkPlacement (owned i).placed) (owned i).geometry (owned i).extra,
      (owned i).callRow⟩ : TypedBatch.Task).SourceAt table i a → (owned k).cell.Outside a
  /-- Every seven-word task header survives the whole merge. -/
  taskRows : ∀ i < count, ∀ k < count, ∀ j < 7, (owned k).cell.Outside (table+7*i+j)

/-- Decode every original scalar from the physical merge source. -/
theorem MergeFields.scalar {w table controls i : ℕ} {Site : Type} {o : Owned Site} {m : Memory w}
    (h : MergeFields o table controls i m) : Stored o.cell table controls i m :=
  merge_stored o m h.task h.control h.tailBase h.tailLength h.privateCount h.privateWords h.prefixEnd h.original.geom

/-- Actual geometric and original opaque sources at the next sparse writer's
typed row after all the supplemental patches. -/
theorem MergeRanges.sources {w table controls count : ℕ} {Site : Type} {owned : ℕ → Owned Site}
    (ranges : MergeRanges owned count table controls) (m : Memory w)
    (fields : ∀ i < count, MergeFields (owned i) table controls i m) (i : ℕ) (hi : i<count) :
    let t := (owned i).typed
    let mt := written m (fun j => (owned j).cell) count
    t.Stored mt table i ∧ WordsAt (readings mt) t.cell.descriptorBase (CellPacket.descriptors t.cell.chunks) ∧
      ∀ c ∈ t.cell.chunks, c.Stored (readings mt) := by
  let h := fields i hi
  exact patchedMetadata m owned i hi h.task h.scalar h.room h.reports h.prefixEnd h.original h.separate
    (ranges.originals i hi) (ranges.patched i hi) (ranges.taskRows i hi)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorNativeTail.lean
section

/-! # The terminal zero run and the unquoted private report suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The raw report tail is read at its actual address, after encoding the
last omitted run in a number of instructions linear in its binary size. -/
theorem finish_run (s : Bank w) (m : Memory w) (width pos tailBase : ℕ) (tail : List Bool)
    (const : Constants (readings s)) (hWidth : readings s 23=width) (hPos : readings s 26=pos)
    (hBase : readings s 24=tailBase) (hLen : readings s 25=tail.length)
    (ordered : pos ≤ width) (tailFit : tailBase+tail.length<2^w)
    (input : CompactWrite.Source m tailBase tail)
    (apart : CompactWrite.Disjoint tailBase tail.length (readings s 20)
      (1+(codeWord (width-pos).bits).length+tail.length))
    (dstFit : readings s 20+1+(codeWord (width-pos).bits).length+tail.length<2^w) :
    BoundedRun pub mac finish s m (11+11*(width-pos).bits.length+7*tail.length)
      (Output (.ofWords s m) (encode width tail pos [])) := by
  have fit : loadTail.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config:={decide:=true}) [loadTail,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,
      hBase,hLen,hWidth,hPos,tailFit,ordered]
  obtain ⟨es,t,q,hq,eq⟩ := loadTail.runReadOnly pub mac m s fit
  have regs : readings t 14=tailBase ∧ readings t 15=tailBase+tail.length ∧ readings t 16=width-pos := by
    simp (config:={decide:=true}) [eq,loadTail,Code.block,Code.evalNat,addressOp,hBase,hLen,hWidth,hPos]
  obtain ⟨src,past,num⟩ := regs
  have constants := keeps_constants q (by decide) (by decide) (by decide) const
  have dst : readings t 20=readings s 20 := congrArg Fin.val (q.keepsReg (by decide))
  have pref := prefix_then (pub:=pub) (mac:=mac) (next:=CellPacketCopy.copy false) (suffix:=tail)
    (f:=7*tail.length+1) t m 0 false (width-pos) constants (by decide) constants.1 num
    (by omega) (fun u mu fs qr eff => by
      have offset : readings u 20=readings t 20+(1+(codeWord (width-pos).bits).length) := by
        simpa [NatState.ofWords,Nat.add_comm 1] using eff.cursor
      have source : readings u 14=tailBase := (congrArg Fin.val (qr.keepsReg (by decide))).trans src
      have last : readings u 15=tailBase+tail.length := (congrArg Fin.val (qr.keepsReg (by decide))).trans past
      have disj := split_apart apart
      have bits := eff.source (by simpa [dst,Nat.add_comm 1] using disj.1) input
      apply (CellPacketCopy.copy_run (pub:=pub) (macros:=mac) false u mu tail
        (keeps_constants qr (by decide) (by decide) (by decide) constants) (by omega)
        (fun i => by rw [source]; exact bits i i.isLt) ?_ ?_).mono le_rfl
        (fun z h => ⟨h.2.2.1,h.2.2.2⟩)
      · change CompactWrite.Disjoint (readings u 14) tail.length (readings u 20) tail.length
        simpa [source,offset,dst] using disj.2
      · change readings u 20+tail.length<2^w
        omega)
  obtain ⟨fs,u,mu,g,hg,effect⟩ := pref
  refine ⟨_,u,mu,q.seq g,?_,?_⟩
  · change traceCost es ≤ 3 at hq
    rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · exact ⟨effect.cursor.trans (congrArg (·+_) dst),effect.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorNativeLayout.lean
section

/-! # Physical descriptor and source invariants for the exterior pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM RationalHitting.StackLanguage

/-- True initial source rows and bits, checked at their absolute addresses. -/
structure Stored {w : ℕ} (m : Memory w) (table tailBase : ℕ) (ss : List Span) (tail : List Bool) : Prop where
  rows : ∀ i : Fin ss.length, Row m (table+3*i.val) ss[i]
  sources : ∀ r ∈ ss, r.Reads m
  reports : CompactWrite.Source m tailBase tail

/-- All real source addresses and exclusive output cursors fit. Each input
interval is disjoint from the complete compact destination. -/
structure Room (w table tailBase dst outLen : ℕ) (ss : List Span) (tail : List Bool) : Prop where
  tableFits : table+3*ss.length<2^w
  sourcesFit : ∀ r ∈ ss, r.source+r.bits.length<2^w
  reportFits : tailBase+tail.length<2^w
  outputFits : dst+outLen<2^w
  tableApart : CompactWrite.Disjoint table (3*ss.length) dst outLen
  sourcesApart : ∀ r ∈ ss, CompactWrite.Disjoint r.source r.bits.length dst outLen
  reportApart : CompactWrite.Disjoint tailBase tail.length dst outLen

/-- The serialized contribution of one interval before the remaining list. -/
def recordBits (pos : ℕ) (r : Span) : List Bool :=
  true :: (codeWord (r.start-pos).bits ++ codeWord r.bits)

theorem record_length (pos : ℕ) (r : Span) :
    (recordBits pos r).length=1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length := by
  simp only [recordBits,List.length_cons,List.length_append]; omega

theorem encode_cons (width pos : ℕ) (tail : List Bool) (r : Span) (ss : List Span) :
    encode width tail pos (r::ss)=recordBits pos r++encode width tail r.stop ss := by
  simp only [encode,recordBits,List.cons_append,List.append_assoc]

/-- Removing the first descriptor and its serialized prefix preserves all address bounds. -/
theorem Room.next {w table tb dst k l : ℕ} {r : Span} {ss : List Span} {tail : List Bool}
    (room : Room w table tb dst (k+l) (r::ss) tail) : Room w (table+3) tb (dst+k) l ss tail := by
  have ht := room.tableFits
  simp only [List.length_cons,Nat.mul_succ] at ht
  refine ⟨by omega,fun x hx => room.sourcesFit x (.tail _ hx),room.reportFits,?_,?_,
    fun x hx => (split_apart (room.sourcesApart x (.tail _ hx))).2,(split_apart room.reportApart).2⟩
  · have := room.outputFits
    omega
  · have sep := (split_apart room.tableApart).2
    simp only [List.length_cons,Nat.mul_succ,CompactWrite.Disjoint] at sep ⊢
    omega

theorem Output.unchanged_at {u z : NatState} {bs : List Bool} (effect : Output u bs z)
    {a n j : ℕ} (apart : CompactWrite.Disjoint a n (u.reg 20) bs.length) (lo : a ≤ j) (hi : j<a+n) :
    z.mem j=u.mem j := by
  rw [effect.memory,CellPacketEncode.putDigits_outside _ _ _ _ (by rcases apart with h | h <;> omega)]

/-- Every remaining triple, its original live source, and the raw suffix
survive the exact physical prefix writes. -/
theorem Stored.next {w table tb k : ℕ} {s t : Bank w} {m mt : Memory w} {r : Span} {ss : List Span}
    {tail prefixBits : List Bool} (stored : Stored m table tb (r::ss) tail)
    (room : Room w table tb (readings s 20) (prefixBits.length+k) (r::ss) tail)
    (effect : Output (.ofWords s m) prefixBits (.ofWords t mt)) : Stored mt (table+3) tb ss tail := by
  refine ⟨?_,fun x hx => effect.source (split_apart (room.sourcesApart x (.tail _ hx))).1
    (stored.sources x (.tail _ hx)),effect.source (split_apart room.reportApart).1 stored.reports⟩
  intro i
  have head : Row m (table+3+3*i.val) ss[i] := by
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm 3] using stored.rows i.succ
  have saved (j : ℕ) (hj : j<3) : readings mt (table+3+3*i.val+j)=readings m (table+3+3*i.val+j) := by
    apply effect.unchanged_at (split_apart room.tableApart).1
    · omega
    · have bound := i.isLt
      simp only [List.length_cons,Nat.mul_succ]
      omega
  exact ⟨(saved 0 (by decide)).trans head.logical,(saved 1 (by decide)).trans head.physical,
    (saved 2 (by decide)).trans head.length⟩

/-- The exclusive end of every ordered prefix stays in the declared logical bank. -/
theorem ordered_bound {width pos : ℕ} {ss : List Span} (ordered : Ordered width pos ss) : pos ≤ width := by
  induction ss generalizing pos with
  | nil => exact ordered
  | cons r rs ih => exact ordered.1.trans ((Nat.le_add_right ..).trans (ih ordered.2))

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorNativeRun.lean
section

/-! # Complete execution of the sparse exterior writer on a real cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Cost for the loop and its terminal case. No term is proportional to the
logical width of an omitted interval. -/
def ticks (w : ℕ) (ss : List Span) (tail : List Bool) :=
  (20+11*w)*(ss.length+1)+7*(ss.map fun r => r.bits.length).sum+7*tail.length

private theorem scan_run (s : Bank w) (m : Memory w) (table width pos tb : ℕ) (ss : List Span) (tail : List Bool)
    (const : Constants (readings s)) (ptr : readings s 21=table) (past : readings s 22=table+3*ss.length)
    (logical : readings s 26=pos) (dense : readings s 23=width)
    (base : readings s 24=tb) (len : readings s 25=tail.length) (ordered : Ordered width pos ss)
    (stored : Stored m table tb ss tail)
    (room : Room w table tb (readings s 20) (encode width tail pos ss).length ss tail) :
    BoundedRun pub mac (.seq (.whileLt 21 22 span) finish) s m (ticks w ss tail)
      (Output (.ofWords s m) (encode width tail pos ss)) := by
  have bound : width<2^w := dense ▸ (s 23).isLt
  induction ss generalizing s m table pos with
  | nil =>
    have sep : CompactWrite.Disjoint tb tail.length (readings s 20)
        (1+(codeWord (width-pos).bits).length+tail.length) := by
      simpa [encode,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room.reportApart
    have fit := room.outputFits
    simp only [encode,List.length_cons,List.length_append] at fit
    obtain ⟨es,t,mt,g,hg,effect⟩ := finish_run (pub:=pub) (mac:=mac) s m width pos tb tail
      const dense logical base len ordered room.reportFits stored.reports sep (by omega)
    have guard : ¬s 21 < s 22 := by change ¬readings s 21 < readings s 22; simp [ptr,past]
    refine ⟨_,t,mt,(Runs.whileDone guard).seq g,?_,effect⟩
    change 1+traceCost es ≤ ticks w [] tail
    have bits : (width-pos).bits.length ≤ w := Nat.size_eq_bits_len _ ▸
      Nat.size_le.mpr ((Nat.sub_le width pos).trans_lt bound)
    simp only [ticks,List.length_nil,Nat.zero_add,Nat.mul_one,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.add_zero]
    omega
  | cons r rs ih =>
    let first := recordBits pos r
    let rest := encode width tail r.stop rs
    have split : encode width tail pos (r::rs)=first++rest := encode_cons ..
    rw [split,List.length_append] at room
    have tab := room.tableFits
    have source := stored.sources r List.mem_cons_self
    have after := ordered_bound ordered.2
    have row : Row m table r := by simpa using stored.rows ⟨0,by simp⟩
    have sep := (split_apart (room.sourcesApart r List.mem_cons_self)).1
    have fit := room.outputFits
    have hfirst : first.length=1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length := record_length ..
    rw [hfirst] at sep fit
    simp only [List.length_cons,Nat.mul_succ] at tab past
    obtain ⟨es,t,mt,g,hg,pointer,position,effect⟩ := span_run (pub:=pub) (mac:=mac) s m r table pos
      const ptr logical row ordered.1 source (by omega) (room.sourcesFit r List.mem_cons_self)
      (after.trans_lt bound) sep (by omega)
    have output : Output (.ofWords s m) first (.ofWords t mt) := effect
    have cursor : readings t 20=readings s 20+first.length := output.cursor
    have carry (j : Reg) (hj : span.keeps j=true) : readings t j=readings s j := congrArg Fin.val (g.keepsReg hj)
    have room' : Room w (table+3) tb (readings t 20) rest.length rs tail := cursor ▸ room.next
    have past' : readings t 22=table+3+3*rs.length := by rw [carry 22 (by decide),past]; omega
    obtain ⟨fs,u,mu,remaining,hr,more⟩ := ih t mt (table+3) r.stop
      (keeps_constants g (by decide) (by decide) (by decide) const) pointer past' position
      ((carry 23 (by decide)).trans dense) ((carry 24 (by decide)).trans base)
      ((carry 25 (by decide)).trans len) ordered.2 (stored.next room output) room'
    have bits : (r.start-pos).bits.length ≤ w := Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr
      ((Nat.sub_le ..).trans_lt ((Nat.le_add_right r.start r.bits.length).trans_lt (after.trans_lt bound)))
    have guard : s 21<s 22 := show readings s 21<readings s 22 by omega
    cases remaining with
    | atom hc _ _ => contradiction
    | @seq _ _ _ _ vs _ _ ws _ _ before last =>
      refine ⟨_,_,_,(Runs.whileStep guard g before).seq last,?_,split ▸ output.append more⟩
      rw [show traceCost (_++ws)=traceCost _+traceCost ws from VPVNP.RAMBuckets.cost_append ..]
      change 1+traceCost (es++vs)+traceCost ws ≤ _
      rw [show traceCost (es++vs)=traceCost es+traceCost vs from VPVNP.RAMBuckets.cost_append ..]
      rw [show traceCost (vs++ws)=traceCost vs+traceCost ws from VPVNP.RAMBuckets.cost_append ..] at hr
      simp only [ticks,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add] at hr ⊢
      omega

/-- The full program reads the actual sorted three-word table, serializes only
its live bits, and appends the raw report suffix. The output cursor is exactly
the exclusive end of the encoded exterior. -/
theorem write_run (s : Bank w) (m : Memory w) (table width tb : ℕ) (ss : List Span) (tail : List Bool)
    (wide : 2<2^w) (ptr : readings s 21=table) (past : readings s 22=table+3*ss.length)
    (dense : readings s 23=width) (base : readings s 24=tb) (len : readings s 25=tail.length)
    (ordered : Ordered width 0 ss) (stored : Stored m table tb ss tail)
    (room : Room w table tb (readings s 20) (encode width tail 0 ss).length ss tail) :
    BoundedRun pub mac write s m (4+ticks w ss tail)
      (Output (.ofWords s m) (encode width tail 0 ss)) := by
  have safe : initRegs.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change (0 < 2^w ∧ 1 < 2^w ∧ 2 < 2^w ∧ 0 < 2^w)
    omega
  obtain ⟨es,t,g,hg,regs⟩ := initRegs.runReadOnly pub mac m s safe
  have carry (j : Reg) (hj : initRegs.keeps j=true) : readings t j=readings s j := congrArg Fin.val (g.keepsReg hj)
  have state : Constants (readings t) ∧ readings t 26=0 := by
    simp (config:={decide:=true}) [Constants,regs,initRegs,Code.block,Code.evalNat]
  have dst := carry 20 (by decide)
  obtain ⟨fs,z,mz,q,hq,out⟩ := scan_run (pub:=pub) (mac:=mac) t m table width 0 tb ss tail state.1
    ((carry 21 (by decide)).trans ptr) ((carry 22 (by decide)).trans past) state.2
    ((carry 23 (by decide)).trans dense) ((carry 24 (by decide)).trans base)
    ((carry 25 (by decide)).trans len) ordered stored (dst ▸ room)
  exact ⟨_,z,mz,g.seq q,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hg hq),
    ⟨out.cursor.trans (congrArg (·+_) dst),out.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankProfileRowSize.lean
section

/-! # Public scalar field count per site template

The alphabet size is fixed by the paid crossing identity before the input length
is selected. The number of scalars in a single origin or terminal row therefore
has a uniform bound independent of the values loaded from the physical header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Relocation preserves the number of source scalars in every wiring record. -/
@[simp] theorem Record.packet_length_shift (r : Record) (off : ℕ) :
    (Packet.record (r.shift off)).length = (Packet.record r).length := by
  cases r with
  | profile c p w hs rs => simp only [shift,Packet.record_profile_length,List.length_map]
  | zero | equal | box => rfl

end CellSparse

namespace Packing.BankCircuit

open CellSparse Crossing.Profile.Cell

/-- One source profile plus one scalar-field-bounded equality or zero pin per spoke. -/
theorem originList_row_size {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ originList b w first, (Packet.record r).length ≤ 16*(A+1) := by
  simp only [originList,originRecords,List.forall_mem_append,List.forall_mem_cons,allRows,List.forall_mem_ofFn_iff,
    Packet.record_profile_length,List.length_ofFn,List.length_nil,Nat.mul_zero,Nat.add_zero]
  refine ⟨⟨by omega,fun _ => ?_⟩,fun _ => ?_⟩
  · change 9 ≤ _; omega
  · change 6 ≤ _; omega

/-- A terminal carries one route and one advertised multiplicity per fixed alphabet symbol. -/
theorem terminalList_row_size {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) :
    ∀ r ∈ terminalList b w, (Packet.record r).length ≤ 16*(A+1) := by
  simp only [terminalList,terminalRecord,Crossing.Profile.Cell.routes,List.forall_mem_cons,allRows,
    List.forall_mem_ofFn_iff,Packet.record_profile_length,List.length_ofFn]
  exact ⟨by omega,fun _ => show 6 ≤ 16*(A+1) by omega⟩

end Packing.BankCircuit

namespace Packing.BankPacket

open CellSparse BankCircuit

/-- The bound holds for each actual emitted and relocated physical origin row. -/
theorem origin_read_row_size {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ (origin (A := A) b first).map (RecordCode.read x), (Packet.record r).length ≤ 16*(A+1) := by
  rw [origin_read,List.forall_mem_append,List.forall_mem_map]
  simp only [Record.packet_length_shift,allRows,List.forall_mem_ofFn_iff]
  exact ⟨originList_row_size _ _ _,fun _ => show 9 ≤ 16*(A+1) by omega⟩

/-- Each actual terminal row satisfies the same bound after its address shifts and ties. -/
theorem terminal_read_row_size {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) :
    ∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x), (Packet.record r).length ≤ 16*(A+1) := by
  rw [terminal_read,List.forall_mem_append,List.forall_mem_map]
  simp only [Record.packet_length_shift,List.forall_mem_cons,List.forall_mem_ofFn_iff]
  exact ⟨terminalList_row_size _ _, show 9 ≤ 16*(A+1) by omega, fun _ => show 9 ≤ 16*(A+1) by omega⟩

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end
