-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISAFiniteScalarMemory
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec
import OAI.Computability.BorderVNP.FiniteEvaluatorHistories
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension
import OAI.Computability.BorderVNP.RoutingISATypedBudget
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands

-- OAI/Computability/BorderVNP/RoutingISAFiniteScalarPrepared.lean
section

/-! # Finite-field suffix execution in the actual validator output memory

Only live header words, the preceding signed tasks' original source data and
the ordinary arena layout are needed. The second call at each cell uses at most
the first call's word budget and adds linear work in the actual reported bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM TypedTaskBuilder FiniteScalarRounds FiniteScalarLibrary

/-- The second burst is at most the first cell-validator burst, even on an empty tail. -/
theorem Row.burst_le {w : ℕ} (r : Row) (hw : 0 < w) (bank : r.task.cell.external=r.supplied++r.claims) :
    (r.words w).length ≤ (r.task.cell.burst w).length := by
  have len (xs : List Bool) : (CompactFrame.pack w xs).length = (2*xs.length)/w+1 := by
    rw [CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw]
  rw [Row.words,CellPacket.Task.burst,len,len]
  apply Nat.succ_le_succ
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  simp [CellPacket.Task.payload,CellPacket.envelope,bank]
  omega

/-- The per-team charge of the suffix consists of fixed overhead per local cell and
one linear scan of the true checked bits. -/
theorem charge_le {w : ℕ} (rows : ℕ → Row) (count : ℕ) (hw : 0 < w) :
    setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ≤
      setup.slots+1+(locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*count +
        (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range count, (rows j).claims.length) := by
  let C := locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6
  let D := CompactWrite.step.slots+3
  have bound (j : ℕ) : (rows j).cost w+1 ≤ C+D*(rows j).claims.length := by
    have q : ((rows j).words w).length ≤ 2*(rows j).claims.length+1 := by
      rw [Row.words,CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw]
      exact Nat.succ_le_succ (Nat.div_le_self ..)
    dsimp [Row.cost,C,D]
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have all := Finset.sum_le_sum (s:=Finset.range count) (fun j _ => bound j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum] at all
  change _ ≤ setup.slots+1+C*count+D*(∑ j ∈ Finset.range count, (rows j).claims.length)
  rw [Nat.mul_comm C count]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  omega

/-- A physically prepared finite team executes the scalar correction on the exact
reported words that survived the signed validators. Its accepting path is unique,
its field returns are the original multipliers, and all actual resources fit the
signed argument cap plus the stated linear suffix cost. -/
theorem prepared_field {Q : Type} {w m fuel n : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (pub : Arg → Word w) (s : Bank w) (original : Memory w) (l : Layout) (publicMem : ℕ → ℕ)
    (rows : ℕ → Row) (d : ℕ → ℕ) (claim : (i : ℕ) → Index F → Fin (d i) → Bool)
    (hp : (pub 0).val=l.frame) (fields : l.Fields (readings original))
    (width : (original (l.frame+30)).val=w) (len : (original (l.frame+90)).val=l.before publicMem l.cells)
    (room : l.Room publicMem w) (ar : l.Arenas publicMem w (fun j => (rows j).task))
    (headerRange : l.SourceRange l.control 8) (tailRange : l.SourceRange l.tails l.cells)
    (ids : ∀ i < l.before publicMem l.cells, (rows i).cell=globalCell l publicMem i)
    (stored : ∀ i < l.before publicMem l.cells, (rows i).task.Stored original l.tasks i)
    (data : ∀ i < l.before publicMem l.cells, (rows i).task.cell.Stored original)
    (bank : ∀ i < l.before publicMem l.cells, (rows i).task.cell.external=(rows i).supplied++(rows i).claims)
    (tail : ∀ i < l.before publicMem l.cells, (original (l.tails+(rows i).cell)).val=(rows i).claims.length)
    (streamAt : ∀ i < l.before publicMem l.cells, (rows i).claims=stream F (claim i))
    (clock : ∀ i < l.before publicMem l.cells, 2*d i*Fintype.card F < fuel)
    (cap : ∀ i < l.before publicMem l.cells, ((rows i).task.cell.burst w).length ≤ TeamScales.width n (1/2)) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    let count := l.before publicMem l.cells
    let after := TypedBatch.written original (fun j => (rows j).task) count
    ∃ es t, Runs pub mac code s after es t (written after rows count) ∧
      TeamContraction.Within (setup.slots+1+(locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*count +
        (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range count, (rows j).claims.length)) (TeamScales.width n (1/2)) (n^25) es ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (bursts es).map (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel) =
        (List.range count).map (fun j => some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (claim j i)))) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ gs v mu, Runs pub mac code s after gs v mu → gs=es ∧ v=t ∧ mu=written after rows count := by
  intro mac count after
  have keep (a : ℕ) (below : a < l.scratch) (apart : a < l.calls ∨ l.calls+3*l.cells ≤ a) :
      after a = original a :=
    TypedBatch.preserve original _ (i:=0) (Nat.zero_le _) a (fun j _ hj => TypedTaskBuilder.below l publicMem ar hj below apart)
  have frame (k : ℕ) (hk : k < 112) : after ((pub 0).val+k)=original (l.frame+k) := by
    rw [hp]
    apply keep
    · have := room.outputs.1; have := ar.calls; omega
    · left; have := room.outputs.1; omega
  have control : (after ((pub 0).val+92)).val=l.control := (congrArg Fin.val (frame 92 (by decide))).trans fields.outer.2.2.2.2.2.2.2
  have tailWord : (after ((after ((pub 0).val+92)).val+7)).val=l.tails := by
    rw [control,keep _ (by have := headerRange.end_le; omega) (by rcases headerRange.calls with h|h <;> omega)]
    exact fields.header.2.2.2.2.2.2.2
  have liveRows := live l publicMem rows room ar tailRange ids stored data bank tail
  have fits : (pub 0).val+92 < 2^w := by rw [hp]; have := room.frame; omega
  have hw : 0 < w := by cases w with
    | zero => simp at fits
    | succ w => exact Nat.zero_lt_succ w
  obtain ⟨es,t,run,cost,events,vals,clean,unique⟩ := field_run F lib old pub s after rows d claim fits
    ((congrArg Fin.val (frame 30 (by decide))).trans width)
    ((congrArg Fin.val (frame 89 (by decide))).trans fields.outer.2.2.2.2.2.2.1)
    ((congrArg Fin.val (frame 90 (by decide))).trans len)
    ((congrArg Fin.val (frame 14 (by decide))).trans fields.outer.2.2.1)
    (by rw [control]; have := room.control; omega) tailWord
    (by have := room.tasks; have := l.before_le publicMem l.cells; omega)
    (fun i hi => (liveRows i hi).1) (fun i hi => (liveRows i hi).2) streamAt clock
  refine ⟨es,t,run,⟨cost.trans (charge_le rows count hw),?_,?_⟩,events,vals,clean,unique⟩
  · intro e he
    by_cases b : isBurst e
    · have mem : e ∈ bursts es := List.mem_filter.mpr ⟨he,b⟩
      rw [events] at mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      have h := List.mem_range.mp hi
      exact ((rows i).burst_le hw (bank i h)).trans (cap i h)
    · cases ha : e.action with
      | ordinary a => simp [TeamTranscript.Action.extra]
      | burst a q => simp [isBurst,ha] at b
  · intro e he
    rw [(clean _ he).1]
    exact Nat.zero_le _

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCells.lean
section

/-! # Chronological field contraction of a team's prepared sparse cells

The team prepares its real compact packets, validates the owned rows at opcode
zero, and reads the surviving bit-major reports at opcode one. The complete
signed-path sum of the first stage and the physical scalar product of the second
stage use the same native program, memory and clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA FieldProcessor TeamContraction TeamRAM
open TypedTaskBuilder FiniteScalarRounds FiniteScalarLibrary
open scoped BigOperators Classical

variable {w n : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The two consecutive fixed code fragments of a finite team's cell evaluator. -/
def code := Code.seq TypedBatch.runCells FiniteScalarBatch.code

/-- The true shared scalar library and signed translator installed at this team. -/
noncomputable def library (F : Type*) [Field F] [Fintype F] (codec : Codec := .dense) :=
  combine F (CompactMachine.siteLibrary codec.driver)

/-- The signed routine carries its terminal sign and the scalar routine carries its
actual field result read from the report words. -/
noncomputable def terminals (F : Type*) [Field F] [Fintype F] (codec : Codec := .dense) :=
  returns F (CompactMachine.siteLibrary codec.driver) (fun _ => signedReturn)

/-- All data words and local field reports consumed at the stage boundary. -/
structure Inputs (F : Type*) [Fintype F] where
  /-- Shared frame, table and arena addresses. -/
  layout : Layout
  /-- Numerical public image used to enumerate owned cells. -/
  publicMem : ℕ → ℕ
  /-- Owned packet tasks with their bit-major scalar reports. -/
  rows : ℕ → FiniteScalarBatch.Row
  /-- Sparse validator inputs indexed by the global call row. -/
  cells : ℕ → CompactMachine.CellInput
  /-- Binary digit width of the count word for each owned row. -/
  digits : ℕ → ℕ
  /-- Bits actually supplied for each local field-element count. -/
  claim : (i : ℕ) → Index F → Fin (digits i) → Bool

variable (X : Inputs F)

/-- Number of owned rows. -/
def Inputs.count := X.layout.before X.publicMem X.layout.cells
/-- The physically supplied signed validator task at one row. -/
def Inputs.tasks (i : ℕ) := (X.rows i).task

/-- The physical assertions on a prepared shared-memory image, covering actual
sparse source intervals, reported field bits, ownership, word cap and private clock. -/
structure Prepared (pub : Arg → Word w) (mem : Memory w) (n : ℕ) (codec : Codec := .dense) : Prop where
  pointer : (pub 0).val=X.layout.frame
  fields : X.layout.Fields (readings mem)
  width : (mem (X.layout.frame+30)).val=w
  countWord : (mem (X.layout.frame+90)).val=X.count
  room : X.layout.Room X.publicMem w
  arenas : X.layout.Arenas X.publicMem w X.tasks
  control : X.layout.SourceRange X.layout.control 8
  tails : X.layout.SourceRange X.layout.tails X.layout.cells
  ids : ∀ i < X.count, (X.rows i).cell=globalCell X.layout X.publicMem i
  stored : ∀ i < X.count, (X.tasks i).Stored mem X.layout.tasks i
  data : ∀ i < X.count, (X.tasks i).cell.Stored mem
  bank : ∀ i < X.count, (X.tasks i).cell.external=(X.rows i).supplied++(X.rows i).claims
  tail : ∀ i < X.count, (mem (X.layout.tails+(X.rows i).cell)).val=(X.rows i).claims.length
  stream : ∀ i < X.count, (X.rows i).claims=FiniteScalarRounds.stream F (X.claim i)
  scalarClock : ∀ i < X.count, 2*X.digits i*Fintype.card F < CompactMachine.nativeClock n
  placed : TypedBatch.PlacedRows pub mem X.tasks X.count n (codec.physical X.cells)
  privateClock : ∀ i < (CellDispatch.Frame.ofMemory pub mem).count,
    (mem ((CellDispatch.Frame.ofMemory pub mem).address i)).val=(CellDispatch.Frame.ofMemory pub mem).team →
      codec.Valid w n (X.cells i) i

/-- Native upper bound for packet preparation and all actual signed cell calls. -/
def Inputs.validatorCost (pub : Arg → Word w) (mem : Memory w) :=
  let f := CellDispatch.Frame.ofMemory pub mem
  let after := TypedBatch.written mem X.tasks X.count
  (TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
    (∑ i ∈ Finset.range X.count, TypedBatch.rowCharge (fun j => (X.tasks j).cell.cost w) i)+1)+
    (17+7*f.count+4*(f.ownedRows after 0 f.count).length+∑ i ∈ Finset.range X.count, ((X.tasks i).cell.burst w).length)

/-- Native upper bound for physically packing and reading just the report tails. -/
def Inputs.scalarCost :=
  FiniteScalarBatch.setup.slots+1+(FiniteScalarBatch.locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*X.count +
    (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range X.count, (X.rows j).claims.length)

/-- The complete true field-return list, in physical owned-cell order. -/
noncomputable def Inputs.outputs : List F :=
  (List.range X.count).map fun j => ∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (X.claim j i))

/-- The fixed team code on the actual allocated field/cell data yields a finite
dictionary of *all* native histories, with exactly the product of the real sparse
validator weights and the finite-field reports, including zero-weight paths. -/
theorem prepared_value_for (codec : Codec) (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (n : ℕ) (h : Prepared X pub mem n codec) :
    let fuel := CompactMachine.nativeClock n
    let mac := TeamSiteEvents.macros (library F codec) fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bits es, execute (code.program.fetch pub mac) ⟨0,s⟩ mem bits = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bits) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub (library F codec) (terminals F codec) fuel code s es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod := by
  intro fuel mac f
  let after := TypedBatch.written mem X.tasks X.count
  have ff : f = ⟨X.layout.team,X.layout.calls,X.layout.cells⟩ := by
    have fo := h.fields.outer
    change readings mem X.layout.frame = _ ∧ _ at fo
    change CellDispatch.Frame.mk _ _ _ = _
    rw [h.pointer]
    exact (congrArg (fun t => CellDispatch.Frame.mk t _ _) fo.1).trans (congrArg₂ (CellDispatch.Frame.mk _) fo.2.2.1 fo.2.2.2.1)
  have froom : f.base+3*f.count ≤ 2^w := by rw [ff]; exact h.room.calls.le
  have fits : (pub 0).val+90 < 2^w := by rw [h.pointer]; have := h.room.frame; omega
  have table : (mem ((pub 0).val+89)).val = X.layout.tasks := h.pointer ▸ h.fields.outer.2.2.2.2.2.2.1
  have width : (mem ((pub 0).val+30)).val = w := h.pointer ▸ h.width
  have len : (mem ((pub 0).val+90)).val = X.count := h.pointer ▸ h.countWord
  have space : X.layout.tasks+7*X.count ≤ 2^w :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (X.layout.before_le X.publicMem X.layout.cells)) _).trans h.room.tasks.le
  have alloc := allocated X.layout X.publicMem h.room h.arenas
  have ctrl := control X.layout X.publicMem h.room h.arenas h.pointer ff
  have rooms (i : ℕ) (hi : i<X.count) : (X.tasks i).callRow+2 < 2^w ∧ (X.tasks i).cell.Room w := by
    constructor
    · rw [(h.arenas.starts i hi).1,Layout.call]
      have one := (global_spec X.layout X.publicMem hi).1
      have total := h.room.calls
      omega
    · exact task_room X.layout X.publicMem h.room h.arenas hi
  obtain ⟨pre,t,prep,cost,accept,bound,ival⟩ := codec.team_value pub s mem X.tasks X.cells mac
    fits width table len space alloc (fun i hi => ⟨h.stored i hi,h.data i hi⟩) rooms ctrl h.placed froom h.privateClock
  have install : CompactMachine.install codec.driver n mac = mac := install_combined F codec.driver n
  rw [install] at prep accept
  let old := CompactBatch.preparedHistories pre f pub after (CompactMachine.choices codec.driver n)
  have admit (es) : es∈old ↔ ∃ z mz, Runs pub mac TypedBatch.runCells s mem es z mz := by
    constructor
    · intro yes
      have run := (accept (es.map TeamRAM.Event.choices) es).mpr ⟨yes,rfl⟩
      exact ((Code.execute_iff_runs (by decide : TypedBatch.runCells.withoutAccept=true)).mp run).1
    · rintro ⟨z,mz,r⟩
      exact ((accept _ es).mp r.execute).1
  have budget (es) (yes : es ∈ old) : Within (X.validatorCost pub mem) (TeamScales.width n (1/2)) (n^25) es := by
    have small := bound es yes
    exact ⟨small.cost.trans (Nat.add_le_add_right cost _),small.length,small.choices⟩
  have decompose {es z mz} (r : Runs pub mac TypedBatch.runCells s mem es z mz) :
      ∃ fs, Runs pub mac callOwnedCells t after fs z mz := by
    obtain ⟨v,mv,xs,ys,_,first,second⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide : TypedBatch.entry.deterministic=true) first
    exact ⟨ys,second⟩
  have same {es z mz gs v mv} (r : Runs pub mac TypedBatch.runCells s mem es z mz) (q : Runs pub mac TypedBatch.runCells s mem gs v mv) : z=v ∧ mz=mv := by
    obtain ⟨_,first⟩ := decompose r
    obtain ⟨_,second⟩ := decompose q
    exact CellDispatch.same_post first second
  have suffix {es z mz} (r : Runs pub mac TypedBatch.runCells s mem es z mz) :
      ∃ gs v mv, Runs pub mac FiniteScalarBatch.code z mz gs v mv ∧ Within X.scalarCost (TeamScales.width n (1/2)) (n^25) gs ∧
        weight pub (library F codec) (terminals F codec) fuel FiniteScalarBatch.code z gs = X.outputs.prod ∧
        ∀ fs u mu, Runs pub mac FiniteScalarBatch.code z mz fs u mu → fs=gs := by
    obtain ⟨_,dispatch⟩ := decompose r
    have preserved : CellDispatch.Frame.ofMemory pub after = f := ctrl.survives.1
    have sp : (CellDispatch.Frame.ofMemory pub after).base+3*(CellDispatch.Frame.ofMemory pub after).count ≤ 2^w := by rw [preserved]; exact froom
    obtain ⟨_,_,_,_,_,rfl⟩ := CellDispatch.directory_decode (by omega) sp dispatch
    obtain ⟨gs,v,run,small,_,reads,clean,unique⟩ := FiniteScalarBatch.prepared_field F (CompactMachine.siteLibrary codec.driver)
      (fun _ => signedReturn) pub z mem X.layout X.publicMem X.rows X.digits X.claim h.pointer h.fields h.width h.countWord h.room
      h.arenas h.control h.tails h.ids h.stored h.data h.bank h.tail h.stream h.scalarClock h.placed.cap
    refine ⟨gs,v,_,run,small,?_,fun fs u mu q => (unique fs u mu q).1⟩
    apply scalar_weight pub _ _ _ run X.outputs _ (fun e he => (clean e he).2)
    simpa only [Inputs.outputs,Inputs.count,List.map_map,Function.comp_def] using reads
  obtain ⟨paths,passes,limits,val⟩ := continue_histories pub (library F codec) (terminals F codec) fuel TypedBatch.runCells FiniteScalarBatch.code s mem old
    (X.validatorCost pub mem) X.scalarCost (TeamScales.width n (1/2)) (n^25) X.outputs.prod admit budget same suffix
  refine ⟨paths,?_,limits,?_⟩
  · intro bits es
    exact (Code.execute_iff_runs (by decide : code.withoutAccept=true)).trans (and_congr_left fun _ => (passes es).symm)
  · unfold code
    rw [val]
    apply congrArg (· * X.outputs.prod)
    calc
      _ = ∑ es ∈ old, ((pathWeight es : ℤ) : F) := by
        apply Finset.sum_congr rfl
        intro es he
        obtain ⟨_,_,r⟩ := (admit es).mp he
        exact old_weight pub (CompactMachine.siteLibrary codec.driver) fuel r (by decide)
      _ = ((∑ es ∈ old, pathWeight es : ℤ) : F) := by simp only [Int.cast_sum]
      _ = _ := congrArg (fun z : ℤ => (z:F)) ival

/-- The contiguous-format specialization of the complete chronological field stage. -/
theorem prepared_value (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (n : ℕ) (h : Prepared X pub mem n) :
    let fuel := CompactMachine.nativeClock n
    let mac := TeamSiteEvents.macros (library F) fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bits es, execute (code.program.fetch pub mac) ⟨0,s⟩ mem bits = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bits) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub (library F) (terminals F) fuel code s es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod :=
  prepared_value_for X .dense pub s mem n h

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCellsPost.lean
section

/-! # Shared state after the finite-field cell stage

The signed validator may admit several private branch strings. Every
returning cell stage leaves the same register bank and the same pair of
chronologically written memory images, so its continuation can read the
original scalar column and frame in their allocated regions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA TypedTaskBuilder

variable {w n : ℕ} {F : Type*} [Fintype F]
variable (X : Inputs F) {pub : Arg → Word w} {m : Memory w}

/-- Exact memory image of the signed packet stores followed by the scalar stores. -/
def Inputs.post (mem : Memory w) : Memory w :=
  FiniteScalarBatch.written (TypedBatch.written mem X.tasks X.count) X.rows X.count

/-- Both writes preserve all words below the scratch arena and outside the published call table. -/
theorem post_outside {codec : Codec} (h : Prepared X pub m n codec) {a : ℕ} (below : a<X.layout.scratch)
    (apart : a<X.layout.calls ∨ X.layout.calls+3*X.layout.cells≤a) : X.post m a=m a := by
  unfold Inputs.post
  rw [FiniteScalarBatch.written_below _ _ _ _ (fun j hj => by
    have start := (h.arenas.starts j hj).2.1
    change (X.rows j).task.cell.scratchBase = _ at start
    omega)]
  exact TypedBatch.preserve m X.tasks (i:=0) (Nat.zero_le _) a
    (fun j _ hj => TypedTaskBuilder.below X.layout X.publicMem h.arenas hj below apart)

/-- Any word in a protected source column survives the entire stage. -/
theorem post_source {codec : Codec} (h : Prepared X pub m n codec) {base len i : ℕ}
    (range : X.layout.SourceRange base len) (hi : i<len) : X.post m (base+i)=m (base+i) :=
  post_outside X h (by have := range.end_le; omega) (by rcases range.calls with hl|hr <;> omega)

/-- Every word of the 112-word frame survives the entire stage. -/
theorem post_frame {codec : Codec} (h : Prepared X pub m n codec) {i : ℕ} (hi : i<112) :
    X.post m ((pub 0).val+i)=m ((pub 0).val+i) := by
  rw [h.pointer]
  exact post_outside X h (by have := h.arenas.calls; have := h.room.outputs.1; omega)
    (.inl (by have := h.room.outputs.1; omega))

/-- Erasing only the private events exposes the common terminal registers and memory
of any two actual returning runs, even with different private signs and tapes. -/
theorem same_post {mac : TeamOpcode.Macros w 8} {s es t mt fs z mz}
    (left : Runs pub mac code s m es t mt) (right : Runs pub mac code s m fs z mz) : t=z ∧ mt=mz := by
  obtain ⟨_,a⟩ := left.eraseCalls
  obtain ⟨_,b⟩ := right.eraseCalls
  exact (a.unique_of_deterministic (by decide) b).2

/-- On every returning branch, the literal validator and scalar opcodes perform
exactly the specified chronological writes to the live shared memory. -/
theorem post_memory_for [Field F] (codec : Codec) (h : Prepared X pub m n codec) {s es z mz}
    (r : Runs pub (TeamSiteEvents.macros (library F codec) (CompactMachine.nativeClock n)) code s m es z mz) :
    mz=X.post m := by
  let mac := TeamSiteEvents.macros (w:=w) (library F codec) (CompactMachine.nativeClock n)
  let after := TypedBatch.written m X.tasks X.count
  have frameFit : (pub 0).val+90 < 2^w := by rw [h.pointer]; have := h.room.frame; omega
  have source : (m ((pub 0).val+89)).val = X.layout.tasks := h.pointer ▸ h.fields.outer.2.2.2.2.2.2.1
  have space : X.layout.tasks+7*X.count ≤ 2^w := by
    have count := X.layout.before_le X.publicMem X.layout.cells
    have bound := h.room.tasks
    unfold Inputs.count
    omega
  have rooms (i : ℕ) (hi : i<X.count) : (X.tasks i).callRow+2 < 2^w ∧ (X.tasks i).cell.Room w := by
    refine ⟨?_,task_room X.layout X.publicMem h.room h.arenas hi⟩
    rw [(h.arenas.starts i hi).1,Layout.call]
    have one := (global_spec X.layout X.publicMem hi).1
    have bound := h.room.calls
    omega
  obtain ⟨_,t,entry,_,_⟩ := TypedBatch.entry_run pub mac s m X.tasks frameFit (h.pointer ▸ h.width)
    source (h.pointer ▸ h.countWord) space (allocated X.layout X.publicMem h.room h.arenas)
    (fun i hi => ⟨h.stored i hi,h.data i hi⟩) rooms
  obtain ⟨v,mv,_,_,_,first,last⟩ := Runs.seq_iff.mp r
  obtain ⟨u,mu,_,_,_,head,dispatch⟩ := Runs.seq_iff.mp first
  obtain ⟨_,rfl,rfl⟩ := entry.unique_of_deterministic (by decide) head
  have frame : CellDispatch.Frame.ofMemory pub m = ⟨X.layout.team,X.layout.calls,X.layout.cells⟩ := by
    have f := h.fields.outer
    change CellDispatch.Frame.mk _ _ _ = _
    rw [h.pointer]
    exact (congrArg (fun t => CellDispatch.Frame.mk t _ _) f.1).trans
      (congrArg₂ (CellDispatch.Frame.mk _) f.2.2.1 f.2.2.2.1)
  have saved := (control X.layout X.publicMem h.room h.arenas h.pointer frame).survives.1
  have capacity : (CellDispatch.Frame.ofMemory pub after).base+3*(CellDispatch.Frame.ofMemory pub after).count ≤ 2^w := by
    rw [show CellDispatch.Frame.ofMemory pub after = _ from saved,frame]
    exact h.room.calls.le
  obtain ⟨_,_,_,_,_,rfl⟩ := CellDispatch.directory_decode (by omega) capacity dispatch
  obtain ⟨_,_,_,_,_,_,_,only⟩ := FiniteScalarBatch.prepared_field F (CompactMachine.siteLibrary codec.driver)
    (fun _ => signedReturn) pub v m X.layout X.publicMem X.rows X.digits X.claim h.pointer
    h.fields h.width h.countWord h.room h.arenas h.control h.tails h.ids h.stored h.data h.bank h.tail h.stream
    h.scalarClock h.placed.cap
  exact (only _ _ _ last).2.2

/-- The dense private input returns the same chronological packet and scalar stores. -/
theorem post_memory [Field F] (h : Prepared X pub m n) {s es z mz}
    (r : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) code s m es z mz) :
    mz=X.post m :=
  post_memory_for X .dense h r

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCellsNative.lean
section

/-! # The bounded field path sum of a prepared cell evaluator

The continuation starts in its real post-broadcast memory. Its clock excludes
the wide startup, broadcast, and the two selector instructions. The finite
dictionary counts every returning path of the code, including zero field weights.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open scoped BigOperators Classical
open private Fork Fork.bit Fork.event forkSpelling from OAI.Computability.BorderVNP.BranchIncidenceCount

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]
variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)

/-- The field path sum on an arbitrary incoming RAM image, at its actual three
resource limits. Every field return is read from the fetched private opcode. -/
noncomputable def boundedWeight (c : Code) (s : Bank w) (mem : Memory w) (ticks burst clock : ℕ) : F :=
  letI := Fintype.ofFinite (Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) s mem ticks burst clock)
  ∑ z : Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) s mem ticks burst clock, weight pub lib ret fuel c s z.val.val.1

/-- An exact finite history dictionary reindexes the true bounded path sum when
every one of its histories fits all three charged cutoffs. -/
theorem boundedWeight_eq_history_sum {c : Code} {s : Bank w} {mem : Memory w} {ticks burst clock : ℕ}
    (paths : Finset (List (TeamRAM.Event w))) (falls : c.withoutAccept = true)
    (accept : ∀ bs es, TeamRAM.execute (c.program.fetch pub (TeamSiteEvents.macros lib fuel)) ⟨0,s⟩ mem bs = some es ↔
      es ∈ paths ∧ es.map TeamRAM.Event.choices = bs)
    (limits : ∀ es ∈ paths, Within ticks burst clock es) :
    boundedWeight pub lib ret fuel c s mem ticks burst clock = ∑ es ∈ paths, weight pub lib ret fuel c s es := by
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib fuel
  let Z := Evaluator.BoundedReturns c pub mac s mem ticks burst clock
  let := Fintype.ofFinite Z
  let events (z : Z) : ↥paths := ⟨z.val.val.1,((accept _ _).mp z.val.property.execute).1⟩
  have bij : Function.Bijective events := by
    constructor
    · intro x y e
      have eq := congrArg Subtype.val e
      obtain ⟨es,t,mt⟩ := x.val.property.eq_of_shared_events y.val.property (congrArg (· ++ []) eq)
      exact Subtype.ext (Subtype.ext (Prod.ext es (Prod.ext t mt)))
    · intro es
      obtain ⟨⟨t,mt,run⟩,_⟩ := (Code.execute_iff_runs falls).mp ((accept _ _).mpr ⟨es.property,rfl⟩)
      exact ⟨⟨⟨(es.val,t,mt),run⟩,limits _ es.property⟩,rfl⟩
  let E := Equiv.ofBijective events bij
  exact (E.sum_comp fun es => weight pub lib ret fuel c s es.val).trans (Finset.sum_coe_sort ..)

private theorem weight_one {c s mem es z mz} (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es z mz)
    (det : c.deterministic = true) (unsigned : c.unsigned = true) : weight pub lib ret fuel c s es = 1 :=
  pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
    (ordinary_of_deterministic run det) (fun e he => (run.unsigned_events unsigned e he).2)

private theorem weight_right {yes no : Code} {x y : Reg} {s mem es z mz}
    (h : s x ≠ s y) (run : Runs pub (TeamSiteEvents.macros lib fuel) no s mem es z mz) :
    weight pub lib ret fuel (.ifEq x y yes no) s (tick w::es) = weight pub lib ret fuel no s es := by
  let c := Code.ifEq x y yes no
  obtain ⟨xs,hx⟩ := spelling run
  have cond : Fork.bit s (Fork.eq x y) = false := by simp [Fork.bit,h]
  have branch := forkSpelling (Fork.eq x y) yes no (s := s) (by simpa only [cond, Bool.false_eq_true,ite_false] using hx)
  have marked := branch.linked c (label c) 0 c.slots (selfContains c)
  have body := hx.linked no (label no) 0 no.slots (selfContains no)
  have first (a : Code) : label a 0 = 0 := by ext; simp [label]
  rw [first] at marked body
  simp only [Fork.event] at marked
  have full : Runs pub (TeamSiteEvents.macros lib fuel) c s mem (tick w::es) z mz := Runs.ifEq (by simpa only [h,ite_false] using run)
  change FieldProcessor.pathProduct c.program _ _ _ _ _ _ = FieldProcessor.pathProduct no.program _ _ _ _ _ _
  rw [trace_value lib ret fuel (DiagonalResidueRAM.at_last full),trace_value lib ret fuel (DiagonalResidueRAM.at_last run),marked,body]
  simp [value,tick,TeamRAM.Sign.value]

private theorem selector_weight (f : BroadcastFrame) {c s mem es z mz} (stable : f.Stable (readings s))
    (positive : (mem f.dst).val ≠ 0)
    (body : Runs pub (TeamSiteEvents.macros lib fuel) c (Function.update s 10 (mem f.dst)) mem es z mz) :
    weight pub lib ret fuel (Evaluator.select c) s (Evaluator.dispatchEvents f mem es) =
      weight pub lib ret fuel c (Function.update s 10 (mem f.dst)) es := by
  let b := Function.update s 10 (mem f.dst)
  have guard : b 10 ≠ b 0 := by
    intro e
    have h := congrArg Fin.val e
    simp only [b,Function.update_self,Function.update_of_ne (by decide : (0 : Reg) ≠ 10)] at h
    exact positive (h.trans stable.1)
  have load := Runs.load pub (TeamSiteEvents.macros lib fuel) 10 9 s mem
  rw [show (s 9).val = f.dst from stable.2.2.2.2.2.2.2.2.2.1] at load
  have branch : Runs pub (TeamSiteEvents.macros lib fuel) (.ifEq 10 0 Evaluator.unit c) b mem (tick w::es) z mz :=
    Runs.ifEq (by simpa only [guard,ite_false] using body)
  exact (weight_seq pub lib ret fuel load branch).trans (by
    rw [weight_one pub lib ret fuel load rfl rfl,one_mul,weight_right pub lib ret fuel guard body])

/-- Bijection between the true field-weighted wide-boot paths and the bounded
body returns on the positive branch. It preserves the chronological tape after
the fixed prefix, and reads every field return at its relocated opcode. -/
theorem positive_weightedBodyEquiv (c : Code) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb} (startup : Runs pub (TeamSiteEvents.macros lib fuel) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros lib fuel) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) (falls : c.withoutAccept = true)
    (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup c) pub (TeamSiteEvents.macros lib fuel) s fields
    ∃ E : Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) (Function.update b 10 (mb f.dst)) mb
        (ticks-(pre.length+hs.length+2)) burst clock ≃ NativePath M ticks burst clock,
      ∀ x, (E x).val = Evaluator.dispatchPrefix f mb pre hs ++ x.val.val.1 ∧
        weight pub lib ret fuel (dispatchTable wideStartup c) s (E x).val =
          weight pub lib ret fuel c (Function.update b 10 (mb f.dst)) x.val.val.1 := by
  intro M
  obtain ⟨E,events⟩ := charged_positiveBodyEquiv fields f startup header stable positive falls ticks burst clock fit
  refine ⟨E,fun x => ⟨events x,?_⟩⟩
  have body := x.val.property
  have branch : Runs pub (TeamSiteEvents.macros lib fuel) (Evaluator.select c) b mb
      (Evaluator.dispatchEvents f mb x.val.val.1) x.val.val.2.1 x.val.val.2.2 :=
    (Evaluator.select_iff f c b mb stable).mpr ⟨_,rfl,by simpa only [positive,ite_false] using body⟩
  have path := events x
  rw [path]
  have rearrange : Evaluator.dispatchPrefix f mb pre hs ++ x.val.val.1 = pre ++ (hs ++ Evaluator.dispatchEvents f mb x.val.val.1) := by
    simp [Evaluator.dispatchPrefix,Evaluator.dispatchEvents,List.append_assoc]
  rw [rearrange,dispatchTable,weight_seq pub lib ret fuel startup (header.seq branch),weight_seq pub lib ret fuel header branch,
    weight_one pub lib ret fuel startup (by decide) (by decide),weight_one pub lib ret fuel header (by decide) (by decide),one_mul,one_mul]
  exact selector_weight pub lib ret fuel f stable positive body

/-- On the positive tag, the actual wide-boot table and its bounded continuation
have identical field sums. The remaining clock subtracts precisely the two
real prefix lengths and two dispatch instructions. -/
theorem positive_native_sum (c : Code) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb} (startup : Runs pub (TeamSiteEvents.macros lib fuel) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros lib fuel) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) (falls : c.withoutAccept = true)
    (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup c) pub (TeamSiteEvents.macros lib fuel) s fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    (∑ p : NativePath M ticks burst clock, weight pub lib ret fuel (dispatchTable wideStartup c) s p.val) =
      boundedWeight pub lib ret fuel c (Function.update b 10 (mb f.dst)) mb (ticks-(pre.length+hs.length+2)) burst clock := by
  intro M
  let := Fintype.ofFinite (NativePath M ticks burst clock)
  let := Fintype.ofFinite (Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) (Function.update b 10 (mb f.dst))
    mb (ticks-(pre.length+hs.length+2)) burst clock)
  obtain ⟨E,events⟩ := positive_weightedBodyEquiv pub lib ret fuel c fields f s startup header stable positive falls ticks burst clock fit
  unfold boundedWeight
  rw [← E.sum_comp (fun z => weight pub lib ret fuel (dispatchTable wideStartup c) s z.val)]
  apply Finset.sum_congr rfl
  intro x _
  exact (events x).2

namespace Cells

variable [Fintype F] (X : Inputs F)

/-- A prepared field-cell image evaluates its actual sparse validators and reports
in the bounded-return model on that memory. No initialized-header assumption is
needed for this continuation. -/
theorem bounded_prepared (s : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (h : Prepared X pub mem n) (time : X.validatorCost pub mem + X.scalarCost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (library F) (terminals F) (CompactMachine.nativeClock n) code s mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod := by
  obtain ⟨paths,accept,limits,val⟩ := prepared_value X pub s mem n h
  apply Eq.trans (boundedWeight_eq_history_sum pub _ _ _ paths (by decide) accept _) val
  intro es he
  have q := limits es he
  exact ⟨q.cost.trans time,fun e hh => (q.length e hh).trans words,fun e hh => (q.choices e hh).trans choices⟩

/-- The full bounded field sum of wide startup, positive-tag dispatch and the
prepared cell evaluator. Both scalar and signed opcodes execute in the physical
program after loading the broadcast word. -/
theorem wide_prepared (n : ℕ) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb}
    (startup : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0)
    (ticks burst clock : ℕ) (h : Prepared X pub mb n)
    (time : pre.length+hs.length+2 + (X.validatorCost pub mb+X.scalarCost) ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup code) pub
      (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) s fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    let d := CellDispatch.Frame.ofMemory pub mb
    (∑ p : NativePath M ticks burst clock,
      weight pub (library F) (terminals F) (CompactMachine.nativeClock n) (dispatchTable wideStartup code) s p.val) =
      ((((d.ownedRows mb 0 d.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod :=
  (positive_native_sum pub _ _ _ code fields f s startup header stable positive (by decide) _ _ _ (by omega)).trans
    (bounded_prepared pub X _ mb n _ _ _ h (by omega) words choices)

end Cells
end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorBoundedSequence.lean
section

/-! # Chronological field sums across a charged evaluator sequence

A returning prefix can spend different amounts of time on different private
choices. Each continuation uses the exact remaining tick budget and the bank
and shared memory returned by that particular prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]

private theorem within_seq {es fs : List (TeamRAM.Event w)} {ticks burst clock : ℕ} :
    Within ticks burst clock (es++fs) ↔ Within ticks burst clock es ∧
      Within (ticks-traceCost es) burst clock fs := by
  have eq : traceCost (es++fs) = traceCost es+traceCost fs := VPVNP.RAMBuckets.cost_append ..
  constructor
  · intro h
    have ct : traceCost (es++fs) ≤ ticks := h.cost
    rw [eq] at ct
    exact ⟨⟨(Nat.le_add_right ..).trans ct,fun e he => h.length e (List.mem_append_left _ he),
      fun e he => h.choices e (List.mem_append_left _ he)⟩,
      ⟨by change traceCost fs ≤ _; omega,fun e he => h.length e (List.mem_append_right _ he),
        fun e he => h.choices e (List.mem_append_right _ he)⟩⟩
  · rintro ⟨a,b⟩
    have ac : traceCost es ≤ ticks := a.cost
    have bc : traceCost fs ≤ ticks-traceCost es := b.cost
    exact ⟨eq.trans_le (by omega),fun e he => (List.mem_append.mp he).elim (a.length e) (b.length e),
      fun e he => (List.mem_append.mp he).elim (a.choices e) (b.choices e)⟩

variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
variable (a b : Code) (s : Bank w) (mem : Memory w) (ticks burst clock : ℕ)

/-- Split a genuine bounded execution exactly at its native sequence boundary.
Both stages retain their true event choices and the same word and private caps. -/
noncomputable def chargedSeqEquiv (mac : TeamOpcode.Macros w 8) :
    (Σ x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock,
      Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock) ≃
      Evaluator.BoundedReturns (.seq a b) pub mac s mem ticks burst clock := by
  let Raw := Σ x : Evaluator.Returns a pub mac s mem, Evaluator.Returns b pub mac x.val.2.1 x.val.2.2
  let both (z : Raw) := Within ticks burst clock z.1.val.1 ∧ Within (ticks-traceCost z.1.val.1) burst clock z.2.val.1
  let combine := Evaluator.seqReturnEquiv a b pub mac s mem
  let check := combine.subtypeEquiv (p := both) (q := fun z => Within ticks burst clock z.val.1) fun z =>
    (within_seq (es := z.1.val.1) (fs := z.2.val.1)).symm
  refine Equiv.trans ?_ check
  exact ⟨fun ⟨x,y⟩ => ⟨⟨x.val,y.val⟩,x.property,y.property⟩,
    fun z => ⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩⟩,fun _ => rfl,fun _ => rfl⟩

/-- Native events of the full charged sequence are exactly those of the prefix
followed by the events from its true post-state. -/
theorem chargedSeqEquiv_events (mac : TeamOpcode.Macros w 8)
    (x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock)
    (y : Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock) :
    (chargedSeqEquiv pub a b s mem ticks burst clock mac ⟨x,y⟩).val.val.1 = x.val.val.1++y.val.val.1 := rfl

/-- The exact bounded field sum for consecutive linked stages, including
arbitrary guessed prefixes and any resource cutoff that truncates a continuation. -/
theorem boundedWeight_seq (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ) :
    let mac := TeamSiteEvents.macros (w := w) lib fuel
    letI := Fintype.ofFinite (Evaluator.BoundedReturns a pub mac s mem ticks burst clock)
    boundedWeight pub lib ret fuel (.seq a b) s mem ticks burst clock =
      ∑ x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock,
        weight pub lib ret fuel a s x.val.val.1 *
          boundedWeight pub lib ret fuel b x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock := by
  intro mac
  let A := Evaluator.BoundedReturns a pub mac s mem ticks burst clock
  let B (x : A) := Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock
  let := Fintype.ofFinite A
  let (x : A) := Fintype.ofFinite (B x)
  let := Fintype.ofFinite (Evaluator.BoundedReturns (.seq a b) pub mac s mem ticks burst clock)
  let E := chargedSeqEquiv pub a b s mem ticks burst clock mac
  unfold boundedWeight
  rw [← E.sum_comp (fun z => weight pub lib ret fuel (.seq a b) s z.val.val.1),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact weight_seq pub lib ret fuel x.val.property y.val.property

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorBoundedReassociation.lean
section

/-! # Moving a sequence boundary in a compiled field evaluator

Rebracketing a list of stages preserves each real event history, both returned
states, the three charged limits and every field scalar. Each side fetches
private calls from its own emitted program counter table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]
variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)

private theorem reassociate_run (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) {s mem es t mt} :
    Runs pub mac (stages.foldr Code.seq (.seq a b)) s mem es t mt ↔
      Runs pub mac (.seq (stages.foldr Code.seq a) b) s mem es t mt := by
  induction stages generalizing s mem es t mt with
  | nil => rfl
  | cons c cs ih =>
    constructor
    · intro r
      obtain ⟨u,mu,fs,gs,rfl,first,rest⟩ := Runs.seq_iff.mp r
      obtain ⟨v,mv,hs,ys,rfl,mid,last⟩ := Runs.seq_iff.mp (ih.mp rest)
      exact List.append_assoc .. ▸ (first.seq mid).seq last
    · intro r
      obtain ⟨v,mv,xs,ys,rfl,left,last⟩ := Runs.seq_iff.mp r
      obtain ⟨u,mu,fs,hs,rfl,first,mid⟩ := Runs.seq_iff.mp left
      exact (List.append_assoc ..).symm ▸ first.seq (ih.mpr (mid.seq last))

/-- On each physical returning run, moving the final sequence boundary retains
the fetched field product, including the individual private routine identifiers. -/
theorem reassociate_weight (stages : List Code) (a b : Code) {s mem es t mt}
    (run : Runs pub (TeamSiteEvents.macros lib fuel) (stages.foldr Code.seq (.seq a b)) s mem es t mt) :
    weight pub lib ret fuel (stages.foldr Code.seq (.seq a b)) s es =
      weight pub lib ret fuel (.seq (stages.foldr Code.seq a) b) s es := by
  induction stages generalizing s mem es t mt with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨u,mu,fs,gs,rfl,first,rest⟩ := Runs.seq_iff.mp run
    obtain ⟨v,mv,hs,ys,rfl,mid,last⟩ := Runs.seq_iff.mp ((reassociate_run pub (TeamSiteEvents.macros lib fuel) cs a b).mp rest)
    simp only [List.foldr_cons]
    rw [weight_seq pub lib ret fuel first rest,ih rest,weight_seq pub lib ret fuel mid last,
      ← List.append_assoc,weight_seq pub lib ret fuel (first.seq mid) last,weight_seq pub lib ret fuel first mid,mul_assoc]

/-- Changing a bracket in the physical stage sequence preserves each returning
history and its complete final state, also with the exact three cutoffs. -/
noncomputable def reassociateEquiv (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) :
    Evaluator.BoundedReturns (stages.foldr Code.seq (.seq a b)) pub mac s mem ticks burst clock ≃
      Evaluator.BoundedReturns (.seq (stages.foldr Code.seq a) b) pub mac s mem ticks burst clock := by
  let E : Evaluator.Returns (stages.foldr Code.seq (.seq a b)) pub mac s mem ≃
      Evaluator.Returns (.seq (stages.foldr Code.seq a) b) pub mac s mem :=
    Equiv.subtypeEquivRight fun _ => reassociate_run pub mac stages a b
  exact E.subtypeEquiv fun _ => Iff.rfl

/-- Every charged history retains all original events, registers and shared
memory under the sequence reassociation. -/
theorem reassociateEquiv_val (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) (x : Evaluator.BoundedReturns (stages.foldr Code.seq (.seq a b)) pub mac s mem ticks burst clock) :
    (reassociateEquiv pub mac stages a b s mem ticks burst clock x).val.val = x.val.val := rfl

/-- Exact bounded sum equality for a finite list of linked source fragments, with
identical post-state and trace costs on both sides of the regrouping. -/
theorem reassociate_boundedWeight (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) :
    boundedWeight pub lib ret fuel (stages.foldr Code.seq (.seq a b)) s mem ticks burst clock =
      boundedWeight pub lib ret fuel (.seq (stages.foldr Code.seq a) b) s mem ticks burst clock := by

  let left := stages.foldr Code.seq (.seq a b)
  let right := Code.seq (stages.foldr Code.seq a) b
  let mac := TeamSiteEvents.macros (w := w) lib fuel
  let charged := reassociateEquiv pub mac stages a b s mem ticks burst clock
  let := Fintype.ofFinite (Evaluator.BoundedReturns left pub mac s mem ticks burst clock)
  let := Fintype.ofFinite (Evaluator.BoundedReturns right pub mac s mem ticks burst clock)
  unfold boundedWeight
  apply Finset.sum_equiv charged (by simp)
  exact fun x _ => reassociate_weight pub lib ret fuel stages a b x.val.property

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubePost.lean
section

/-! # The cube evaluator on the actual memory left by the cell routines

The cell argument writer, signed validators, and finite scalar packer preserve
the allocated input regions of the cube lookup. In particular, the bounds for
dynamic recipe addresses and resolved input references hold in the final
memory, where the next native instructions execute.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TypedTaskBuilder BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {F : Type*} [Fintype F] {n b h K s w N : ℕ}
variable {pub : Arg → Word w} {mem : Memory w}
variable (X : Cells.Inputs F) {codec : Cells.Codec} (hc : Cells.Prepared X pub mem N codec)

namespace CubePacket

variable (P : Inputs n b h K s F)

include hc in
/-- Transport the protected live frame, triple stream and owned packet banks once
the scalar/recipe deck has been located in the actual post-cell memory. -/
private theorem post_of_tables (original : Prepared P pub mem)
    (tripleRange : X.layout.SourceRange P.frame.triples (3*P.frame.count))
    (bankRange : ∀ i, X.layout.SourceRange (P.visits i).base (bankWidth n b h K s))
    (recipes : P.frame.recipeAt (readings (X.post mem)) n b h K s)
    (zero : ((X.post mem) P.frame.zeroAddr).val=0) (one : ((X.post mem) P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, ((X.post mem) (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) (fun e => CubeWord.encode (P.entry e)) k) :
    Prepared P pub (X.post mem) := by
  apply transfer_of_tables P original _ (fun j hj => Cells.post_source X hc tripleRange hj)
    (fun i j hj => Cells.post_source X hc (bankRange i) hj) recipes zero one deck
  intro j hj
  apply Cells.post_frame X hc
  simp [frameWords] at hj
  omega

/-- A scalar deck may use separate allocated intervals for its two literals,
fixed recipe table and finite-field value table. -/
structure Sources (l : Layout) : Prop where
  /-- Memory word containing literal zero. -/
  zero : l.SourceRange P.frame.zeroAddr 1
  /-- Memory word containing literal one. -/
  one : l.SourceRange P.frame.oneAddr 1
  /-- Row-major fixed address recipes. -/
  recipes : l.SourceRange P.frame.recipes (CubeConstants.recipes n b h K s).length
  /-- Scalar table indexed by the generated bits. -/
  values : l.SourceRange P.table (2^argumentWidth n b h K s)
  /-- The runtime triples of all owned vertices. -/
  triples : l.SourceRange P.frame.triples (3*P.frame.count)
  /-- Physical selector, demand and incident supply words for each owned visit. -/
  banks : ∀ i, l.SourceRange (P.visits i).base (bankWidth n b h K s)

include hc in
/-- The original cube inputs survive the entire cell stage on their allocated
intervals, including every computed address read by the native lookup. -/
theorem Prepared.post (original : Prepared P pub mem) (sources : Sources P X.layout) :
    Prepared P pub (X.post mem) := by
  apply original.transfer P
  intro a h
  cases h with
  | frame j needed =>
    apply Cells.post_frame X hc
    simp [frameWords] at needed
    omega
  | zero => exact Cells.post_source X hc sources.zero (i:=0) (by decide)
  | one => exact Cells.post_source X hc sources.one (i:=0) (by decide)
  | recipe j bound => exact Cells.post_source X hc sources.recipes bound
  | value j bound => exact Cells.post_source X hc sources.values bound
  | triple j bound => exact Cells.post_source X hc sources.triples bound
  | bank i j bound => exact Cells.post_source X hc (sources.banks i) bound

end CubePacket

namespace CubeDeck

variable (table : TableEntry n b h K s → F) (f : Frame) (fresh : ℕ)
variable (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)

local notation "packet" => inputs table f fresh visits dst demand
local notation "stop" => CubeConstants.arenaEnd fresh (entry table)

include hc in
/-- For the assembled native initializer there is just one common protected deck.
The runtime triples and the routed packet bits each remain in their original
source regions when the succeeding evaluator reads them. -/
theorem prepared_post (original : CubePacket.Prepared packet pub mem)
    (deckRange : X.layout.SourceRange fresh (stop-fresh))
    (tripleRange : X.layout.SourceRange f.triples (3*f.count))
    (bankRange : ∀ i, X.layout.SourceRange (visits i).base (bankWidth n b h K s)) :
    CubePacket.Prepared packet pub (X.post mem) := by
  have deck : At table f fresh (readings mem) := ⟨original.recipe,original.deck,original.zero,original.one⟩
  have retained := At.preserve table f fresh deck f (mem':=readings (X.post mem)) (fun a lo hi => by
    have eq : fresh+(a-fresh)=a := by omega
    have word := Cells.post_source X hc deckRange (i:=a-fresh) (by omega)
    rw [eq] at word
    exact congrArg Fin.val word)
  exact CubePacket.post_of_tables X hc packet original tripleRange bankRange retained.recipe retained.zero retained.one retained.words

end CubeDeck
end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCellsCube.lean
section

/-! # The complete local field multiplier of the positive diagonal branch

The actual finite sparse validator, its scalar readback, and the cube vertex
lookup share one native program and one chronological memory. The packet
lookup consumes the independently supplied cube vertex inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CellsCube

open VPVNP.BurstRAM RoutingISA FieldProcessor TeamContraction TeamRAM
open scoped BigOperators Classical

variable {w dim b h K s : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Actual local positive-branch multiplication after routing and field report preparation. -/
def code : Code := .seq Cells.code CubePacket.code

/-- The additional single-word scalar input and its private clock fit uniformly
at large lengths, also at one processor. The field deck is fixed before the length. -/
theorem eventually_cube_width (F : Type*) [Fintype F] :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r w : ℕ, 1≤r → TeamScales.logWidth r n ≤ w →
      2*Fintype.card F < w ∧ 2*Fintype.card F < CompactMachine.nativeClock n ∧ 1 ≤ TeamScales.width n (1/2) := by
  filter_upwards [Filter.eventually_ge_atTop (2^(2*Fintype.card F):ℕ),Filter.eventually_ge_atTop (2*Fintype.card F+1:ℕ),Filter.eventually_ge_atTop (1:ℕ)] with n hp hn npos
  intro r w hr hw
  have log : Nat.clog 2 (n+1) ≤ TeamScales.logWidth r n := (GeometryAdviceRate.indexWidths hr npos).2.1
  have enough : 2*Fintype.card F < Nat.clog 2 (n+1) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  have pow : n ≤ n^25 := Nat.le_self_pow (by decide : 25≠0) n
  have rn : 1 ≤ (n:ℝ) := by exact_mod_cast npos
  refine ⟨enough.trans_le (log.trans hw),?_,?_⟩
  · unfold CompactMachine.nativeClock; omega
  · exact (Nat.le_floor_iff (by positivity : 0 ≤ (n:ℝ)^(1/2:ℝ))).mpr (by simpa using Real.one_le_rpow rn (by norm_num : (0:ℝ) ≤ 1/2))

variable (X : Cells.Inputs F) (Y : CubePacket.Inputs dim b h K s F)

/-- All native path weights of the linked field team, summed on their real
incoming memory and within the measured local time and burst bounds. The cube
reads its actual visit arrays from the memory left by the signed validators and
field report packs. -/
theorem prepared_value_for (codec : Cells.Codec) (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (n : ℕ)
    (cells : Cells.Prepared X pub mem n codec) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2)) :
    let fuel := CompactMachine.nativeClock n
    let lib := Cells.library F codec
    let mac := TeamSiteEvents.macros lib fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bs es, execute (code.program.fetch pub mac) ⟨0,bank⟩ mem bs = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bs) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost+Y.cost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub lib (Cells.terminals F codec) fuel code bank es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i := by
  intro fuel lib mac f
  obtain ⟨initial,accept,cost,val⟩ := Cells.prepared_value_for X codec pub bank mem n cells
  have admit (es) : es∈initial ↔ ∃ z mz, Runs pub mac Cells.code bank mem es z mz := by
    constructor
    · intro hi
      exact ((Code.execute_iff_runs (by decide : Cells.code.withoutAccept=true)).mp
        ((accept (es.map TeamRAM.Event.choices) es).mpr ⟨hi,rfl⟩)).1
    · rintro ⟨_,_,r⟩; exact ((accept _ es).mp r.execute).1
  have later {es z mz} (r : Runs pub mac Cells.code bank mem es z mz) :
      ∃ gs t mt, Runs pub mac CubePacket.code z mz gs t mt ∧ Within Y.cost (TeamScales.width n (1/2)) (n^25) gs ∧
        weight pub lib (Cells.terminals F codec) fuel CubePacket.code z gs = ∏ i, Y.scalar i ∧
        ∀ fs v mv, Runs pub mac CubePacket.code z mz fs v mv → fs=gs := by
    obtain rfl := Cells.post_memory_for X codec cells r
    obtain ⟨gs,t,mt,path,limit,v,_,only⟩ := CubePacket.run Y pub (CompactMachine.siteLibrary codec.driver)
      (fun _ => signedReturn) fuel z (X.post mem) cube wide clock
    exact ⟨gs,t,mt,path,⟨limit.cost,fun e he => (limit.length e he).trans oneWord,
      fun e he => (limit.choices e he).trans (Nat.zero_le _)⟩,v,fun fs u mu rr => (only fs u mu rr).1⟩
  obtain ⟨paths,steps,limits,weighted⟩ := continue_histories pub lib (Cells.terminals F codec) fuel Cells.code CubePacket.code bank mem initial
    (X.validatorCost pub mem+X.scalarCost) Y.cost (TeamScales.width n (1/2)) (n^25) (∏ i, Y.scalar i)
    admit cost (fun a b => Cells.same_post a b) later
  refine ⟨paths,?_,limits,?_⟩
  · intro bs es
    exact (Code.execute_iff_runs (by decide : code.withoutAccept=true)).trans (and_congr_left fun _ => (steps es).symm)
  · exact weighted.trans (congrArg (· * ∏ i, Y.scalar i) val)

/-- Dense cell packets followed by the cube vertex lookups give the local product
of the validator weights, field reports, and cube entries. -/
theorem prepared_value (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (n : ℕ)
    (cells : Cells.Prepared X pub mem n) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2)) :
    let fuel := CompactMachine.nativeClock n
    let lib := Cells.library F
    let mac := TeamSiteEvents.macros lib fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bs es, execute (code.program.fetch pub mac) ⟨0,bank⟩ mem bs = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bs) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost+Y.cost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub lib (Cells.terminals F) fuel code bank es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  prepared_value_for X Y .dense pub bank mem n cells cube wide clock oneWord

end FiniteEvaluator.CellsCube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCellsCubeNative.lean
section

/-! # Charged field path sum of the sparse-cell and cube evaluator

The cube continuation consumes the true post-cell RAM image. The full wide
startup and positive dispatch retain their native cost and read both private
routines at the program counters of the assembled table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CellsCube

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open scoped BigOperators Classical

variable {w dim b h K d : ℕ} {F : Type*} [Field F] [Fintype F]
variable (X : Cells.Inputs F) (Y : CubePacket.Inputs dim b h K d F) (pub : Arg → Word w)

/-- All real charged returns of the consecutive validator, report and cube stages
have total field value equal to the three corresponding products. -/
theorem bounded_prepared_for (codec : Cells.Codec) (bank : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (cells : Cells.Prepared X pub mem n codec) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : X.validatorCost pub mem+X.scalarCost+Y.cost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (Cells.library F codec) (Cells.terminals F codec) (CompactMachine.nativeClock n) code bank mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i := by
  obtain ⟨paths,accept,limits,val⟩ := prepared_value_for X Y codec pub bank mem n cells cube wide fuel oneWord
  apply Eq.trans (boundedWeight_eq_history_sum pub _ _ _ paths (by decide) accept _) val
  intro es he
  have q := limits es he
  exact ⟨q.cost.trans time,fun e hh => (q.length e hh).trans words,fun e hh => (q.choices e hh).trans choices⟩

/-- All real charged returns of the consecutive validator, report and cube stages
have total field value equal to the three corresponding products. -/
theorem bounded_prepared (bank : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (cells : Cells.Prepared X pub mem n) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : X.validatorCost pub mem+X.scalarCost+Y.cost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (Cells.library F) (Cells.terminals F) (CompactMachine.nativeClock n) code bank mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  bounded_prepared_for X Y pub .dense bank mem n ticks burst clock cells cube wide fuel oneWord time words choices

/-- Execute wide startup and the positive tag before the combined local evaluator.
The total tick limit charges the actual startup, broadcast, selector, sparse
validation, scalar readback and cube lookup. -/
theorem wide_prepared (n : ℕ) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (bank : Bank w) {pre post after hs loaded mb}
    (startup : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) wideStartup bank
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) readBroadcast post after hs loaded mb)
    (stable : f.Stable (readings loaded)) (positive : (mb f.dst).val ≠ 0)
    (ticks burst clock : ℕ) (cells : Cells.Prepared X pub mb n) (cube : CubePacket.Prepared Y pub (X.post mb))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : pre.length+hs.length+2 + (X.validatorCost pub mb+X.scalarCost+Y.cost) ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup code) pub
      (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) bank fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    let localFrame := CellDispatch.Frame.ofMemory pub mb
    (∑ p : NativePath M ticks burst clock,
      weight pub (Cells.library F) (Cells.terminals F) (CompactMachine.nativeClock n) (dispatchTable wideStartup code) bank p.val) =
      ((((localFrame.ownedRows mb 0 localFrame.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  (positive_native_sum pub _ _ _ code fields f bank startup header stable positive (by decide) _ _ _ (by omega)).trans
    (bounded_prepared X Y pub _ mb n _ _ _ cells cube wide fuel oneWord (by omega) words choices)

end FiniteEvaluator.CellsCube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCodecWitness.lean
section

/-! # Report-dependent field descriptions for a single fixed physical decoder

The private report choices change the bytes described at the source. Every
sparse description nevertheless drives the same physical table and field
return. This permits one fixed machine before any report choices are made.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA

/-- Use the attained logical sparse fields in the proof of a fixed decoder. -/
def Cells.Codec.withFields (codec : Cells.Codec) (fields : ℕ → SparseExterior.Field) : Cells.Codec :=
  match codec with
  | .dense => .dense
  | .sparse _ => .sparse fields

/-- For every trace budget the proof's fields yield exactly the same native
field weighted sum on the actual instruction table. -/
theorem Cells.Codec.bounded_withFields {F : Type*} [Field F] [Fintype F] {w : ℕ}
    (codec : Cells.Codec) (fields : ℕ → SparseExterior.Field) (pub : Arg → Word w)
    (fuel : ℕ) (c : Code) (s : Bank w) (m : Memory w) (ticks burst clock : ℕ) :
    boundedWeight pub (Cells.library F (codec.withFields fields)) (Cells.terminals F (codec.withFields fields))
      fuel c s m ticks burst clock =
    boundedWeight pub (Cells.library F codec) (Cells.terminals F codec) fuel c s m ticks burst clock := by
  cases codec <;> rfl

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPrepareReportsReady.lean
section

/-! # Constructing the finite-cell evaluator input after the real supplemental splice

The physical seven-word task rows and four-word controls select the owned
packets. The splice rewrites their descriptor intervals. Its counter inputs
are zero on finite-only cells. The proof obtains source storage and ownership
from these physical rows and uses the same chronological supplied scalar bits
for the validator and scalar stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.TypedTaskBuilder
open RoutingISA.CellPacket RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical

variable {Site : Type} {F : Type*} [Fintype F]

/-- The concrete evaluator inputs obtained from the owned packet table and
the actual scalar report matrices. A global cell selects its packet by its
true local rank in the ownership scan. -/
noncomputable def inputs (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool) :
    Cells.Inputs F where
  layout := l
  publicMem := raw
  rows i := ⟨(owned i).typed,globalCell l raw i,supplied i,FiniteScalarRounds.stream F (claims i)⟩
  cells i := TypedBatch.cellInput (owned (l.before raw i)).placed
  digits := digits
  claim := claims

/-- The sparse splice only touches its own merged-count and descriptor words.
These public frame, control, tail and call addresses must survive it. -/
def MetaOutside (l : TypedTaskBuilder.Layout) (count : ℕ) (owned : ℕ → Supplement.Batch.Owned Site) : Prop :=
  ∀ j < count,
    (∀ k < 112, (owned j).cell.Outside (l.frame+k)) ∧
    (∀ k < 8, (owned j).cell.Outside (l.control+k)) ∧
    (∀ k < l.cells, (owned j).cell.Outside (l.tails+k) ∧ (owned j).cell.Outside (l.call k))

/-- All conditions of the actual two-call finite cell program after the
supplemental initializer. The true task and source storage conditions follow
from its proved physical readback, and each globally owned call is matched to
its task through the ownership scan. -/
theorem prepared_after_splice {w n controls : ℕ} (pub : Arg → Word w) (m : Memory w)
    (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (ptr : (pub 0).val=l.frame) (fields : l.Fields (readings m))
    (width : (m (l.frame+30)).val=w) (num : (m (l.frame+90)).val=l.before raw l.cells)
    (room : l.Room raw w) (arena : l.Arenas raw w (fun i => (owned i).typed))
    (control : l.SourceRange l.control 8) (tails : l.SourceRange l.tails l.cells)
    (initial : ∀ i < l.before raw l.cells, Supplement.Batch.Initial (owned i) l.tasks controls i m)
    (alloc : Supplement.Batch.Allocation l.frame l.tasks controls (l.before raw l.cells) w owned)
    (apart : MetaOutside l (l.before raw l.cells) owned)
    (owner : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c)
    (call : ∀ i < l.before raw l.cells, (owned i).callRow=l.call (globalCell l raw i))
    (zero : ∀ i < l.before raw l.cells, (owned i).extra=[])
    (bank : ∀ i < l.before raw l.cells, (owned i).placed.external=supplied i++FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < l.before raw l.cells, (m (l.tails+globalCell l raw i)).val=(FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < l.before raw l.cells, 2*digits i*Fintype.card F < nativeClock n)
    (cap : ∀ i < l.before raw l.cells, ((owned i).typed.cell.burst w).length ≤ TeamScales.width n (1/2))
    (legal : ∀ i < l.before raw l.cells, (owned i).placed.directory.ProfileWidths ∧
      TypedBatch.cellClock w (TypedBatch.cellInput (owned i).placed) ≤ n^25) :
    Cells.Prepared (inputs l raw owned supplied digits claims) pub
      (Supplement.Batch.written m (fun i => (owned i).cell) (l.before raw l.cells)) n := by
  let count := l.before raw l.cells
  let cs := fun i => (owned i).cell
  let mt := Supplement.Batch.written m cs count
  have keep (a : ℕ) (h : ∀ j < count, (owned j).cell.Outside a) : (mt a).val=(m a).val :=
    congrArg Fin.val (Supplement.Batch.preserve m cs (i:=0) (Nat.zero_le _) a (fun j _ hj => h j hj))
  have outer (j : ℕ) (h : j < 112) := keep (l.frame+j) (fun i hi => (apart i hi).1 j h)
  have inner (j : ℕ) (h : j < 8) := keep (l.control+j) (fun i hi => (apart i hi).2.1 j h)
  have frame : l.Fields (readings mt) := by
    constructor
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := fields.outer
      exact ⟨(outer 0 (by decide)).trans a,(outer 7 (by decide)).trans b,(outer 14 (by decide)).trans c,
        (outer 15 (by decide)).trans d,(outer 72 (by decide)).trans e,(outer 87 (by decide)).trans f,
        (outer 89 (by decide)).trans g,(outer 92 (by decide)).trans h⟩
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := fields.header
      exact ⟨(inner 0 (by decide)).trans a,(inner 1 (by decide)).trans b,(inner 2 (by decide)).trans c,
        (inner 3 (by decide)).trans d,(inner 4 (by decide)).trans e,(inner 5 (by decide)).trans f,
        (inner 6 (by decide)).trans g,(inner 7 (by decide)).trans h⟩
  have dispatch : CellDispatch.Frame.ofMemory pub mt=⟨l.team,l.calls,l.cells⟩ := by
    unfold CellDispatch.Frame.ofMemory
    rw [ptr]
    congr 1
    · exact frame.outer.1
    · exact frame.outer.2.2.1
    · exact frame.outer.2.2.2.1
  have cellAddr (i : ℕ) : (CellDispatch.Frame.ofMemory pub mt).address i=l.call i := by
    rw [dispatch]
    simp [CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
  have owns (i : ℕ) (hi : i < l.cells) (hm : (mt (l.call i)).val=l.team) : l.owner raw i=l.team :=
    (owner i hi).symm.trans ((keep (l.call i) (fun j hj => ((apart j hj).2.2 i hi).2)).symm.trans hm)
  change Cells.Prepared (inputs l raw owned supplied digits claims) pub mt n
  refine ⟨ptr,frame,(outer 30 (by decide)).trans width,(outer 90 (by decide)).trans num,
    room,arena,control,tails,fun _ _ => rfl,?_,?_,bank,?_,fun _ _ => rfl,scalar,?_,?_⟩
  · intro i hi
    exact Supplement.Batch.task_row m cs (owned i).typed (initial i hi).taskRow (fun k hk j hj => alloc.taskRows i hi k hk j hj)
  · intro i hi
    have init := initial i hi
    apply Supplement.Batch.typed_stored m cs hi (owned i).placed (owned i).geometry (owned i).callRow
      (owned i).extra rfl init.report init.prefixEnd init.stored init.mergeRoom init.original init.separateCount
    · exact alloc.originals i hi
    · exact alloc.patched i hi
  · intro i hi
    have bound := (global_spec l raw hi).1
    exact (keep _ (fun j hj => ((apart j hj).2.2 _ bound).1)).trans (tail i hi)
  · refine ⟨?_,cap⟩
    intro i hi hm
    rw [cellAddr] at hm ⊢
    rw [dispatch] at hi hm
    have own := owns i hi hm
    let rank := l.before raw i
    have rk : rank < count := l.before_strict raw hi own
    refine ⟨rank,rk,(call rank rk).trans (congrArg l.call (global_at l raw hi own)),?_⟩
    change (Supplement.task (owned rank).layout (owned rank).placed (owned rank).geometry (owned rank).extra).payload =
      CellSparse.Packet.input (owned rank).placed.directory (owned rank).placed.privateWires (owned rank).placed.external
    rw [Supplement.payload_eq,zero rank rk,List.append_nil]
    rfl
  · intro i hi hm
    rw [cellAddr] at hm
    rw [dispatch] at hi hm
    exact legal (l.before raw i) (l.before_strict raw hi (owns i hi hm))

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPrepareReportsSources.lean
section

/-! # Physical sources of finite cell packets after report guessing and task placement

The supplied boundary bits arrive before the report pass. The report code appends
its guesses at the canonical offset. The typed task builder publishes the argument
row and preserves the combined bank, original geometry and zero supplement counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement
open CellSparse CellSparse.Packet TeamRAM

variable {Site : Type} {w : ℕ}

/-- Physical readback of the whole argument's supplied bank, including the
boundary delivered before the guess pass and the subsequently appended bits. -/
theorem source_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (supplied : List Bool) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (width : r.canonical=supplied.length) (incoming : CompactWrite.Source initial r.base supplied)
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (incomingApart : ∀ i < supplied.length, ∀ z ∈ early++r::late, z.Outside l (r.base+i))
    (taskApart : ∀ i < (supplied++r.bits).length, ¬ b.outputAt (r.base+i)) :
    CompactWrite.Source after r.base (supplied++r.bits) := by
  intro i hi
  change readings after (r.base+i)=_
  rw [published,Batch.task_published_outside _ _ _ (taskApart i hi)]
  by_cases left : i < supplied.length
  · rw [List.getElem_append_left left,image_outside _ _ _ (incomingApart i left)]
    exact incoming i left
  · have len : i-supplied.length < r.bits.length := by rw [List.length_append] at hi; omega
    have right : supplied.length ≤ i := by omega
    rw [List.getElem_append_right right]
    have get := (final_readback l early late r (readings initial) sep apart).2.2.2 ⟨i-supplied.length,len⟩
    simpa only [Row.start,width,Fin.getElem_fin,show r.base+supplied.length+(i-supplied.length)=r.base+i by omega] using get

/-- The true bit width and the two zero private sidecar counters survive
publication of the compact seven-word task directory. -/
theorem counters_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (taskApart : ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1], ¬ b.outputAt a) :
    readings after (l.tails+r.number)=r.bits.length ∧ readings after (l.counters+2*r.number)=0 ∧
      readings after (l.counters+2*r.number+1)=0 := by
  have eq (a : ℕ) (h : a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1]) :
      readings after a=image l (early++r::late) (readings initial) a := by
    rw [published,Batch.task_published_outside _ _ _ (taskApart _ h)]
  have h := final_readback l early late r (readings initial) sep apart
  exact ⟨(eq _ (by simp)).trans h.1,(eq _ (by simp)).trans h.2.1,(eq _ (by simp)).trans h.2.2.1⟩

/-- Static source words of this owned cell, excluding its subsequently guessed
bits, the runtime counter words, and the task builder's output row. -/
def staticAt (o : Batch.Owned Site) (controls i a : ℕ) : Prop :=
  (controls+4*i ≤ a ∧ a < controls+4*i+4) ∨ a=o.layout.tail+1 ∨ a=o.layout.tail+2 ∨
  (o.placed.descriptorBase ≤ a ∧ a < o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length) ∨
  (∃ c ∈ prefixChunks o.placed, c.base ≤ a ∧ a < c.endSource) ∨
  (o.geometry ≤ a ∧ a < o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length)

/-- Geometry controls, public record list and previously delivered private boxes
present before the report pass and the seven-word task producer. -/
structure Static (o : Batch.Owned Site) (controls i : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Four words selecting supplemental source, counter, merged count and report field count. -/
  controlsAt : WordsAt m (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords]
  /-- Geometry word addressed by the initial tail descriptor. -/
  tailBase : m (o.layout.tail+1)=o.geometry
  /-- Word count of the public rows and field-report metadata. -/
  tailLength : m (o.layout.tail+2)=1+(o.placed.rows.flatMap record).length+o.layout.reportWords
  /-- Public descriptors for the original private and public source chunks. -/
  descriptors : WordsAt m o.placed.descriptorBase (CellPacket.descriptors (prefixChunks o.placed))
  /-- Actual length-delimited box and natural-word contents referenced by the descriptors. -/
  boxes : ∀ c ∈ prefixChunks o.placed, c.Stored m
  /-- Public immutable sparse record and bit-major report-address lists. -/
  geometry : WordsAt m o.geometry (fieldList record o.placed.rows++fieldList vector o.placed.reports)

/-- The preparer establishes the complete pre-splice source certificate for
one genuinely owned finite cell. The old geometry supplies only immutable
fields. The seven-word task row, zero counts and scalar bits are obtained
from the two native stages' physical memory images. -/
theorem initial_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (o : Batch.Owned Site) (controls i : ℕ) (supplied : List Bool) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (room : b.Room (image l (early++r::late) (readings initial)) w)
    (rank : i < b.before (image l (early++r::late) (readings initial)) b.cells)
    (task : let mem := image l (early++r::late) (readings initial)
      b.row mem (TypedTaskBuilder.globalCell b mem i)=TypedTaskBuilder.parameters o.typed)
    (old : Static o controls i (readings initial)) (clear : ∀ a, staticAt o controls i a →
      (∀ z ∈ early++r::late, z.Outside l a) ∧ ¬ b.outputAt a)
    (empty : o.extra=[]) (counter : o.layout.counters=l.counters+2*r.number)
    (report : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail)
    (mergeRoom : Batch.Room o.cell w) (typedRoom : o.typed.callRow+2 < 2^w ∧ o.typed.cell.Room w)
    (separateCount : o.layout.merged < o.layout.tail ∨ o.layout.tail+12 ≤ o.layout.merged)
    (start : o.placed.externalBase=r.base) (external : o.placed.external=supplied++r.bits)
    (width : r.canonical=supplied.length) (incoming : CompactWrite.Source initial r.base supplied)
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (incomingApart : ∀ j < supplied.length, ∀ z ∈ early++r::late, z.Outside l (r.base+j))
    (bank : ∀ j < (supplied++r.bits).length, ¬ b.outputAt (r.base+j))
    (countersApart : ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1], ¬ b.outputAt a) :
    Batch.Initial o b.tasks controls i after := by
  have keep (a : ℕ) (ha : staticAt o controls i a) : readings after a=readings initial a := by
    rw [published,Batch.task_published_outside _ _ _ (clear a ha).2,image_outside _ _ _ (clear a ha).1]
  have counts := counters_after_tasks l b early late r initial after published sep apart countersApart
  refine ⟨TypedTaskBuilder.stored_parameters b _ room after published rank o.typed task,?_,
    (keep _ (.inr (.inl rfl))).trans old.tailBase,(keep _ (.inr (.inr (.inl rfl)))).trans old.tailLength,
    by simpa [empty,counter] using counts.2.1,by simpa [empty,counter] using counts.2.2,
    report,prefixEnd,?_,mergeRoom,typedRoom,separateCount⟩
  · intro j
    rw [keep _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩)]
    exact old.controlsAt j
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro j
      rw [keep _ (.inr (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩))))]
      exact old.descriptors j
    · intro c hc
      exact (old.boxes c hc).congr (fun a lo hi => keep a (.inr (.inr (.inr (.inr (.inl ⟨c,hc,lo,hi⟩))))))
    · intro j
      rw [keep _ (.inr (.inr (.inr (.inr (.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩)))))]
      exact old.geometry j
    · rw [empty]; intro j; exact Fin.elim0 j
    · rw [start,external]
      exact source_after_tasks l b early late r supplied initial after published width incoming sep apart incomingApart bank

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end
