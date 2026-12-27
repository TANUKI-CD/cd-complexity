-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FiniteScalarLibrarySign
import OAI.Computability.BorderVNP.RoutingISAFiniteScalarMemory
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.CellCQFListMapCost
import OAI.Computability.VPVNP.RAMTapeWordSimple
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.DiagonalReportOrder
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
import OAI.Computability.BorderVNP.PackedSewnRecordCost
import OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows

-- OAI/Computability/BorderVNP/FiniteEvaluatorCellWeight.lean
section

/-! # Actual signed-cell and field-scalar weights in the emitted team program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor FiniteScalarLibrary

variable {w p r k a m g : ℕ} {Q Γ : Type} {F : Type*} [Field F] [Fintype F]

/-- A real private mark was admitted at that exact identifier with the stated old
words, complete private choices and the sign recorded by the RAM. -/
theorem trace_valid {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {mac : TeamOpcode.Macros w a}
    {s mem es z mz} (h : NativePrefix (P.fetch pub mac) s mem es z mz) :
    ∀ j e, (some j,e) ∈ trace P pub mac s es → mac j e.old e.choices = some e.sign := by
  induction h with
  | nil => simp [trace]
  | @cons s mem act bs next sg rest z mz action step _ ih =>
    rw [trace,step]
    intro j e he
    rcases List.mem_cons.mp he with he | he
    · obtain ⟨id,rfl⟩ := Prod.mk.inj he
      rw [← TeamOpcode.prepare_action] at step
      cases tag : (TeamOpcode.prepare P pub s).1 with
      | native | sign => rw [tag] at id; contradiction
      | call i addr len pc =>
        rw [tag] at id step
        have e : j=i := Option.some.inj id
        subst j
        simp only [TeamOpcode.Exit.action,Instr.advance] at step
        split at step <;> try contradiction
        obtain ⟨z,hz,heq⟩ := Option.map_eq_some_iff.mp step
        exact hz.trans (congrArg some (congrArg Prod.snd heq))
    · exact ih j e he

/-- On a stage that never fetches the new scalar opcode, the actual combined
processor returns the original signed history interpreted in the finite field. -/
theorem old_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) {c s mem es z mz} (run : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) c s mem es z mz)
    (old : uses 1 c = false) :
    weight pub (combine F lib) (returns F lib (fun _ => signedReturn)) fuel c s es = (TeamContraction.pathWeight es : F) := by
  obtain ⟨xs,hx⟩ := spelling run
  have own := hx.linked c (label c) 0 c.slots (selfContains c)
  rw [show label c 0 = 0 by ext; simp [label]] at own
  have prefixRun := DiagonalResidueRAM.at_last run
  have good := trace_valid prefixRun
  have events := trace_events prefixRun
  rw [own] at good events
  rw [weight,trace_value _ _ _ prefixRun,own,← events,TeamContraction.pathWeight,Int.cast_list_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨id,e⟩ he
  cases id with
  | none => rfl
  | some j =>
    have hj : j≠1 := by rintro rfl; have := hx.ids 1 e he; rw [old] at this; contradiction
    exact combined_signed lib fuel j hj e (good j e he)

/-- All scalar-stage bursts really fetch slot one and multiply precisely the
reported field return list. The comparison of marked lists includes length-zero
private reads and the deterministic packing and address instructions. -/
theorem scalar_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : Returns Q (Option Bool) F m 8) (fuel : ℕ) {s mem es z mz}
    (run : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) FiniteScalarBatch.code s mem es z mz)
    (reported : List F)
    (reads : (FiniteScalarBatch.bursts es).map (returned (combine F lib 1) (returns F lib old 1) fuel) = reported.map some)
    (clean : ∀ e ∈ es, e.sign=.plus) :
    weight pub (combine F lib) (returns F lib old) fuel FiniteScalarBatch.code s es = reported.prod := by
  have id : ∀ i, uses i FiniteScalarBatch.code=true → i=1 := by decide
  rw [positive_weight 1 pub _ _ fuel run id clean]
  have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
    funext e; rcases e with ⟨act,old,bits,sg⟩; cases act <;> rfl
  rw [flags]
  have factors := congrArg (List.map (fun x : Option F => x.getD 0)) reads
  apply congrArg List.prod
  simp only [FiniteScalarBatch.bursts,List.map_map,Function.comp_def,Option.getD_some] at factors
  exact factors.trans (List.map_id reported)

/-- The concrete validator and scalar stage coexist in the actual literal library.
Every compiled native path has exactly the original signed validator weight
multiplied by the genuine field returns of its own scalar suffix. -/
theorem cells_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) {s mem es t mt fs z mz}
    (validator : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) TypedBatch.runCells s mem es t mt)
    (scalar : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) FiniteScalarBatch.code t mt fs z mz)
    (reported : List F)
    (reads : (FiniteScalarBatch.bursts fs).map (returned (combine F lib 1) (returns F lib (fun _ => signedReturn) 1) fuel) = reported.map some)
    (clean : ∀ e ∈ fs, e.sign=.plus) :
    weight pub (combine F lib) (returns F lib (fun _ => signedReturn)) fuel (.seq TypedBatch.runCells FiniteScalarBatch.code) s (es++fs) =
      (TeamContraction.pathWeight es : F) * reported.prod := by
  rw [weight_seq pub _ _ fuel validator scalar,old_weight pub lib fuel validator (by decide),
    scalar_weight pub lib _ fuel scalar reported reads clean]

/-- Installing the concrete sparse validator in its literal slot zero still
agrees with the combined field library at every runtime identifier. -/
theorem install_combined (F : Type*) [Field F] [Fintype F] (gen : CellMacro.Generator.Fragment CellMacro.Generator.IO) (n : ℕ) :
    let lib := combine F (CompactMachine.siteLibrary gen)
    let mac := TeamSiteEvents.macros (w := w) lib (CompactMachine.nativeClock n)
    CompactMachine.install gen n mac = mac := by
  intro lib mac
  funext j
  by_cases hj : j=0
  · subst j
    rw [CompactMachine.install,Function.update_self]
    funext vs bs
    change _ = (combine F (CompactMachine.siteLibrary gen) 0).eval (CompactMachine.nativeClock n) vs bs
    rw [original_eval _ _ _ (by decide)]
    exact (CompactMachine.siteMacro_eval gen n vs bs).symm
  · rw [CompactMachine.install,Function.update_of_ne hj]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeWord.lean
section

/-! # One fixed deck word for each selected cube field element

A deck entry encodes one binary count digit for every field element. Exactly one
digit is set. A sufficiently wide physical word is the complete compact packet,
including its terminator, so the same scalar routine used at cells can multiply
one actual selected cube entry in a single word read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeWord

open VPVNP BurstRAM RoutingISA FiniteScalarRounds FiniteScalarLibrary FieldProcessor
open scoped BigOperators Classical
open private frame_length from OAI.Computability.BorderVNP.PackedCellAddressScatter

variable {F : Type*} [Field F] [Fintype F]

/-- The single count digit of the selected field element. -/
noncomputable def indicator (v : F) : Index F → Fin 1 → Bool := fun i _ => decide (i = Fintype.equivFin F v)

/-- Integer stored in the common fixed cube table. It is independent of the
runtime RAM word width, number of packets, and batch size. -/
noncomputable def encode (v : F) : ℕ := TapeWord.value (CompactFrame.frameBits (stream F (indicator v)))

omit [Field F] in
/-- The fixed deck word uses no more than the framed single row of field IDs. -/
theorem encode_lt (v : F) : encode v < 2^(2*Fintype.card F+1) := by
  simpa only [encode,frame_length,stream_length,one_mul] using TapeWord.value_lt (CompactFrame.frameBits (stream F (indicator v)))

/-- The scalar product represented by the one count digit is the actual field value. -/
theorem indicator_value (v : F) :
    (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (indicator v i))) = v := by
  rw [Finset.prod_eq_single (Fintype.equivFin F v)]
  · simp [indicator,List.ofFn_succ,FieldPowers.digits]
  · intro j _ ne
    simp [indicator,ne,List.ofFn_succ,FieldPowers.digits]
  · simp

omit [Field F] in
/-- A word fetched from the actual field deck is exactly the complete physical
packed argument expected by the private scalar routine. -/
theorem pack_eq {w : ℕ} (v : F) (word : Word w) (wide : 2*Fintype.card F<w) (read : word.val = encode v) :
    CompactFrame.pack w (stream F (indicator v)) = [word] := by
  let xs := stream F (indicator v)
  have hlen : xs.length=Fintype.card F := by simp only [xs,stream_length,one_mul]
  have hw : 0<w := by omega
  have len : (CompactFrame.pack w xs).length=1 := by
    rw [CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw,hlen,Nat.div_eq_of_lt wide]
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp len
  have hb := CompactFrame.inputBits_pack hw xs
  rw [hu] at hb
  have actual : TeamPrivateCall.inputBits [u] = wordBits u := by
    simp [TeamPrivateCall.inputBits,wordBits,LiveHeader.testBit_wordBits]
  rw [actual] at hb
  have vEq := congrArg TapeWord.value hb
  simp only [TapeWord.value_wordBits,TapeWord.value_append,TapeWord.value_zeros,Nat.mul_zero,Nat.add_zero] at vEq
  have eq : u=word := Fin.ext (vEq.trans read.symm)
  change CompactFrame.pack w xs = [word]
  rw [hu,eq]

variable {w m : ℕ} {Q : Type}

/-- At this physical one-word call the only admitted private script is empty.
The true terminal contributes exactly the field scalar, including zero. -/
theorem returned (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8) (v : F) (word : Word w) (event : TeamRAM.Event w)
    (wide : 2*Fintype.card F<w) (read : word.val = encode v) (words : event.old=[word]) (fuel : ℕ)
    (clock : 2*Fintype.card F<fuel) :
    (∀ bs, TeamSiteEvents.macros (combine F lib) fuel 1 [word] bs = if bs.isEmpty then some .plus else none) ∧
    FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel event =
      if event.choices.isEmpty then some v else none := by
  have packet := pack_eq v word wide read
  have hw : 0<w := by omega
  have bound : 2*1*Fintype.card F < fuel := by simpa using clock
  constructor
  · intro bs
    rw [← packet]
    exact macro_one F lib (indicator v) hw fuel bound bs
  · rw [scalar_return F lib old (indicator v) hw event fuel (words.trans packet.symm) bound,indicator_value]

end FiniteEvaluator.CubeWord

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPublicPhase.lean
section

/-! # Shared geometry and scalar packet preparation of the finite-field evaluator

The positive branch resolves the original pins and public adaptive profile,
chooses the packet grouping, and performs real two-hop transmission. Each
team then installs the finite scalar words, checks its own selected packet
and singleton rows, and scatters the delivered ends into the owned host cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally
open private header_returns from OAI.Computability.BorderVNP.PackedGridPaddingBudget

variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- Resolve the checked profile and pins, schedule the selected groups, and
perform actual shared, padded, and relayed bit transfers. -/
def publicPhase (n K h : ℕ) : Code := .block [
  preparePins, Evaluator.epochPlacement, Packing.Directory.ISA.program,
  Evaluator.scheduleGroups n (selectorWidth n K h), Evaluator.route]

/-- Real instructions from the completed transfers to the physical task
directory, with one fixed scalar lookup word per cube table position. -/
noncomputable def openCells (table : TableEntry n b h K s → F) : Code := .block [
  CubeConstants.install (fun e => CubeWord.encode (table e)), TeamRows.ownedGroups n b h K s,
  Padding.verify, HostScatter.program, Packing.BundleDirectory.program, CellControlRows.program]

/-- The public stages return to the next instruction in the enclosing finite evaluator. -/
theorem publicPhase_returns (n K h : ℕ) : (publicPhase n K h).withoutAccept = true := by
  simp only [publicPhase,Evaluator.epochPlacement,Evaluator.scheduleGroups,Evaluator.route,Code.block,Code.withoutAccept,
    header_returns,
    show preparePins.withoutAccept=true by decide,show GeometryAdvice.reconstruct.withoutAccept=true by decide,
    show PrivatePlacement.program.withoutAccept=true by decide,show Packing.Directory.ISA.program.withoutAccept=true by decide,
    show LabelIndex.directoryProgram.withoutAccept=true by decide,show NativeIntervals.prepare.withoutAccept=true by decide,
    show CubePowers.install.withoutAccept=true by decide,show HeaderDecode.program.withoutAccept=true by decide,
    show CubeLengths.minimum.withoutAccept=true by decide,show GroupWeights.checkedSchedule.withoutAccept=true by decide,
    show CellBanks.install.withoutAccept=true by decide,show PairDirectory.directory.withoutAccept=true by decide,
    show Transmission.DataWriter.program.withoutAccept=true by decide,show SharedRows.program.withoutAccept=true by decide,
    show scheduleTable.withoutAccept=true by decide,show checkPadding.withoutAccept=true by decide,
    show checkRelays.withoutAccept=true by decide,show transmitRanges.withoutAccept=true by decide,Bool.and_self]

/-- The cell-input producer reaches its continuation even for a zero-valued
scalar at an otherwise valid cube table position. -/
theorem openCells_returns (table : TableEntry n b h K s → F) : (openCells table).withoutAccept = true := by
  simp only [openCells,Code.block,Code.withoutAccept,(CubeConstants.install_unsigned _).2,TeamRows.ownedGroups_returns,
    show Padding.verify.withoutAccept=true by decide,show HostScatter.program.withoutAccept=true by decide,
    show Packing.BundleDirectory.program.withoutAccept=true by decide,show CellControlRows.program.withoutAccept=true by decide,
    Bool.and_self]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteReportPermutation.lean
section

/-! # Guessing bit-major field claims with the native count-bit loop

The native report loop guesses a flat word of fresh bits. The ordinary
gadget-major row decoder and the finite-field bit-major row decoder index
that same word in different rectangular shapes. Their bijection is exact
for every field cardinality and every subtotal width, including width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarRounds

open DiagonalTallyCellReports

/-- Rectangular index change that preserves the actual flat ordinal. -/
def reorder (m n : ℕ) : (Fin m × Fin n) ≃ (Fin n × Fin m) :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm m n)).trans finProdFinEquiv.symm)

/-- Interpret a bit-major count table in the indices expected by the native report
guess loop. The map permutes coordinates, preserving every possible choice word. -/
def nativeCounts (m n : ℕ) : (Fin m → Fin n → Bool) ≃ (Fin m → Fin n → Bool) where
  toFun f := fun i j => let a := reorder m n (i,j); f a.2 a.1
  invFun f := fun i j => let a := (reorder m n).symm (j,i); f a.1 a.2
  left_inv f := by funext i j; simp
  right_inv f := by funext i j; simp

private theorem ordinal {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).val = i.val*n+j.val := by change _+_*_=_; ring

/-- Chronological row-major reading of the permuted counts gives exactly the
bit-major physical field payload accepted by the scalar tape table. -/
theorem nativeCounts_flatten (F : Type*) [Fintype F] {d : ℕ} (c : Index F → Fin d → Bool) :
    (List.ofFn fun v : Index F => List.ofFn ((nativeCounts (Fintype.card F) d c) v)).flatten = stream F c := by
  let q := Fintype.card F
  let read (k : Fin (q*d)) := let z : Fin d × Fin q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm q d) k); c z.2 z.1
  have first : (List.ofFn fun v : Fin q => List.ofFn ((nativeCounts q d c) v)).flatten = List.ofFn read := by
    rw [List.ofFn_mul]
    congr 2
    funext v
    apply congrArg List.ofFn
    funext j
    change read (finProdFinEquiv (v,j)) = read ⟨v.val*d+j.val,_⟩
    exact congrArg read (Fin.ext (ordinal v j))
  rw [first,List.ofFn_mul',stream]
  congr 2
  funext j
  apply congrArg List.ofFn
  funext v
  have fits : q*j.val+v.val < q*d := by
    simpa only [ordinal,Nat.mul_comm j.val q,Nat.mul_comm d q] using (finProdFinEquiv (j,v)).isLt
  have same : Fin.cast (Nat.mul_comm q d) (⟨q*j.val+v.val,fits⟩ : Fin (q*d)) = finProdFinEquiv (j,v) := by
    apply Fin.ext
    change q*j.val+v.val = _
    rw [ordinal,Nat.mul_comm q j.val]
  simp only [read,same,Equiv.symm_apply_apply]

/-- In the finite-field branch, all the native count guesses give the one canonical
bit-major exterior suffix. Empty weighted-use fields contribute no extra bits. -/
theorem report_bits {F : Type*} [Fintype F] (l : ReportLayout) (r : ReportCell l) (g : l.gadgets=Fintype.card F)
    (c : Index F → Fin l.countWidth → Bool)
    (counts : ∀ v j, r.counts v j=nativeCounts (Fintype.card F) l.countWidth c (Fin.cast g v) j)
    (use : ∀ b ∈ r.bundles, b.useCount=0) : r.bits = stream F c := by
  have empty : (r.bundles.flatMap (fun b => List.ofFn b.uses)) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_flatMap]
    apply List.sum_eq_zero_iff.mpr
    intro k hk
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
    rw [List.length_ofFn]; exact use _ hb
  rw [ReportCell.bits,empty,List.append_nil,←nativeCounts_flatten F c]
  apply congrArg List.flatten
  simpa only [List.ofFn_congr g,Fin.cast_cast,Fin.cast_refl,id] using congrArg List.ofFn (show
    (fun v : Fin l.gadgets => List.ofFn (r.counts v)) =
      (fun v : Fin l.gadgets => List.ofFn ((nativeCounts (Fintype.card F) l.countWidth c) (Fin.cast g v))) from
    funext fun v => congrArg List.ofFn (funext (counts v)))

end FiniteScalarRounds

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPrepareReports.lean
section

/-! # Preparing scalar report tails at the owned cells of a finite field team

The geometry packet carries the bit-major subtotal address vectors. This
stage fills their chronological bit values in the supplied cell bank, publishes
the real tail lengths and clears the two supplemental-record counters. The
subsequent typed task builder and packet splice use these physical words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open RoutingISA DiagonalResidueRAM DiagonalTallyCellReports

namespace Reports

/-- The six-word owned-cell header table and its physical count come from
the control-row producer. Control words 27 and 22 hold the scalar alphabet
size and common count width. Words 14 and 7 point to the counters and tails. -/
def setup : Code := .block [
  readFrame 2 60 61 92, readControl 0 17, readFrame 1 60 61 90,
  .constant 60 6, .binary .mul 1 1 60, .binary .add 1 0 1,
  readControl 10 27, readControl 11 22, readControl 13 14, readControl 14 7]

/-- Read the owned global cell ordinal, physical supplied base and canonical
length. Advance the row cursor past the remaining three fields. -/
def beginCell : Code := .block [
  .constant 63 1, consume 0 7, consume 0 22, consume 0 4,
  .constant 60 3, .binary .add 0 0 60, .binary .add 22 22 4,
  .binary .mul 18 10 11]

/-- Publish the exact number of supplied scalar bits and both zero counters
for the supplement splice. There are no weighted-unary operands in this stage. -/
def publish : Code := .block [
  .binary .add 60 14 7, .store 60 18,
  .constant 61 2, .binary .mul 60 7 61, .binary .add 60 13 60,
  .constant 61 0, .store 60 61, .binary .add 60 60 63, .store 60 61]

/-- A fresh binary guess at every bit-major scalar position. -/
def cell : Code := .block [beginCell,publish,guessReports]

/-- The corresponding concrete address vectors in the geometry's report
metadata. Each list is the little-endian word for one scalar. -/
def fields (base scalars digits : ℕ) : List (List ℕ) :=
  List.ofFn fun v : Fin scalars => List.ofFn fun i : Fin digits => base + (finProdFinEquiv (i,v)).val

/-- The actual scalar address in a single geometry report word. -/
theorem fields_at (base scalars digits : ℕ) (v : Fin scalars) (i : Fin digits) :
    ((fields base scalars digits)[v.val]'(by simp [fields]))[i.val]'(by simp [fields]) =
      base + i.val*scalars + v.val := by
  simp [fields,Nat.mul_comm]
  omega

end Reports

/-- Parameter-free report preparation over the actual owned six-word rows.
The scalar count and digit width come from the public frame. -/
def prepareReports : Code := .seq Reports.setup (.whileLt 0 1 Reports.cell)

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPrepareReportsRun.lean
section

/-! # Native register and memory transitions of finite scalar report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyCellReports
open TeamRAM

/-- Public pointers and uniform field alphabet/word width for this team. -/
structure Layout where
  /-- Address of the team frame. -/
  frame : ℕ
  /-- Pointer stored in frame word 92. -/
  control : ℕ
  /-- Beginning of the compact six-word owned-cell directory. -/
  headers : ℕ
  /-- Beginning of the two-word supplemental counters per global cell. -/
  counters : ℕ
  /-- Table of appended bit lengths by global cell ordinal. -/
  tails : ℕ
  /-- Number of scalar labels in the fixed finite field alphabet. -/
  scalars : ℕ
  /-- Number of little-endian bits reported per scalar. -/
  digits : ℕ

/-- The setup reads these actual frame words, including the true owned count
published before report preparation. -/
def Layout.Seed (l : Layout) (owned : ℕ) (m : ℕ → ℕ) : Prop :=
  m (l.frame+92)=l.control ∧ m (l.frame+90)=owned ∧ m (l.control+17)=l.headers ∧
  m (l.control+27)=l.scalars ∧ m (l.control+22)=l.digits ∧ m (l.control+14)=l.counters ∧
  m (l.control+7)=l.tails

/-- Registers retained across all subsequent cells and report guesses. -/
def Layout.Loaded (l : Layout) (r : Reg → ℕ) : Prop :=
  r 10=l.scalars ∧ r 11=l.digits ∧ r 13=l.counters ∧ r 14=l.tails

/-- Physical setup of the row loop. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (owned : ℕ) (ptr : (pub 0).val=l.frame) (seed : l.Seed owned (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (room : l.headers+6*owned < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ TraceOK es [] es.length ∧ traceCost es ≤ setup.slots ∧
      l.Loaded (readings t) ∧ (t 0).val=l.headers ∧ (t 1).val=l.headers+6*owned := by
  obtain ⟨hc,ho,hh,hs,hd,hct,ht⟩ := seed
  simp only [readings] at hc ho hh hs hd hct ht
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readControl,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,readings,ptr,hc,ho,hh]
    omega
  obtain ⟨es,t,run,cost,st⟩ := setup.runReadOnly pub mac m s safe
  have quiet := run.unsigned_events (by decide : setup.unsigned=true)
  have trace : TraceOK es [] es.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (quiet e he).1,fun e he => (quiet e he).2⟩
  refine ⟨es,t,run,trace,cost,?_⟩
  change l.Loaded (readings t) ∧ readings t 0=_ ∧ readings t 1=_
  rw [st]
  simp (config := {decide := true}) [setup,readControl,readFrame,Code.block,Code.evalNat,Function.update,
    addressOp,readings,ptr,hc,ho,hh,hs,hd,hct,ht,Layout.Loaded,Nat.mul_comm 6]

/-- The three header fields read by this stage and the bits chosen at this row. -/
structure Row where
  /-- Global cell ordinal in the current compact header. -/
  number : ℕ
  /-- Physical beginning of this cell’s supplied bit array. -/
  base : ℕ
  /-- Length of the already delivered boundary before the reports. -/
  canonical : ℕ
  /-- Actual fresh report bits in chronological order. -/
  bits : List Bool

/-- Start of the actual reported-bit interval in the supplied bank. -/
def Row.start (r : Row) := r.base+r.canonical

/-- Only the first three words of the six-word public header are read. -/
def Row.Stored (r : Row) (p : ℕ) (m : ℕ → ℕ) : Prop := m p=r.number ∧ m (p+1)=r.base ∧ m (p+2)=r.canonical

/-- All scratch arithmetic and addressed words of a single row are in the machine range. -/
def Row.Fits (r : Row) (l : Layout) (w p : ℕ) : Prop :=
  p+6 < 2^w ∧ r.start+r.bits.length < 2^w ∧ l.counters+2*r.number+1 < 2^w ∧
  l.tails+r.number < 2^w ∧ r.bits.length=l.scalars*l.digits

/-- Exact values stored before the fresh scalar bits. -/
def Row.counters (r : Row) (l : Layout) (m : ℕ → ℕ) :=
  Function.update (Function.update (Function.update m (l.tails+r.number) r.bits.length)
    (l.counters+2*r.number) 0) (l.counters+2*r.number+1) 0

/-- Full output image for one owned cell. -/
def Row.image (r : Row) (l : Layout) (m : ℕ → ℕ) :=
  Packing.BottomReports.Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat)

/-- Native evaluation of the whole deterministic header and counter fragment. -/
private theorem prefix_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (r : Row) (p : ℕ) (ptr : (s 0).val=p) (loaded : l.Loaded (readings s))
    (stored : r.Stored p (readings m)) (fit : r.Fits l w p) :
    let headCode := Code.seq beginCell publish
    ∃ es t mt, Runs pub mac headCode s m es t mt ∧ TraceOK es [] headCode.slots ∧ traceCost es=headCode.slots ∧
      readings mt=r.counters l (readings m) ∧ (t 0).val=p+6 ∧ (t 18).val=r.bits.length ∧ (t 22).val=r.start := by
  intro headCode
  let z := NatState.ofWords s m
  obtain ⟨hf,hd,hc,ht⟩ := loaded
  obtain ⟨hn,hb,hs⟩ := stored
  obtain ⟨ph,space,counter,tail,length⟩ := fit
  change z.reg 0=p at ptr
  change z.reg 10=l.scalars at hf
  change z.reg 11=l.digits at hd
  change z.reg 13=l.counters at hc
  change z.reg 14=l.tails at ht
  change z.mem p=r.number at hn
  change z.mem (p+1)=r.base at hb
  change z.mem (p+2)=r.canonical at hs
  dsimp only [Row.start] at space
  have wpos : w ≠ 0 := by rintro rfl; simp at ph
  have safe : headCode.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [headCode,beginCell,publish,consume,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,ptr,hf,hd,hc,ht,hn,hb,hs,
      Nat.add_assoc,Nat.mul_comm r.number 2]
    omega
  obtain ⟨es,t,mt,run,_,state⟩ := headCode.runFixed pub mac s m safe
  change NatState.ofWords t mt=headCode.fixedEval (readings pub) z at state
  have trace : TraceOK es [] headCode.slots := by
    obtain ⟨rfl,_,_⟩ := run.unique_of_deterministic (by decide) (effect_runs pub mac false s m headCode (by decide))
    simp [headCode,beginCell,publish,consume,Code.block,effect,TraceOK,tick,Code.slots]
  refine ⟨es,t,mt,run,trace,(plain_return headCode (by decide) run).1.trans trace.1,?_⟩
  change (NatState.ofWords t mt).mem=_ ∧ (NatState.ofWords t mt).reg 0=_ ∧ (NatState.ofWords t mt).reg 18=_ ∧
    (NatState.ofWords t mt).reg 22=_
  rw [state]
  simp (config := {decide := true}) [headCode,beginCell,publish,consume,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update,ptr,hf,hd,hc,ht,hn,hb,hs,Nat.add_assoc,Nat.mul_comm r.number 2,Row.start,Row.counters,length]
  rfl

/-- Every prescribed chronological report stream is an actual native run at
its physical tail address; the only nondeterministic events are those bits. -/
theorem cell_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (r : Row) (p : ℕ) (ptr : (s 0).val=p) (loaded : l.Loaded (readings s))
    (stored : r.Stored p (readings m)) (fit : r.Fits l w p) :
    ∃ es t mt, Runs pub mac cell s m es t mt ∧ TraceOK es r.bits (beginCell.slots+publish.slots+6*r.bits.length+6) ∧
      traceCost es=beginCell.slots+publish.slots+6*r.bits.length+6 ∧ readings mt=r.image l (readings m) ∧
      (t 0).val=p+6 ∧ (t 1).val=(s 1).val ∧ l.Loaded (readings t) := by
  obtain ⟨es,u,mu,rp,tp,cp,mem,pos,num,start⟩ := prefix_run pub mac s m l r p ptr loaded stored fit
  obtain ⟨ts,t,rg,tg,kept⟩ := guessReports_runs pub mac u mu r.start r.bits start num fit.2.1
  have rc : Runs pub mac cell s m (es++ts) t (putBits mu r.start r.bits) := by
    change Runs pub mac (.seq beginCell (.seq publish guessReports)) _ _ _ _ _
    cases rp with
    | seq first second => simpa only [List.append_assoc] using Runs.seq first (Runs.seq second rg)
    | atom h => cases h
  have trace := tp.append tg
  have hk (j : Reg) (h : cell.keeps j=true) : readings t j=readings s j := congrArg Fin.val (rc.keepsReg h)
  refine ⟨_,_,_,rc,?_,?_,?_,(congrArg Fin.val (kept 0 (by decide))).trans pos,hk 1 (by decide),?_⟩
  · simpa only [Code.slots,Nat.add_assoc,List.nil_append] using trace
  · have plain := (plain_return cell (by decide) rc).1
    rw [plain,trace.1]
    simp [Code.slots,Nat.add_assoc]
  · rw [guessed_readings mu r.start r.bits (by have := fit.1; omega)]
    rw [mem]
    rfl
  · exact ⟨(hk 10 (by decide)).trans loaded.1,(hk 11 (by decide)).trans loaded.2.1,
      (hk 13 (by decide)).trans loaded.2.2.1,(hk 14 (by decide)).trans loaded.2.2.2⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPrepareReportsBatch.lean
section

/-! # Complete traversal and exact tape replay of native finite report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM
open TeamContraction

/-- All memory updates, in true owned-row order. -/
def image (l : Layout) (rows : List Row) (m : ℕ → ℕ) := rows.foldl (fun mem row => row.image l mem) m

/-- The public three header reads and address bounds at their actual
chronological locations. The recursively computed memory is the preceding
row's explicit counter and bit image. -/
def Inputs (l : Layout) (w : ℕ) : List Row → ℕ → (ℕ → ℕ) → Prop
  | [],_,_ => True
  | r::rs,p,m => r.Stored p m ∧ r.Fits l w p ∧ Inputs l w rs (p+6) (r.image l m)

/-- All report guesses, and all deterministic work for exactly those rows. -/
def ticks : List Row → ℕ
  | [] => 1
  | r::rs => 1+(beginCell.slots+publish.slots+6*r.bits.length+6)+ticks rs

private theorem loop_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (rows : List Row) (s : Bank w) (m : Memory w) (p : ℕ)
    (loaded : l.Loaded (readings s)) (ptr : (s 0).val=p) (stop : (s 1).val=p+6*rows.length)
    (inputs : Inputs l w rows p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 0 1 cell) s m es t mt ∧
      TraceOK es (rows.flatMap Row.bits) (ticks rows) ∧ traceCost es=ticks rows ∧ readings mt=image l rows (readings m) := by
  induction rows generalizing s m p with
  | nil =>
    have endLoop : ¬s 0<s 1 := by change ¬(s 0).val<(s 1).val; simp [ptr,stop]
    exact ⟨_,s,m,.whileDone endLoop,by simp [TraceOK,tick,ticks],
      by simp [traceCost,tick,ticks,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],rfl⟩
  | cons r rs ih =>
    have advance : p+6*(r::rs).length=p+6+6*rs.length := by simp; omega
    have runLoop : s 0<s 1 := by change (s 0).val<(s 1).val; rw [ptr,stop,advance]; omega
    obtain ⟨es,u,mu,one,trace,cost,mem,pos,limit,keep⟩ :=
      cell_run pub mac s m l r p ptr loaded inputs.1 inputs.2.1
    obtain ⟨fs,t,mt,rest,tail,bound,final⟩ := ih u mu (p+6) keep pos (limit.trans (stop.trans advance)) (mem ▸ inputs.2.2)
    refine ⟨_,_,_,.whileStep runLoop one rest,?_,?_,?_⟩
    · rw [ticks,show 1+(beginCell.slots+publish.slots+6*r.bits.length+6)+ticks rs =
        (beginCell.slots+publish.slots+6*r.bits.length+6+ticks rs)+1 by omega]
      exact (trace.append tail).cons_tick
    · change 1+traceCost (es++fs)=_
      rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,cost,bound,ticks]
      omega
    · rw [final,mem]; rfl

/-- A complete native preparation for any chosen chronological field report
bits. The final image covers all report tails and all supplement counters,
and every prefix bit is consumed at its real owned-cell address. -/
theorem prepare_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (rows : List Row) (ptr : (pub 0).val=l.frame) (seed : l.Seed rows.length (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (room : l.headers+6*rows.length < 2^w)
    (inputs : Inputs l w rows l.headers (readings m)) :
    ∃ es t mt, Runs pub mac prepareReports s m es t mt ∧ TraceOK es (rows.flatMap Row.bits) es.length ∧
      traceCost es ≤ setup.slots+ticks rows ∧ readings mt=image l rows (readings m) := by
  obtain ⟨as,u,init,head,hcost,loaded,pos,stop⟩ := setup_run pub mac s m l rows.length ptr seed frame control room
  obtain ⟨bs,t,mt,run,body,bcost,mem⟩ := loop_run pub mac l rows u m l.headers loaded pos stop inputs
  refine ⟨_,_,_,init.seq run,?_,?_,mem⟩
  · simpa only [List.nil_append,List.length_append,← body.1] using head.append body
  · rw [show traceCost (as++bs)=traceCost as+traceCost bs from VPVNP.RAMBuckets.cost_append ..,bcost]
    omega

/-- A second native run using the same supplied choices must have the same
return, memory and chronological execution. This rules out surplus private
branch traces in the report preparer. -/
theorem prepare_unique {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {es fs t u mt mu} (first : Runs pub mac prepareReports s m es t mt)
    (second : Runs pub mac prepareReports s m fs u mu)
    (bits : es.flatMap Event.choices=fs.flatMap Event.choices) : es=fs ∧ t=u ∧ mt=mu :=
  unique_returns (c := prepareReports) (by decide) first second (tail := []) (tail' := []) (by simpa using bits)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPrepareReportsMemory.lean
section

/-! # Readback of real owned-cell scalar tails and zero supplement counters

The six-word producer fixes the physical supplied base and canonical prefix of
each globally owned cell. Distinct output words and intervals preserve every
earlier report, supplement counter, and subsequent public header read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM Packing.BottomReports

/-- An address outside all three public counters and the fresh bit region of this cell. -/
def Row.Outside (r : Row) (l : Layout) (a : ℕ) : Prop :=
  a ≠ l.tails+r.number ∧ a ≠ l.counters+2*r.number ∧ a ≠ l.counters+2*r.number+1 ∧
  (a < r.start ∨ r.start+r.bits.length ≤ a)

/-- The three bookkeeping cells are distinct from each other and from the guessed tail. -/
def Row.Separated (r : Row) (l : Layout) : Prop :=
  (l.tails+r.number ≠ l.counters+2*r.number ∧ l.tails+r.number ≠ l.counters+2*r.number+1) ∧
  ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1],
    a < r.start ∨ r.start+r.bits.length ≤ a

/-- Every address outside the actual local writes keeps its incoming word. -/
theorem Row.image_outside (r : Row) (l : Layout) (m : ℕ → ℕ) {a : ℕ} (h : r.Outside l a) :
    r.image l m a=m a := by
  obtain ⟨ht,hc,hc',hb⟩ := h
  rw [Row.image,Writer.write_outside _ _ _ _ (by simpa using hb)]
  simp [Row.counters,Function.update,ht,hc,hc']

/-- The two zero counters, exact bit length, and every physical scalar bit
can be read back from the native row output. -/
theorem Row.readback (r : Row) (l : Layout) (m : ℕ → ℕ) (sep : r.Separated l) :
    let mt := r.image l m
    mt (l.tails+r.number)=r.bits.length ∧ mt (l.counters+2*r.number)=0 ∧
      mt (l.counters+2*r.number+1)=0 ∧ ∀ j : Fin r.bits.length, mt (r.start+j.val)=r.bits[j].toNat := by
  intro mt
  have atCounter (a : ℕ) (h : a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1]) :
      mt a=r.counters l m a := Writer.write_outside _ _ _ _ (by simpa using sep.2 a h)
  refine ⟨?_,?_,?_,?_⟩
  · rw [atCounter _ (by simp)]
    simp [Row.counters,Function.update,sep.1.1,sep.1.2]
  · rw [atCounter _ (by simp)]
    simp [Row.counters,Function.update]
  · rw [atCounter _ (by simp)]
    simp [Row.counters]
  · intro j
    let k : Fin (r.bits.map Bool.toNat).length := ⟨j.val,by simp⟩
    have get := Writer.write_read (r.counters l m) r.start (r.bits.map Bool.toNat) k
    change Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat) (r.start+j.val)=r.bits[j.val].toNat
    change Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat) (r.start+j.val)=(r.bits.map Bool.toNat)[j.val] at get
    simpa only [List.getElem_map] using get

/-- Later disjoint writes preserve an earlier observed word through the full
chronological list. -/
theorem image_outside (l : Layout) (rows : List Row) (m : ℕ → ℕ) {a : ℕ} (h : ∀ r ∈ rows, r.Outside l a) :
    image l rows m a=m a := by
  induction rows generalizing m with
  | nil => rfl
  | cons r rs ih =>
    change image l rs (r.image l m) a=_
    rw [ih _ (fun s hs => h s (List.mem_cons_of_mem _ hs)),r.image_outside _ _ (h r List.mem_cons_self)]

/-- Final readback for any selected row in the real native traversal. -/
theorem final_readback (l : Layout) (early late : List Row) (r : Row) (m : ℕ → ℕ) (sep : r.Separated l)
    (apart : ∀ z ∈ late, ∀ a, ¬r.Outside l a → z.Outside l a) :
    let mt := image l (early++r::late) m
    mt (l.tails+r.number)=r.bits.length ∧ mt (l.counters+2*r.number)=0 ∧
      mt (l.counters+2*r.number+1)=0 ∧ ∀ j : Fin r.bits.length, mt (r.start+j.val)=r.bits[j].toNat := by
  let old := image l early m
  let mid := r.image l old
  intro mt
  have eq (a : ℕ) (h : ¬r.Outside l a) : mt a=mid a := by
    change List.foldl (fun mem row => row.image l mem) m (early++r::late) a=_
    rw [List.foldl_append]
    exact image_outside l late mid (fun z hz => apart z hz a h)
  have result := r.readback l old sep
  refine ⟨(eq _ (by simp [Row.Outside])).trans result.1,(eq _ (by simp [Row.Outside])).trans result.2.1,
    (eq _ (by simp [Row.Outside])).trans result.2.2.1,fun j => ?_⟩
  exact (eq _ (by have := j.isLt; unfold Row.Outside; omega)).trans (result.2.2.2 j)

/-- Native chronological input conditions follow from actual initial headers,
individual address bounds, and separation of earlier writes from later header words. -/
theorem inputs_from_stored (l : Layout) (w p : ℕ) (rows : List Row) (m : ℕ → ℕ)
    (headers : ∀ i : Fin rows.length, rows[i].Stored (p+6*i.val) m)
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (p+6*i.val))
    (apart : ∀ i j : Fin rows.length, i < j → ∀ k : Fin 3, rows[i].Outside l (p+6*j.val+k.val)) :
    Inputs l w rows p m := by
  induction rows generalizing p m with
  | nil => trivial
  | cons r rs ih =>
    have h0 := headers 0
    have f0 := room 0
    refine ⟨by simpa using h0,by simpa using f0,ih (p+6) (r.image l m) ?_ ?_ ?_⟩
    · intro i
      have pos : p+6*i.succ.val=p+6+6*i.val := by simp; omega
      have h := headers i.succ
      change rs[i].Stored (p+6*i.succ.val) m at h
      rw [pos] at h
      have a (k : Fin 3) : r.image l m (p+6+6*i.val+k.val)=m (p+6+6*i.val+k.val) :=
        r.image_outside l m (by
          have hsep := apart 0 i.succ (Fin.succ_pos i) k
          change r.Outside l (p+6*i.succ.val+k.val) at hsep
          rwa [pos] at hsep)
      exact ⟨(a 0).trans h.1,(a 1).trans h.2.1,(a 2).trans h.2.2⟩
    · intro i
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room i.succ
    · intro i j h k
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using apart i.succ j.succ (Fin.succ_lt_succ_iff.mpr h) k

/-- Field preparation reads the actual six-word controller's owned global cell
number, supplied base and canonical count. -/
theorem controller_header (l : CellControlRows.Layout) (mem : ℕ → ℕ) {w j : ℕ}
    (fit : l.Room w) (owned : j < l.before mem l.cells) (bs : List Bool) :
    let c := TypedTaskBuilder.globalCell l.toLayout mem j
    let row : Row := ⟨c,mem (l.banks+2*c+1),mem (l.offsets+2*l.cables+c),bs⟩
    row.Stored (l.six+6*j) (l.published mem) := by
  intro c r
  have get := (CellControlRows.published_rows l mem fit owned).1
  exact ⟨get ⟨0,by change 0 < 6; decide⟩,get ⟨1,by change 1 < 6; decide⟩,get ⟨2,by change 2 < 6; decide⟩⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorGeometryFields.lean
section

/-! # Actual bit-major field report pins and opaque original-site pointers

The shared terminal frame computes the private and supplied extents and all
opaque source pointers. Transposing the two count-address pins makes digit
the outer physical loop, while the report directory still groups bits by
field value. The skipped owner has zero private wires and no reports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports FiniteEvaluator
open private zero_value from OAI.Computability.BorderVNP.PackedBankProfiles
open RoutingISA
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]

/-- Input pin of a scalar address in the shared digit-major address frame. -/
def transpose {g digits : ℕ} : Spare.Field C g digits (Fin entries) → Spare.Field C digits g (Fin entries)
  | .inl none => .inl none
  | .inl (some (.inl c)) => .inl (some (.inl c))
  | .inl (some (.inr (c,v,j))) => .inl (some (.inr (c,j,v)))
  | .inr i => .inr i

/-- The immutable private-wire pin of a physical owner, or the hole's literal zero. -/
abbrev priv (g digits : ℕ) : Fin (C+1) → Spare.Field C g digits (Fin entries) := Spare.priv

/-- One vector of little-endian count addresses per actual scalar ID; the hole has none. -/
abbrev rep (g digits : ℕ) : Fin (C+1) → List (List (Spare.Field C g digits (Fin entries))) := Spare.reports

/-- Native absolute pointer for the one-copy opaque description. -/
def pointerField (g digits : ℕ) (i : Fin entries) : Spare.Field C g digits (Fin entries) := .inr i

variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)

/-- The fully shared finite word frame, computing opaque pointers and
bit-major count addresses from the actual terminal geometry bank. -/
noncomputable def frame : Frame σ (Spare.Field C g digits (Fin entries) × Fin w) :=
  (SignedFields.frame F boxes entry arena stride gap desc digits g).select (fun p => (transpose p.1,p.2))

/-- The transposed bit selection costs no additional gates. -/
theorem frame_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C ≤ R) (originals : C+entries+1 ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame F boxes entry arena stride gap desc g digits).size ≤
      8000*R*(W+1)^3+(C+C*digits*g)*w*(100*(w+1))+2 :=
  SignedFields.frame_cubic F boxes entry arena stride gap desc digits g R W rows originals widths

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
    {x : σ → Bool} (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

/-- Numeric operand value decoded from the physically emitted word. -/
noncomputable def operand (p : Spare.Field C g digits (Fin entries)) :=
  value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (p,b))
local notation3 "args" => operand F boxes entry arena stride gap desc g digits (x:=x)
local notation3 "privateN" c => guessedSize N cell c+siteSize N cell c (fun v => (state v).size)
local notation3 "baseN" c => (privateN c)+suppliedSize N cell c

include physical sizeFit in
/-- The true private wire count from the terminal marker column. -/
theorem private_read (c : Fin C) : args ((priv g digits) c.castSucc)=privateN c := by
  simpa only [operand,priv,Spare.priv,Fin.lastCases_castSucc,frame,Frame.select_eval,transpose,SignedFields.frame_eval,
    Spare.fields_eval,Sum.elim_inl,Option.elim_some] using
    FinalReports.private_value (g:=digits) (digits:=g) N cell _ sid edges ports F physical sizeFit c

include physical sizeFit in
/-- The emitted count bit for scalar v at binary place j lives at true
private size plus supplied size plus j times the alphabet size plus v. -/
theorem address_read (c : Fin C) (v : Fin g) (j : Fin digits)
    (room : (baseN c)+j.val*g+v.val < 2^w) :
    args (.inl (some (.inr (c,v,j))))=(baseN c)+j.val*g+v.val := by
  simpa only [operand,frame,Frame.select_eval,transpose,SignedFields.frame_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_some] using
    FinalReports.address_value N cell _ sid edges ports F physical sizeFit c j v room

include physical sizeFit in
/-- Every one-copy source pointer is the actual private-placement address
in its retained host's receiving arena. -/
theorem pointer_read (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val) (hd : desc < 2^w)
    (room : ∀ c : Fin C, (∑ i : Fin entries, if cell (host i)=c then desc else 0) < 2^w)
    (i : Fin entries) (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w) :
    args (pointerField g digits i)=arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  simpa only [operand,frame,Frame.select_eval,pointerField,transpose] using
    SignedFields.pointer_read F boxes entry arena stride gap desc digits g N cell state sid edges ports x physical sizeFit
      host hosts old owners hd room i limit

variable {cap h t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V)
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (sx : Pins R B h → Bool) (ly : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => History.directory S L boxes sh lh (priv g digits) (rep g digits) args sx ly cells off box

private theorem countPins_major {g digits : ℕ} (get : Spare.Field C g digits (Fin entries) → ℕ) (c : Fin C)
    (base : ℕ) (atBit : ∀ (v : Fin g) (j : Fin digits), get (.inl (some (.inr (c,v,j))))=base+j.val*g+v.val) :
    (countPins (g:=g) (digits:=digits) c).map (List.map fun p => get (.inl (some p)))=Reports.fields base g digits := by
  simp only [countPins,Reports.fields,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext v
  apply congrArg List.ofFn
  funext j
  have h := atBit v j
  simpa [Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

private theorem address_fit {base digits g bound : ℕ} (room : base+digits*g ≤ bound) (j : Fin digits) (v : Fin g) :
    base+j.val*g+v.val < bound := by
  have before := Nat.mul_le_mul_right g (show j.val+1 ≤ digits from j.isLt)
  rw [Nat.add_mul,Nat.one_mul] at before
  have pos := v.isLt
  omega

private theorem directory_from_fields (get : Spare.Field C g digits (Fin entries) → ℕ) (c : Fin C) (work base : ℕ)
    (privateWord : get ((priv g digits) c.castSucc)=work)
    (bits : ∀ (v : Fin g) (j : Fin digits), get (.inl (some (.inr (c,v,j))))=base+j.val*g+v.val) :
    let D := History.directory S L boxes sh lh (priv g digits) (rep g digits) get sx ly cells off box
    D.privateWires c.castSucc=work ∧ D.reports c.castSucc=Reports.fields base g digits := by
  intro D
  have given := Spare.directory_real (C:=C) (g:=g) (digits:=digits) (E:=Fin entries) S L boxes sh lh sx ly cells off box get c
  simp only [priv,Spare.priv,Fin.lastCases_castSucc] at privateWord
  exact ⟨given.1.trans privateWord,given.2.trans (countPins_major get c base bits)⟩

include physical sizeFit in
/-- Private width and bit-major report words in the real physical cell entry. -/
theorem directory_real (c : Fin C) (room : (baseN c)+digits*g ≤ 2^w) :
    (G₀).privateWires c.castSucc= (privateN c) ∧ (G₀).reports c.castSucc=Reports.fields (baseN c) g digits := by
  exact directory_from_fields boxes g digits S L sh lh sx ly cells off box args c (privateN c) (baseN c)
    (private_read F boxes entry arena stride gap desc g digits N cell state sid edges ports physical sizeFit c)
    (fun v j => address_read F boxes entry arena stride gap desc g digits N cell state sid edges ports physical sizeFit c v j
      (address_fit room j v))

/-- Native directory fields of the inactive sentinel. -/
theorem directory_hole :
    (G₀).privateWires (Fin.last C)=0 ∧ (G₀).reports (Fin.last C)=[] := by
  obtain ⟨size,empty⟩ := Spare.directory_spare S L boxes sh lh sx ly cells off box args
  refine ⟨size.trans ?_,empty⟩
  simp only [operand,frame,Frame.select_eval,transpose,SignedFields.frame_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_none,zero_value]

/-- The exact sparse source volume, charging the opaque slot words, the
real cells' count addresses and one empty directory entry. -/
theorem sourceVolume_eq :
    History.sourceVolume S L boxes (rep (C:=C) (entries:=entries) g digits)=
      1+a+C+S.rows.length+History.tagWords S+L.rows.length+History.tagWords L+
      (C+C*g*digits+1+entries)+(∑ i, (boxes i).length)+(∑ i, (SiteWords.boxWords (boxes i)).length)+
      (C*(1+g*(1+digits))+1) := by
  simpa only [rep,Fintype.card_fin] using
    (Spare.sourceVolume_eq (C:=C) (g:=g) (digits:=digits) (E:=Fin entries) S L boxes)

end CellPacketGeometry.History.Native.FiniteFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCellKey.lean
section

/-! # Actual cell bank addresses under an injective public numbering -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged.CellKey

open Crossing Packing Packing.Inherited Packing.CellAddresses
open private endRow from OAI.Computability.BorderVNP.DiagonalPostInputMap
open private offset from OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
open private start_congr from OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
open scoped Classical

variable {D s m np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (code : C ↪ ℕ) (c : C)
local notation3 "key" => fun v => code (cell v)

private def inside : N.InsideEdge key (code c) ≃ N.InsideEdge cell c :=
  Equiv.subtypeEquivRight fun _ => by simp only [code.injective.eq_iff]

private def boundary : Boundary N key (code c) ≃ Boundary N cell c where
  toFun e := ⟨⟨e.val.val,fun h => e.val.property (congrArg code h)⟩,
    e.property.imp (fun h => code.injective h) (fun h => code.injective h)⟩
  invFun e := ⟨⟨e.val.val,fun h => e.val.property (code.injective h)⟩,
    e.property.imp (congrArg code) (congrArg code)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def supplied : Supplied N key (code c) ≃ Supplied N cell c :=
  Equiv.sumCongr (boundary N cell code c) (Equiv.subtypeEquivRight fun _ => code.injective.eq_iff)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : N.Site → Site)
local notation3 "size" => fun u => (state u).size

omit [Fintype P] in
private theorem supplied_number (t : Supplied N key (code c)) :
    suppliedRow N key (code c) edgeID portID t = suppliedRow N cell c edgeID portID (supplied N cell code c t) := by
  rcases t with e | p
  · have ends : endRow N key (code c) edgeID e = endRow N cell c edgeID (boundary N cell code c e) := by
      simp only [endRow,Function.Embedding.coeFn_mk,boundary,Equiv.coe_fn_mk,code.injective.eq_iff]
      by_cases h : cell (N.src e.val.val) = c <;> simp [h]
    exact congrArg (fun z : Fin m ⊕ Fin m => ((finSumFinEquiv (Sum.inl (finSumFinEquiv z) :
      Fin (m+m) ⊕ Fin np)) : ℕ)) ends
  · rfl

omit [Fintype P] in
private theorem supplied_start (i : Fintype (Supplied N key (code c))) (j : Fintype (Supplied N cell c))
    (t : Supplied N key (code c)) :
    @CellSlabs.start _ i (suppliedRow N key (code c) edgeID portID) (suppliedWidth N key (code c)) t =
      @CellSlabs.start _ j (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (supplied N cell code c t) :=
  @start_congr _ _ i j (supplied N cell code c) _ _ _ _ (supplied_number N cell code c edgeID portID)
    (fun z => by cases z <;> rfl) t

/-- Numeric private and supplied bank sizes are independent of the injective cell name. -/
theorem bankSizes : guessedSize N key (code c)=guessedSize N cell c ∧ siteSize N key (code c) size=siteSize N cell c size ∧
    suppliedSize N key (code c)=suppliedSize N cell c := by
  refine ⟨?_,?_,?_⟩
  · unfold guessedSize
    convert! Fintype.sum_equiv (inside N cell code c) (fun e => N.width e.val) (fun e => N.width e.val)
      (fun _ => rfl) using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let eqv : {v : N.Site // key v=code c} ≃ {v : N.Site // cell v=c} :=
      Equiv.subtypeEquivRight fun _ => code.injective.eq_iff
    unfold siteSize
    convert! Fintype.sum_equiv eqv (fun v => (state v.val).size) (fun v => (state v.val).size) (fun _ => rfl)
      using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · unfold suppliedSize
    convert! Fintype.sum_equiv (supplied N cell code c) (suppliedWidth N key (code c)) (suppliedWidth N cell c)
      (fun z => by cases z <;> rfl) using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

/-- First address of the supplied bank after internal wires and site slabs. -/
theorem external : externalBase N key (code c) size = externalBase N cell c size := by
  obtain ⟨g,s,_⟩ := bankSizes N cell code c state
  exact congrArg₂ Nat.add g s

/-- First address of a selected site slab after an injective renaming. -/
theorem site (v : {v : N.Site // cell v = c}) :
    siteBase N key (code c) siteID size ⟨v.val,congrArg code v.property⟩ = siteBase N cell c siteID size v := by
  let eqv : {v : N.Site // (code (cell v)) = (code c)} ≃ {v : N.Site // cell v = c} :=
    Equiv.subtypeEquivRight fun _ => code.injective.eq_iff
  apply congrArg₂ Nat.add (bankSizes N cell code c state).1
  apply @start_congr _ _ _ _ eqv <;> intro _ <;> rfl

private theorem wire (v : {v : N.Site // cell v = c}) (e : Incident N v.val) :
    wireBase N key (code c) edgeID portID size ⟨v.val,congrArg code v.property⟩ e =
      wireBase N cell c edgeID portID size v e := by
  by_cases h : cell (N.src e.val) = cell (N.dst e.val)
  · simp only [wireBase,h,dite_true]
    apply @start_congr _ _ _ _ (inside N cell code c) <;> intro _ <;> rfl
  · have hn : code (cell (N.src e.val)) ≠ code (cell (N.dst e.val)) := fun H => h (code.injective H)
    simp only [wireBase,h,hn,dite_false]
    apply congrArg₂ Nat.add (external N cell code c state)
    apply supplied_start N cell code c edgeID portID

private theorem port (v : {v : N.Site // cell v = c}) (p : Attached N v.val) :
    portBase N key (code c) edgeID portID size ⟨v.val,congrArg code v.property⟩ p =
      portBase N cell c edgeID portID size v p := by
  apply congrArg₂ Nat.add (external N cell code c state)
  apply supplied_start N cell code c edgeID portID

/-- The natural-labelled private cell binding and the finite-labelled physical emitter have
the same entire record list, including empty incidences and both classes of cable endpoints. -/
theorem binding_key (v : N.Site) :
    Placement.ties N key (code (cell v)) siteID edgeID portID state ⟨v,rfl⟩ =
      Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩ := by
  unfold Placement.ties
  apply List.map_congr_left
  intro r _
  have hs := site N cell code (cell v) siteID state ⟨v,rfl⟩
  rcases r with e | p
  · have hw := wire N cell code (cell v) edgeID portID state ⟨v,rfl⟩ e
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inl,hs,hw]
  · have hp := port N cell code (cell v) edgeID portID state ⟨v,rfl⟩ p
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inr,hs,hp]

end FiniteEvaluator.Merged.CellKey

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryFeeds.lean
section

/-! # Joining the genuine public tapes and terminal geometric field programs once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork Crossing LiveWords CellSparse Packet
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

/-- The common public source buffer before the site-owner lookup and three stable sorts. -/
abbrev Bundle (R B U V E : Type) (a d t k w : ℕ) :=
  Pins R B d ⊕ (Pins U V t ⊕ ((Fin a × Column k w) ⊕ ((E × Fin w) ⊕ Bool)))

/-- Direct physical pin selection for the joined upstream buffers. -/
def access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w where
  history := Sum.inl
  binding z := .inr (.inl z)
  table s col := .inr (.inr (.inl (s,col)))
  field e := .inr (.inr (.inr (.inl e)))
  valid := .inr (.inr (.inr (.inr true)))
  zero := .inr (.inr (.inr (.inr false)))

/-- Actual producers, all on the same terminal branch. Their finite row and
field layouts remain fixed before this branch is evaluated. -/
structure Feeds (σ R B U V E : Type) [Fintype σ] [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E]
    (a d t k w : ℕ) where
  /-- The chronological site-program producer after public sewing. -/
  history : Frame σ (Pins R B d)
  /-- The absolute terminal wire and port binding producer. -/
  binding : Frame σ (Pins U V t)
  /-- The public cell and two relocation prefixes for each site. -/
  table : Frame σ (Fin a × Column k w)
  /-- The upstream report, pointer, and private-size field producer. -/
  field : Frame σ (E × Fin w)
  /-- The upstream validity bit, shared with the final geometry output. -/
  valid : σ

variable (F : Feeds σ R B U V E a d t k w)

private def flag (good : σ) (b : Bool) : Expr σ := if b then .input good else .const false

/-- Evaluate all the actual producers, retaining one shared constant false for
leading zeroes and unused operands. This is composed outside the two source consumers. -/
noncomputable def Feeds.frame : Frame σ (Bundle R B U V E a d t k w) :=
  parallelFrame F.history (parallelFrame F.binding (parallelFrame F.table (parallelFrame F.field
    ((Frame.initial (id : σ → σ)).step (flag F.valid)))))

theorem Feeds.frame_size : F.frame.size ≤ F.history.size+F.binding.size+F.table.size+F.field.size+2 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (flag F.valid) 1
    (fun b => by cases b <;> simp [flag,StatementCircuit.Expr.size])
  simp only [Frame.initial_size,Fintype.card_bool,mul_one,zero_add] at h
  simp only [Feeds.frame,parallelFrame_size]
  omega

local notation3 "A₀" => (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)

theorem Feeds.history_read (x : σ → Bool) : F.frame.eval x ∘ (A₀).history = F.history.eval x := by
  funext j; simp [Feeds.frame,access]

theorem Feeds.binding_read (x : σ → Bool) : F.frame.eval x ∘ (A₀).binding = F.binding.eval x := by
  funext j; simp [Feeds.frame,access]

theorem Feeds.table_read (x : σ → Bool) (s : Fin a) (col : Column k w) :
    F.frame.eval x ((A₀).table s col) = F.table.eval x (s,col) := by simp [Feeds.frame,access]

theorem Feeds.field_read (x : σ → Bool) (e : E × Fin w) : F.frame.eval x ((A₀).field e) = F.field.eval x e := by
  simp [Feeds.frame,access]

theorem Feeds.valid_read (x : σ → Bool) : F.frame.eval x (A₀).valid = x F.valid := by
  simp [Feeds.frame,access,flag,StatementCircuit.Expr.eval]

theorem Feeds.zero_read (x : σ → Bool) : F.frame.eval x (A₀).zero = false := by
  simp [Feeds.frame,access,flag,StatementCircuit.Expr.eval]

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)
local notation3 "T₀" => template S L boxes sh lh priv rep
variable (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)

/-- The complete terminal packet output circuit. The two source consumers use
the same retained history, binding, field and cell-prefix buffers. -/
noncomputable def Feeds.ordered : Frame σ (GeometryFrameEncoding.Outputs
    (Total (T₀).publicDepth (T₀).chunkDepth) w) := by
  let up := source (cap := cap) S L A₀ hd ht room croom hs hl
  let keys := anchors S L A₀ hd ht room
  let outer := Template.orderedFrame (template S L boxes sh lh priv rep) up keys base pointer pad dest H
  exact Frame.subst outer F.frame

/-- Numerical cost from actual generating frames and true native lookup/roster
dimensions. The common earlier terminal frame may be substituted once after
joining this output to the cable and routing output columns. -/
theorem Feeds.ordered_size (W : ℕ) (wk : k≤W) (ww : w≤W) (wq : q≤W)
    (wp : (T₀).publicDepth≤W) (wd : (T₀).chunkDepth≤W) (wb : (T₀).recordDepth≤W)
    (wh : Nat.clog 2 ((roster a S L).length+(C+1))≤W) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).size ≤
      F.history.size+F.binding.size+F.table.size+F.field.size+2+
        siteCost a (roster a S L).length q k w + (roster a S L).length*q*8 +
        16000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have baseCost := frame_size_le_source S L boxes sh lh priv rep
    (source S L A₀ hd ht room croom hs hl) (anchors S L A₀ hd ht room) base pointer pad dest H W wk ww wq wp wd wb wh
  have us := source_size (cap := cap) S L A₀ hd ht room croom hs hl
  have ak := anchors_size S L A₀ hd ht room
  have pre := F.frame_size
  simp only [Feeds.ordered,Frame.subst_size]
  omega

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryOrderedBuffer.lean
section

/-! # Site-major typed buffers in a combined native geometry output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding
open private field from OAI.Computability.BorderVNP.CellPacketGeometryArrays

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}
variable (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) (anchors : Frame σ (Fin s × Fin q))
variable (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (pad : s<2^q) (dest H : ℕ) (x : σ → Bool)
variable (owner : Fin s → Fin C) (anchor : Fin s → Fin s) (linked : ∀ i, owner (anchor i)=owner i)

private noncomputable abbrev runtimeArgs (e : E) := value fun j : Fin w => up.eval x (.inl (.inr (.inl (e,j))))
private noncomputable abbrev runtimeFields (i : Fin s) (e : I) := value fun j : Fin w => up.eval x (.inr (i,e,j))
private noncomputable abbrev branchDirectory := (T.directory owner (runtimeArgs up x) (runtimeFields up x)).regroup anchor

local notation3 "g₀" => up.eval x
local notation3 "args₀" => fun (e : E) => value fun (j : Fin w) => (g₀) (.inl (.inr (.inl (e,j))))
local notation3 "fields₀" => fun (i : Fin s) (e : I) => value fun (j : Fin w) => (g₀) (.inr (i,e,j))
local notation3 "D₀" => T.directory owner (args₀) (fields₀)
local notation3 "G₀" => (D₀).regroup anchor
local notation3 "sorted₀" => T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad

include linked in
private theorem wordExtent : T.atoms.length=(G₀).words.length :=
  (((D₀).regroup_wordCapacity anchor rfl linked).trans (T.wordCapacity owner (args₀) (fields₀))).symm

private theorem chunkExtent : T.chunkLabels.length=((G₀).referenceRows pin).length := by
  simpa only [List.length_map] using congrArg List.length
    ((T.chunkLabels_eval owner (args₀) (fields₀) pin).trans ((D₀).regroup_owners anchor pin).symm)

variable (wide : 2^T.recordDepth ≤ 2^(w+k)) (keysFit : C<2^k)
variable (actual : ∀ i : Fin s, value (fun j : Fin q => anchors.eval x (i,j))=(anchor i).val)
variable (keys : ∀ i : Fin s, value (fun j : Fin k => up.eval x (.inl (.inl (i,j))))=(owner i).val)
variable (boxFit : ∀ c : Fin C, ((branchDirectory T up x owner anchor).cellBoxes c).length<2^w)
variable (rowFit : ∀ c : Fin C, ((branchDirectory T up x owner anchor).cellRecords c).length<2^w)
variable (fits : ∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (runtimeFields up x z.1))
variable (lit : ∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2=.literal n → n<2^w)

include linked wide keysFit actual keys boxFit rowFit fits lit in
private theorem ordered_inputs :
    (∀ i : Fin T.atoms.length, ((G₀).words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (SiteSort.pair ((sorted₀).eval x) i)) ∧
    (∀ i : Fin T.chunkLabels.length, value (fun j => (sorted₀).eval x (.inr (.inl (i,j)))) =
      (((G₀).referenceRows pin).get (i.cast (chunkExtent T up pin x owner anchor))).1.val) ∧
    (fun e => value fun j => (sorted₀).eval x (.inr (.inr (.inl (e,j))))) = T.arguments (args₀) (fields₀) ∧
    (sorted₀).eval x (.inr (.inr (.inr ()))) = (g₀) (.inl (.inr (.inr ()))) := by
  have rows (c : Fin C) := ((D₀).regroup_counts anchor rfl linked c).symm.trans_lt (rowFit c)
  obtain ⟨_,labels,argsOk,ok⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    x owner keys keysFit boxFit rows fits lit
  obtain ⟨words,rest⟩ := T.orderedPins_values up anchors baseOwner T.sort_rooms.2.2 pad wide x owner anchor linked
    actual keys keysFit boxFit rows fits lit
  refine ⟨words,?_,funext (fun e => (congrArg value (funext fun j => rest (.inr (.inl (e,j))))).trans (argsOk e)),
    (rest _).trans ok⟩
  intro i
  have h := congrArg (fun ys : List (Fin C) => ys[i.val]?)
    ((T.chunkLabels_eval owner (args₀) (fields₀) pin).trans ((D₀).regroup_owners anchor pin).symm)
  have bound : i.val < ((G₀).referenceRows pin).length := (i.cast (chunkExtent T up pin x owner anchor)).isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,
    Option.map_some,Option.some.injEq] at h
  exact (congrArg value (funext fun j => rest (.inl (i,j)))).trans ((labels i).trans (congrArg Fin.val h))

include linked wide keysFit actual keys boxFit rowFit fits lit in
/-- The validity output of the site-major frame is the validity bit of the real
upstream geometry. It is available even before its word banks are emitted. -/
theorem Template.ordered_valid :
    (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inr ()) = (g₀) (.inl (.inr (.inr ()))) := by
  have h := (ordered_inputs T up anchors baseOwner pin pad x owner anchor linked wide keysFit actual keys
    boxFit rowFit fits lit).2.2.2
  unfold Template.orderedFrame
  rw [joint_valid]
  exact (Frame.step_eval ..).trans h

include linked wide keysFit actual keys boxFit rowFit fits lit in
/-- A combined native emitter which publishes every word of this one Boolean
frame at the stated addresses supplies the genuine typed site-major buffers,
with the canonical three sort depths of the template. -/
theorem Template.ordered_buffers (sourceFit : dest+2^T.publicDepth<2^w) (hd : 2^T.chunkDepth≤2^w)
    (header : H<2^w) (one : 1<2^w) (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val) =
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^T.publicDepth)), Schema.Buffers (G₀)
      (wordExtent T up x owner anchor linked ▸ T.sort_rooms.1) (chunkExtent T up pin x owner anchor ▸ T.sort_rooms.2.1)
      dest H (fun i => (((G₀).referenceRows pin).get i).2) (fun i => (((G₀).referenceRows pin).get i).1)
      (T.arguments (args₀) (fields₀)) mem π := by
  obtain ⟨words,ids,argsEq,_⟩ := ordered_inputs T up anchors baseOwner pin pad x owner anchor linked wide keysFit
    actual keys boxFit rowFit fits lit
  obtain ⟨π,buf⟩ := Schema.fixed_buffers_of_output T.sort_rooms.1 T.sort_rooms.2.1 dest H
    (T.reference baseOwner pin) (sorted₀) x keysFit sourceFit hd header one (G₀) pin
    (wordExtent T up x owner anchor linked) (chunkExtent T up pin x owner anchor)
    (T.fixedReference_regroup baseOwner owner pin (args₀) (fields₀) anchor linked) words ids mem output
  exact ⟨π,argsEq ▸ buf⟩

end CellPacketGeometry.LiveWords

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork LiveWords CellSparse Packet GeometryFrameEncoding

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

/-- Read any published word bit or the validity bit of the ordered packet bank
from the true retained feed frame of the single native emitter. -/
theorem Feeds.ordered_eval (F : Feeds σ R B U V E a d t k w)
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
    (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
    (pad : (roster a S L).length<2^q) (dest H : ℕ) (x : σ → Bool) (z) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).eval x z =
    ((template S L boxes sh lh priv rep).orderedFrame
      (source (cap := cap) S L access hd ht room croom hs hl) (anchors S L access hd ht room)
      base pointer pad dest H).eval (F.frame.eval x) z :=
  Frame.subst_eval ..

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryBus.lean
section

/-! # Reading the emitted packet source fields from genuine retained site programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork ParseBatchSort CellSparse LiveWords

variable {a C cap k w d t q : ℕ} {R B U V E σ A : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable (siteID : A ↪ Fin a) (state : A → Site) (binding : A → List Record)
variable (historic : S.Image (F.history.eval x) (siteID.trans Fin.valEmbedding) state)
variable (final : L.Section (F.binding.eval x) (siteID.trans Fin.valEmbedding) binding)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)
local notation3 "A₀" => (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
local notation3 "up₀" => source (cap := cap) S L A₀ hd ht room croom hs hl
local notation3 "site₀" => anchor S L (F.history.eval x) (F.binding.eval x)
local notation3 "cells₀" => cellOf S L (F.history.eval x) (F.binding.eval x) cells

/-- Public operand numerals from the genuine source-field producer. -/
noncomputable def Feeds.arguments (e : E) : ℕ := value (fun j => F.field.eval x (e,j))

include historic final in
/-- All raw numerical pins required by the native ordered geometry come from
the four actual feed frames, with the two historical owner-range guarantees
derived from the installed per-site programs. -/
theorem Feeds.bus (tc : ∀ i, value (fun j => F.table.eval x (i,.inl j))=(cells i).val)
    (ts : ∀ i b, value (fun j => F.table.eval x (i,.inr (b,j)))=(if b then box else off) i) :
    (∀ i, value (fun j => (anchors S L A₀ hd ht room).eval (F.frame.eval x) (i,j)) = (site₀ i).val) ∧
    (∀ i, value (fun j => (up₀).eval (F.frame.eval x) (.inl (.inl (i,j)))) = (cells₀ i).val) ∧
    (fun (e : E) => value (fun j => (up₀).eval (F.frame.eval x) (.inl (.inr (.inl (e,j)))))) = F.arguments x ∧
    (fun (i : Fin (roster a S L).length) (g : Field cap) => value (fun j => (up₀).eval (F.frame.eval x) (.inr (i,g,j)))) =
      fun i => scalarArgs S L (F.history.eval x) (F.binding.eval x) off box ((roster a S L).get i) := by
  have old (r : R) (hr : r∈S.rows) (active : F.frame.eval x ((A₀).history (.inl (r,.inl ()))) = true) :
      owner (F.frame.eval x ∘ (A₀).history) r < a := by
    rw [F.history_read]
    have yes := (congrFun (F.history_read x) (.inl (r,.inl ()))).symm.trans active
    obtain ⟨v,hit⟩ := historic.owners r hr yes
    rw [hit]
    exact (siteID v).isLt
  have last (r : U) (hr : r∈L.rows) (active : F.frame.eval x ((A₀).binding (.inl (r,.inl ()))) = true) :
      owner (F.frame.eval x ∘ (A₀).binding) r < a := by
    rw [F.binding_read]
    have yes := (congrFun (F.binding_read x) (.inl (r,.inl ()))).symm.trans active
    obtain ⟨v,hit⟩ := final.owners r hr yes
    rw [hit]
    exact (siteID v).isLt
  refine ⟨fun i => ?_,fun i => ?_,?_,?_⟩
  · simpa only [F.history_read,F.binding_read] using
      anchors_value S L A₀ hd ht room (F.frame.eval x) old last i
  · have cellsRead s : value (fun j => F.frame.eval x ((A₀).table s (.inl j))) = (cells s).val := by
      simpa only [F.table_read] using tc s
    simpa only [F.history_read,F.binding_read] using source_cell (cap := cap) S L A₀ hd ht room croom hs hl
      (F.frame.eval x) cells old last cellsRead i
  · funext e
    simp only [source_field,F.field_read,Feeds.arguments]
  · funext i g
    have starts s b : value (fun j => F.frame.eval x ((A₀).table s (.inr (b,j)))) = (if b then box else off) s := by
      simpa only [F.table_read] using ts s b
    simpa only [F.history_read,F.binding_read] using source_scalar S L A₀ hd ht room croom hs hl (F.frame.eval x)
      off box old last (F.zero_read x) starts i g

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
