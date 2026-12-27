-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.PackedRetainedFields
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec

-- OAI/Computability/BorderVNP/DiagonalJointPositiveProgram.lean
section

/-! # Joint weighted preparations of the real positive signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

open scoped BigOperators Classical

variable {dim box lanes selectors symbols w : ℕ} (id : TableEntry dim box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n : ℕ)

/-- Concrete returning state after the packet boot on a team of the
positive branch, with the private-call and total budgets on that state. -/
structure PositiveTeam (w : ℕ) where
  /-- Public word registers fixed in the genuine processor header. -/
  pub : Arg → Word w
  /-- The fixed private routine table; slot zero executes the cell generator. -/
  routines : TeamOpcode.Macros w 8
  /-- Post-boot register file and the physically initialized shared memory. -/
  bank : Bank w
  /-- Shared memory at entry to the positive branch. -/
  memory : Memory w
  /-- Number of independent substituted bits on this team (zero off the lead team). -/
  guessWidth : ℕ
  /-- All and only genuine returns from the signed machine's pin preparation. -/
  pins : (Fin guessWidth → Bool) ≃ Pins.Return pub (install gen n routines) bank memory
  /-- Ticks already charged by the actual startup. -/
  used : ℕ
  /-- Initial native cutoff from the physical packet. -/
  limit : ℕ
  /-- Native burst allowance. -/
  burst : ℕ
  /-- Room for each actual bounded cell burst. -/
  burstFit : TeamScales.width n (1/2) ≤ burst
  /-- Addressability of the native cell-dispatch prefix. -/
  frameFit : (pub 0).val+15 < 2^w
  /-- Directory extent for every returning preparation. -/
  room : ∀ b (p : SignedPreps id pub routines gen n bank memory pins b),
    let f := Frame.ofMemory pub p.val.2.2
    f.base+3*f.count ≤ 2^w
  /-- Physically addressed sparse cell inputs and their genuine generator receipts. -/
  cells : ∀ b (p : SignedPreps id pub routines gen n bank memory pins b),
    GeneratedCells gen n pub p.val.2.2
  /-- Bounds for the actual preparation, private calls, deterministic tally and residue reader. -/
  window : SignedStageWindow id pub routines gen n bank memory pins used limit

namespace PositiveTeam

variable {id gen n} (S : PositiveTeam id gen n w)

/-- The substituted local pin guess and actual physical preparation return. -/
abbrev Prefix := Σ b : Fin S.guessWidth → Bool,
  SignedPreps id S.pub S.routines gen n S.bank S.memory S.pins b

/-- Finiteness follows from the charged public-stage runs, also on rejected
continuations, so the sum retains the whole true prefix domain. -/
noncomputable instance prefixFinite : Fintype S.Prefix := by
  letI (b : Fin S.guessWidth → Bool) := @Fintype.ofFinite _ (S.window.preparationFinite id S.pub S.routines
    gen n S.bank S.memory S.pins b)
  unfold Prefix
  infer_instance

/-- Memory produced by this actual prefix, including its materialized cell directory. -/
abbrev postMemory (p : S.Prefix) := p.2.val.2.2

/-- Genuine sparse private input contract for that preparation's own frame. -/
noncomputable abbrev generated (p : S.Prefix) := S.cells p.1 p.2

/-- Signed contribution of the exact native events preceding the private call. -/
def prefixWeight (p : S.Prefix) := pathWeight p.2.val.1

private theorem native_positive (c : Code) (native : c.nativeOnly = true) : c.positive = true := by
  induction c <;> simp_all [Code.nativeOnly,Code.positive,Bool.and_eq_true]

/-- The true preparation uses only ordinary bit choices and unsigned RAM
operations, so its entire chronological prefix contributes one. -/
theorem prefixWeight_one (p : S.Prefix) : S.prefixWeight p = 1 := by
  apply List.prod_eq_one
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  change TeamRAM.Sign.value a.sign = 1
  rw [(p.2.property.positive (native_positive _ (signedPrepare_nativeOnly id))) a ha]
  rfl

/-- Actual deterministic subtotal check followed by the lead-team matrix
entry count, or the other team's unit check. -/
noncomputable def readerWeight (p : S.Prefix) :=
  let mac := install gen n S.routines
  tallyValue S.pub mac (cellBank S.pub mac p.2.val.2.1 p.2.val.2.2) p.2.val.2.2
    signedOccurrences signedOccurrences_deterministic

/-- The bounded positive body factors through its actual local prefix,
independent owned cell calls and deterministic subtotal continuation. -/
theorem local_sum (hn : 1 ≤ n) :
    boundedValue (signedBody id) S.pub (install gen n S.routines) S.bank S.memory
      (S.limit-S.used) S.burst (n^25) =
      ∑ p : S.Prefix, S.prefixWeight p * ((S.generated p).product * S.readerWeight p) := by
  let (b : Fin S.guessWidth → Bool) := @Fintype.ofFinite _ (S.window.preparationFinite id S.pub S.routines
    gen n S.bank S.memory S.pins b)
  have source := signedBody_bounded_product id S.pub S.routines gen n S.bank S.memory S.pins S.window hn S.burst
    S.burstFit S.frameFit S.room S.cells
  refine source.trans ?_
  exact (Fintype.sum_sigma (fun p : S.Prefix => S.prefixWeight p * ((S.generated p).product * S.readerWeight p))).symm

end PositiveTeam

/-- Complete product on all agreeing positive-branch teams. The remaining
indices are true joint native prefixes and one independently guessed private
bit vector per actually owned cell. -/
theorem joint_positive_program {teams : ℕ} (hn : 1 ≤ n) (S : Fin teams → PositiveTeam id gen n w)
    (joint : ∀ a : (u : Fin teams) → (S u).Prefix,
      JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a) :
    (∏ u, boundedValue (signedBody id) (S u).pub (install gen n (S u).routines)
      (S u).bank (S u).memory ((S u).limit-(S u).used) (S u).burst (n^25)) =
      ∑ a : (u : Fin teams) → (S u).Prefix, ∑ z : (joint a).Private,
        (∏ u, (S u).prefixWeight (a u)) * (joint a).privateWeight z * (∏ u, (S u).readerWeight (a u)) := by
  refine (Finset.prod_congr rfl fun u _ => (S u).local_sum hn).trans ?_
  exact joint_private_sum (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated)
    (fun u => (S u).prefixWeight) (fun u => (S u).readerWeight) joint

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointAcceptedTerms.lean
section

/-! # Accepting preparation and tally fibers of the genuine positive body -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped BigOperators Classical

variable {dim box lanes selectors symbols w teams n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : Fin teams → PositiveTeam id gen n w)

/-- Whether the actual deterministic tally checks return on the prepared cell bank.
This condition precedes any lead-team field computation. -/
def PositiveTeam.tallyReturns (T : PositiveTeam id gen n w) (p : T.Prefix) : Prop :=
  Nonempty (Returns (finishExpansion signedOccurrences) T.pub (install gen n T.routines)
    (cellBank T.pub (install gen n T.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2)

/-- A rejected native tally has no continuation weight. -/
theorem PositiveTeam.readerWeight_reject (T : PositiveTeam id gen n w) (p : T.Prefix)
    (bad : ¬ T.tallyReturns p) : T.readerWeight p = 0 := by
  let mac := install gen n T.routines
  let bank := cellBank T.pub mac p.2.val.2.1 p.2.val.2.2
  let : IsEmpty (Returns (finishExpansion signedOccurrences) T.pub mac bank p.2.val.2.2) :=
    not_nonempty_iff.mp bad
  unfold PositiveTeam.readerWeight tallyValue
  exact Finset.sum_eq_zero fun x _ => isEmptyElim x

variable (joint : ∀ a : (u : Fin teams) → (S u).Prefix,
    JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a)

/-- A joint preparation and all physical private cell bits. Each prefix
already contains its actual local pin guess. -/
abbrev PositiveAssignment := (a : (u : Fin teams) → (S u).Prefix) × (joint a).Private

/-- The physical cell validations and each team's own completed native
subtotal checks are exactly the predicates defining this finite fiber. -/
def positivePass (a : PositiveAssignment S joint) : Prop :=
  (joint a.1).privateWeight a.2 ≠ 0 ∧ ∀ u, (S u).tallyReturns (a.1 u)

/-- The remaining local cell sign times the actual native residue continuation
on all teams. No reduction of the field value is needed to define acceptance. -/
noncomputable def positiveWeight (a : PositiveAssignment S joint) : ℤ :=
  (joint a.1).privateWeight a.2 * ∏ u, (S u).readerWeight (a.1 u)

/-- The product of the bounded, agreeing evaluation bodies is the sum on
true passing native preparations and private cells. Real zero-valued residue
entries remain in the fiber. -/
theorem joint_accepted_sum (hn : 1 ≤ n) :
    (∏ u, boundedValue (signedBody id) (S u).pub (install gen n (S u).routines)
      (S u).bank (S u).memory ((S u).limit-(S u).used) (S u).burst (n^25)) =
      ∑ a : {a : PositiveAssignment S joint // positivePass S joint a}, positiveWeight S joint a.val := by
  refine (joint_positive_program id gen n hn S joint).trans ?_
  simp only [PositiveTeam.prefixWeight_one,Finset.prod_const_one,one_mul]
  refine (Fintype.sum_sigma (fun a : PositiveAssignment S joint => positiveWeight S joint a)).symm.trans ?_
  have no (a : {a : PositiveAssignment S joint // ¬ positivePass S joint a}) :
      positiveWeight S joint a.val = 0 := by
    by_cases z : (joint a.val.1).privateWeight a.val.2 = 0
    · exact mul_eq_zero_of_left z _
    · have failure : ¬ ∀ u, (S u).tallyReturns (a.val.1 u) := fun h => a.property ⟨z,h⟩
      obtain ⟨u,hu⟩ := not_forall.mp failure
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ u) ((S u).readerWeight_reject _ hu))
  have h := Fintype.sum_subtype_add_sum_subtype (positivePass S joint) (positiveWeight S joint)
  simpa only [no,Finset.sum_const_zero,add_zero] using h.symm

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJoinedPrivateBank.lean
section

/-! # The private bits and checked observations of the physically owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.JoinedCells

open VPVNP.BurstRAM TeamContraction CellDispatch CellMacro.Generator CellSparse
open scoped BigOperators Classical

variable {teams w n : ℕ} {gen : Fragment IO} {Prefix : Fin teams → Type}
    {pub : Fin teams → Arg → Word w} {mem : ∀ u, Prefix u → Memory w}
    {rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem rows pre)

/-- Identify the private bits of every issued native call with the actual
flat bank at the corresponding cell. The width includes both its internal
cables and the staged site words. -/
def bankEquiv {Cell : Type} (number : J.Cell ≃ Cell) (size : Cell → ℕ)
    (width : ∀ c, (J.cells c).privateWires = size (number c)) :
    J.Private ≃ ((c : Cell) → Fin (size c) → Bool) :=
  Equiv.piCongr number fun c => Equiv.arrowCongr (finCongr (width c)) (Equiv.refl Bool)

/-- Reading a transported bank digit gives the corresponding literal
private choice at its true cell and offset. -/
theorem bankEquiv_read {Cell : Type} (number : J.Cell ≃ Cell) (size : Cell → ℕ)
    (width : ∀ c, (J.cells c).privateWires = size (number c))
    (z : J.Private) (c : J.Cell) (i : Fin (J.cells c).privateWires) :
    J.bankEquiv number size width z (number c) (Fin.cast (width c) i) = z c i := by
  rw [bankEquiv,Equiv.piCongr_apply_apply]
  rfl

/-- The addressed physical word sequence presented to one signed sparse
checker, including the guessed private bank followed by the delivered
external data and its reported subtotals. -/
def bankAt (z : J.Private) (c : J.Cell) : ℕ → Bool :=
  lookup (List.ofFn (z c) ++ (J.cells c).external)

/-- Joint passing is exactly one successful guarded observation list
and truthful report for each actual cell. -/
theorem privateWeight_ne_zero_iff (free : ∀ c, (J.cells c).directory.SignFree) (z : J.Private) :
    J.privateWeight z ≠ 0 ↔ ∀ c, ∃ os, (J.cells c).directory.guardedObservations (J.bankAt z c) = some os ∧
      countsValid (J.bankAt z c) (J.cells c).directory.reportedCounts os := by
  unfold privateWeight
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr' fun c => ?_
  rw [(free c).weight_guarded]
  change (if _ then (1:ℤ) else 0) ≠ 0 ↔ _
  split_ifs with h <;> simp_all [bankAt]

/-- Every passing physical assignment has unit sign, regardless of the
field scalar identified by any one of its selected table positions. -/
theorem privateWeight_one (free : ∀ c, (J.cells c).directory.SignFree) (z : J.Private)
    (passed : J.privateWeight z ≠ 0) : J.privateWeight z = 1 := by
  have all := (J.privateWeight_ne_zero_iff free z).mp passed
  apply Finset.prod_eq_one
  intro c _
  exact ((free c).weight_guarded _).trans (ite_eq_left (all c))

end RoutingISA.Evaluator.JoinedCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointReaderValue.lean
section

/-! # The actual matrix entry left on a globally accepted physical assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {dim box lanes selectors symbols w n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : PositiveTeam id gen n w)

/-- The unique returning deterministic subtotal computation on a passing
prepared assignment. Its output memory contains the serialized totals. -/
noncomputable def finish (p : S.Prefix) (ok : S.tallyReturns p) :
    Returns (finishExpansion signedOccurrences) S.pub (install gen n S.routines)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 :=
  ok.some

/-- A returning nonlead tally has exactly the unit continuation weight. -/
theorem other_reader_one (p : S.Prefix) (ok : S.tallyReturns p)
    (other : (S.finish p ok).val.2.2 (S.pub 0).val ≠ 0) : S.readerWeight p = 1 :=
  Diagonal.tallyValue_otherTeam _ _ _ _ signedOccurrences signedOccurrences_deterministic (by decide)
    (S.finish p ok).property other

end RoutingISA.Evaluator.PositiveTeam

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator
open BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {teamPred r multBits tally w pin exp : ℕ} (reader : ChosenReader chart (teamPred+1) r multBits tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- Physical lead-team receipt on the native memory produced by its genuine
finished subtotal stage. Its fields name actual locations and bytes, not
an assertion that a contraction or a matrix has the desired value. -/
structure ReaderImage (pub : Arg → Word w) (out : Memory w)
    (rowBits colBits : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (μ : Fin (pairedTableParameters (k+1) s) →₀ ℕ) (δ : G.Entry ⊕ ι → ℕ) where
  /-- Packed reader's public work registers and source addresses. -/
  base : ℕ
  /-- Start of the native residue entry's working region. -/
  entry : ℕ
  /-- Packed literal containing its actual gate program. -/
  dense : ℕ
  /-- Substituted binary index. -/
  row : ℕ
  /-- Live binary index. -/
  col : ℕ
  /-- Binary subtotal word array. -/
  totals : ℕ
  /-- The same extended directory stored in the native packet. -/
  extension : Fin 81 → Word w
  /-- Physical output of the finite-field staged reader is allocated in this word range. -/
  layout : DiagonalResidueRAM.Layout base entry dense
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) (Fintype.card (guess reader)) reader.gates w
  /-- The startup frame fits the public address space. -/
  frame : (pub 0).val+30 < 2^w
  /-- Native read of the finite circuit header. -/
  control : packFrame pub out dense entry (6+3*reader.gates+Fintype.card query)
  /-- The bytes of the actual advised circuit remain at the addressed memory range. -/
  literal : DiagonalTallyBits.WordsAt out dense ((reader.nativePacket base entry row col totals extension).entry.map wordBits)
  /-- Every named original bit of the substituted row is present. -/
  rowImage : ∀ j, out (row+j.val) = wordBit w (rowBits j)
  /-- Every original bit of the independent live column is present. -/
  colImage : ∀ j, out (col+j.val) = wordBit w (colBits j)
  /-- The accumulated parameter exponents occupy their numbered coordinates. -/
  powers : ∀ (i : Fin h) (j : Fin tally), out (totals+i.val*tally+j.val) = wordBit w ((μ i).testBit j.val)
  /-- Every gadget coordinate is the true sum of its occurrence multiplicities. -/
  gadgets : ∀ (i : G.Entry ⊕ ι) (j : Fin tally), out (totals+(h+(Fintype.equivFin (G.Entry ⊕ ι) i).val)*tally+j.val) =
    wordBit w ((δ i).testBit j.val)

variable {dim box lanes selectors symbols n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : Fin (teamPred+1) → PositiveTeam id gen n w)
    (joint : ∀ a : (u : Fin (teamPred+1)) → (S u).Prefix,
      JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a)
    (a : PositiveAssignment S joint) (ok : positivePass S joint a)

/-- Reduction of this actual accepted joint term. All nonlead subtotal
continuations return one. The lead team's genuine circuit handles the
independently guessed raw pin, including out-of-range codes. -/
theorem joint_entry (rowBits : Fin ((h+2)*pin) → Bool) (j : Index (Fin (Module.finrank (ZMod R.p) chart.E))
    (Fin h) (chart.pinRadius (teamPred+1) r)) (t : Tally (Fin (teamPred+1)) (Fin h) (G.Entry ⊕ ι) exp)
    (sign : (joint a.1).privateWeight a.2 = 1)
    (team : ∀ u, ((S u).finish (a.1 u) (ok.2 u)).val.2.2 ((S u).pub 0).val = u.val)
    (I : ReaderImage reader (S 0).pub ((S 0).finish (a.1 0) (ok.2 0)).val.2.2 rowBits
      ((boxPinCodec h reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u, t.counts u l))
    (range : ResidueIndex.Fits (chart.pinRadius (teamPred+1) r) (parameterShift t.exponents))
    (widthP : ∀ i, t.exponents i < 2^tally)
    (multiplicity : ∀ l, ∑ u, t.counts u l < 2^multBits)
    (widthG : ∀ l, ∑ u, t.counts u l < 2^tally) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    (positiveWeight S joint a : ZMod R.p) = (codec.decode rowBits).elim 0 fun i =>
      entryWeight R.p (Module.finBasis (ZMod R.p) chart.E) (chart.pinRadius (teamPred+1) r) (R.p^reader.power)
        (pow_pos R.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice) t.exponents i j
        (t.coefficient chart.gadgets) := by
  intro codec
  unfold positiveWeight
  rw [sign,one_mul,Finset.prod_eq_single (0 : Fin (teamPred+1))]
  · have read := reader.tallyValue_entry (S 0).pub _ _ _ signedOccurrences signedOccurrences_deterministic (by decide)
      ((S 0).finish (a.1 0) (ok.2 0)).property (Fin.ext (team 0)) I.base I.entry I.dense I.row I.col I.totals I.extension
      I.layout I.frame I.control I.literal rowBits (codec.encode j) t.exponents (fun l => ∑ u, t.counts u l)
      I.rowImage I.colImage I.powers I.gadgets range widthP multiplicity widthG
    have back : (boxPinCodec h reader.rankFits reader.boxFits).decode (codec.encode j) = some j :=
      (codec.decode_eq_some (codec.encode j) j).mpr rfl
    change _ = (codec.decode rowBits).elim 0 _ at read
    simp only [back,Option.elim_some] at read
    refine read.trans ?_
    unfold Tally.coefficient
    congr 1
  · intro u _ other
    exact (S u).other_reader_one (a.1 u) (ok.2 u) (fun eq => other (Fin.ext ((team u).symm.trans (congrArg Fin.val eq))))
  · simp

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointExterior.lean
section

/-! # Joint signed preparations on the full physical shared exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Every processor selected the positive branch and passed its true
prefix comparison on this shared exterior assignment. -/
def PositiveExterior (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (w : ℕ) (ext : Exterior R r link → Bool) : Prop :=
  ∀ u, modeTag (w:=w) G args pin ext u ≠ 0 ∧
    (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u))

/-- A shared assignment that fails even one real startup comparison has
zero contribution to the positive mode. -/
theorem positive_mask_reject (physical : Program) {a e : ℕ} (eval : Code) (mac : TeamOpcode.Macros w 8)
    (data : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (he : eval.withoutAccept = true) :
    let G := wiringWith physical (withStartup eval).program (data.withPacket pack) d link n e fit
    (∀ u, (args u).Fitted G u (pack u) (data.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ data.limit.val) →
    ∀ ext, ¬ PositiveExterior G args pin w ext → (∏ u, positiveMaskedNativeValue G eval mac data.publicWords
      data.registers args pin data.limit.val data.burst.val (n^25) ext u) = 0 := by
  intro G ready time ext bad
  by_contra h
  apply bad
  intro u
  have nz : positiveMaskedNativeValue G eval mac data.publicWords data.registers args pin data.limit.val
      data.burst.val (n^25) ext u ≠ 0 := fun hz => h (Finset.prod_eq_zero (Finset.mem_univ u) hz)
  have tag : modeTag (w:=w) G args pin ext u ≠ 0 := fun z => nz (ite_eq_left z)
  refine ⟨tag,packetNative_guarded physical eval mac data pack fit args pin ext u he (ready u) (time u) ?_⟩
  simpa only [positiveMaskedNativeValue,ite_eq_right tag] using nz

variable {dim box lanes selectors symbols : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}

/-- An accepting positive path across the entire wired instance. Its exterior
is shared, its team prefixes include the genuine local pin guesses, and its
private cell guesses occur once for each physically owned cell. -/
abbrev AcceptedExterior {X : Type*} (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a) :=
  (x : X) × {a : PositiveAssignment (S x) (joint x) // positivePass (S x) (joint x) a}

/-- Sum over all actual shared wires, followed by all successful private
preparations and passing cells. A mathematically zero residue entry stays
in the accepted domain. The local post-boot state and its cutoff are supplied
by the physical startup execution. -/
theorem sum_accepted_exteriors (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (eval : Code) (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (limit burst : ℕ) (hn : 1 ≤ n)
    {supported : (Exterior R r link → Bool) → Prop}
    (S : {ext : Exterior R r link → Bool // supported ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a)
    (reject : ∀ ext, ¬ supported ext →
      (∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u) = 0)
    (boot : ∀ x u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) x.val u =
      boundedValue (signedBody id) (S x u).pub (install gen n (S x u).routines) (S x u).bank (S x u).memory
        ((S x u).limit-(S x u).used) (S x u).burst (n^25)) :
    (∑ ext, ∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u) =
      ∑ a : AcceptedExterior S joint, positiveWeight (S a.1) (joint a.1) a.2.val := by
  let f := fun ext => ∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u
  have split := Fintype.sum_subtype_add_sum_subtype (supported) f
  have zero (a : {ext : Exterior R r link → Bool // ¬ supported ext}) : f a.val = 0 :=
    reject a.val a.property
  simp only [zero, Finset.sum_const_zero,add_zero] at split
  refine split.symm.trans ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  refine (Finset.prod_congr rfl fun u _ => boot x u).trans ?_
  exact joint_accepted_sum (S x) (joint x) hn

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeTimedArenaReject.lean
section

/-! # Rejection and local readiness on the allocated timed packet arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

set_option maxRecDepth 4000

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "a" => freeWidth physical α 32 64 r w n
local notation "l" => link ξ (R+1) n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
local notation "arena" => programArena physical R r w n a l header copied
local notation "args" => fun u : Fin (R+1) => StartupArena.unitAddresses arena off (pack u)
local notation "encoded" => fun (extra : Fin (R+1) → Arg → Word w) u =>
  PacketOperands.bank (StartupArena.operands arena u off (pack u)) (extra u)

/-- The actual encoded operands and runtime allowance for every site on the same
chosen geometry. Both assertions apply before choosing a live pin or exterior. -/
def AllocatedPacketReady : Prop :=
  ∀ (S : SiteData R r 64 32 w a) (extra : Fin (R+1) → Arg → Word w) (u : Fin (R+1)),
    let G := wiringWith physical P (S.withPacket pack) d l n e geo.fits
    let addr := args u
    addr.Fitted G u (pack u) (encoded extra u) off ∧
      packetUnitBudget addr.advice.count w (G.transferFrame u addr.header addr.dst)
        (G.pinLayout u addr.ibase addr.hbase addr.starbase) ≤ ticks ξ r n

/-- A malformed assignment to the actual shared exterior contributes zero for
every external pin and every installed private literal, at the original tick cutoff. -/
def AllocatedPacketRejects : Prop :=
  ∀ (S : SiteData R r 64 32 w a) (extra : Fin (R+1) → Arg → Word w),
    S.publicWords = encoded extra → S.limit.val = ticks ξ r n → ∀ (pin : Fin d → Bool),
    let G := wiringWith physical P (S.withPacket pack) d l n e geo.fits
    ∀ ext, ¬ PositiveExterior G args pin w ext →
      (∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u) = 0

theorem AllocatedPacketReady.rejects (he : eval.withoutAccept = true)
    (ready : AllocatedPacketReady eval lib mark geo header copied pack) :
    AllocatedPacketRejects eval lib mark geo header copied pack := by
  intro S extra words ticksEq pin G
  apply positive_mask_reject physical eval (TeamSiteEvents.macros lib (n^25+1)) S pack geo.fits args pin he
  · intro u
    rw [words]
    exact (ready S extra u).1
  · intro u
    rw [ticksEq]
    exact (ready S extra u).2

/-- A single length threshold gives local readiness of every fitted packet arena.
The time estimate uses the full measured startup, broadcast and unit path. -/
theorem eventually_allocatedPacketReady {ξ η : ℝ} (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {α : ℝ} {R r w e d : ℕ} (geo : Scale physical ((withStartup eval).slots+1)
      64 32 α ξ r n R w e) (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d),
      2 < R+1 → (R+1:ℕ) ≤ (n:ℝ)^η → 0 < header → header ≤ r*link ξ (R+1) n →
      (∀ u, (pack u).bits.length ≤ copied) → copied ≤ r →
      let free := freeWidth physical α 32 64 r w n
      let A := programArena physical R r w n free (link ξ (R+1) n) header copied
      A.next < 2^w → AllocatedPacketReady eval lib mark geo header copied pack := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ small eta] with n budget
  intro α R r w e d geo header copied pack three teams hdr cap length copies free A ceiling S extra u G addr
  have h := fitted_programArena physical P (S.withPacket pack) geo.fits header copied u (pack u) (extra u)
    three hdr cap (length u) copies ceiling
  exact ⟨h,budget w d _ (pack u) addr.advice (G.transferFrame u addr.header addr.dst)
    (G.pinLayout u addr.ibase addr.hbase addr.starbase) h.physical rfl teams h.packet h.gather.count rfl⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointFiberColumn.lean
section

/-! # The accepted native path fiber and its signed prime-field column -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 1200000

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots
open RoutingISA RoutingISA.Evaluator CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {teamPred r multBits tally w pin exp : ℕ} (reader : ChosenReader chart (teamPred+1) r multBits tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "Raw" => (Fin ((h+2)*pin) → Bool)
local notation "Idx" => Index (Fin (Module.finrank (ZMod R.p) chart.E)) (Fin h) (chart.pinRadius (teamPred+1) r)
local notation "Counts" => Tally (Fin (teamPred+1)) (Fin h) (G.Entry ⊕ ι) exp

variable {dim box lanes selectors symbols n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} {X : Type} [Fintype X] (S : X → Fin (teamPred+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (teamPred+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a)
    (Path : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Type) [∀ b, Fintype (Path b)]
    (assigned : ∀ b, Path b → Tally (Fin (teamPred+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)

/-- Path-level data for a live native column. The bijection accounts for the
entire exterior, all private pin guesses, public profiles, cube selectors,
shared and local bits, owned cell witnesses and subtotal checks. The memory
image refers to the actual output of the unique finishing run on that path. -/
structure NativeColumnFiber (j : Idx) where
  /-- Decode every accepted complete native assignment, with its inverse. -/
  path : AcceptedExterior S joint ≃ (Σ b : Raw, Path b)
  /-- Passing Boolean private validators contribute unit sign on these cells. -/
  cellSign : ∀ a : AcceptedExterior S joint, (joint a.1 a.2.val.1).privateWeight a.2.val.2 = 1
  /-- The finish stage retained each processor's literal team number. -/
  team : ∀ (a : AcceptedExterior S joint) u, ((S a.1 u).finish (a.2.val.1 u) (a.2.property.2 u)).val.2.2
    ((S a.1 u).pub 0).val = u.val
  /-- Physical lead input to the installed finite-field reader. -/
  image : ∀ a : AcceptedExterior S joint, let p := path a
    let t := assigned p.1 p.2
    ReaderImage reader (S a.1 0).pub ((S a.1 0).finish (a.2.val.1 0) (a.2.property.2 0)).val.2.2 p.1
      ((boxPinCodec h reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u, t.counts u l)

/-- Sum the values of the complete physical preparations using their decoded
rows and genuine reader-memory images. An invalid substituted raw code is
handled by the reader's real zero contribution. -/
theorem NativeColumnFiber.sum {j : Idx} (F : NativeColumnFiber reader S joint Path assigned j)
    (bounds : ∀ b a, let t := assigned b a
      ResidueIndex.Fits (chart.pinRadius (teamPred+1) r) (parameterShift t.exponents) ∧
      (∀ i, t.exponents i < 2^tally) ∧ (∀ l, ∑ u, t.counts u l < 2^multBits) ∧
      (∀ l, ∑ u, t.counts u l < 2^tally)) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    ((∑ a : AcceptedExterior S joint, positiveWeight (S a.1) (joint a.1) a.2.val : ℤ) : ZMod R.p) =
      ∑ i : Idx, ∑ a : Path (codec.encode i), entryWeight R.p (Module.finBasis (ZMod R.p) chart.E)
        (chart.pinRadius (teamPred+1) r) (R.p^reader.power) (pow_pos R.prime.pos reader.power)
        (signedEquations chart.E k s ord chart.advice) (assigned (codec.encode i) a).exponents i j
        ((assigned (codec.encode i) a).coefficient chart.gadgets) := by
  intro codec
  let amount := fun (b : Raw) (a : Path b) (i : Idx) => entryWeight R.p (Module.finBasis (ZMod R.p) chart.E)
    (chart.pinRadius (teamPred+1) r) (R.p^reader.power) (pow_pos R.prime.pos reader.power)
    (signedEquations chart.E k s ord chart.advice) (assigned b a).exponents i j ((assigned b a).coefficient chart.gadgets)
  rw [Int.cast_sum]
  refine (Fintype.sum_equiv F.path _ (fun p => (codec.decode p.1).elim 0 (amount p.1 p.2)) ?_).trans ?_
  · intro a
    let p := F.path a
    obtain ⟨range,powers,mult,gadgets⟩ := bounds p.1 p.2
    exact joint_entry reader (S a.1) (joint a.1) a.2.val a.2.property p.1 j (assigned p.1 p.2)
      (F.cellSign a) (F.team a) (F.image a) range powers mult gadgets
  · rw [Fintype.sum_sigma]
    exact codec.sum_decode_paths Path amount

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativePositivePacket.lean
section

/-! # Positive teams at the actual post-broadcast signed packet state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open BorderVNP.Cube CellMacro.Generator

variable {dim box lanes selectors symbols w d : ℕ}

/-- Boot information carried into the positive program. The 31 scalar words,
81 extension words, packed entry circuit, reference index and copied common header
all come from the executed startup on the original processor fields. -/
structure PositivePacketBoot (L : Layout) (F : ProcessorFields L) (f : BroadcastFrame)
    (p : ReferencePacket w d) (pub : Arg → Word w) (a : UnitAddresses)
    (initial : Memory w) (used : ℕ) (saved : Memory w) : Prop where
  spent : used ≤ jointBudget a.advice.count w+f.readTicks+2
  input : F.ContainsInput saved
  frame : Frame L (readings pub) (readings saved)
  copied : ∀ j < a.header, readings saved (a.dst+j) = readings initial (f.addr f.partner j)
  packet : ∃ m, PacketFrame L f a.advice p.entry.length w (readings pub) (readings m) ∧
    (∀ i : Fin 81, m ((pub 0).val+31+i.val) = p.extension i) ∧
    DiagonalTallyBits.WordsAt m a.advice.dst (p.entry.map wordBits) ∧
    (∀ i : Fin d, m (a.starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
    (∀ i : Fin 31, m ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    readings saved = f.copied (readings m) f.header

/-- Exact cost, choice spelling and scratch memory of every true substituted pin
return used for the positive team's prefix dictionary. -/
def PositivePinOutputs {k : ℕ} (L : Layout) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (E : (Fin k → Bool) ≃ Pins.Return pub mac s m) : Prop :=
  ∀ b, (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
    traceCost (E b).val.1 ≤ pinSetup.slots+17*L.count+1 ∧
    (∀ e ∈ (E b).val.1, e.sign = .plus) ∧ Ready L L.count (E b).val.2.1 ∧
    (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count

/-- Measured continuation evidence on the actual startup and pin state. -/
structure PositiveContinuation (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (n : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {k : ℕ} (E : (Fin k → Bool) ≃ Pins.Return pub (install gen n mac) s m) (used limit : ℕ) where
  /-- Packed private inputs on the true native directory. -/
  cells : ∀ b (p : SignedPreps id pub mac gen n s m E b), GeneratedCells gen n pub p.val.2.2
  /-- Actual allocation of all rows read by private cell calls. -/
  room : ∀ b (p : SignedPreps id pub mac gen n s m E b), let f := CellDispatch.Frame.ofMemory pub p.val.2.2
    f.base+3*f.count ≤ 2^w
  /-- The real phase costs fit the original cutoff with the startup already charged. -/
  window : SignedStageWindow id pub mac gen n s m E used limit

/-- Every agreeing positive tag selects a real positive team, including when its
bounded body has signed value zero. The pin bijection is constructed by executing the
native pin code; the continuation evidence is evaluated in precisely this saved state. -/
theorem positiveMasked_team (physical : UniversalMachine.Program) {R r a link n e : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (cap : TeamScales.width n (1/2) ≤ S.burst.val) :
    let P := (withStartup (signedBody id)).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let ad := args u
    let f := G.transferFrame u ad.header ad.dst
    let L := G.pinLayout u ad.ibase ad.hbase ad.starbase
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let pub := S.publicWords u
    let initial := processorMemory F w
    let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    ad.Fitted G u (pack u) pub (adviceOffsetWith physical r 32 64 w n) →
    jointBudget ad.advice.count w+f.readTicks+2 ≤ S.limit.val →
    LoopFits w L → modeTag (w := w) G args pin ext u ≠ 0 → f.Agrees (readings initial) →
    (∀ used b mb, PositivePacketBoot L F f (pack u) pub ad initial used mb →
      ∀ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub (install gen n mac) b mb,
      PositivePinOutputs L pins → Nonempty (PositiveContinuation id gen n pub mac b mb pins used S.limit.val)) →
    ∃ T : PositiveTeam id gen n w,
      T.pub = pub ∧ T.routines = mac ∧ T.limit = S.limit.val ∧ T.burst = S.burst.val ∧
      T.guessWidth = L.guessWidth ∧ PositivePinOutputs L T.pins ∧
      PositivePacketBoot L F f (pack u) pub ad initial T.used T.memory ∧
      positiveMaskedNativeValue G (signedBody id) mac S.publicWords S.registers args pin S.limit.val
        S.burst.val (n^25) ext u =
        boundedValue (signedBody id) T.pub (install gen n T.routines) T.bank T.memory (T.limit-T.used) T.burst (n^25) := by
  intro P G ad f L F pub initial mac ready time fits tag good stages
  have replay := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext ad.header ad.dst
    ad.ibase ad.hbase ad.starbase pub mac (S.registers u) ad.advice (signedBody id) (signedBody_withoutAccept id)
    S.limit.val S.burst.val (n^25) ready.operands ready.physical ready.gather ready.extended
    ready.literalOffset ready.packet ready.reference tag time
  obtain ⟨used,b,mb,cost,input,frame,copy,packet,eq⟩ := replay.2 good
  have boot : PositivePacketBoot L F f (pack u) pub ad initial used mb := ⟨cost,input,frame,copy,packet⟩
  obtain ⟨stride,count,width,_⟩ := ready.pinRoom
  have regRoom : readings pub 0+24 < 2^w := by
    have before := ready.physical.frame
    have after := ready.physical.out
    change (pub 0).val+31 ≤ f.dst at before
    change f.dst+f.header < 2^w at after
    change (pub 0).val+24 < 2^w
    omega
  obtain ⟨pins,outputs⟩ := preparePins_exact L pub (install gen n mac) mb b frame regRoom
    (show 0<L.teams by change 0<R+1; omega) stride count width fits
  obtain ⟨c⟩ := stages used b mb boot pins outputs
  let T : PositiveTeam id gen n w :=
    ⟨pub,mac,b,mb,L.guessWidth,pins,used,S.limit.val,S.burst.val,cap,by change (pub 0).val+24 < 2^w at regRoom; omega,
      c.room,c.cells,c.window⟩
  refine ⟨T,rfl,rfl,rfl,rfl,rfl,outputs,boot,?_⟩
  rw [positiveMaskedNativeValue,ite_eq_right tag]
  change packetNative G (signedBody id) mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u =
    boundedValue (signedBody id) pub (install gen n mac) b mb (S.limit.val-used) S.burst.val (n^25)
  have installed : mac = install gen n mac := siteLibrary_installed gen n
  rw [← installed]
  exact eq

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeWiredFiber.lean
section

/-! # The live column from the accepted physical executions of the chosen signed program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin exp t link inner : ℕ} (reader : ChosenReader chart (R+1) r mult tally w pin)
    {Edge : Type} {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)

local notation "h" => pairedTableParameters (k+1) s
local notation "Raw" => Fin ((h+2)*pin) → Bool
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "codec" => boxPinCodec h reader.rankFits reader.boxFits
local notation "Counts" => Tally (Fin (R+1)) (Fin h) (e.Entry ⊕ ι) exp

variable (G : Wiring R r t ((pairedTableParameters (k+1) s+2)*pin) link inner (k+1) Edge) (args : Fin (R+1) → UnitAddresses)
    (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (limit burst : ℕ) (Path : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Type) [∀ raw, Fintype (Path raw)]
    (assigned : ∀ raw, Path raw → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (e.Entry ⊕ ι) exp)

/-- The data obtained after running the startup and the private calls for
one live pin. Each team is indexed by the same assignment of the original
exterior wires. The decoder recovers complete substituted paths from the
actual accepted native returns, including the true reader memory image. -/
structure ChosenReader.WiredPinExecution (j : Idx) where
  /-- Shared exteriors on which every team can reach the private call. -/
  supported : (Exterior R r link → Bool) → Prop
  /-- A failed pre-call preparation on an agreeing exterior contributes zero. -/
  unsupported : ∀ ext, PositiveExterior G args ((codec).encode j) w ext → ¬ supported ext →
    (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
      limit burst ((k+1)^25) ext u) = 0
  /-- Returning program for each team on the jointly prepared exteriors. -/
  model : {ext : Exterior R r link → Bool // PositiveExterior G args ((codec).encode j) w ext ∧ supported ext} →
    Fin (R+1) → PositiveTeam id gen (k+1) w
  /-- Cell preparations on the same physical private bit banks. -/
  joined : ∀ x (a : (u : Fin (R+1)) → (model x u).Prefix), JoinedCells (fun u => (model x u).pub)
    (fun u => (model x u).postMemory) (fun u => (model x u).generated) a
  /-- Value and remaining cutoff after the real exterior startup. -/
  boot : ∀ x u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
    limit burst ((k+1)^25) x.val u =
    boundedValue (signedBody id) (model x u).pub (install gen (k+1) (model x u).routines)
      (model x u).bank (model x u).memory ((model x u).limit-(model x u).used) (model x u).burst ((k+1)^25)
  /-- Bijection and reader input for the full profile and original private assignments. -/
  fiber : NativeColumnFiber reader model joined Path assigned j

variable {reader id gen G args mac pub reg limit burst Path assigned}

/-- On this pin the physically installed program has exactly the desired
column. The signed mode split, startup rejection, positive execution, and
the four numerical reader inputs refer to one shared wiring and one clock. -/
theorem ChosenReader.WiredPinExecution.column [Fintype Edge] {j : Idx}
    (run : reader.WiredPinExecution id gen G args mac pub reg limit burst Path assigned j)
    (modes : signedContraction G.slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
          limit burst ((k+1)^25) ext u)
    (reject : ∀ ext, ¬ PositiveExterior G args ((codec).encode j) w ext →
      (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
        limit burst ((k+1)^25) ext u) = 0)
    (bounds : ∀ raw a, let z := assigned raw a
      Fits (chart.pinRadius (R+1) r) (parameterShift z.exponents) ∧
      (∀ i, z.exponents i < 2^tally) ∧ (∀ g, ∑ u, z.counts u g < 2^mult) ∧ (∀ g, ∑ u, z.counts u g < 2^tally)) :
    (signedContraction G.slot ((codec).encode j) : ZMod C.p) =
      (if j = reader.star then 1 else 0) + ∑ i, ∑ a : Path ((codec).encode i),
        entryWeight C.p (Module.finBasis (ZMod C.p) chart.E) (chart.pinRadius (R+1) r) (C.p^reader.power)
          (pow_pos C.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice)
          (assigned ((codec).encode i) a).exponents i j ((assigned ((codec).encode i) a).coefficient chart.gadgets) := by
  have combine := sum_accepted_exteriors G args ((codec).encode j) (signedBody id) mac pub reg limit burst
    (Nat.succ_pos k) run.model run.joined (fun ext bad => by
      by_cases agrees : PositiveExterior G args ((codec).encode j) w ext
      · exact run.unsupported ext agrees (fun ready => bad ⟨agrees,ready⟩)
      · exact reject ext agrees) run.boot
  have bits : (codec).encode j = (codec).encode reader.star ↔ j = reader.star := by
    constructor
    · intro eqn
      have a := ((codec).decode_eq_some ((codec).encode j) j).2 rfl
      have b := ((codec).decode_eq_some ((codec).encode j) reader.star).2 eqn
      exact Option.some.inj (a.symm.trans b)
    · rintro rfl
      rfl
  have weighted := NativeColumnFiber.sum reader run.model run.joined Path assigned run.fiber bounds
  rw [modes, combine, Int.cast_add]
  apply congrArg₂ (·+·)
  · by_cases same : j = reader.star
    · simp only [ite_eq_left (bits.mpr same), ite_eq_left same, Int.cast_one]
    · simp only [ite_eq_right (mt bits.mp same), ite_eq_right same, Int.cast_zero]
  · refine Eq.trans (congrArg (fun v : ℤ => (v : ZMod C.p)) ?_) weighted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPhysicalUnitClock.lean
section

/-! # Site-independent length of the transmitted packet unit check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

set_option maxRecDepth 4000

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "a" => freeWidth physical α 32 64 r w n
local notation "l" => link ξ (R+1) n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
local notation "arena" => programArena physical R r w n a l header copied
local notation "args" => fun u : Fin (R+1) => StartupArena.unitAddresses arena off (pack u)
local notation "encoded" => fun (extra : Fin (R+1) → Arg → Word w) u =>
  PacketOperands.bank (StartupArena.operands arena u off (pack u)) (extra u)


/-- The physical unit check inspects all partner blocks, the common header
and every pin. Its cost is independent of any literal, numeric pin value,
or address of the stored reader program. -/
def lengthUnitBudget (teams processors ell hdr pins bits copied : ℕ) :=
  packetUnitBudget copied bits (⟨0,teams,processors,0,ell,hdr,0⟩ : BroadcastFrame)
    (⟨0,teams,processors,0,ell,pins,0,0,0⟩ : Layout)

/-- Extract the numerical budget from the actual readiness certificate on
the chosen geometry, reserving the same tick for every team and exterior. -/
theorem AllocatedPacketReady.lengthClock (ready : AllocatedPacketReady eval lib mark geo header copied pack) :
    lengthUnitBudget (R+1) r l header d w copied ≤ ticks ξ r n := by
  let S := TimedProcessor.scaleData P lib mark geo (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => false) (fun _ _ _ => false)
  exact (ready S (fun _ _ => 0) 0).2

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeCanonicalBoot.lean
section

/-! # The positive team on the boot trace used by the checked adaptive profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator

variable {w d k : ℕ}

/-- Compare the genuine geometric result after a prescribed local pin with the result
of the complete profiled startup on those very bits. The signed processor, boot trace,
initial memory and pin indices agree at the machine instruction level. -/
theorem profile_at_pin_return (f : BroadcastFrame) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {es z saved} (boot : Runs pub mac JointHeader.bootHeader s initial es z saved)
    (stable : f.Stable (readings z)) (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (geo : Returns GeometryAdvice.reconstruct pub mac (pins b).val.2.1 (pins b).val.2.2) :
    (profile b).val.2 = geo.val.2 ∧ geo.val.1.flatMap TeamRAM.Event.choices = [] ∧
      traceCost (profile b).val.1 = traceCost es + 2 + traceCost (pins b).val.1 + traceCost geo.val.1 := by
  obtain ⟨u,mu,pre,head,rfl,start,copy⟩ := Runs.seq_iff.mp boot
  let front := dispatchPrefix f saved pre head
  let all : Returns (withStartup pinGeometry) pub mac s initial :=
    ⟨(front++((pins b).val.1++geo.val.1),geo.val.2),
      (evaluation_startup_iff f pinGeometry start copy stable positive).mpr
        ⟨_,rfl,(pins b).property.seq geo.property⟩⟩
  have noFront : front.flatMap TeamRAM.Event.choices = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro e he
    have small := (dispatchPrefix_effects f start copy).1.choices e he
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
  obtain ⟨a,eq⟩ := profile.surjective all
  have stream := guesses a
  rw [eq] at stream
  change (front++((pins b).val.1++geo.val.1)).flatMap TeamRAM.Event.choices = List.ofFn a at stream
  simp only [List.flatMap_append,noFront,streams,List.nil_append] at stream
  have lengths := congrArg List.length stream
  simp only [List.length_append,List.length_ofFn] at lengths
  have rest : geo.val.1.flatMap TeamRAM.Event.choices = [] := List.length_eq_zero_iff.mp (by omega)
  rw [rest,List.append_nil] at stream
  have same := List.ofFn_injective stream
  subst a
  refine ⟨congrArg (fun p => p.val.2) eq,rest,?_⟩
  rw [eq]
  change traceCost (front++((pins b).val.1++geo.val.1)) = _
  simp only [front,dispatchPrefix,traceCost,RAMBuckets.cost_append]
  change (traceCost pre+(traceCost head+2))+(traceCost (pins b).val.1+traceCost geo.val.1) =
    (traceCost pre+traceCost head)+2+traceCost (pins b).val.1+traceCost geo.val.1
  omega

variable {dim box lanes selectors symbols R r t link inner n : ℕ} {Edge : Type}

/-- The positive team at the specified measured continuation, retaining its exact
pin equivalence, packed row functions and clock. -/
def PositiveContinuation.team {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {saved : Memory w}
    {pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n mac) bank saved} {used limit : ℕ}
    (C : PositiveContinuation id gen n pub mac bank saved pins used limit) (burst : ℕ)
    (cap : TeamScales.width n (1/2) ≤ burst) (frame : (pub 0).val+15 < 2^w) : PositiveTeam id gen n w :=
  ⟨pub,mac,bank,saved,k,pins,used,limit,burst,cap,frame,C.room,C.cells,C.window⟩

/-- Construct the physical positive team at a specified boot execution. This version
uses the exact saved state of the adaptive history interpreter and the measured startup
cost, so all local history and cell arguments refer to that same state. -/
theorem positiveMasked_at_boot (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (u : Fin (R+1)) (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (trace : List (TeamRAM.Event w)) (z : Bank w) (saved : Memory w) :
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    let L := G.pinLayout u ad.ibase ad.hbase ad.starbase
    let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    let bank := Function.update z 10 (saved f.dst)
    Runs (pub u) mac JointHeader.bootHeader (reg u) (processorMemory F w) trace z saved →
    f.Stable (readings z) → (saved f.dst).val ≠ 0 → modeTag (w := w) G args pin ext u ≠ 0 →
    traceCost trace + 2 ≤ limit → ∀ (frame : (pub u 0).val+15 < 2^w)
      (pins : (Fin L.guessWidth → Bool) ≃ Pins.Return (pub u) (install gen n mac) bank saved)
      (C : PositiveContinuation id gen n (pub u) mac bank saved pins (traceCost trace+2) limit),
      let T := C.team burst cap frame
      positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst (n^25) ext u =
          boundedValue (signedBody id) T.pub (install gen n T.routines) T.bank T.memory (T.limit-T.used) T.burst (n^25) := by
  intro ad F f L mac bank boot stable savedPositive tagged room frame pins C T
  obtain ⟨v,mv,first,head,spelling,start,copy⟩ := Runs.seq_iff.mp boot
  have use : traceCost trace=first.length+head.length := by
    rw [spelling,show traceCost (first++head)=traceCost first+traceCost head from RAMBuckets.cost_append ..,
      start.deterministic_cost (by decide),copy.deterministic_cost (by decide)]
  have val := startup_selected_value f (signedBody id) F (reg u) start copy stable (signedBody_withoutAccept id)
    limit burst (n^25) (by rw [use] at room; omega)
  rw [selected,ite_eq_right savedPositive] at val
  rw [positiveMaskedNativeValue,ite_eq_right tagged]
  change packetNative G (signedBody id) mac pub reg args pin limit burst (n^25) ext u =
    boundedValue (signedBody id) (pub u) (install gen n mac) bank saved (limit-(traceCost trace+2)) burst (n^25)
  rw [←siteLibrary_installed gen n,use]
  exact val

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeProfileReject.lean
section

/-! # Rejection of every positive signed path on an invalid encoded profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator PackedHistoryCircuit BorderVNP.Cube BorderVNP.Cube.Tally

/-- On a completed positive header, failure of the actual geometry profile forces the
positive native value to vanish for every time and burst cutoff. This covers exterior
assignments for which there is no authenticated source layout to charge. -/
theorem positiveMasked_zero_of_profile_empty {dim box lanes selectors symbols R r t d link inner n w : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (G : Wiring R r t d link inner n Edge)
    (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (u : Fin (R+1)) (ticks burst clock : ℕ) (trace : List (TeamRAM.Event w)) (z : Bank w) (saved : Memory w) :
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    let initial := processorMemory F w
    Runs (pub u) mac JointHeader.bootHeader (reg u) initial trace z saved →
    f.Stable (readings z) → (saved f.dst).val ≠ 0 →
    ¬ Nonempty (Returns (withStartup pinGeometry) (pub u) mac (reg u) initial) →
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin ticks burst clock ext u = 0 := by
  intro ad F f initial boot stable positive empty
  by_cases zero : modeTag (w := w) G args pin ext u = 0
  · exact ite_eq_left zero
  rw [positiveMaskedNativeValue,ite_eq_right zero]
  let machine := processorMachine (signedProgram id) (pub u) mac (reg u) F
  have impossible : IsEmpty (NativePath machine ticks burst clock) := by
    constructor
    intro p
    obtain ⟨⟨v,mv,run⟩,_⟩ := (signedProgram_execute_iff id).mp p.property.1
    obtain ⟨history,_,_,_⟩ := (evaluation_geometry_iff f PrivatePlacement.program
      (scheduleGroups dim (selectorWidth dim selectors lanes))
      (signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)) signedOccurrences boot stable positive).mp run
    exact empty ⟨history⟩
  change nativeValue machine ticks burst clock = 0
  simp [nativeValue]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeTimedArenaChecks.lean
section

/-! # Both modes and the complete malformed-exterior test for the selected reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots
open Branch Crossing MvPolynomial RoutingISA RoutingISA.Evaluator TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}
variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4500 in
/-- On the true joint length sequence, the selected residue reader's packet and
the ordinary scalar bank fit on every team. Its sewn contraction therefore has
exactly the reference and positive evaluator terms, simultaneously for every chart,
placement of the remaining evaluator fields, private site descriptions and live pin. -/
theorem JointSchedule.eventually_chosen_packet_checks (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {Qstate Γ : Type} [Fintype Qstate] {μ g : ℕ} (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Qstate Γ μ g) (mark : Fin 8 → Γ) (distinct : ∀ i, (lib i).alphabet.blank ≠ mark i) :
    let P := (withStartup eval).program
    let physical := TimedProcessor.machine P lib mark
    let ξ := (s.τ:ℝ)/5
    ∀ᶠ t : ℕ in atTop, let n := t+1
      let r := stretch b.ρ n
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n
      let T := f (adviceScale b.σ b.ρ n)
      let e := Wires.sortExponent (block ξ n)
      ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
        let free := freeWidth physical s.α 32 64 r W n
        let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
        ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
          let pack := fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))
          AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack ∧
          AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack ∧
          AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack := by
  intro P physical ξ
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < ξ := by dsimp [ξ]; positivity
  have small : ξ ≤ 1 := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  have eta : 2*(s.α:ℝ) ≤ 1-ξ := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  filter_upwards [b.eventually_chosen_packet_modes (aux:=aux) (q:=q) f hf c k eval he lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually (eventually_allocatedPacketReady eval lib mark positive small eta),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_lengths 0),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_physical_arena (G:=G) (aux:=aux) (q:=q) f hf c k P lib physical)]
    with t offered checks sizes room
  intro n r H W R T e
  have hn : 1 ≤ n := Nat.succ_pos t
  have linkEq : H.link n = link ξ (R+1) n := by
    dsimp only [H,R,ξ]
    rw [(b.sizes hn).1]
    rfl
  obtain ⟨geo,modes⟩ := offered
  refine ⟨geo,?_⟩
  intro l size ord common chart prime alg reader charge L hdr free arena valuation entry totals extension pack
  have identity := modes chart reader charge L hdr valuation entry totals extension
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have hcap : L.header ≤ r*H.link n := by have := L.fits edge; omega
  obtain ⟨copies,_,ceiling⟩ := room chart reader charge L.header hcap
  have allocated : arena.next+r*n < 2^W := by
    dsimp only [arena,programArena]
    rw [←linkEq]
    exact ceiling
  have ready := checks geo L.header reader.packetBitCount pack three sizes.teams.2 hdr
    (linkEq ▸ hcap) (fun u => (reader.packetAt_length _).le) copies
    ((Nat.le_add_right arena.next (r*n)).trans_lt allocated)
  exact ⟨identity,ready,ready.rejects eval lib mark geo L.header reader.packetBitCount pack he⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFixedSignedSites.lean
section

/-! # The single signed site table for a fixed shortening and prime-field cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM Branch Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Filter _root_.OAI.Computability.BorderVNP.Cube
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} {F K : Type*} [Field F] [Field K] (G : PaidIdentity F D m) (cube : FixedCube K)

local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width

/-- Number each scalar position in the shared reader's own coordinate order. -/
noncomputable def FixedCube.scalarNumber : G.Entry ⊕ entries ↪ ℕ :=
  (Fintype.equivFin (G.Entry ⊕ entries)).toEmbedding.trans Fin.valEmbedding

/-- Literal table of cube scalar IDs used by the native packet and tally operations. -/
noncomputable def FixedCube.cubeID (v : entries) : ℕ := cube.scalarNumber G (Sum.inr v)

/-- Original shortening and cube entries always address separate scalar words,
including when their field values are equal or vanish. -/
theorem FixedCube.paid_ne_cube (i : G.Entry) (v : entries) :
    cube.scalarNumber G (.inl i) ≠ cube.cubeID G v := by
  intro h
  have eq := (cube.scalarNumber G).injective h
  cases eq

/-- The universal machine's actual finite program. Its only private routine
restores the occupied external spans, translates the original directory and
executes its checks. Its physical timer covers every malformed input too.
This table is fixed before the length, possible border circuit, or field chart. -/
noncomputable def FixedCube.signedSiteProgram : UniversalMachine.Program :=
  TimedProcessor.machine (signedProgram (cube.cubeID G)).program
    (siteLibrary SparseExterior.driver) (fun _ => some false)

/-- Joint startup, address and exterior-rejection checks on a single length
for the actual sparse signed site program. -/
def SignedSitesAt [NeZero D]
    {S : PackedHistoryCircuit.Normalized.SiteSchedule G} {extra E d Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (φ : K →+* F) (q : ℕ) (f : ℕ → ℕ) (c k n : ℕ) : Prop :=
    let eval := signedBody (cube.cubeID G)
    let lib := siteLibrary SparseExterior.driver
    let mark : Fin 8 → Option Bool := fun _ => some false
    let physical := cube.signedSiteProgram G
    let ξ := (s.τ:ℝ)/5
    let r := stretch b.ρ n
    let H := b.physical
    let W := H.word n
    let R := H.teamsPred n
    let T := f (adviceScale b.σ b.ρ n)
    let e := Wires.sortExponent (block ξ n)
    ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
    ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
      {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
      [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
      (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
      reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
      let free := freeWidth physical s.α 32 64 r W n
      let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
      ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
        let pack := fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))
        AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack ∧
        AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack ∧
        AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack

set_option maxRecDepth 4500 in
/-- All sufficiently large lengths simultaneously support the genuine fixed
signed program, sparse private library and both checked startup modes.
The uniform cutoff precedes the common advice field and every later reader. -/
theorem JointSchedule.eventually_fixed_signed_sites [NeZero D]
    {S : PackedHistoryCircuit.Normalized.SiteSchedule G} {extra E d Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (φ : K →+* F) (q : ℕ) (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ t : ℕ in atTop, SignedSitesAt G cube b φ q f c k (t+1) := by
  exact b.eventually_chosen_packet_checks (G := G) (aux := φ ∘ cube.table) (q := q) f hf c k
    (signedBody (cube.cubeID G)) (signedBody_withoutAccept _) (siteLibrary SparseExterior.driver)
    (fun _ => some false) (fun _ => (by decide : (none : Option Bool) ≠ some false))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeTimedReaderSites.lean
section

/-! # The broadcast-mode identity on the chosen reader's joint literal itself -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {common : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch common} [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
variable {R r mult tally w pins n e m g : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (reader : ChosenReader chart (R+1) r mult tally w pins)
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pins
local notation "l" => link ξ (R+1) n
local notation "a" => freeWidth physical α 32 64 r w n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (L : Routing.WireLayout (R+1) r (link ξ (R+1) n))
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a l L.header
variable (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1800000 in
/-- The site's actual startup data, including the two boot/geometry stripes and the
private half-literal of the stored directory, is the very wiring in the native mode sum. -/
theorem ChosenReader.sewn_startup_modes (modes : AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (pin : Fin indexWidth → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth l n e geo.fits
    let args := fun u => (arena).unitAddresses off (pack u)
    signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        T.publicWords T.registers args pin (ticks ξ r n) (TeamScales.width n (1/2)) (n^25) ext u := by
  intro S T G args
  have banks : (fun u => (reader.siteOperandsWith physical P S place geo.fits L.header u).bank (extra u)) =
      fun u => ((arena).operands u off (pack u)).bank (extra u) := by
    funext u
    rw [reader.siteOperands_arenaWith physical P S geo.fits valuation entry totals extension L u]
  let pub := fun u => ((arena).operands u off (pack u)).bank (extra u)
  have publicEq : T.publicWords = pub := banks
  let chosen := TimedProcessor.scaleData P lib mark geo pub regs (fun _ _ => false) T.free
  have same : T = chosen.withPacket pack :=
    congrArg (fun words => { T with publicWords := words }) publicEq
  rw [show G = wiringWith physical P (chosen.withPacket pack) indexWidth l n e geo.fits from
    congrArg (fun data => wiringWith physical P data indexWidth l n e geo.fits) same,publicEq]
  exact modes extra regs T.free pin

set_option maxRecDepth 3500 in
/-- On precisely the same jointly installed site, every packet fits and its unit
time is charged. The positive product vanishes for each malformed exterior wire. -/
theorem ChosenReader.sewn_startup_checks
    (ready : AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack)
    (rejects : AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth l n e geo.fits
    let args := fun u => (arena).unitAddresses off (pack u)
    (∀ u, let addr := args u
      addr.Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget addr.advice.count w (G.transferFrame u addr.header addr.dst)
        (G.pinLayout u addr.ibase addr.hbase addr.starbase) ≤ T.limit.val) ∧
    ∀ (pin : Fin indexWidth → Bool) ext, ¬ PositiveExterior G args pin w ext →
      (∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        T.publicWords T.registers args pin T.limit.val T.burst.val (n^25) ext u) = 0 := by
  intro S T G args
  have words : T.publicWords = fun u => ((arena).operands u off (pack u)).bank (extra u) := by
    funext u
    change (reader.siteOperandsWith physical P S place geo.fits L.header u).bank (extra u) = _
    rw [reader.siteOperands_arenaWith physical P S geo.fits valuation entry totals extension L u]
  refine ⟨?_,rejects T extra words rfl⟩
  intro u
  rw [words]
  exact ready T extra u

end Diagonal

end BorderVNP
end Computability
end OAI

end
