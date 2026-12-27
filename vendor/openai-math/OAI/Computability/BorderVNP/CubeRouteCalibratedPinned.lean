-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries
import OAI.Computability.BorderVNP.DiagonalFundedWriterCableIndex
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnique
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.FiniteCellEvaluation
import OAI.Computability.BorderVNP.PackedCompleteInnerHistory
import OAI.Computability.BorderVNP.CellPacketPhysical
import OAI.Computability.BorderVNP.PackedSewnWireRoute
import OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskMatrices
import OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsSources
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.CubeRouteScheduledGuard
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/FiniteDiagonalReceivedTerms.lean
section

/-! # Group the finite-field routed terms by their actual received shared lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment
open scoped BigOperators Classical
set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ)

/-- The two real transmission outputs visible to every successful joint
run before the independent private team choices are made. -/
def receivedWords (z : V.Public R) :
    LengthDeclaration L.dimension L.alphabet × (Symbols L.alphabet → List Bool) :=
  (z.val.declaration,z.val.shared)

/-- Exactly the declarations and full shared word arrays produced by
the genuine routed assignments of this selected terminal network. -/
abbrev Received := Set.range (V.receivedWords R)

/-- The received public class of one full checked native word. -/
def receive (z : V.Public R) : V.Received R := ⟨V.receivedWords R z,z,rfl⟩

private theorem receive_surjective : Function.Surjective (V.receive R) := fun z =>
  ⟨z.property.choose,Subtype.ext z.property.choose_spec⟩

/-- Choose one routed assignment merely to name this fiber. Its original
private work bank and private team words do not affect the fiber. -/
noncomputable def receivedRaw (a : V.Received R) : V.Raw R :=
  (V.readPublic R a.property.choose,fun _ _ => false)

/-- Full accepted words yielding a specified received class are precisely
the private fiber used by the actual owned-group traversal. -/
noncomputable def receivedFiberEquiv (a : V.Received R) :
    {z : V.Public R // V.receive R z = a} ≃ V.PublicFiber R (V.receivedRaw R a) := by
  let z := a.property.choose
  have encoded : Routed.encode (V.owners R) (V.readPublic R z) = z.val :=
    congrArg Subtype.val ((Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).apply_symm_apply z)
  have seen : V.receivedWords R z=a.val := a.property.choose_spec
  refine Equiv.subtypeEquivRight fun b => ?_
  change V.receive R b=a ↔ b.val.declaration=(Routed.encode (V.owners R) (V.readPublic R z)).declaration ∧
    b.val.shared=(Routed.encode (V.owners R) (V.readPublic R z)).shared
  rw [encoded,Subtype.ext_iff,←seen,Prod.ext_iff]
  rfl

/-- Genuine private words over a shared transmission are counted once
each. This fiber may contain many positive, negative, or zero contributions. -/
theorem value_by_received (bank : Ports bits) :
    letI : Fintype (V.Public R) := Fintype.ofEquiv _ (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply)
    letI : Finite (V.Received R) := Finite.of_surjective _ (V.receive_surjective R)
    letI : Fintype (V.Received R) := Fintype.ofFinite _
    (∑ z : V.Public R, V.publicValue R bank z) =
      ∑ a : V.Received R, ∑ z : V.PublicFiber R (V.receivedRaw R a), V.publicValue R bank z.val := by
  let : Fintype (V.Public R) := Fintype.ofEquiv _ (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply)
  let : Finite (V.Received R) := Finite.of_surjective _ (V.receive_surjective R)
  let : Fintype (V.Received R) := Fintype.ofFinite _
  refine (Fintype.sum_fiberwise (V.receive R) (V.publicValue R bank)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  exact Fintype.sum_equiv (V.receivedFiberEquiv R a) _ _ (fun _ => rfl)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedRouteReject.lean
section

/-! # Zero field contribution when the shared routing words cannot be decoded

A shared route may return before any team runs the private owned-group
instructions. Every complete family of subsequent returns must reproduce
a genuine checked declaration and the exact received shared rows. If this
pair is absent, at least one team's sum over owned-group returns is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical

variable {Team : Type*} [Fintype Team] {n b h K s w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry n b h K s → F) (length : ℕ) (codec : Cells.Codec) (prep : Code)
variable (pub : Team → Arg → Word w) (regs : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local_atom "lib" => Cells.library F codec
local_atom "ret" => Cells.terminals F codec
local_atom "fuel" => CompactMachine.nativeClock length
local_atom "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local_atom "head" => CubeTriple.installGroups table
local_atom "whole" => Code.seq (openCells table) (Code.seq prep privateReturns)

/-- If the actual private prefixes cannot all return, one of the local
bounded sums has no terms. This applies for every choice of residual clocks. -/
theorem zero_of_no_tuple (empty : ((u : Team) → Evaluator.Returns head (pub u) mac (regs u) (mem u)) → False) :
    (∏ u, boundedWeight (pub u) lib ret fuel whole (regs u) (mem u) (ticks u) burst clock) = 0 := by
  have miss : ¬ ∀ u, Nonempty (Evaluator.Returns head (pub u) mac (regs u) (mem u)) :=
    fun complete => empty (fun u => Classical.choice (complete u))
  obtain ⟨u,none⟩ := not_forall.mp miss
  apply Finset.prod_eq_zero (Finset.mem_univ u)
  rw [group_sum_stage table length codec prep (pub u) (regs u) (mem u) (ticks u) burst clock]
  exact Finset.sum_eq_zero (fun p _ => (none ⟨p.val⟩).elim)

end FiniteEvaluator.OwnedContinuation

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open TeamRows FiniteEvaluator RoutingISA TeamContraction VPVNP.BurstRAM
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (header profile cells cables maxRows stride : ℕ)
local_atom "ar" => planArena L R header profile cells cables maxRows stride
variable (decl : LengthDeclaration L.dimension L.alphabet) (group : Fin L.alphabet → Fin (R+1))
variable (shared : Symbols L.alphabet → List Bool)

omit [Fintype F] in
/-- The declaration and shared words read by a genuine complete joint family
belong to the exact finite received class of the selected field network. -/
theorem observed_received (family : TeamRows.Returns (Fin (R+1)) ar w)
    {q : NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)}
    (actual : ObservedOwned ar decl group family (V.owners R) shared q) :
    (decl,shared) ∈ Set.range (V.receivedWords R) := by
  let z := Assignment.Routed.wordsEquiv (V.owners R) L.bitWidth L.supply q
  have all := (Assignment.Routed.realizes_iff (V.owners R) Fin.valEmbedding (family.layout ar Fin.valEmbedding decl)
    (fun _ => (ar).header.packetBase) (fun _ => (ar).singleBank) (fun _ => rfl) (fun _ => rfl) q (family.observed ar decl shared)).mp actual.observed
  exact ⟨z,congrArg (fun z => (z.declaration,z.shared)) all⟩

variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (length : ℕ) (codec : Cells.Codec) (prep : Code)
variable (pub : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)
variable (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local_atom "lib" => Cells.library F codec
local_atom "ret" => Cells.terminals F codec
local_atom "fuel" => CompactMachine.nativeClock length
local_atom "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local_atom "head" => CubeTriple.installGroups table
local_atom "whole" => Code.seq (openCells table) (Code.seq prep privateReturns)

/-- A fixed physical broadcast absent from the received public fibers has
zero weight. The reconstructed histories supply both their observed words
and their actual decoded assignments. -/
theorem invalid_received_zero
    (recover : ((u : Fin (R+1)) → Evaluator.Returns head (pub u) mac (regs u) (mem u)) →
      ∃ family : TeamRows.Returns (Fin (R+1)) ar w, ∃ q, ObservedOwned ar decl group family (V.owners R) shared q)
    (invalid : (decl,shared) ∉ Set.range (V.receivedWords R)) :
    (∏ u, boundedWeight (pub u) lib ret fuel whole (regs u) (mem u) (ticks u) burst clock)=0 := by
  apply OwnedContinuation.zero_of_no_tuple table length codec prep pub regs mem ticks burst clock
  intro paths
  obtain ⟨family,q,observed⟩ := recover paths
  exact invalid (V.observed_received R header profile cells cables maxRows stride decl group shared family observed)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCellTraceSite.lean
section

/-! # Actual typed scalar reports on local packed site banks

Append the bit-major scalar report after the site's guessed and supplied
words. Locality preserves its complete guard/observation result, including
the physical padded slabs and grouped ties in a born bottom box. Summing the
real typed checker tails against the native scalar product recovers the
original packed field value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.PackedSite

open Crossing CellSparse FieldDirectory Packing.Inherited VPVNP RAMSerialization
open scoped Classical BigOperators
open private bits_left bits_right from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
open private lookupPrefix lookupSuffix reportBits_eq from OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnique
open private bitDigits from OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnique
open private prod_counted from OAI.Computability.BorderVNP.FiniteCellEvaluation

variable (s : Site) {F : Type*} [Fintype F]

/-- Exact bit-major report metadata on top of the original physical inherited site. -/
def directory (scalars digits : ℕ) : Directory :=
  {s.directory with reportedCounts := FiniteEvaluator.Reports.fields s.size scalars digits}

/-- Supplied old lanes followed by the actual scalar report bits. -/
def external {digits : ℕ} (x : Fin s.incoming → Bool) (c : Fin (Fintype.card F) → Fin digits → Bool) :=
  List.ofFn x ++ Copied.reportBits c

/-- The original packed site sees the same actual bank on all of its allocated addresses. -/
theorem observation {digits : ℕ} (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) :
    s.observe (lookup (List.ofFn g ++ external s x c)) = s.observe (bits g x) := by
  apply locality
  intro i hi
  by_cases left : i < s.work
  · exact (lookupPrefix g _ ⟨i,left⟩).trans (bits_left g x ⟨i,left⟩).symm
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt left)
    have hj : j < s.incoming := by change s.work+j < s.work+s.incoming at hi; omega
    rw [lookupSuffix]
    exact (lookupPrefix x _ ⟨j,hj⟩).trans (bits_right g x ⟨j,hj⟩).symm

/-- Each genuine report row reads its advertised scalar digit after the original entire bank. -/
theorem report_read {digits : ℕ} (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) (v : Fin (Fintype.card F)) (i : Fin digits) :
    lookup (List.ofFn g ++ external s x c) (s.size+(finProdFinEquiv (i,v)).val) = c v i := by
  rw [Site.size,Nat.add_assoc,lookupSuffix,external,lookupSuffix,reportBits_eq]
  simp only [lookup,List.head?_drop,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (i,v)).isLt,
    Fin.eta,Option.getD_some]
  exact congrArg (fun p : Fin digits × Fin (Fintype.card F) => c p.2 p.1) (finProdFinEquiv.symm_apply_apply (i,v))

private theorem word_digits (b : ℕ → Bool) (xs : List ℕ) : word b xs = FieldPowers.digits (xs.map b) := by
  induction xs with
  | nil => rfl
  | cons i is ih => cases e : b i <;> simp [word,FieldPowers.digits,e,ih]

/-- The fixed field alphabet contains every selected ID, and each little-endian
report word gives its true number of occurrences in this local observation. -/
def ValidReport {digits : ℕ} (obs : List (Bool × Option ℕ)) (c : Fin (Fintype.card F) → Fin digits → Bool) : Prop :=
  (∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F) ∧
    ∀ j : Fin (Fintype.card F), (obs.filterMap Prod.snd).count j.val = FieldPowers.digits (List.ofFn (c j))

private theorem counts {digits : ℕ} (obs : List (Bool × Option ℕ)) (g : Fin s.work → Bool)
    (x : Fin s.incoming → Bool) (c : Fin (Fintype.card F) → Fin digits → Bool) :
    countsValid (lookup (List.ofFn g ++ external s x c)) (directory s (Fintype.card F) digits).reportedCounts obs ↔
      ValidReport obs c := by
  let rows := FiniteEvaluator.Reports.fields s.size (Fintype.card F) digits
  have hlen : rows.length=Fintype.card F := by simp [rows,FiniteEvaluator.Reports.fields]
  have hd (j : Fin rows.length) :
      word (lookup (List.ofFn g ++ external s x c)) rows[j] = FieldPowers.digits (List.ofFn (c (Fin.cast hlen j))) := by
    have row : rows[j] = List.ofFn fun i : Fin digits => s.size+(finProdFinEquiv (i,Fin.cast hlen j)).val := by
      change (List.ofFn fun v : Fin (Fintype.card F) => List.ofFn fun i : Fin digits =>
        s.size+(finProdFinEquiv (i,v)).val)[j.val] = _
      rw [List.getElem_ofFn]
      rfl
    rw [row,word_digits,List.map_ofFn]
    congr 2
    funext i
    exact report_read s g x c (Fin.cast hlen j) i
  change countsValid _ rows obs ↔ _
  unfold countsValid ValidReport
  constructor
  · rintro ⟨range,mul⟩
    refine ⟨by simpa only [hlen] using range,fun j => ?_⟩
    exact (mul (Fin.cast hlen.symm j)).trans (hd (Fin.cast hlen.symm j))
  · rintro ⟨range,mul⟩
    refine ⟨by simpa only [hlen] using range,fun j => ?_⟩
    exact (mul (Fin.cast hlen j)).trans (hd j).symm

private theorem raw (scalars digits : ℕ) (b : ℕ → Bool) :
    (directory s scalars digits).weight b = (s.observe b).elim 0 (fun obs =>
      if countsValid b (directory s scalars digits).reportedCounts obs then
        if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0) := by
  have eq : (directory s scalars digits).observations b=s.directory.observations b := rfl
  unfold Directory.weight Site.observe
  rw [eq]
  by_cases pass : ∀ r ∈ s.rows, r.Valid s.boxes b
  · have hp : ∀ r ∈ (directory s scalars digits).records, r.Valid (directory s scalars digits).boxes b := pass
    cases o : s.directory.observations b <;> simp only [ite_eq_left pass,and_iff_right hp,Option.elim_none,Option.elim_some]
  · have hp : ¬(∀ r ∈ (directory s scalars digits).records, r.Valid (directory s scalars digits).boxes b) := pass
    cases o : s.directory.observations b <;> simp [pass,hp]

/-- The physical sparse directory returns its original site's sign precisely
on the correct scalar count report. A rejected packed site returns zero. -/
theorem entry {digits : ℕ} (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) :
    (directory s (Fintype.card F) digits).weight (lookup (List.ofFn g ++ external s x c)) =
      (s.observe (bits g x)).elim 0 (fun obs => if ValidReport obs c then
        if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0) := by
  rw [raw,observation s locality]
  cases h : s.observe (bits g x) <;> simp only [Option.elim_none,Option.elim_some,counts]

/-- There is one binary field report even when some original factors have
no scalar ID, or an ID representing the zero element. -/
theorem uniqueReport {digits : ℕ} (obs : List (Bool × Option ℕ))
    (range : ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : (obs.filterMap Prod.snd).length < 2^digits) :
    ∃! c : Fin (Fintype.card F) → Fin digits → Bool, ValidReport obs c := by
  let n (j : Fin (Fintype.card F)) : Fin (2^digits) :=
    ⟨(obs.filterMap Prod.snd).count j.val,(List.count_le_length ..).trans_lt fit⟩
  refine ⟨fun j => wordBits digits (n j),⟨range,fun j => by simp [bitDigits,n]⟩,?_⟩
  intro c hc
  funext j
  apply (wordBits digits).symm.injective
  apply Fin.ext
  simpa only [bitDigits,n,Equiv.symm_apply_apply] using (hc.2 j).symm

/-- On a fixed packed bank, summing the true residual checker paths and the
bit-major scalar scanner over report choices recovers the packed field output. -/
theorem residual_field {digits : ℕ} [Field F] (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (range : ∀ obs, s.observe (bits g x)=some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ obs, s.observe (bits g x)=some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ c : Fin (Fintype.card F) → Fin digits → Bool,
      ((∑ p ∈ Compact.assignmentTails (directory s (Fintype.card F) digits) [] (List.ofFn g) (external s x c),
        TeamTape.haltWeight true p.2 : ℤ) : F) *
        ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (c v))) =
      (s.observe (bits g x)).elim 0 (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) := by
  simp only [Compact.assignmentTails_sum,entry s locality]
  cases ho : s.observe (bits g x) with
  | none => simp
  | some obs =>
    simp only [Option.elim_some]
    obtain ⟨c,hc,uc⟩ := uniqueReport (F := F) obs (range obs ho) (fit obs ho)
    rw [Finset.sum_eq_single c]
    · rw [ite_eq_left hc,fieldWeight,prod_counted (Fintype.equivFin F).symm _ (range obs ho)]
      simp only [← hc.2]
      split <;> simp
    · intro b _ hb
      simp [ite_eq_right (fun h => hb (uc b h))]
    · simp

/-- The sum over all original private assignments equals the true inherited
site table on this supplied word. -/
theorem site_field {digits : ℕ} [Field F] (locality : s.Local) (x : Fin s.incoming → Bool)
    (range : ∀ (g : Fin s.work → Bool) obs, s.observe (bits g x)=some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ (g : Fin s.work → Bool) obs, s.observe (bits g x)=some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ g : Fin s.work → Bool, ∑ c : Fin (Fintype.card F) → Fin digits → Bool,
      ((∑ p ∈ Compact.assignmentTails (directory s (Fintype.card F) digits) [] (List.ofFn g) (external s x c),
        TeamTape.haltWeight true p.2 : ℤ) : F) *
        ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (c v))) =
      s.value (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) x :=
  Finset.sum_congr rfl fun g _ => residual_field s locality g x (range g) (fit g)

end FiniteDiagonal.CellTrace.PackedSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorMergedSite.lean
section

/-! # The actual merged finite cell packet and its bit-major field reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open VPVNP Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal.CellTrace RoutingISA RoutingISA.CompactMachine
open scoped BigOperators Classical

variable {D M np ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
  (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

/-- The actual physical owned-cell table treated as one inherited site. Its
private extent contains the real within-cell wires and all fully staged
work slabs, and its external extent contains just the delivered endpoints. -/
noncomputable def site : Site :=
  let D := Placement.packet N cell c siteID edgeID portID state []
  ⟨externalBase N cell c (fun v => (state v).size),suppliedSize N cell c,D.boxes,[D.records]⟩

/-- The synthetic site's directory is exactly the real rebased and merged
geometry packet before supplying its finite scalar-report addresses. -/
theorem directory_eq :
    (site N cell c siteID edgeID portID state).directory =
      Placement.packet N cell c siteID edgeID portID state [] := by
  simp [site,Site.directory,Site.rows,Placement.packet,Directory.mergeSites]

/-- Attaching the chronological bit-major report metadata does not change
any inherited box byte or private wire interval. -/
theorem report_directory (scalars digits : ℕ) :
    PackedSite.directory (site N cell c siteID edgeID portID state) scalars digits =
      Placement.packet N cell c siteID edgeID portID state
        (Reports.fields (site N cell c siteID edgeID portID state).size scalars digits) := by
  unfold PackedSite.directory
  rw [directory_eq]
  rfl

section
variable {F : Type*} [Field F] [Fintype F] (s : Site) (digits : ℕ)

/-- The actual compact native validator inputs, including the chronological
bit-major scalar report after the original delivered fields. -/
noncomputable def validator (x : Fin s.incoming → Bool) (report : Fin (Fintype.card F) → Fin digits → Bool) : CellInput :=
  ⟨PackedSite.directory s (Fintype.card F) digits,s.work,PackedSite.external s x report⟩

/-- The actual field product read by the fixed scalar routine from this
particular matrix of count bits. -/
noncomputable def reportScalar (report : Fin (Fintype.card F) → Fin digits → Bool) : F :=
  ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (report v))

/-- Summing the signed validator times the real scalar-return value over
all physical reports restores exactly the original site's full value. -/
theorem sum_validator (locality : s.Local) (x : Fin s.incoming → Bool)
    (range : ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g x) = some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g x) = some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
      ((validator s digits x report).weight : F) * reportScalar digits report) =
      s.value (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) x := by
  change (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
    ((∑ g : Fin s.work → Bool, (PackedSite.directory s (Fintype.card F) digits).weight
      (lookup (List.ofFn g ++ PackedSite.external s x report)) : ℤ) : F) * reportScalar digits report) = _
  simp only [Int.cast_sum,Finset.sum_mul,reportScalar]
  rw [Finset.sum_comm]
  have eq := PackedSite.site_field (F := F) s (digits := digits) locality x range fit
  simpa only [Compact.assignmentTails_sum] using eq

end
end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorMergedValue.lean
section

/-! # Complete staged field packets and their original owned-cell sums -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal FiniteDiagonal.FieldSiteDirectory
open Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment
open scoped BigOperators Classical
open private privateWires_append privateStaging_append from OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D M np ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
  (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
  (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
  (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)
  {F : Type*} [Field F] (values : ℕ → F)

private theorem bits_lookup {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    Inherited.bits u v = lookup (List.ofFn u ++ List.ofFn v) := by
  rw [← List.ofFn_fin_append]
  funext i
  by_cases hi : i < a+b
  · simp only [Inherited.bits,dite_eq_left hi]
    exact (by simpa only [List.append_nil] using lookup_prefix (Fin.append u v) [] ⟨i,hi⟩ :
      lookup (List.ofFn (Fin.append u v)) i = Fin.append u v ⟨i,hi⟩).symm
  · simp [Inherited.bits,hi,CellSparse.lookup]

private theorem observation_guarded (s : Site) (w : ℕ → Bool) :
    (s.observe w).elim 0 (fieldWeight values) = MergeField.guarded values s.directory w := by
  change (if ∀ r ∈ s.rows, r.Valid s.boxes w then s.directory.observations w else none).elim 0 (fieldWeight values) =
    (if ∀ r ∈ s.rows, r.Valid s.boxes w then (s.directory.observations w).elim 0 (fieldWeight values) else 0)
  by_cases pass : ∀ r ∈ s.rows, r.Valid s.boxes w
  · rw [ite_eq_left pass,ite_eq_left pass]
  · rw [ite_eq_right pass,ite_eq_right pass]
    rfl

include hs loc schema relative in
private theorem guarded_product (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) :
    let s := site N cell c siteID edgeID portID state
    (s.observe (Inherited.bits (Fin.append g a) x)).elim 0 (fieldWeight values) =
    ∏ v : {v : N.Site // cell v = c}, Placement.siteFactor N cell c siteID edgeID portID state
      (fun _ => fieldWeight values) (Placement.cellBoxes N cell c siteID state) (Placement.boxBase N cell c siteID state) g x v a := by
  intro s
  rw [observation_guarded,show s.directory = _ from directory_eq N cell c siteID edgeID portID state,bits_lookup,List.ofFn_fin_append,List.append_assoc]
  let sites := Placement.orderedSites N cell c siteID
  let merged := Placement.cellBoxes N cell c siteID state
  let base := Placement.boxBase N cell c siteID state
  let fac := fun v => Placement.siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight values) merged base g x v a
  unfold Placement.packet
  rw [MergeField.guarded_merge]
  have eq : (sites.map (fun v => MergeField.guarded values ⟨merged,
      Placement.siteRows N cell c siteID edgeID portID state base v,[]⟩
      (lookup (bank N cell c (fun u => (state u).size) g a x)))).prod = (sites.map fac).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro v _
    simpa only [List.append_nil] using Placement.guarded_siteRows N cell c siteID edgeID portID state hs g a x values merged base loc
      (fun u r hr => (schema u r hr).1) (Placement.boxBase_fits N cell c siteID state) (Placement.boxBase_read N cell c siteID state)
      (fun u => (relative u.val).reachable _) v []
  have nodup : sites.Nodup := by apply Finset.sort_nodup
  have whole : sites.toFinset = Finset.univ := by apply Finset.sort_toFinset
  exact eq.trans ((List.prod_toFinset fac nodup).symm.trans (congrArg (Finset.prod · fac) whole))

include hs loc schema relative in
/-- The physical private vector includes all incoming copies and bindings.
Eliminating those forced staging lanes gives the product of the original
site tables, at the real incoming words and the guessed inside cables. -/
theorem value_factors (T : N.Tables F)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (fieldWeight values) T)
    (x : Fin (suppliedSize N cell c) → Bool) :
    (site N cell c siteID edgeID portID state).value (fieldWeight values) x =
    ∑ g, CellAddresses.factor N cell c edgeID portID T g x := by
  let s := site N cell c siteID edgeID portID state
  let score := fun (b : Fin s.work → Bool) => (s.observe (Inherited.bits b x)).elim 0 (fieldWeight values)
  change (∑ b : Fin s.work → Bool, score b) = _
  refine ((Fin.appendEquiv (α := Bool) (guessedSize N cell c) (siteSize N cell c (fun v => (state v).size))).sum_comp score).symm.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  refine (Finset.sum_congr rfl (fun a _ => guarded_product N cell c siteID edgeID portID state hs loc schema relative values g a x)).trans ?_
  exact Placement.sum_siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight values)
    (Placement.cellBoxes N cell c siteID state) (Placement.boxBase N cell c siteID state) g x hs loc
    (fun v r hr => (schema v r hr).1) (Placement.boxBase_fits N cell c siteID state) (Placement.boxBase_read N cell c siteID state)
    (fun v => (relative v.val).reachable _) T models

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorMergedRaw.lean
section

/-! # Field reports restore the original host tensor at its two routed endpoints -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal FiniteDiagonal.FieldSiteDirectory BorderVNP.Cube Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment
open private privateWires_append privateStaging_append from OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D ns teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin ns)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)
  (bank : Ports bits) (q : Routed (b := L.bitWidth) (s := L.supply) owners) (c : L.Cell)

private noncomputable abbrev incomingBits := Placement.endSupply N L.cell c S.edgeID S.portID bank (routedEnds L owners q)

/-- Original work assignments at each site vary independently after fixing
the genuine internal wires. They realize exactly the cell's true field table. -/
theorem raw_factors :
    (∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool,
      S.rawCell L siteID owners bank q c g) =
    ∑ g, CellAddresses.factor N L.cell c S.edgeID S.portID T g (incomingBits S L owners bank q c) := by
  let score := S.rawCell L siteID owners bank q c
  let incoming := incomingBits S L owners bank q c
  refine ((Fin.appendEquiv (α := Bool) (guessedSize N L.cell c) (siteSize N L.cell c S.workWidth)).sum_comp score).symm.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  let value := fun (v : {v : N.Site // L.cell v = c}) (z : Fin (S.site v.val).work → Bool) =>
    ((S.site v.val).observe (Inherited.bits z
      (Placement.canonical N L.cell c S.edgeID S.portID v g incoming ∘ Fin.cast (S.incoming v.val)))).elim 0
        (fieldWeight S.values)
  let total := fun (z : ∀ v : {v : N.Site // L.cell v = c}, Fin (S.site v.val).work → Bool) =>
    ∏ v, value v (z v)
  calc
    _ = ∑ a, total (siteWords N L.cell c siteID S.workWidth a) := by
      apply Finset.sum_congr rfl
      intro a _
      change S.rawCell L siteID owners bank q c (Fin.append g a) = _
      simp only [rawCell,privateWires_append,privateStaging_append]
      rfl
    _ = ∑ z, total z := (siteWords N L.cell c siteID S.workWidth).sum_comp total
    _ = ∏ v, ∑ z, value v z := (Fintype.prod_sum value).symm
    _ = _ := by
      unfold CellAddresses.factor
      apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro v _
      exact S.models v.val (fun e j => (wire N L.cell c S.edgeID S.portID v e j).elim g incoming)
        (fun p j => incoming (port N L.cell c S.edgeID S.portID v p j))

/-- Eliminating the forced incidence slots of the true merged packet yields
precisely the original private-work sum at the actual independent cable ends. -/
theorem value_raw (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes) :
    (site N L.cell c siteID S.edgeID S.portID S.site).value (fieldWeight S.values) (incomingBits S L owners bank q c) =
      ∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool, S.rawCell L siteID owners bank q c g :=
  (value_factors N L.cell c siteID S.edgeID S.portID S.site S.incoming loc schema relative S.values T S.models _).trans
    (raw_factors S L siteID owners bank q c).symm

section
variable [Fintype F] (digits : ℕ)

/-- Summing exactly the native signed compact-validator output times its
actual bit-major field return over reports recovers the owned-cell
summand on this history, including true zero scalar entries. -/
theorem validator_raw (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes)
    (codes : S.values = FieldPowers.entry (Fintype.equivFin F).symm)
    (locality : (site N L.cell c siteID S.edgeID S.portID S.site).Local)
    (range : let s := site N L.cell c siteID S.edgeID S.portID S.site
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (incomingBits S L owners bank q c))=some obs →
        ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : let s := site N L.cell c siteID S.edgeID S.portID S.site
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (incomingBits S L owners bank q c))=some obs →
        (obs.filterMap Prod.snd).length < 2^digits) :
    let s := site N L.cell c siteID S.edgeID S.portID S.site
    (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
      ((validator s digits (incomingBits S L owners bank q c) report).weight : F) * reportScalar digits report) =
    ∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool, S.rawCell L siteID owners bank q c g := by
  intro s
  rw [sum_validator s digits locality _ range fit,←codes]
  exact value_raw S L siteID owners bank q c loc schema relative

end
end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorMergedOwned.lean
section

/-! # Independent scalar-report matrices for the real owned host rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited Packing.CellAddresses FiniteDiagonal
open BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment FieldSiteDirectory
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})

/-- The exact fully staged sparse site and its delivered field word at an
owned row ordinal. -/
noncomputable abbrev rowSite (i : Fin rows.length) :=
  site N L.cell (order i).val V.siteID S.edgeID S.portID S.site

/-- Ordered delivered data at the physical source and destination ends,
followed by the genuine external arguments of this host cell. -/
noncomputable abbrev rowInput (i : Fin rows.length) :=
  Placement.endSupply N L.cell (order i).val S.edgeID S.portID bank
    (routedEnds L (V.owners R) (V.readPublic R z))

/-- The true integer signed-validator weight times the true field scalar
return from this particular native row. -/
noncomputable def rowScore (i : Fin rows.length) (claim : Fin (Fintype.card F) → Fin digits → Bool) : F :=
  ((validator (rowSite V R z u rows order i) digits (rowInput V R bank z u rows order i) claim).weight : F) *
    reportScalar digits claim

/-- Summing the genuine bit-major reports independently for all owned
rows produces the exact host factor of the checked global public term. -/
theorem owned_validators (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes)
    (codes : S.values = FieldPowers.entry (Fintype.equivFin F).symm)
    (locality : ∀ i, (rowSite V R z u rows order i).Local)
    (range : ∀ i, let s := rowSite V R z u rows order i
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (rowInput V R bank z u rows order i))=some obs →
        ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ i, let s := rowSite V R z u rows order i
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (rowInput V R bank z u rows order i))=some obs →
        (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ claims : TaskReadback.Matrices F digits rows, ∏ i,
      rowScore V R bank z u digits rows order i (claims i)) =
    ∏ c : {c : L.Cell // V.cellOwner R z c = u},
      ∑ g, S.rawCell L V.siteID (V.owners R) bank (V.readPublic R z) c.val g := by
  rw [← Fintype.prod_sum]
  refine (Finset.prod_congr rfl (fun i _ => validator_raw S L V.siteID (V.owners R) bank (V.readPublic R z) (order i).val
    digits loc schema relative codes (locality i) (range i) (fit i))).trans ?_
  exact order.prod_comp (fun c => ∑ g, S.rawCell L V.siteID (V.owners R) bank (V.readPublic R z) c.val g)

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorMergedHostRows.lean
section

/-! # Field host factors from the actual owned-row RAM

The signed dispatch scans global call rows. The field scanner traverses compact
local rows. Both products use the same physical cell, by the rank computed from
the stored owner column. The local matrix comes from the bit-major report bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {F : Type*} [Field F] [Fintype F] {Orig : Type} {w : ℕ}

/-- The product of native signed validators on the physical global owner scan,
expressed in the compact local rank of each true seven-word task row. -/
theorem owned_product (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (m : Memory w)
    (value : ℕ → ℤ) (owners : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c) :
    let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
    ((f.ownedRows m 0 f.count).map (fun c => value (l.before raw c))).prod =
      ∏ i : Fin (l.before raw l.cells), value i.val := by
  intro f
  have addr (i : Fin f.count) : f.address i.val=l.call i.val := by
    simp [f,CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.add_comm,Nat.mul_comm]
  have eq := f.ownedRows_product m (Equiv.refl (Fin l.cells)) (fun c => value (l.before raw c))
    (fun c => l.owner raw c.val) (fun c => value (l.before raw c.val))
    (fun i => (addr i) ▸ owners i.val i.isLt) (fun _ _ => rfl)
  refine eq.trans ?_
  change (∏ c : Fin l.cells, if l.owner raw c.val=l.team then value (l.before raw c.val) else 1)=_
  rw [← Finset.prod_filter,Finset.prod_subtype (p:=fun c : Fin l.cells => l.owner raw c.val=l.team) _ (by simp)]
  exact (TypedTaskBuilder.ownedOrder l raw).prod_comp (fun i => value i.val)

/-- The signed validator and scalar products on the true RAM have one joint
factor for each local ownership ordinal. -/
theorem hostFactor_rows (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (pub : Arg → Word w) (m : Memory w) (frame : CellDispatch.Frame.ofMemory pub m=⟨l.team,l.calls,l.cells⟩)
    (owners : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c) :
    (inputs l raw owned supplied digits claims).hostFactor pub m =
      ∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
        Merged.reportScalar (digits i.val) (claims i.val) := by
  rw [Cells.Inputs.hostFactor,frame]
  let count := l.before raw l.cells
  let validator := fun i => (TypedBatch.cellInput (owned i).placed).weight
  change (((((⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame).ownedRows m 0 l.cells).map
      (fun c => validator (l.before raw c))).prod : ℤ) : F) *
      ((List.range count).map (fun i => Merged.reportScalar (digits i) (claims i))).prod=_
  rw [owned_product l raw m validator owners,Int.cast_prod]
  have rng : List.range count=List.ofFn (fun i : Fin count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [rng,List.map_ofFn,List.prod_ofFn,← Finset.prod_mul_distrib]
  rfl

/-- Exact host factors at the true memory returned by the supplemental splice.
The global owner words used here were written by the task producer and
survive the actual splice. -/
theorem hostFactor_after_splice (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (pub : Arg → Word w) (m : Memory w) (published : readings m=l.published raw)
    (apart : MetaOutside l (l.before raw l.cells) owned) {n : ℕ}
    (ready : Cells.Prepared (inputs l raw owned supplied digits claims) pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) n) :
    let after := Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)
    (inputs l raw owned supplied digits claims).hostFactor pub after =
      ∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
        Merged.reportScalar (digits i.val) (claims i.val) := by
  intro after
  apply hostFactor_rows
  · unfold CellDispatch.Frame.ofMemory
    rw [show (pub 0).val=l.frame from ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  · intro c hc
    have kept := Batch.preserve m (fun j => (owned j).cell) (i:=0) (Nat.zero_le (l.before raw l.cells))
      (l.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
    change readings after (l.call c)=_
    rw [show readings after (l.call c)=readings m (l.call c) from congrArg Fin.val kept,published]
    exact l.published_owner raw ready.room hc

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedLookupReports.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Signed table IDs survive every actual local report assignment -/

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyMaterialize DiagonalTallyRAM

variable {w : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- A cell publishes its guessed tail inside its receive bank. All remaining
report writes start in the pre-task or later descriptor allocation. -/
theorem ReportAllocation.bank_or_pre (h : ReportAllocation pre post banks l cs q)
    (seg : ReportWrite) (hs : seg ∈ cellWrites cs q) :
    seg.address+seg.data.length ≤ banks.bankStart+banks.cells*banks.stride ∨ pre.start ≤ seg.address := by
  rcases cellWrites_range cs q seg hs with streams|⟨c,hc,r⟩
  · right
    have a : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
    have b := h.preBefore
    have p : post.start ≤ post.packed := by
      simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
    have t : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
    have u : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
    simp only [cursorRange,h.initial,ReportWrite.within] at streams
    omega
  · obtain ⟨base,room⟩ := h.receiving c hc
    have ordinal := Nat.mul_le_mul_right banks.stride (h.bankNumber c hc)
    rw [Nat.succ_mul] at ordinal
    change c.external = banks.bankStart+c.number*banks.stride at base
    simp only [cellRange,ReportWrite.within,h.widths,h.supplement,h.counters,
      BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at r
    omega

/-- All reported assignments, including rows later rejected by their cells,
preserve each protected primary, incoming packet or fixed-deck operand. -/
theorem ReportAllocation.read_before_tasks (h : ReportAllocation pre post banks l cs q)
    {m : Memory w} {pub : Arg → Word w} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (r : Returns prepareCellReports pub mac s m) (addr : ℕ)
    (clear : addr ≠ l.frame+35) (early : addr<banks.bankStart ∨
      (banks.bankStart+banks.cells*banks.stride ≤ addr ∧ addr<pre.start)) :
    r.val.2.2 addr=m addr := by
  let E := assignedReportReturnEquiv seed mac s
  let rows := E.symm r
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape = rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have actual : ReportAllocation pre post banks l rows.val q := same ▸ h.tape _ _
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  change readings (E (E.symm r)).val.2.2=_ at image
  rw [E.apply_symm_apply,prepareWrites_image] at image
  apply Fin.ext
  change readings r.val.2.2 addr=readings m addr
  rw [image]
  apply writes_outside
  intro seg hs
  rcases List.mem_append.mp hs with cell|last
  · have lo := actual.aboveBankStart seg cell
    have gap := actual.bank_or_pre seg cell
    omega
  · rcases List.mem_singleton.mp last with rfl
    change addr<l.frame+35 ∨ l.frame+35+1 ≤ addr
    omega

end DiagonalTallyCellReports

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open RoutingISA.Evaluator BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
local_atom "X" => gadgetLookup a pub owner team demand A
local_atom "deckEnd" => CubeConstants.arenaEnd a.cube.stop a.id

/-- At every actual report return the fixed cube ID, selected references, and
all their source words are the ones recovered on the original owned return. -/
theorem wordPrepared_on_reports (V : SignedPrep.Visits a.id pub mac s m)
    (H : OpenSuffix.Inputs)
    (prepared : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (packet : A.packetBase=a.cube.header.packetBase)
    (primary : (pub 0).val+112 ≤ a.cube.header.packetBase)
    (placement : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H (pub 0).val (readings V.owned.val.2.2) w)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (frame : l.frame=(pub 0).val) (start : banks.bankStart=a.cube.cellBank)
    (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride) :
    CubePacket.WordPrepared X a.id pub V.reports.val.2.2 := by
  have past : a.cube.stop ≤ deckEnd := by simp only [CubeConstants.arenaEnd,CubeConstants.idBase]; omega
  have locus {j : ℕ} (read : CubePacket.ReadAt X pub j) := gadgetLookup_readAt a pub owner team demand A packet read
  have controls := OpenSuffix.placed_words H a.cube a.before deckEnd X ready placement V.controls.property
    primary past a.constants_le_before (fun _ => locus)
  apply CubePacket.WordPrepared.transfer X prepared
  intro addr read
  refine Eq.trans (alloc.read_before_tasks seed mac _ V.reports addr ?_ ?_) (controls addr read)
  · rcases locus read with ⟨j,hj,rfl⟩ | h | h
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · omega
    · have headEnd := alloc.frameBefore
      have banksEnd := a.literal_bounds.1
      omega
  · rcases locus read with ⟨j,hj,rfl⟩ | h | h
    · left
      have hr := alloc.frameBefore
      simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · exact Or.inl (start ▸ h.2)
    · right
      rw [start,count,stride,a.literal_bounds.1]
      exact ⟨h.1,h.2.trans_le a.constants_le_before⟩

end RoutingISA.SignedTaskArena

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyMaterialize DiagonalTallyRAM

variable {w : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {a : SignedTaskArena.Layout} {banks : CellBanks.Layout}
    (alloc : ReportAllocation a.before a.after banks l cs q)

include alloc

/-- Reads of a report operand occupy a receive bank, an allocated supplement
word, or a post-task descriptor word. None intersects the fragment tables. -/
theorem ReportAllocation.signedOperand_region (addr : ℕ) (read : operandReads q.descriptors (cellOperands cs q) addr)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) :
    a.cube.cellBank ≤ addr ∧ (addr<a.fragments.start ∨ (a.fragments.limit≤addr ∧ addr<a.before.merged) ∨
      a.after.start≤addr) := by
  have cubeEnd := a.literal_bounds
  have zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by rw [start,count,stride,zero,cubeEnd.1]
  have zeroHi : l.zeroAddr<a.before.start := by rw [zero]; omega
  have loc := alloc.read_extent zeroLo zeroHi read
  have pp : a.after.start ≤ a.after.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have base : a.fragments.limit=a.before.start := rfl
  have low : a.cube.stop < a.fragments.start := by
    change a.cube.stop < CubeConstants.arenaEnd a.cube.stop a.id
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  refine ⟨start ▸ loc.1,?_⟩
  rcases cell_reads_covered cs q addr read with ⟨seg,hs,lo,hi⟩|rfl
  · have disjoint := alloc.bank_or_pre seg hs
    rw [start,count,stride,cubeEnd.1] at disjoint
    rcases loc.2.1 with small|big <;> omega
  · omega

variable {m : Memory w} {pub : Arg → Word w} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)

/-- The true guessed owned-cell report supplies the exact descriptor inputs
and their count on its returning memory, for every possible proposed report. -/
theorem receivedOperands (r : Returns prepareCellReports pub mac s m)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zeroAddr : l.zeroAddr=a.cube.stop) (zero : (m l.zeroAddr).val=0) (wpos : 0<w)
    (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w) :
    let rr := cellsOfTape cs ((reportReturnEquiv seed mac s).symm r)
    supplied r.val.2.2 (cellEnd rr q) q.descriptors (cellOperands rr q) ∧
      (r.val.2.2 ((pub 0).val+35)).val=(cellOperands rr q).length := by
  let E := reportReturnEquiv seed mac s
  intro rr
  have lo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by rw [start,count,stride,zeroAddr,a.literal_bounds.1]
  have hi : l.zeroAddr<a.before.start := zeroAddr ▸ (Nat.le_add_right a.cube.stop 1).trans_lt a.literal_bounds.2
  have got := reportReturnEquiv_supplied alloc seed mac s (E.symm r) lo hi zero wpos dim width source
  have post := (reportReturnEquiv_spec seed mac s (E.symm r)).2.2
  change supplied (E (E.symm r)).val.2.2 _ _ _ at got
  change readings (E (E.symm r)).val.2.2=_ at post
  rw [E.apply_symm_apply] at got post
  refine ⟨got,?_⟩
  change readings r.val.2.2 ((pub 0).val+35)=_
  rw [seed.framePointer,post,Function.update_self]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteCalibratedPreparation.lean
section

/-! # The physical wire layout obtained from the genuine guarded schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

/-- The common native table fixes both routed directions of every physical block.
The header length is chosen before scheduling and is independent of its payload. -/
def scheduledWire {N r link : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (header : ℕ)
    (teams : N = tab.teams) (enough : 2 < tab.teams)
    (fits : ∀ x y, header+legLoad enough (tab.widthMatrix row) x y+legLoad enough (tab.widthMatrix row) y x ≤ r*link) :
    WireLayout N r link := by
  subst N
  exact ⟨enough,tab.widthMatrix row,header,fun b => fits b.val.1 b.val.2⟩

theorem scheduledWire_fields {N r link : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (header : ℕ)
    (teams : N = tab.teams) (enough : 2 < tab.teams)
    (fits : ∀ x y, header+legLoad enough (tab.widthMatrix row) x y+legLoad enough (tab.widthMatrix row) y x ≤ r*link) :
    let L := scheduledWire tab row header teams enough fits
    L.header = header ∧ L.width = tableWidth tab row teams := by
  subst N
  exact ⟨rfl,rfl⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local_atom "entries" => List.length (D.directory pp lp)
local_atom "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local_atom "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local_atom "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local_atom "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local_atom "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local_atom "BF" => fun u => G.transferFrame u header (dst u)
local_atom "weights" => LocalRow.weightLayout ar frame (Fin.val (Prod.fst decl))
local_atom "teamLayout" => LocalRow.teamLayout ar R

/-- Recover the true wire allocation and a joint pre-route certificate from the physical public
schedules. The actual budget guard supplies its capacity. -/
theorem calibrated_sharedRoutePrepared {α ξ : ℝ} {scale : ℕ} (calibrated : RouteRecords.FitsLinksAt α ξ scale)
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (done : ∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u))
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t)
    (orig : ℕ → ℕ) {A : Type*} [Fintype A]
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d) (recv : A → Fin ar.cells) (size : A → ℕ)
    (image : GroupWeights.PhysicalImage weights orig ar.header.blocks ar.b ar.K ar.h decl label recv size)
    (setup : GroupWeights.CheckedFrame weights teamLayout orig w (TeamScales.exterior ξ r scale))
    (order : Fin entries ≃ A) (sizes : ∀ i : Fin entries, (D.directory pp lp)[i.val].width = size (order i))
    (cells : ∀ i : Fin entries, owner (D.directory pp lp)[i.val].cell = group (label (recv (order i)) decl.1))
    (sourceTeams : D.teams = R+1) (storage : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (procs : 0 < D.processors) (fields : 0 < D.fields) (fieldBound : D.fields ≤ 2) (block : 0 < D.block)
    (literalRoom : D.literal ≤ TeamScales.literal α scale)
    (teamRoom : (ar.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (header : ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (linkRoom : link = TeamScales.link ξ ar.teams scale)
    (accepted : ∀ {v mv fs}, Runs (pub 0) (mac 0) (LocalRow.groupPrefix ar.n (Tally.selectorWidth ar.n ar.K ar.h))
      (startReg 0) (initial 0) fs v mv →
      GroupWeights.ScheduleResult weights teamLayout orig (readings mv) ∧
      ∀ x : Fin ar.header.d, readings mv (ar.ownerBase+x.val) = (group x).val) :
    ∃ L : WireLayout (R+1) r link, L.header = header ∧ L.width = tableWidth tab row teamCount ∧
      SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) ∧
        (sharedLayout).Fits w (readings (H u).sharedInput) ∧
        SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  obtain ⟨v,mv,fs,_,_,_,_,_,run,_,_,_⟩ := (H 0).groupBudget
  obtain ⟨sched,owners⟩ := accepted run
  obtain ⟨rowFit,capacity⟩ := RouteRecords.groupPrefix_table_room calibrated ((BF) 0) (base 0) setup run sched image
    D pp lp order sizes owner group cells owners tab rfl teamCount enough sourceTeams storage procs fields fieldBound
    block processors literalRoom teamRoom headerRoom linkRoom
  have cap : ∀ x y, header+legLoad enough ((tab).widthMatrix row) x y+legLoad enough ((tab).widthMatrix row) y x ≤ r*link := by
    intro x y
    rw [Nat.mul_comm r link]
    exact capacity x y
  let L := scheduledWire tab row header teamCount enough cap
  obtain ⟨length,wid⟩ := scheduledWire_fields tab row header teamCount enough cap
  have rooms (u : Fin (R+1)) (x y : Fin ar.teams) :
      L.header+legLoad enough ((tab).widthMatrix row) x y+legLoad enough ((tab).widthMatrix row) y x ≤
        (G.transferFrame u L.header (dst u)).capacity := by
    rw [length]
    change _ ≤ link*r
    rw [Nat.mul_comm link r]
    exact cap x y
  have physical (u : Fin (R+1)) : ProfileRouteInputs ((PF) u) (G.transferFrame u L.header (dst u))
      (pub u) (guess u) (initial u) := length.symm ▸ sources u
  have fit (u : Fin (R+1)) : (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val := length.symm ▸ frameFit u
  obtain ⟨prepared,actual⟩ := SharedRoutePrepared.of_complete_schedules (wire := L) H done teamCount enough wid space
    arenaFit rowFit rooms low base pointers physical inputRoom subRoom fit cell id width placement bounds slabs processors literal
  exact ⟨L,length,wid,prepared,fun u => (actual u).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteExteriorTables.lean
section

/-! # Equality of the actual ordered tables and physical wire layouts across exteriors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical Packing.Directory RoutingISA

/-- Equality of the native routing columns only requires equal receivers at cells present in the compact data list. -/
theorem combinedRow_congr {R a q : ℕ} {xs ys : List Row} {left right : ℕ → Fin (R+1)}
    (blocks K h : ℕ) (D : LengthDeclaration a q) {g g' : Fin q → Fin (R+1)}
    (data : xs=ys) (hosts : ∀ i : Fin xs.length, left xs[i.val].cell=right xs[i.val].cell) (groups : g=g') :
    combinedRow xs left blocks K h D g = combinedRow ys right blocks K h D g' := by
  subst ys
  subst g'
  funext k
  unfold combinedRow
  split
  · rename_i hk
    cases e : (ordinal xs.length q).symm ⟨k,hk⟩ with
    | inl i => simp only [Sum.elim_inl,dataRow,hosts i]
    | inr p => rfl
  · rfl

end Cube.RouteRecords

namespace Routing.WireLayout

/-- Header and width uniquely determine the full typed four-region wire layout. -/
theorem eq_of_fields {N r link : ℕ} (L M : WireLayout N r link) (head : L.header=M.header) (wid : L.width=M.width) :
    L=M := by
  cases L
  cases M
  cases head
  cases wid
  rfl

end Routing.WireLayout

namespace TeamContraction

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube BorderVNP.Cube.Physical Packing.Directory

/-- The computed table on each exterior, at exactly the frame and count read by the native route. -/
def exteriorTable (a : CubeArena.Layout) (frame : ℕ) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) :=
  a.table frame ((D.directory pp lp).length+a.header.d.choose 2)

/-- The common four columns, indexed by their genuine populated ordinal. -/
noncomputable def exteriorRows {R : ℕ} (a : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration a.n a.header.d) (group : Fin a.header.d → Fin (R+1)) :=
  RouteRecords.combinedRow (D.directory pp lp) owner a.header.blocks a.K a.h decl group

/-- If the same network and source placements produced the native owners, the entire routing table and
typed wire allocation agree across the two exterior inputs. Slots outside the populated data list may
have arbitrary values in either placement memory. -/
theorem exterior_tables_of_placement {R r link : ℕ} {T : Type*} (ref : T)
    (a : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ) (frame : ℕ)
    {I : Type*} [Fintype I] (cell : I → Fin a.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (place : ∀ t, BankPlacement D (pp t) (lp t) I cell id width) (keys : ∀ t k, (place t).key k=(place ref).key k)
    (bound : D.DestinationBounds) (owner : T → ℕ → Fin (R+1)) (decl : LengthDeclaration a.n a.header.d)
    (group : T → Fin a.header.d → Fin (R+1))
    (owners : ∀ t, group t=group ref ∧ ∀ c < a.cells, owner t c=owner ref c)
    (L : T → WireLayout (R+1) r link) (header : ℕ) (teams : R+1=a.teams)
    (calibrated : ∀ t, (L t).header=header ∧ (L t).width=tableWidth (exteriorTable a frame D (pp t) (lp t))
      (exteriorRows a D (pp t) (lp t) (owner t) decl (group t)) teams) :
    ∀ t, D.directory (pp t) (lp t)=D.directory (pp ref) (lp ref) ∧
      exteriorTable a frame D (pp t) (lp t)=exteriorTable a frame D (pp ref) (lp ref) ∧
      exteriorRows a D (pp t) (lp t) (owner t) decl (group t) =
        exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref) ∧ (L t).width=(L ref).width ∧ L t=L ref := by
  intro t
  have data := (place t).directory_eq (place ref) (keys t) bound
  have tab : exteriorTable a frame D (pp t) (lp t) = exteriorTable a frame D (pp ref) (lp ref) := by
    simp only [exteriorTable,data]
  have row : exteriorRows a D (pp t) (lp t) (owner t) decl (group t) =
      exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref) :=
    RouteRecords.combinedRow_congr _ _ _ _ data (fun i => (owners t).2 _ (BankPlacement.populated_cell_lt (place t) bound i)) (owners t).1
  have sameWidth : (L t).width=(L ref).width := by
    rw [(calibrated t).2,(calibrated ref).2,row]
    exact congrArg (fun count : ℕ => tableWidth (a.table frame (count+a.header.d.choose 2))
      (exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref)) teams) (congrArg List.length data)
  exact ⟨data,tab,row,sameWidth,WireLayout.eq_of_fields _ _ ((calibrated t).1.trans (calibrated ref).1.symm) sameWidth⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRoutePackedExteriorLayouts.lean
section

/-! # Physical wire-layout independence for genuine exterior-indexed public executions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena CubeHeaderInstall Crossing Physical MeanChoice LabelIndex
open BorderVNP.TeamContraction BorderVNP.Routing BorderVNP.RoutingISA.Transmission

/-- All executions on the common packed network and copied header yield one compact data list, one ordered
routing table, and one typed wire layout. The common group and cell owners follow from the label and
directory programs on the separate processor memories. The calibrated layout fields are the actual
outputs of the public budget guard and descriptor writers. -/
theorem packed_exterior_layouts {R w D : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (banks afterLabels : T → Bank w) (mem selected : T → Memory w)
    (trace : T → List (TeamRAM.Event w)) (final : T → ℕ → ℕ)
    (f : T → BroadcastFrame) (old : T → Fin 81 → Word w)
    (fresh profile gates outputs bits off ell : ℕ) (raw : List Bool)
    (pins : ∀ u, BootPins (pub u) (f u) (jointFields (a.extension (old u)) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw (mem u))
    (fit : ∀ u, LabelPrefixFits (pub u 0).val w (readings (mem u)))
    (labelRun : ∀ u, Runs (pub u) (mac u) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (banks u) (mem u) (trace u) (afterLabels u) (selected u))
    (count : ∀ u, readings (mem u) ((pub u 0).val+11)=a.cells) (room : a.stop < 2^w)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1) (positive : 0 < a.header.d)
    {P : Type*} {pinWidth : P → ℕ} (N : Network D P pinWidth) (cell : N.Site → Fin a.cells)
    {A : Type*} [Fintype A] (recv : A → Fin a.cells) (width : A → ℕ)
    {r link : ℕ} (directory : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ)
    {I : Type*} [Fintype I] (hostCell : I → Fin a.cells) (id : I ↪ ℕ) (bitsAt : I → ℕ)
    (placed : ∀ u, Packing.Directory.BankPlacement directory (pp u) (lp u) I hostCell id bitsAt)
    (keys : ∀ u k, (placed u).key k=(placed ref).key k) (bounds : directory.DestinationBounds)
    (L : T → WireLayout (R+1) r link) (teams : R+1=a.teams) :
    let dir := fun u => LabelIndex.layout (pub u 0).val (readings (mem u))
    let cells := fun u => finCongr ((count u).symm : a.cells=(dir u).cells)
    let input := fun u => powerHeaderImage a (f u).dst (readings (selected u))
    let group := fun u (g : Fin a.header.d) => TeamNative.owner R ((weightLayout a frame axis.val).weight (input u)) g.val
    let owner := fun u => a.receivingOwner frame axis R (input u)
    ∀ (edges : ∀ u, N.CrossingEdge cell ↪ Fin (dir u).cableCount) (data : ∀ u, A ↪ Fin (dir u).deliveryCount),
      (∀ u, RowPlacement (networkRows N cell recv width) (fromTables (dir u) (readings (mem u)) (fit u).endpoints)
        (cells u) ((edges u).sumMap (data u))) →
      (∀ u, NativeEntry a frame controls axis R (input u) (readings (mem u)) (final u)) →
      (∀ u, DirectorySources a frame controls axis (fun m => a.ScannerWords frame (team u).val axis.val
        (fun g => (group u g).val) (readings (pub u)) m rows) w (final u)) →
      (∀ u, (L u).header=raw.length ∧ (L u).width=tableWidth (exteriorTable a frame directory (pp u) (lp u))
        (exteriorRows a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u)) teams) →
      ∀ u, directory.directory (pp u) (lp u)=directory.directory (pp ref) (lp ref) ∧
        exteriorTable a frame directory (pp u) (lp u)=exteriorTable a frame directory (pp ref) (lp ref) ∧
        exteriorRows a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u) =
          exteriorRows a directory (pp ref) (lp ref) (owner ref) ⟨axis,rows⟩ (group ref) ∧
        (L u).width=(L ref).width ∧ L u=L ref := by
  intro dir cells input group owner edges data labelPlace native sources calibrated
  have owners := packed_exterior_owners team ref a frame controls axis pub mac banks afterLabels mem selected trace final
    f old fresh profile gates outputs bits off ell raw pins fit labelRun count room rows axes positive
    N cell recv width edges data labelPlace native sources
  exact exterior_tables_of_placement ref a directory pp lp frame hostCell id bitsAt placed keys bounds
    owner ⟨axis,rows⟩ group owners L raw.length teams calibrated

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteCommonSchedules.lean
section

/-! # Common native writer receipts at the actual joint public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena CubeHeaderInstall Crossing Physical MeanChoice LabelIndex
open BorderVNP.TeamContraction BorderVNP.Routing BorderVNP.RoutingISA.Transmission

/-- Canonicalize every received eleven-stage writer receipt on the exact nine-stage prefix of
its own run. Directory, symbol owner and receiving-cell agreement follow from the original
placements and the two native label passes. All processor states and trace words are retained. -/
theorem packed_returned_writers {R w D : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (banks afterLabels : T → Bank w) (mem selected : T → Memory w)
    (trace : T → List (TeamRAM.Event w))
    (f : T → BroadcastFrame) (old : T → Fin 81 → Word w)
    (fresh profile gates outputs bits off ell : ℕ) (raw : List Bool)
    (pins : ∀ u, BootPins (pub u) (f u) (jointFields (a.extension (old u)) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw (mem u))
    (fit : ∀ u, LabelPrefixFits (pub u 0).val w (readings (mem u)))
    (labelRun : ∀ u, Runs (pub u) (mac u) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (banks u) (mem u) (trace u) (afterLabels u) (selected u))
    (count : ∀ u, readings (mem u) ((pub u 0).val+11)=a.cells) (room : a.stop < 2^w)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1) (positive : 0 < a.header.d)
    {P : Type*} {pinWidth : P → ℕ} (N : Network D P pinWidth) (cell : N.Site → Fin a.cells)
    {A : Type*} [Fintype A] (recv : A → Fin a.cells) (width : A → ℕ)
    (directory : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ)
    {I : Type*} [Fintype I] (hostCell : I → Fin a.cells) (id : I ↪ ℕ) (bitsAt : I → ℕ)
    (placed : ∀ u, Packing.Directory.BankPlacement directory (pp u) (lp u) I hostCell id bitsAt)
    (keys : ∀ u k, (placed u).key k=(placed ref).key k) (bounds : directory.DestinationBounds)
    (ports : T → Pins.Layout) (preTicks : T → ℕ) (pass : T → Prop) (regs : T → Bank w) (memOut : T → Memory w)
    (events : T → List (TeamRAM.Event w)) (who : ∀ u, (f u).team=(team u).val) :
    let dir := fun u => LabelIndex.layout (pub u 0).val (readings (mem u))
    let cells := fun u => finCongr ((count u).symm : a.cells=(dir u).cells)
    let input := fun u => powerHeaderImage a (f u).dst (readings (selected u))
    let group := fun u (g : Fin a.header.d) => TeamNative.owner R ((weightLayout a frame axis.val).weight (input u)) g.val
    let owner := fun u => a.receivingOwner frame axis R (input u)
    ∀ (edges : ∀ u, N.CrossingEdge cell ↪ Fin (dir u).cableCount) (data : ∀ u, A ↪ Fin (dir u).deliveryCount),
      (∀ u, RowPlacement (networkRows N cell recv width) (fromTables (dir u) (readings (mem u)) (fit u).endpoints)
        (cells u) ((edges u).sumMap (data u))) →
      (∀ u, TestRun (pub u) (mac u) (.block (beforeWriters a.n (Tally.selectorWidth a.n a.K a.h))) (banks u)
        (mem u) (preTicks u) (pass u) (fun z => WriterSources a frame controls (f u).team R ⟨axis,rows⟩ (group u)
          (readings (pub u)) (input u) (readings (mem u)) z.mem w)) →
      ∀ H : ∀ u, WriterHistory a.n (Tally.selectorWidth a.n a.K a.h) (pub u) (mac u) (banks u) (mem u)
        (events u) (regs u) (memOut u),
      (∀ u, ReturnedWriters a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u) (ports u) (H u)) →
      ∀ u, pass u ∧ ReturnedWriters a directory (pp ref) (lp ref) (owner ref) ⟨axis,rows⟩ (group ref) (ports u) (H u) := by
  intro dir cells input group owner edges data labelPlace before H done
  have post u := (before u).sound (H u).prefixRun
  have owners := packed_exterior_owners team ref a frame controls axis pub mac banks afterLabels mem selected trace
    (fun u => readings (H u).dataInput) f old fresh profile gates outputs bits off ell raw pins fit labelRun count
    room rows axes positive N cell recv width edges data labelPlace (fun u => (post u).2.1)
    (fun u => by rw [← who u]; exact (post u).2.2)
  intro u
  exact ⟨(post u).1,(done u).congr_tables ((placed u).directory_eq (placed ref) (keys u) bounds) (placed ref)
    bounds (owners u).2 (owners u).1⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteCalibratedPinned.lean
section

/-! # Constructing the joint route on the actual pinned public schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local_atom "entries" => List.length (D.directory pp lp)
local_atom "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local_atom "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local_atom "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local_atom "BF" => fun u => G.transferFrame u header (dst u)

/-- Bind the table's size, every receiving cell, the group histogram, its scaled guard, and the link
capacities to the real pre-scheduling word image at team zero. The canonical receipts of all teams
come from their actual eleven-stage returns. The only preliminary wire parameter is the length of
the common header. -/
theorem pinned_sharedRoutePrepared {α ξ : ℝ} {scale : ℕ} (calibrated : RouteRecords.FitsLinksAt α ξ scale)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (teamCount : R+1=ar.teams) (enough : 2 < ar.teams) (space : entries+ar.header.d.choose 2 ≤ ar.maxRows)
    (arenaFit : ar.stop < 2^w) (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val=frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0=Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (procs : 0 < D.processors) (fieldBound : D.fields ≤ 2) (block : 0 < D.block)
    (literalRoom : D.literal ≤ TeamScales.literal α scale)
    (teamRoom : (ar.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (header : ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (linkRoom : link=TeamScales.link ξ ar.teams scale)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ) (profile : List Bool) (claims : List (List Bool))
    (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap) (selected : Memory w) {fs reg}
    (labelRun : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) fs reg selected) :
    let f := (BF) 0
    let raw := padded (spelling (profile++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh profile.length gates outputs bitWidth w ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
    let fields := jointFields (ar.extension old) fresh profile.length gates outputs bitWidth off ell
      ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) rawDecl.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (rawDecl.2 p j)⟩
    let orig := powerHeaderImage ar f.dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun g : Fin ar.header.d => TeamNative.owner R (wl.weight orig) g.val
    let owner := ar.receivingOwner frame axis R orig
    let g := ar.sharedRows frame axis.val entries
    let row := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
    BootPins (pub 0) f fields raw (initial 0) → ar.header=physical → f.dst+raw.length ≤ ar.header.header →
      0 < ar.header.d → 0 < ar.header.blocks → 0 < bankWidth ar.n ar.b ar.h ar.K ar.s →
      LabelPrefixFits frame w (readings (initial 0)) → readings (initial 0) (frame+11)=ar.cells →
      (old 0).val=TeamScales.exterior ξ r scale → 1000000 < 2^w → 1000000*TeamScales.exterior ξ r scale*(R+1) < 2^w →
      declarationInRange rawDecl → 1000000*(ar.stop+3*D.teams*(D.processors*D.literal))+2*ar.stop < 2^w →
      (∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u)) →
      ∃ L : WireLayout (R+1) r link, L.header=header ∧ L.width=tableWidth tab row teamCount ∧
        SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
        ∀ u, g.Emitted (readings (H u).sharedInput) (readings (final u)) ∧ g.Fits w (readings (H u).sharedInput) ∧
          SymbolFrame g (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  intro f raw physical fields axis decl orig wl group owner g row pins shape copied groups blocks stride fit cellCount
    budget million scaled valid rawRoom done
  have columns := P.guard_columns arenaFit
  dsimp only at columns
  rw [← published] at columns
  have rawMass := P.raw_histogram_room f old fresh gates outputs bitWidth off ell (mac 0) (startReg 0)
    profile claims pad rawDecl
  dsimp only at rawMass
  rw [← published,base 0] at rawMass
  have mass : (∑ i ∈ Finset.range ar.header.d, wl.weight orig i) < 2^w := by
    change (∑ i ∈ Finset.range ar.header.d, (weightLayout ar frame axis.val).weight orig i) < 2^w
    have axisEq : axis.val=readCode (ar.n+1) rawDecl.1 := Nat.mod_eq_of_lt valid.1
    rw [axisEq]
    exact rawMass pins shape low copied groups blocks stride arenaFit fit cellCount procs block fieldBound rawRoom labelRun valid
  have native := native_guard_inventory (pub 0) f ar old fresh gates outputs bitWidth off ell (mac 0) (startReg 0)
    (initial 0) profile claims pad rawDecl R (TeamScales.exterior ξ r scale) (D.directory pp lp) selected labelRun
  dsimp only at native
  rw [base 0] at native columns
  obtain ⟨label,recv,image,setup,cells,accepted⟩ := native pins shape low copied groups blocks stride arenaFit fit
    cellCount rfl teamCount.symm budget million scaled valid mass columns.1 columns.2
  exact calibrated_sharedRoutePrepared calibrated H done teamCount enough space arenaFit low base pointers sources
    inputRoom subRoom frameFit cell id widths P.placement P.destinations P.slabs processors literal orig label recv
    (fun j : Fin entries => (D.directory pp lp)[j.val].width) image setup (Equiv.refl _) (fun _ => rfl)
    (fun i => (cells i).2) sourceTeams P.tailRoom procs P.fields fieldBound block literalRoom teamRoom headerRoom linkRoom accepted

end TeamContraction

end BorderVNP
end Computability
end OAI

end
