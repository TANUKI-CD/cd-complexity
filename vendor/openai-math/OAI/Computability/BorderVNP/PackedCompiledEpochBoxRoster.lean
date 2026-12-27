-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.CellCQFListMapCost
import OAI.Computability.BorderVNP.PackedBottomGridBank
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.PackedFieldBoundSites
import OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.PackedSewnTileFragments
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.PackedSubdivisionCompilerRows

-- OAI/Computability/BorderVNP/PackedInheritedHookSavedBlock.lean
section

/-! # Complete immutable terminal packet on the genuine shared population pass

The frame is chosen before the old saved layout is known. For any represented
layout, all of its active words at a terminal are precisely the fixed profile
prefix followed by the nine-word rows in the physical sparse cable order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

private noncomputable abbrev dense := densePack p slot
private noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev priorID := CutCircuit.denseRows p.layout slot
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense p slot) (which p slot bin) perm)
private noncomputable abbrev G := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G perm e p slot bin positive first q).Site → ℕ)

local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => G perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

omit [Fintype S] [Field K] [Fintype P] in
/-- All three actual cut words for every charged saved cable come from the one
public population, pool, and clipping frame on the prior sparse records. -/
theorem saved_cut (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z) (a : S)
    (z : {u : (p₀).layout.Edge // b₀ u = some a}) (b : Band D) (col : CutCircuit.Result) :
    value (fun k => cut.eval x ((old₀ z.val,b),col,k)) =
      col.read (descriptor (p₀).layout b₀ perm m (fun a => (binCode a).val) z b) := by
  let u := (Names.denseSlot p.layout slot).symm z.val
  have hu : bin u = some a := z.property
  have hr := CutCircuit.live_charged p.layout slot bin perm m (fun a => (binCode a).val) u a hu b
  let z' : {z : (p₀).layout.Edge // b₀ z = some a} := ⟨(Names.denseSlot p.layout slot) u,by
    change bin ((Names.denseSlot p.layout slot).symm ((Names.denseSlot p.layout slot) u)) = _
    rw [Equiv.symm_apply_apply]; exact hu⟩
  have hz : z' = z := Subtype.ext ((Names.denseSlot p.layout slot).apply_symm_apply z.val)
  have h : CutCircuit.liveDescriptor p.layout slot bin perm m (fun a => (binCode a).val) u b =
      descriptor (p₀).layout b₀ perm m (fun a => (binCode a).val) z' b := hr
  rw [hz] at h
  exact (hc p.layout bin slot x hpop htotal hwidth u b col).trans (congrArg col.read h)

/-- The whole field-word list of the saved terminal, supplied by the immutable
birth packet compiler and its shared live hook frame. -/
theorem saved_terminal_records (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (rep : Represents G₀ cell aux sID eID portID F x) (room : ∀ v,incoming G₀ v < 2^w)
    (a : S) (t : Fin D × Bool) (hone : 1 < 2^w)
    (hcount : value (fun k => counts.eval x (a,none,k)) = blocks (p₀).layout b₀ perm m a)
    (fit : ∀ z : {z : (p₀).layout.Edge // b₀ z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks (p₀).layout b₀ perm m a +
        incoming G₀ ((G₀).dst (seedHook e p₀ b₀ perm a t.1 z (decide (or₀ z.val = t.2)))) +
        count (p₀).layout b₀ (perm t.1 a) < 2^w) :
    (emitted e first (relativeRaw e p₀ b₀ perm or₀ first q a eID portID) (.inr (.inl t))).map Packet.record ++
      (eligible p₀ b₀ perm a t.1).map (fun z => payload (native e seed F counts cut occupied) x
        (old₀ z.val,t.1,decide (or₀ z.val = t.2))) =
      (terminalSite e p₀ b₀ perm or₀ first q a sID eID portID (fun a => (binCode a).val) t).rows.map Packet.record := by
  have hp := terminal_payloads e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux rep room
    (fun a => (binCode a).val) a t hone hcount (fun z col =>
      saved_cut pop binCode perm cut p slot bin hc x hpop htotal hwidth _ z _ col) fit
  let pre := emitted e first (relativeRaw e p₀ b₀ perm or₀ first q a eID portID) (.inr (.inl t))
  have he := terminal_emitted e p₀ b₀ perm or₀ first q a sID eID portID (fun a => (binCode a).val) t
  exact (congrArg (pre.map Packet.record ++ ·) hp).trans
    ((List.map_append (f := Packet.record)).symm.trans (congrArg (List.map Packet.record) he))

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalCellFields.lean
section

/-! # Raw and local numeric bounds for the final sorted physical cell

The ordered private box directory keeps the original gadget identifiers. Only
the field bound on local wire addresses enters the expanded generator clock.
The public rows include each retained site program, its actual relocated box
prefix, and every physical cable/argument tie.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse CellAddresses InheritedBank BankBoxOrdinal DiagonalTallyCellReports
open scoped Classical
open private off from OAI.Computability.BorderVNP.TransmissionStartupRate
open private load from OAI.Computability.BorderVNP.TransmissionStartupRate

set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site)

/-- All internally guessed cable bits and the allocated persistent site slabs. -/
noncomputable def privateBits (c : ℕ) := guessedSize N cell c + siteSize N cell c (fun v => (state v).size)

/-- The count block immediately follows all the physical external ports. -/
noncomputable def countBase (c : ℕ) := privateBits N cell state c + suppliedSize N cell c

private theorem count_addresses (b g w : ℕ) {bs : List ℕ} (h : bs ∈ countFields b g w) :
    bs.length = w ∧ ∀ x ∈ bs, x < b+g*w := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  refine ⟨List.length_ofFn,?_⟩
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  have h : (i.val+1)*w ≤ g*w := Nat.mul_le_mul_right _ i.isLt
  rw [Nat.add_mul,Nat.one_mul] at h
  have hj := j.isLt
  omega

private theorem firstBox_le {c : ℕ} {v : N.Site} (hv : v ∈ sites siteID owner c)
    (reports : List (List ℕ)) : firstBox siteID owner state v ≤
    (directory owner N cell siteID edgeID portID state c reports).boxes.length := by
  rw [directory_boxes,table_length,← site_owner siteID owner hv]
  unfold firstBox base
  apply Finset.sum_le_sum
  intro i _
  split_ifs with ha hb hb
  · rfl
  · exact False.elim (hb ha.1)
  all_goals exact Nat.zero_le _

private theorem mem_sum {i : ℕ} {xs : List ℕ} (h : i ∈ xs) : i ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem factor_count (fs : List Factor) : fs.length ≤ (fs.map Factor.staticMass).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have h : 1 ≤ f.staticMass := by
      cases f with
      | truth ws rs | sign ws rs | gadget ws rs => exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      | unary => exact le_refl 1
    simpa only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_comm fs.length 1] using Nat.add_le_add h ih

private theorem box_sizes (D : Directory) :
    D.boxes.length ≤ Packet.storedMass D ∧ ∀ fs ∈ D.boxes, fs.length ≤ Packet.storedMass D := by
  refine ⟨Nat.le_add_right ..,fun fs hs => (factor_count fs).trans ?_⟩
  let m := fun xs : List Factor => (xs.map Factor.staticMass).sum
  have hm : m fs ∈ D.boxes.map m := List.mem_map.mpr ⟨fs,hs,rfl⟩
  exact (mem_sum hm).trans (Nat.le_add_left _ D.boxes.length)

/-- The canonical cell subtotal word needs exactly the bits of a binary
integer up to the supplied cap. This bound applies directly to the selected,
merged and physically tied cell directory. -/
theorem directory_report_width (c gadgets cap order r : ℕ) (hr : 1 ≤ r) (hc : cap ≤ order) :
    ∀ bs ∈ (directory owner N cell siteID edgeID portID state c
      (countFields (countBase N cell state c) gadgets (Nat.clog 2 (cap+1)))).reportedCounts,
      bs.length ≤ TeamScales.logWidth r order := by
  intro bs h
  rw [countField_length _ _ _ h,Packet.Emit.Finish.countWidth_eq]
  exact (Nat.size_le_size hc).trans (CellMacro.Generator.size_le_logWidth order r hr)

/-- The actual final merged packet meets both numeric restrictions of the
native compiler. The arbitrary global gadget ID bound occurs only in the
raw packet bound, which the native routine measures by its binary width. -/
theorem compiler_fields (c gadgets digits M E Z high : ℕ)
    (ho : ∀ v, owner (siteID v) = cell v) (hin : ∀ v, (state v).incoming = incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M)
    (hexp : load N cell state c true ≤ M) (hg : gadgets ≤ M+1) (hd : digits ≤ M+1)
    (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hfactors : ∀ v ∈ sites siteID owner c, ∀ fs ∈ (state v).boxes, ∀ f ∈ fs,
      f.FieldBound (4*(M+E+1)^3) ∧ f.IDBound high) :
    let q := privateBits N cell state c
    let V := 4*(M+E+1)^3
    let dir := directory owner N cell siteID edgeID portID state c
      (countFields (countBase N cell state c) gadgets digits)
    dir.CompactFields q V ∧ Packet.RawFields dir q (max V high) := by
  let q := privateBits N cell state c
  let base := countBase N cell state c
  let rs := countFields base gadgets digits
  let dir := directory owner N cell siteID edgeID portID state c rs
  let V := 4*(M+E+1)^3
  change dir.CompactFields q V ∧ Packet.RawFields dir q (max V high)
  have hbank : base ≤ 3*M := (merged_bank_capacity N state cell c hin).trans (Nat.mul_le_mul_left _ hexp)
  have hq : q ≤ base := Nat.le_add_right ..
  have hW : 1 ≤ M+E+1 := by omega
  have hsquare : (M+1)^2 ≤ (M+E+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hW (by decide))
  have hM : M+1 ≤ (M+E+1)^3 :=
    (show M+1 ≤ M+E+1 by omega).trans (Nat.le_self_pow (by decide) _)
  have cap : base+gadgets*digits ≤ V := by
    rw [pow_two] at hsquare
    have hgd := (Nat.mul_le_mul hg hd).trans hsquare
    dsimp only [V]; omega
  have hsmall : 3*M+1 ≤ V := by dsimp only [V]; omega
  have hstore := (directory_load owner N cell siteID edgeID portID state c rs ho hschema).2.2.1.trans hpub
  have hvisit := (directory_load owner N cell siteID edgeID portID state c rs ho hschema).2.2.2.trans hexp
  obtain ⟨_,_,hlen,hreports,_⟩ := compiler_static N cell siteID edgeID portID owner state c base gadgets digits M E
    ho hschema hpub hexp hg hd
  have length := box_sizes dir
  have box : ∀ fs ∈ dir.boxes, fs.length ≤ V ∧ ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound high := by
    intro fs hm
    refine ⟨(length.2 fs hm).trans (hstore.trans (by dsimp only [V]; omega)),?_⟩
    change fs ∈ (sites siteID owner c).flatMap (fun v => (state v).boxes) at hm
    obtain ⟨v,hv,hfs⟩ := List.mem_flatMap.mp hm
    exact hfactors v hv fs hfs
  have row : ∀ r ∈ dir.records, Packet.RecordFields r V := by
    intro r hr
    change r ∈ (sites siteID owner c).flatMap (fun v =>
      (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++
        binding N cell siteID edgeID portID state v) at hr
    obtain ⟨v,hv,hr⟩ := List.mem_flatMap.mp hr
    have he := (ho v).symm.trans (site_owner siteID owner hv)
    rcases List.mem_append.mp hr with hp | ht
    · have hf := siteBase_fits N cell (cell v) siteID (fun i => (state i).size) ⟨v,rfl⟩
      have h0 : off N cell siteID state v ≤ privateBits N cell state (cell v) :=
        (Nat.le_add_right _ _).trans hf
      rw [he] at h0
      have h1 := (firstBox_le N cell siteID edgeID portID owner state hv rs).trans (length.1.trans hstore)
      exact ((state v).placed_recordFields (hscalar v hv) _ _ r hp).mono
        ((Nat.add_le_add_right (max_le (h0.trans (hq.trans hbank)) (by omega : firstBox siteID owner state v ≤ 3*M)) Z).trans hz)
    · have h := Placement.ties_recordFields N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩ (hin v) r ht
      change Packet.RecordFields r (countBase N cell state (cell v)+1) at h
      rw [he] at h
      exact h.mono ((Nat.add_le_add_right hbank 1).trans hsmall)
  have rep : ∀ bs ∈ dir.reportedCounts, bs.length ≤ V ∧ ∀ i ∈ bs, i ≤ V := by
    intro bs hb
    obtain ⟨hl,ha⟩ := count_addresses base gadgets digits hb
    exact ⟨hl.le.trans (hd.trans (by dsimp only [V]; omega)),fun i hi => (ha i hi).le.trans cap⟩
  have hqv := hq.trans (hbank.trans (by omega : 3*M ≤ V))
  refine ⟨dir.compact_of_local hqv (hvisit.trans (by omega)) row (fun fs hf =>
    ⟨(box fs hf).1,fun f h => ((box fs hf).2 f h).1⟩) rep,?_⟩
  have vl : V ≤ max V high := le_max_left ..
  refine ⟨hqv.trans vl,⟨length.1.trans (hstore.trans (by omega)),hlen.trans vl,hreports.trans vl⟩,?_,
    fun r hr => (row r hr).mono vl,fun bs hb => ⟨(rep bs hb).1.trans vl,fun i hi => ((rep bs hb).2 i hi).trans vl⟩⟩
  intro fs hm
  refine ⟨(box fs hm).1.trans vl,fun f hf => ?_⟩
  obtain ⟨hfield,hids⟩ := (box fs hm).2 f hf
  exact ⟨hfield.mono vl,hids.mono (le_max_right ..)⟩

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalCellClock.lean
section

/-! # Native signed execution on the actual owner-sorted geometry packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales DiagonalTallyCellReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
open private load from OAI.Computability.BorderVNP.TransmissionStartupRate
open private compact_digits small_width from OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec

set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

/-- True sparse private input at a final cell, with the original one-copy
tables and a fixed-width subtotal field for every gadget. -/
noncomputable def cellInput {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ)
    (external : List Bool) : CellInput :=
  ⟨directory owner N cell siteID edgeID portID state c (countFields (countBase N cell state c) gadgets digits),
   privateBits N cell state c, external⟩

/-- Additional source-weight equalities and padding tests follow the sorted
site records. Both input pieces share the same private and external bit bank. -/
def withWiring (input : CellInput) (extra : List Record) : CellInput :=
  {input with directory := BottomReports.appendRows input.directory extra}

/-- Format and resource bounds of the actual sorted directory, independent of the
physical representation chosen for the exterior bits. -/
structure ClockFormat (input : CellInput) (M E high order r T H B j R k : ℕ) : Prop where
  static : input.directory.StaticBounds 3076 M
  compact : input.directory.CompactFields input.privateWires (4*(M+E+1)^3)
  records : input.directory.records.length ≤ 4*(M+E+1)^3
  reports : input.directory.reportedCounts.length ≤ 4*(M+E+1)^3
  mass : Packet.storedMass input.directory ≤ 3076*(M+1)^2
  raw : Packet.RawFields input.directory input.privateWires (max (4*(M+E+1)^3) high)
  rawDigits : (max (4*(M+E+1)^3) high).size+1 ≤ (B+10)*(logWidth r order+1)^(j+1)
  format : ∀ rec ∈ input.directory.records, (Packet.record rec).length ≤ H
  tables : ∀ fs ∈ input.directory.boxes, ∀ f ∈ fs, f.TableBound T
  digits : ∀ bs ∈ input.directory.reportedCounts, bs.length ≤ R*(logWidth r order+1)^k
  widths : input.directory.ProfileWidths

/-- The real inherited sites and the appended source-weight tests meet the
private compiler's format and scalar-width bounds. -/
theorem wiring_clock_format {order r M E Z high T H B j R k : ℕ} (hn : 1 ≤ order) (hr : 1 ≤ r)
    (hH : 9 ≤ H) (hM : M ≤ TeamScales.width order (1/5)) (hE : E ≤ TeamScales.width order (1/4))
    (hhigh : high.size+1 ≤ B*(logWidth r order+1)^j) (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool)
    (howner : ∀ v, owner (siteID v) = cell v) (hin : ∀ v, (state v).incoming = incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hd : digits ≤ M+1) (hdigits : digits ≤ R*(logWidth r order+1)^k)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hrows : ∀ v ∈ sites siteID owner c, (state v).RowBound H) (htables : ∀ v, (state v).TableBound T)
    (hfactors : ∀ v, (state v).SplitFields (4*(M+E+1)^3) high)
    (extra : List Record) (hlen : extra.length ≤ 2*(M+1))
    (hextra : ∀ rec ∈ extra, BottomReports.Wiring rec)
    (hfields : ∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) :
    ClockFormat (withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external) extra)
      M E high order r T H B j R k := by
  let base := countBase N cell state c
  let rs := countFields base gadgets digits
  let initial := cellInput N cell siteID edgeID portID owner state c gadgets digits external
  let input := withWiring initial extra
  let V := 4*(M+E+1)^3
  let L := logWidth r order+1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hV : V.size+1 ≤ 10*L := compact_digits hr (hM.trans (small_width hn _ (by norm_num)))
    (hE.trans (small_width hn _ (by norm_num)))
  have raw : (max V high).size+1 ≤ (B+10)*L^(j+1) := by
    rcases max_choice V high with hv|hh
    · rw [hv]
      have h1 : L ≤ L^(j+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
      exact hV.trans (Nat.mul_le_mul (by omega) h1)
    · rw [hh]
      exact hhigh.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hL (Nat.le_succ _)))
  obtain ⟨static,store,_,reps,_⟩ := compiler_static N cell siteID edgeID portID owner state c base gadgets digits M E
    howner hschema hpub hexp hg hd
  obtain ⟨compact,fields⟩ := compiler_fields N cell siteID edgeID portID owner state c gadgets digits M E Z high
    howner hin hschema hpub hexp hg hd hz hscalar (fun v _ => hfactors v)
  have rows := record_count_le N cell siteID edgeID portID owner state c rs howner
  have rowCount : initial.directory.records.length + extra.length ≤ V := by
    have h₁ := rows.trans (Nat.mul_le_mul_left 2 hpub)
    have h₂ : M+1 ≤ (M+E+1)^3 := (show M+1 ≤ M+E+1 by omega).trans (Nat.le_self_pow (by decide) _)
    change (directory owner N cell siteID edgeID portID state c rs).records.length+extra.length ≤ 4*(M+E+1)^3
    omega
  have rowLength : input.directory.records.length ≤ V := by
    simpa only [input,withWiring,BottomReports.appendRows,List.length_append] using rowCount
  obtain ⟨localFields,rawFields⟩ := BottomReports.append_fields compact fields (le_max_left ..) extra hextra hfields
    (rowCount.trans (le_max_left ..))
  refine ⟨BottomReports.append_static static extra hextra hlen,localFields,rowLength,reps,
    store.trans (Nat.mul_le_mul_right _ (by decide)),rawFields,raw,?_,?_,?_,?_⟩
  · exact BottomReports.append_format hH (directory_rowBound owner N cell siteID edgeID portID state c rs hH hrows) extra hextra
  · exact sortedDirectory_tableBound N cell siteID edgeID portID owner state c rs htables
  · intro bs h
    rw [countField_length base gadgets digits h]
    exact hdigits
  · exact BottomReports.append_profile (directory_profileWidths owner N cell siteID edgeID portID state c rs
      (fun v _ => hschema v)) extra hextra

/-- The stretching exponent and order threshold precede every geometry,
program, external bit vector and local site. The fixed native call on that
actual sorted packet respects both paper limits and realizes its exact signed
cell contraction. -/
theorem eventually_cell_with_wiring (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → external.length ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ extra : List Record, extra.length ≤ 2*(M+1) →
      (∀ rec ∈ extra, BottomReports.Wiring rec) → (∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) →
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external) extra
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires input.external)
      words.length ≤ TeamScales.width order (1/2) ∧ cellClock w input ≤ order^25 ∧
        ∑ o ∈ choices cellDriver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hw⟩ := eventually_private_cell 3076 T (B+10) (j+1) H R k
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw,eventually_ge_atTop 1] with order hclock hn
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors extra hlen hextra hfields
  let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external) extra
  have format := wiring_clock_format hn hr hH hM hE hhigh hz N cell siteID edgeID portID owner state c gadgets
    digits external howner hin hschema hpub hexp hg hd hdigits hscalar hrows htables hfactors extra hlen hextra hfields
  exact hclock r M E w _ hr hrω hM hE hw hwn input hext format.static format.compact format.records format.reports
    format.mass format.raw format.rawDigits format.format format.tables format.digits format.widths

/-- Native signed evaluation on the sorted cell before optional source-weight checks. -/
theorem eventually_sorted_cell (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → external.length ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      let input := cellInput N cell siteID edgeID portID owner state c gadgets digits external
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires input.external)
      words.length ≤ TeamScales.width order (1/2) ∧ cellClock w input ≤ order^25 ∧
        ∑ o ∈ choices cellDriver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hw⟩ := eventually_cell_with_wiring T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw] with order h
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
  have res := h r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
    [] (Nat.zero_le _) (by simp) (by simp)
  simpa only [withWiring,BottomReports.appendRows,List.append_nil] using res

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalCellSupplement.lean
section

/-! # The true supplemented private call on the owner-sorted final cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales BottomReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
open private load from OAI.Computability.BorderVNP.TransmissionStartupRate

set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

/-- The real supplemental source cursor stays in the cubic compact-field range.
The number and format of the added rows come directly from the original factors. -/
theorem supplement_resources {D M E c gadgets digits : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (state : N.Site → Site) (cell : N.Site → ℕ)
    (hin : ∀ v, (state v).incoming = incoming N v) (hexp : load N cell state c true ≤ M)
    (bundles : List Bundle) (hsum : (bundles.map (fun x => count x.factors)).sum+bundles.length ≤ 2*(M+1))
    (htail : suppliedSize N cell c+gadgets*digits+(bundles.map Bundle.useBits).sum ≤ E)
    (hboxes : ∀ x ∈ bundles, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
      x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) :
    let extra := supplements (countBase N cell state c+gadgets*digits) bundles
    extra.length ≤ 2*(M+1) ∧ (∀ rec ∈ extra, Wiring rec) ∧ (∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) := by
  intro extra
  let start := countBase N cell state c + gadgets*digits
  let V := 4*(M+E+1)^3
  have hbank := (merged_bank_capacity N state cell c hin).trans (Nat.mul_le_mul_left 3 hexp)
  have hp : privateBits N cell state c ≤ 3*M := (Nat.le_add_right _ _).trans hbank
  have hc : M+E+1 ≤ (M+E+1)^3 := Nat.le_self_pow (by decide) _
  have hend : nextCursor start bundles ≤ V := by
    change privateBits N cell state c + suppliedSize N cell c + gadgets*digits + (bundles.map Bundle.useBits).sum ≤
      4*(M+E+1)^3
    omega
  exact ⟨(supplements_length start bundles).trans_le hsum,supplements_wiring start bundles,
    supplements_recordFields start bundles V (by dsimp only [V]; omega) hend hboxes⟩

/-- The actual copied original factors determine the number of supplemental
records, the cursor increments, and the final typed packet. Its fixed native
clock and signed value follow from the genuine bundle bounds. -/
theorem eventually_supplemented_cell (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → external.length ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ bundles : List Bundle, (bundles.map (fun x => count x.factors)).sum + bundles.length ≤ 2*(M+1) →
      suppliedSize N cell c + gadgets*digits + (bundles.map Bundle.useBits).sum ≤ E →
      (∀ x ∈ bundles, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) →
      let start := countBase N cell state c + gadgets*digits
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external)
        (supplements start bundles)
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires input.external)
      words.length ≤ TeamScales.width order (1/2) ∧ cellClock w input ≤ order^25 ∧
        ∑ o ∈ choices cellDriver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hw⟩ := eventually_cell_with_wiring T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw] with order bound
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
    bundles hsum htail hboxes
  let start := countBase N cell state c + gadgets*digits
  have checks := supplement_resources N state cell hin hexp bundles hsum htail hboxes
  apply bound r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
    (supplements start bundles)
  · exact checks.1
  · exact checks.2.1
  · exact checks.2.2

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalCellSparseClock.lean
section

/-! # The private RLE clock on the final owned, sorted cell and its real wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales DiagonalTallyCellReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
open private load from OAI.Computability.BorderVNP.TransmissionStartupRate

set_option maxHeartbeats 1800000

/-- Choose the stretching exponent before every public geometry, local sparse
source list and exterior assignment. The physically fetched RLE packet recovers
the sorted cell's exact signed contraction within both private machine limits. -/
theorem eventually_sparse_cell_with_wiring (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (field : SparseExterior.Field),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → field.width+field.tail.length ≤ E → SparseExterior.Ordered field.width 0 field.spans →
      (∀ span ∈ field.spans, 0 < span.bits.length) →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ extra : List Record, extra.length ≤ 2*(M+1) →
      (∀ rec ∈ extra, BottomReports.Wiring rec) → (∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) →
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values) extra
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)
      words.length ≤ TeamScales.width order (1/2) ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 ∧
        ∑ o ∈ choices SparseExterior.driver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hcell⟩ := SparseExterior.eventually_private_cell 3076 T (B+10) (j+1) H R k
  refine ⟨ω,hω,?_⟩
  filter_upwards [hcell,eventually_ge_atTop 1] with order hclock hn
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits hext horder hpos hscalar hrows htables hfactors
    extra hlen hextra hfields
  let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values) extra
  have format := wiring_clock_format hn hr hH hM hE hhigh hz N cell siteID edgeID portID owner state c gadgets
    digits field.values howner hin hschema hpub hexp hg hd hdigits hscalar hrows htables hfactors extra hlen hextra hfields
  have result := hclock r M E w input.privateWires _ hr hrω hM hE hw hwn input.directory field hext horder hpos
    format.static format.compact format.records format.reports format.mass format.raw format.rawDigits
    format.format format.tables format.digits
  exact ⟨result.1,result.2,SparseExterior.cell_value input.directory input.privateWires field hw format.widths result.2⟩

open BottomReports

/-- The genuine source bundles determine the copied row count, the count/use
tail and the final sparse packet. The physically fetched word cap and full
signed private clock follow from the original factors and cell loads. -/
theorem eventually_sparse_supplemented_cell (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (field : SparseExterior.Field),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k →
      SparseExterior.Ordered field.width 0 field.spans → (∀ span ∈ field.spans, 0 < span.bits.length) →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ bundles : List Bundle, (bundles.map (fun x => count x.factors)).sum + bundles.length ≤ 2*(M+1) →
      field.width = suppliedSize N cell c → field.tail.length = gadgets*digits+(bundles.map Bundle.useBits).sum →
      field.width+field.tail.length ≤ E →
      (∀ x ∈ bundles, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) →
      let start := countBase N cell state c + gadgets*digits
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values)
        (supplements start bundles)
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)
      words.length ≤ TeamScales.width order (1/2) ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 ∧
        ∑ o ∈ choices SparseExterior.driver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,valid⟩ := eventually_sparse_cell_with_wiring T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [valid] with order bound
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits ord pos hscalar hrows htables hfactors
    bundles hsum supplied tail extent hboxes
  have total : suppliedSize N cell c+gadgets*digits+(bundles.map Bundle.useBits).sum ≤ E := by omega
  have checks := supplement_resources N state cell hin hexp bundles hsum total hboxes
  exact bound r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits extent ord pos hscalar hrows htables hfactors
    (supplements (countBase N cell state c+gadgets*digits) bundles) checks.1 checks.2.1 checks.2.2

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalRecordWordFits.lean
section

/-! # Operand bounds of the actual signed sewn and relocated records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (old : Site.Programs N)

local notation3 (prettyPrint := false) "live" => sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port old
local notation3 (prettyPrint := false) "read" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- Public scalar magnitudes of a signed clipped or copied interval are
bounded by the actual staged extent and the predecessor's operands. -/
theorem sewnPrograms_scalarBound (v : N.Site) {bound : ℕ} (prior : (old v).program.ScalarBound bound) :
    (live v).program.ScalarBound (max bound (max 1 (live v).program.size)) := by
  let f := read v ∘ Fin.cast (old v).size
  exact stage_scalarBound (old v).program prior (intervals f) f (intervals_cover f)

end Packing.SewnField

namespace Packing.Inherited.FinalCell

open Crossing CellSparse CellAddresses InheritedBank BankBoxOrdinal
open private off from OAI.Computability.BorderVNP.TransmissionStartupRate
open scoped Classical

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site)

/-- A field bound valid for every record of the final sparse directory. Its
three terms are the actual assignment stack, the global number of boxes
and a bound on the unrelocated local scalars. Arbitrary reported counts do
not affect the set of records. -/
theorem packet_recordFields (ho : ∀ v, owner (siteID v) = cell v)
    (incoming_eq : ∀ v, (state v).incoming = incoming N v)
    {scalar boxes : ℕ} (localFields : ∀ v, (state v).ScalarBound scalar)
    (boxBound : (∑ i, (slots siteID (fun v => (state v).boxes) i).length) ≤ boxes)
    (c : ℕ) (reports : List (List ℕ)) :
    ∀ r ∈ (directory owner N cell siteID edgeID portID state c reports).records,
      Packet.RecordFields r (max (countBase N cell state c) boxes+scalar+1) := by
  intro r hr
  obtain ⟨v,hv,placed⟩ := List.mem_flatMap.mp hr
  have atCell : cell v = c := (ho v).symm.trans (site_owner siteID owner hv)
  rcases List.mem_append.mp placed with hr | ht
  · have start := siteBase_fits N cell (cell v) siteID (fun u => (state u).size) ⟨v,rfl⟩
    have bit : off N cell siteID state v ≤ countBase N cell state c := by
      change off N cell siteID state v+(state v).size ≤ privateBits N cell state (cell v) at start
      change off N cell siteID state v ≤ privateBits N cell state c+_
      rw [atCell] at start
      omega
    have box : firstBox siteID owner state v ≤ boxes := by
      apply le_trans _ boxBound
      unfold firstBox base
      exact Finset.sum_le_sum (fun i _ => by split <;> simp)
    exact ((state v).placed_recordFields (localFields v) _ _ _ hr).mono
      ((Nat.add_le_add_right (max_le_max bit box) scalar).trans (Nat.le_succ _))
  · have wire := Placement.ties_recordFields N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩
      (incoming_eq v) r ht
    change Packet.RecordFields r (countBase N cell state (cell v)+1) at wire
    rw [atCell] at wire
    exact wire.mono (Nat.succ_le_succ ((le_max_left ..).trans (Nat.le_add_right _ _)))

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedScheduledSparseCell.lean
section

/-! # A scheduled physical private call at a genuine owner-sorted cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales BottomReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
open private load from OAI.Computability.BorderVNP.TransmissionStartupRate

/-- The private budget in the common selected stretch schedule applies to the
actual supplemented cell. Its inputs are the inherited loads, physical sparse
field, and genuine original bundle rows at that length. -/
theorem scheduled_sparse_cell {order r M E w Z high T H B j R k : ℕ}
    (scheduled : Diagonal.SparseCellBudgetAt 3076 T (B+10) (j+1) H R k order r)
    (hn : 1 ≤ order) (hr : 1 ≤ r) (hH : 9 ≤ H) (hM : M ≤ TeamScales.width order (1/5))
    (hE : E ≤ TeamScales.width order (1/4)) (hw : 0<w) (hwn : w≤order)
    (hhigh : high.size+1 ≤ B*(logWidth r order+1)^j) (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ)
    (field : SparseExterior.Field)
    (howner : ∀ v, owner (siteID v)=cell v) (hin : ∀ v, (state v).incoming=incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hd : digits ≤ M+1) (hdigits : digits ≤ R*(logWidth r order+1)^k)
    (hord : SparseExterior.Ordered field.width 0 field.spans) (hpos : ∀ span ∈ field.spans, 0 < span.bits.length)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hrows : ∀ v ∈ sites siteID owner c, (state v).RowBound H) (htables : ∀ v, (state v).TableBound T)
    (hfactors : ∀ v, (state v).SplitFields (4*(M+E+1)^3) high)
    (bundles : List Bundle) (hsum : (bundles.map (fun x => count x.factors)).sum+bundles.length ≤ 2*(M+1))
    (supplied : field.width = suppliedSize N cell c) (tail : field.tail.length = gadgets*digits+(bundles.map Bundle.useBits).sum)
    (extent : field.width+field.tail.length ≤ E) (hboxes : ∀ x ∈ bundles,
      count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧ x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) :
    let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values)
      (supplements (countBase N cell state c+gadgets*digits) bundles)
    let words := CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)
    words.length ≤ TeamScales.width order (1/2) ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 ∧
      ∑ o ∈ choices SparseExterior.driver order words, o.2.value = input.weight := by
  let extra := supplements (countBase N cell state c+gadgets*digits) bundles
  let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values) extra
  have total : suppliedSize N cell c + gadgets*digits + (bundles.map Bundle.useBits).sum ≤ E := by omega
  have checks := supplement_resources N state cell hin hexp bundles hsum total hboxes
  have cert := wiring_clock_format hn hr hH hM hE hhigh hz N cell siteID edgeID portID owner state c gadgets digits
    field.values howner hin hschema hpub hexp hg hd hdigits hscalar hrows htables hfactors extra checks.1 checks.2.1 checks.2.2
  exact scheduled M E w input.privateWires _ hM hE hw hwn input.directory field extent hord hpos
    cert.static cert.compact cert.records cert.reports cert.mass cert.raw cert.rawDigits cert.format cert.tables cert.digits cert.widths

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryCompilerRows.lean
section

/-! # Fixed compiler rows through the actual selected private history

Every attained child carries its own executable private programs. A public
crossing stage installs their retained and fresh site programs, and the dense
save reorders the cables. Induction on the actual histogram trace carries the
fixed row bounds through both operations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

/-- Each private lineage exposes precisely the executable retained or born
site installed at its true host by the crossing stage. -/
theorem privatePrograms_program (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program =
      roundSites e s.input s.label s.perm s.orient (0,false) q seedName position siteID edgeID portID
        (fun u => (old u.1 u.2).program)
        (fun u => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot) portID
          u e s.label s.perm seedName s.orient (0,false) q edgeID) v := by
  rcases v with oldV | fresh <;> rfl

set_option maxHeartbeats 1800000 in
/-- On each attained histogram, every current site is exactly the installed
site of the selected crossing, with the same fixed compiler bounds. -/
theorem privatePrograms_compilerRows (prior : ∀ j v, ((old j v).program).CompilerRows e)
    (v : (s.result e q).pack.layout.Site) :
    ((s.privatePrograms e q old siteID edgeID portID seedName position v).program).CompilerRows e := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_compilerRows e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ (fun u => prior u.1 u.2) v

/-- The local scalar address and global signed ID scales hold on each
selected installed one-copy table. -/
theorem privatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (globalIDs : ∀ z, position z ≤ U) (prior : ∀ j v, (old j v).program.SplitFields V U)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program.SplitFields V U := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_splitFields e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ localSize globalIDs (fun u => prior u.1 u.2) v

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [NeZero D] [Field K] in
private theorem carry_forall {E : ℕ} {P : Type} {b : P → ℕ} {fin fin' : Fintype P} {d : ℕ}
    (Q : Site → Prop) (p saved : PlacedPack D P b K I d) (edges : p.pack.layout.Edge ↪ Fin E)
    (h : saved = p.dense edges) (u : @Site.Programs D P fin b p.pack.layout) (good : ∀ v, Q (u v).program) :
    ∀ v, Q ((carryPrivatePrograms p saved edges h (fin' := fin') u v).program) := by
  subst saved
  exact good

set_option maxHeartbeats 1800000 in
/-- Reindexing the selected programs through the exact saved cable order
preserves any pointwise property of the executable site program. -/
theorem savePrivatePrograms_forall (Q : Site → Prop) (i : Fin rounds) (c : Fin k → A i.val)
    (q : (F.stage i c).Index e) (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (step : ∀ v, Q (((F.stage i c).privatePrograms e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number v).program)) :
    ∀ v, Q ((F.savePrivatePrograms store rows number i c q old v).program) := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q)
    (rows.ports (i.val+1)) (rows.seeds i) number
  exact carry_forall Q (st.result e q) (view (i.val+1) (F.advance i c q)) (store.number i c q)
    (store.stored i c q) next step

set_option maxHeartbeats 1800000 in
/-- A depth-indexed site invariant that holds at each selected private
transition holds on every replayed program. The induction follows the same
child and histogram indices as the native history. -/
theorem replayPrivatePrograms_induction (Q : ℕ → Site → Prop)
    (step : ∀ (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout),
      (∀ j v, Q i.val (old j v).program) → ∀ v,
      Q (i.val+1) (((F.stage i c).privatePrograms e q old (rows.sites i c q)
        (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number v).program))
    (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, Q 0 (initial v).program) (q : (F.system.histories n hn a).Index) :
    ∀ v, Q n ((F.replayPrivatePrograms store rows number n hn a initial q v).program) := by
  let good := fun (i : ℕ) (x : A i) (pr : Site.Programs (view i x).pack.layout) => ∀ v, Q i (pr v).program
  apply F.replayPrivatePrograms_invariant store rows number good
    (fun i c q old prior => F.savePrivatePrograms_forall store rows number (Q (i.val+1)) i c q old
      (step i c q old prior)) n hn a initial ?_ q
  clear q hn
  induction n with
  | zero => exact bottom
  | succ n ih =>
    intro j
    exact ih (a j) (subInitial (view := view) n a initial j) (fun v => bottom ⟨j,v⟩)

set_option maxHeartbeats 1800000 in
/-- At every actual attained state, the compiler receives the same fixed
per-record and per-factor bounds chosen from the paid identity, and its
selector widths remain valid. -/
theorem replayPrivatePrograms_compilerRows (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.CompilerRows e) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.CompilerRows e :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.CompilerRows e)
    (fun i c q old h => (F.stage i c).privatePrograms_compilerRows e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn a initial bottom q

/-- The same true selected history carries the separate local scalar and
global ID scales. An ID's numeric value is independent of the dimension of
the factor table containing it. -/
theorem replayPrivatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (globalIDs : ∀ z, number z ≤ U) (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.SplitFields V U) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.SplitFields V U :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.SplitFields V U)
    (fun i c q old h => (F.stage i c).privatePrograms_splitFields e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number localSize globalIDs h) n hn a initial bottom q

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNamedBoxRoster.lean
section

/-! # The fixed table roster at the actual saved named rows

A public rectangle carries the same site ordinals across a dense cable save.
The next fixed roster repeats the child rectangle and appends every seed's
immutable factor table. This construction is independent of the histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel Epoch Epoch.Round
open Cover Packing Packing.Inherited Packing.Inherited.BoxRoster CellSparse Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

private theorem savedRoster {D d ns ne : ℕ} {K P : Type}
    {fin fin' : Fintype P} {bits : P → ℕ} (p saved : PlacedPack D P bits K (Cube D) d)
    (dir : Directory p ns ne) (dst : Directory saved ns ne) (stored : saved = p.dense dir.cables)
    (ids : HEq dst dir.dense) (old : @Site.Programs D P fin bits p.pack.layout)
    (known : Fin ns → List (List Factor))
    (h : Realizes dir.sites (fun v => (old v).program.boxes) known) :
    Realizes dst.sites (fun v => (carryPrivatePrograms p saved dir.cables stored (fin := fin) (fin' := fin') old v).program.boxes) known := by
  subst saved
  obtain rfl := eq_of_heq ids
  exact h

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
    {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type u}
    {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b, src.Node last high V E w k i}
    (r : src.NamedRun last high V E w cap keep hk nodes)
/-- Exact number of complete public template populations at each inner level. -/
noncomputable def rosterSeeds (src : SourcePath b e h H ν) (last high : ℕ) (i : Fin b) : ℕ :=
  Fintype.card (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))

local notation3 "States" => NamedState.Admissible (src.NamedGood last high V E w cap keep)

variable (rows : r.program.SiteRows) (number : e.Entry → ℕ)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (rosterSeeds src last high i))
variable (base : Fin (V 0) → List (List Factor))

/-- Publicly fixed factor arrays on the consecutive named rectangles. The
initial array may contain the supplied opaque original factors. -/
noncomputable abbrev boxRoster : (j : ℕ) → Fin (V j) → List (List Factor) := BoxRoster.steps (b := b) (k := k) (V := V) e number (rosterSeeds src last high) rect base

/-- Exact all-slot table roster after the actual named program's second
stable save, under its attained histogram. -/
theorem savePrivatePrograms_roster (i : Fin b) (c : Fin k → States i.val) (q : (r.program.stage i c).Index e)
    (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
    (good : ∀ j, Realizes (c j).val.names.sites (fun v => (old j v).program.boxes) (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base i.val)) :
    Realizes (r.program.advance i c q).val.names.sites
      (fun v => (r.program.savePrivatePrograms r.saveNames rows number i c q old v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base (i.val+1)) := by
  let st := r.program.stage i c
  let srcID := parallelName (fun j => (c j).val.names.sites)
  let dir := r.directory i c q
  let slots := siteRows e st.input srcID (r.directorySeed i).toEmbedding
  let pr := st.privatePrograms e q old (rows.sites i c q) dir.cables (rows.ports (i.val+1)) (rows.seeds i) number
  let cuts := fun v => Layer.orderedCuts st.input (CutCircuit.denseRows (raw (fun j => (c j).val.placed)).layout st.slot)
    (rows.ports (i.val+1)) v e st.label st.perm (rows.seeds i) st.orient (0,false) q dir.cables
  let known := BoxRoster.parallel (k := k) fun _ => boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base i.val
  have hold : Realizes srcID (fun v => (old v.1 v.2).program.boxes) known := Realizes.parallel good
  have ha := sewn_realizes e number st.input st.label st.perm st.orient (0,false) q (rows.seeds i)
    srcID (r.directorySeed i) (rows.sites i c q) dir.cables (rows.ports (i.val+1))
    (fun v => (old v.1 v.2).program) cuts known hold
  have he (v) : (pr v).program = roundSites e st.input st.label st.perm st.orient (0,false) q
      (rows.seeds i) number (rows.sites i c q) dir.cables (rows.ports (i.val+1))
      (fun v => (old v.1 v.2).program) cuts v :=
    st.privatePrograms_program e q old _ _ _ _ _ v
  have ht : Realizes slots (fun v => (pr v).program.boxes) (BoxRoster.sewn e number known) := by
    simpa only [he] using ha
  have hn := ht.reindex dir.sites (finCongr (rect i)) (fun v => Fin.ext ((r.directorySeed_spec i c q).1 v))
  have hs := savedRoster (fin' := portFintype) (st.result e q) (r.program.advance i c q).val.placed dir
    (r.program.advance i c q).val.names (r.stored i c q) (r.saved_names i c q) pr _ hn
  simp only [boxRoster,BoxRoster.steps,dite_eq_left i.isLt]
  convert! hs using 2

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNamedBoxReplay.lean
section

/-! # The complete factor roster on a selected named inner history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Epoch Epoch.Round Cover
open Packing Packing.Inherited Packing.Inherited.BoxRoster CellSparse Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
    {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type u}
    {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, src.Node last high V E w k i}
    (r : src.NamedRun last high V E w cap keep hk nodes)
local notation3 "States" => NamedState.Admissible (src.NamedGood last high V E w cap keep)
variable (rows : r.program.SiteRows) (number : e.Entry → ℕ)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val)
    (rosterSeeds src last high i))
variable (base : Fin (V 0) → List (List Factor))

/-- Every attained original histogram has the same public slot array, with
the actual original factors in the repeated input rows and all holes preserved. -/
theorem replayPrivatePrograms_roster (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → States 0)
    (initial : ∀ z, Site.Programs (flat z).val.placed.pack.layout)
    (leaf : ∀ z, Realizes (flat z).val.names.sites (fun v => (initial z v).program.boxes) base)
    (q : (r.program.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    let state := RowTrace.state r.program.system n hn (leavesEquiv k _ n flat) q
    let input := nestedPrivatePrograms (fun a : States 0 => a.val.placed.pack) n flat initial
    Realizes state.val.names.sites
      (fun v => (r.program.replayPrivatePrograms r.saveNames rows number n hn (leavesEquiv k _ n flat) input q v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base n) := by
  intro state input
  let valid := fun (n : ℕ) (x : States n) (pr : Site.Programs x.val.placed.pack.layout) =>
    Realizes x.val.names.sites (fun v => (pr v).program.boxes) (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base n)
  have start : Program.LeavesWithin (view := fun _ (a : States _) => a.val.placed) valid n (leavesEquiv k _ n flat) input :=
    Program.nestedLeaves_within (fun _ (a : States _) => a.val.placed) valid n flat initial leaf
  exact r.program.replayPrivatePrograms_invariant r.saveNames rows number valid
    (fun i c q old h => r.savePrivatePrograms_roster rows number rect base i c q old h) n hn _ input start q

/-- The actual terminal flatten keeps every prescribed public row at its native
site index, including unused slots and original private table references. -/
theorem flatPrivatePrograms_roster (flat : Fin (k^b) → States 0) (initial : ∀ z, Site.Programs (flat z).val.placed.pack.layout)
    (leaf : ∀ z, Realizes (flat z).val.names.sites (fun v => (initial z v).program.boxes) base)
    (q : r.program.Hist flat) :
    let state := RowTrace.state r.program.system b le_rfl (leavesEquiv k _ b flat) q
    Realizes state.val.names.sites
      (fun v => (r.program.flatPrivatePrograms r.saveNames rows number flat initial q v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base b) := by
  intro state
  exact r.replayPrivatePrograms_roster rows number rect base b le_rfl flat initial leaf q

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPrivateScalarReplay.lean
section

/-! # Local scalar words through the actual normalized private history

Every physical birth has a bound from its expanded tile and its old bin
population. A retained site's equality intervals use its current physical
extent. Both properties follow the original ordinal through the two dense
sorts, including zero-width intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Shortening.SeedIntervals Packing Packing.Inherited
  InheritedProfile InheritedBank Epoch Epoch.Round Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

namespace Stage

/-- The ordinary normalized record-factor certificate bounds every physical birth tile
from the expanded budgets of the actual children selected by the history. -/
theorem birthTileCap_of_children {C T : ℕ} (cert : s.RecordFactor e C) (hT : 0<T)
    (cap : ∀ j, RecordsWithin (child j) (data j) true T) :
    BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun v => productTileName d' ((s.result e q).site v)) (fun u => (data u.1).prior u.2)
      (fun u => (data u.1).payload u.2) (C*k*T) := by
  have bound := cert q true (fun j => (data j).prior) (fun j => (data j).payload) (T-1) (fun j t => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact cap j t)
  rw [show 1+(T-1)=T by omega] at bound
  exact fun t => (Nat.le_add_left _ 1).trans (bound t)

/-- An attained normalized crossing preserves the scalar bound given by the
birth budget and the current site's extent, on retained and fresh sites alike. -/
theorem privatePrograms_scalarBound {M B U : ℕ} (hm : 0 < m)
    (cap : BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun v => productTileName d' ((s.result e q).site v)) (fun u => (data u.1).prior u.2)
      (fun u => (data u.1).payload u.2) M)
    (pool : ∀ a, count s.input.layout s.label a ≤ B) (limit : birthScalarLimit e M B ≤ U)
    (base : ∀ j v, let pr := (old j v).program
      pr.ScalarBound (max U (max 1 pr.size))) (v : (s.result e q).pack.layout.Site) :
    let pr := (s.privatePrograms e q old sites edges ports seeds number v).program
    pr.ScalarBound (max U (max 1 pr.size)) := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  rcases v with v | ⟨a,v⟩
  · let s₀ := previous v
    let inc := incoming (s.result e q).pack.layout (.inl v)
    have hin : s₀.incoming = incoming s.input.layout v := (old v.1 v.2).size.trans (s.input_incoming v.1 v.2).symm
    have cover := Layer.ordered_covers s.input oldID ports v e s.label s.perm seeds s.orient (0,false) q edges
    have retained := s₀.scalarBound_retain (base v.1 v.2) (fun z hz => (cover.oldFit z hz).trans_eq hin.symm) cover.newFit
    change (s₀.retain inc (cuts v)).ScalarBound (max U (max 1 (s₀.size+inc)))
    intro x hx
    have h := retained x hx
    change x.2 ≤ max (max U (max 1 s₀.size)) (max 1 (s₀.size+inc)) at h
    omega
  · have h := roundSites_fresh_scalarBound e s.input s.label s.perm s.orient (0,false) q _ _ _ M cap hm a
      sites edges ports seeds number B pool previous cuts v
    intro pr x hx
    exact (h x hx).trans (limit.trans (le_max_left ..))

end Stage

namespace Program

variable {b : ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [NeZero D] in
/-- Each stage's ordinary expanded tile bound fits the complete epoch's cumulative
factor, even when that stage occurs on a selected inner branch of the history. -/
theorem stageCapacity_le (C : Fin b → ℕ) (T : ℕ) (i : Fin b) :
    C i*k*((1+∑ j, loadMultiplier e*C j*k)^i.val*T) ≤ (1+∑ j, loadMultiplier e*C j*k)^b*T := by
  let f := 1+∑ j, loadMultiplier e*C j*k
  have hf : 0<f := Nat.add_pos_left (by decide : 0<1) _
  have hm : 0<loadMultiplier e := by unfold loadMultiplier; omega
  have step := (Finset.single_le_sum (f := fun j => loadMultiplier e*C j*k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (Nat.le_add_left _ 1)
  have h : C i*k ≤ f := (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_left _ hm)).trans step
  have pow := Nat.pow_le_pow_right hf (Nat.succ_le_of_lt i.isLt)
  calc
    C i*k*(f^i.val*T) ≤ f*(f^i.val*T) := Nat.mul_le_mul_right _ h
    _ = f^(i.val+1)*T := by rw [pow_succ',Nat.mul_assoc]
    _ ≤ f^b*T := Nat.mul_le_mul_right _ pow

set_option maxHeartbeats 2400000 in
/-- Scalar bounds on the genuinely executed programs of every selected normalized
branch. The expanded tile budget is derived recursively from the original leaves;
the locality premise bounds the population of each selected bin on those tiles. -/
theorem replayPrivatePrograms_scalarBound (hm : 0 < m) (C : Fin b → ℕ) (cert : ∀ i c, (F.stage i c).RecordFactor e (C i))
    (T : ℕ) (hT : 0<T) (L V U : ℕ)
    (large : (1+∑ j, loadMultiplier e*C j*k)^b*T ≤ L)
    (pool : ∀ i c (q : (F.stage i c).Index e) (prior payload : (F.stage i c).input.layout.Site → ℕ),
      let s := F.stage i c
      BirthTileCap e s.input s.label s.perm s.orient (0,false) q
        (fun v => productTileName (depth (i.val+1)) ((s.result e q).site v)) prior payload L →
      ∀ a, count s.input.layout s.label a ≤ V*L)
    (limit : birthScalarLimit e L (V*L) ≤ U) (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (data : ∀ j, RecordData (view 0 (flat j)).pack.layout) (leafCap : ∀ j, RecordsWithin (view 0 (flat j)) (data j) true T)
    (initial : Site.Programs (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout)
    (base : ∀ v, let s := (initial v).program
      s.ScalarBound (max U (max 1 s.size))) (q : F.FlatHist n hn flat) :
    ∀ v, let pr := (F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) initial q v).program
         pr.ScalarBound (max U (max 1 pr.size)) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let a (j : Fin k) := leavesEquiv k _ n (sub j)
    let c (j : Fin k) := RowTrace.state F.system n (by omega) (a j) (q.1 j)
    let networks := fun j : Fin k => (parallelLeaves (fun a => (view 0 a).pack) n (a j)).layout
    let src (j : Fin k) (v : (networks j).Site) := (initial ⟨j,v⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq networks j v))
    let subData (j : Fin k) (x : Fin (k^n)) := data (copyIndex k n (j,x))
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n (by omega) (a j) (src j) (q.1 j)
    let fields (j : Fin k) := F.replayBankRecords store n (by omega) (sub j) (subData j) (q.1 j)
    let factor := 1+∑ j, loadMultiplier e*C j*k
    have child (j : Fin k) : RecordsWithin (view n (c j)) (fields j) true (factor^n*T) :=
      F.replayBankRecords_bound store C cert true T hT n (by omega) (sub j) (subData j) (fun x => leafCap _) (q.1 j)
    have hp : 0<factor^n*T := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0<1) _) _) hT
    let s := F.stage i c
    have cap := s.birthTileCap_of_children e q.2 fields (cert i c) hp child
    have full : BirthTileCap e s.input s.label s.perm s.orient (0,false) q.2
        (fun v => productTileName (depth (i.val+1)) ((s.result e q.2).site v)) (fun u => (fields u.1).prior u.2)
        (fun u => (fields u.1).payload u.2) L :=
      fun t => (cap t).trans ((stageCapacity_le (e := e) C T i).trans large)
    have good (j : Fin k) := ih (by omega) (sub j) (subData j) (fun x => leafCap _) (src j) (fun u => base ⟨j,u⟩) (q.1 j)
    exact F.savePrivatePrograms_forall store rows number (fun pr => pr.ScalarBound (max U (max 1 pr.size))) i c q.2 old
      (s.privatePrograms_scalarBound e q.2 old fields (rows.sites i c q.2) (store.number i c q.2) (rows.ports (i.val+1))
        (rows.seeds i) number hm full (pool i c q.2 _ _ full) limit good)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFlatCompilerRows.lean
section

/-! # Compiler bounds of the flattened private programs returned by an epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {K : Type*} {P : Type} [Fintype P] {bits : P → ℕ} {X : Type*} (leaf : X → Pack D P bits K)

/-- Flattening the input site banks in row-major order preserves every
pointwise property of their current executable programs. -/
theorem nestedPrivatePrograms_forall (Q : Site → Prop) (n : ℕ) (flat : Fin (k^n) → X)
    (initial : ∀ i, Site.Programs (leaf (flat i)).layout) (h : ∀ i v, Q (initial i v).program) :
    ∀ v, Q ((nestedPrivatePrograms leaf n flat initial v).program) := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rintro ⟨j,v⟩
    exact ih (fun z => flat (copyIndex k n (j,z))) (fun z => initial (copyIndex k n (j,z)))
      (fun z => h (copyIndex k n (j,z))) v

namespace Program

variable {m rounds : ℕ} [NeZero D] {K : Type} [Field K] {I : Type} [Fintype I]
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
    (flat : Fin (k^rounds) → A 0) (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)

/-- All flattened output programs meet the fixed compiler row bounds of the
paid identity when the actual independent input banks do. -/
theorem flatPrivatePrograms_compilerRows (base : ∀ i v, (initial i v).program.CompilerRows e) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.CompilerRows e :=
  F.replayPrivatePrograms_compilerRows store rows number rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) (fun s => s.CompilerRows e) _ flat initial base) q

/-- Local scalar fields and global IDs retain their separate uniform scales
through the actual dense save and flattening at the end of the epoch. -/
theorem flatPrivatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (ids : ∀ z, number z ≤ U) (base : ∀ i v, (initial i v).program.SplitFields V U) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.SplitFields V U :=
  F.replayPrivatePrograms_splitFields store rows number localSize ids rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) (fun s => s.SplitFields V U) _ flat initial base) q

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCompiledEpochBoxRoster.lean
section

/-! # The public box roster on every return of a compiled outer epoch

The native histogram consumes the subdivided child array and fills the fixed
rectangles of its paid templates. Its returned site numbers preserve this
array across the final port flattening.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.StaticRows Packing Packing.Inherited CellSparse
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem returnedRoster {D : ℕ} {K : Type*} {P : Type} {bits : P → ℕ} (p : Pack D P bits K)
    {s s' : Shape} (hs : s' = s) (rows : Rows s p.layout)
    {body : p.layout.Site → List (List Factor)} {known : Fin s.sites → List (List Factor)}
    (h : BoxRoster.Realizes rows.site body known) :
    BoxRoster.Realizes (returnedRows (p := p) hs rows).site body (known ∘ finCongr (congrArg Shape.sites hs)) := by
  subst s'
  exact h

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "d" => offset S start t
local notation "counts" => SourcePath.NamedRun.rosterSeeds S.source S.last (S.high d)

/-- Every actual histogram of the compiled outer epoch returns the same public
roster when all children realize the given padded input roster. -/
theorem epochBoxRoster (rows : A.epoch.F.SiteRows) (number : e.Entry → ℕ)
    (rect : ∀ i : Fin S.rounds, V (i.val+1) = siteCapacity e (S.fanIn*V i.val) (counts i))
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (known : Fin (shape t).sites → List (List Factor))
    (hprev : ∀ i, BoxRoster.Realizes (c i).val.rows.site (fun v => (old i v).program.boxes) known)
    (q : A.epoch.F.Hist (A.epoch.run c).flat) :
    BoxRoster.Realizes (A.epoch.term c q).val.rows.site
      (fun v => (A.epoch.privatePrograms rows c old number q v).program.boxes)
      (SourcePath.NamedRun.boxRoster (src := S.source) (last := S.last) (high := S.high d)
        (k := S.fanIn) (V := V) number rect
        (BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth) S.rounds
        ∘ finCongr (congrArg Shape.sites endShape)) := by
  let flat := (A.epoch.run c).flat
  let initial := A.epoch.installedPrivatePrograms rows c old
  let input := BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth
  have leaf := fun i => A.installedBoxRoster rows c old i known (hprev i)
  have root := A.program.flatPrivatePrograms_roster rows number rect input flat initial leaf q
  let p := flattenPack S.rounds (A.epoch.F.terminal flat q).pack
  let dir := ((A.returned c).run.root q).val.names
  let nativeRows : Rows ⟨V S.rounds,E S.rounds⟩ p.layout := (Terminal.boundaryRows dir).flatten
  change BoxRoster.Realizes ((A.returned c).rows q).site _ _
  rw [(A.returned c).rows_eq q]
  exact returnedRoster p endShape nativeRows root

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end
