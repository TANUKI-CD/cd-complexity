-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedInheritedWorkSeedBank
import OAI.Computability.BorderVNP.PackedCompleteInnerHistory
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.PackedSewnTileFragments
import OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.PackedFrozenOldPorts
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.PackedFinalTieTerminal

-- OAI/Computability/BorderVNP/PackedFrozenMeasuredNode.lean
section

/-! # The actual selected geometric stage emits the four chronological tape sections -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)
private abbrev Seed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed I Bin d' ↪ Fin (2^bbits)) (seed : Seed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed I Bin d'))
variable (oldF : Fields sites s.rowCount np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin s.rowCount × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
variable (states : (raw child).layout.Site → Site) (name : Seed I Bin d' → ℕ) (position : e.Entry → ℕ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 "L" => (s.result e q).pack.layout
local notation3 "key" => (sID).trans (F.sites.trans Fin.valEmbedding)
local notation3 "slices" => (fun v => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot)
  portID v e s.label s.perm name s.orient (0,false) q eID)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full immutable tape image is obtained from the selected ready table, the
old and saved endpoint pins, and the independently verified child records.
The geometric measurement bounds each population and the row-count pass bounds
every physical tile, including unused ordinal slots. -/
theorem frozen_node (hm : 0 < m) (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (ready : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (cuts : ComputesCuts (m := m) pop code s.perm cut)
    (oldEnds : Views.EndpointData (raw child).layout oldF oldSite s.slot portID x)
    (ends : Views.EndpointData L F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    (previous : S.Section (carried.eval x) key (FrozenTape.carriedRows e s.input states))
    (hw : ∀ v,value (x ∘ work (oldSite v)) = (states v).work)
    (he : ∀ v,value (x ∘ extent (oldSite v)) = (states v).size)
    (hin : ∀ v,(states v).incoming = incoming (raw child).layout v)
    (paid : ∀ v,(states v).work ≤ (data v.1).payload v.2) (hp : ∀ r,ports r = true ↔ r ∈ Set.range portID)
    {factor T M U : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ U)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    (FrozenTape.Node.schema e (0,false) (A := Seed I Bin d') S s.rowCount np w).Image
      ((FrozenTape.Node.frame e (0,false) hm seed.toEmbedding carried oldF (Views.literalFields F literal) cut counts
        work extent col.occupied ports occupied).eval x) key
      (roundSites e s.input s.label s.perm s.orient (0,false) q name position sID eID portID states slices) := by
  have source := s.frozenMeasuredSourceData e q data pop col code seed oldSite portID dummy F literal counts occupied
    radius hk measure x lit ready ends enabled hist cert hT childCap recordsFit binsFit room
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  have bound : M < 2^w := by
    have f := (HookTape.sourceRoom_fits e (0,false) M U room).2.1
    omega
  have masks (r : Fin s.rowCount) : x (col.occupied r) = true ↔ r ∈ Set.range (CutCircuit.denseRows (raw child).layout s.slot) := by
    rw [ready.occupied]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨Names.denseSlot (raw child).layout s.slot z,by simp [CutCircuit.denseRows]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(Names.denseSlot (raw child).layout s.slot).symm z,rfl⟩
  apply FrozenTape.Node.image e (0,false) hm seed.toEmbedding S carried oldF (Views.literalFields F literal) cut counts
    work extent col.occupied ports occupied pop code s.perm cuts (raw child) s.slot s.bin s.positive q oldSite portID
    states (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) position sID (fun _ => 0)
    x M U source previous oldEnds hw he hin paid _ masks hp name
  intro r
  apply (HookTape.virtual_capacity L sID (fun v => productAddress d' ((s.result e q).site v)) M _ _ _ r).trans_lt bound
  intro t
  exact ((Nat.le_add_left _ 1).trans (cap t)).trans recordsFit

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenMeasuredFixed.lean
section

/-! # Running the same selected shortening-node frame at its fixed public row capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)
private abbrev NamedSeed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {rows : ℕ} (cap : s.rowCount = rows)
local notation3 "orig" => s.slot.trans (finCongr cap).toEmbedding
variable (pop : PublicPopulation.Pins (Fin rows) σ bbits w) (col : Columns σ rows D w)
variable (code : NamedSeed I Bin d' ↪ Fin (2^bbits)) (seed : NamedSeed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e rows n) → SiteShape e (densePack (raw child) (s.slot.trans (finCongr cap).toEmbedding)) (NamedSeed I Bin d'))
variable (oldF : Fields sites rows np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e rows n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (NamedSeed I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin rows × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e rows n) → σ)
variable (states : (raw child).layout.Site → Site) (name : NamedSeed I Bin d' → ℕ) (position : e.Entry → ℕ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 (prettyPrint := false) "eID" => (outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding).trans
    (finCongr (congrArg (fun t => edgeCapacity e t n) cap)).toEmbedding
local notation3 "L" => (s.result e q).pack.layout
local notation3 "key" => (sID).trans (F.sites.trans Fin.valEmbedding)
local notation3 (prettyPrint := false) "slices" => (fun v => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot)
  portID v e s.label s.perm name s.orient (0,false) q eID)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full immutable tape image is obtained from the selected ready table, the
old and saved endpoint pins, and the independently verified child records.
The geometric measurement bounds each population and the row-count pass bounds
every physical tile, including unused ordinal slots. -/
theorem frozen_node_fixed (hm : 0 < m) (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (ready : Ready e pop col code seed (raw child) s.bin s.positive oldSite orig dummy x)
    (cuts : ComputesCuts (m := m) pop code s.perm cut)
    (oldEnds : Views.EndpointData (raw child).layout oldF oldSite orig portID x)
    (ends : Views.EndpointData L F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    (previous : S.Section (carried.eval x) key (FrozenTape.carriedRows e s.input states))
    (hw : ∀ v,value (x ∘ work (oldSite v)) = (states v).work)
    (he : ∀ v,value (x ∘ extent (oldSite v)) = (states v).size)
    (hin : ∀ v,(states v).incoming = incoming (raw child).layout v)
    (paid : ∀ v,(states v).work ≤ (data v.1).payload v.2) (hp : ∀ r,ports r = true ↔ r ∈ Set.range portID)
    {factor T M U : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ U)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    (FrozenTape.Node.schema e (0,false) (A := NamedSeed I Bin d') S rows np w).Image
      ((FrozenTape.Node.frame e (0,false) hm seed.toEmbedding carried oldF (Views.literalFields F literal) cut counts
        work extent col.occupied ports occupied).eval x) key
      (roundSites e s.input s.label s.perm s.orient (0,false) q name position sID eID portID states slices) := by
  cases cap
  exact s.frozen_node e q data S pop col code seed oldSite portID dummy oldF F literal counts cut carried work
    extent ports occupied states name position hm radius hk measure x lit ready cuts oldEnds ends enabled hist
    previous hw he hin paid hp cert hT childCap recordsFit binsFit room

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenOldFields.lean
section

/-! # The measured old-endpoint fields on occupied and vacant cable rows

The selected pre-stage gives genuine widths at occupied rows. A single
bitwise mask supplies the zero widths on holes required by the incidence
prefix scan. The grouped ports use the fixed attachment and width headers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.OldFields

open Crossing Shortening DirectoryCircuit ParseBatchSort CellAddressCircuit VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private zero_value from OAI.Computability.BorderVNP.ShortenPublicRelative
open scoped Classical

variable {D m rows sites np b w : ℕ} {σ : Type*} [Fintype σ]
    (pop : PublicPopulation.Pins (Fin rows) σ b w) (col : Columns σ rows D w)

/-- Source pins followed by the masked old width fields and the two shared literal values. -/
abbrev Pin (σ : Type*) (rows w : ℕ) := σ ⊕ ((Fin rows × Fin w) ⊕ Bool)

private def expr : ((Fin rows × Fin w) ⊕ Bool) → StatementCircuit.Expr σ
  | .inl (i,j) => .and (.input (col.occupied i)) (.input (pop.width i j))
  | .inr b => .const b

/-- All live old widths and the two shared literal wires on the same original assignment. -/
noncomputable def frame : Frame σ (Pin σ rows w) :=
  ((Frame.initial id).step (expr pop col)).withInput

/-- Each old cable-width bit uses one conjunction and two wire references. -/
theorem frame_size : (frame pop col).size ≤ (rows*w+2)*3 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expr pop col) 3 (fun z => by
    rcases z with ⟨_,_⟩ | b
    · exact le_rfl
    · exact (by decide : 1 ≤ 3))
  simpa only [frame,Frame.withInput_size,Frame.initial_size,zero_add,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool] using h

/-- The original selected fields keep their wire identities. -/
theorem original (x : σ → Bool) (v : σ) : (frame pop col).eval x (.inl v) = x v := by simp [frame]

/-- Both constant values are shared by the old and the new virtual fields. -/
theorem literal (x : σ → Bool) (b : Bool) : (frame pop col).eval x (.inr (.inr b)) = b := by
  simp [frame,expr,StatementCircuit.Expr.eval]

/-- The width of a vacant row is always zero, and an occupied row reads the selected population field. -/
theorem masked (x : σ → Bool) (r : Fin rows) (j : Fin w) :
    (frame pop col).eval x (.inr (.inl (r,j))) = (x (col.occupied r) && x (pop.width r j)) := by
  simp [frame,expr,StatementCircuit.Expr.eval]

variable (fit : sites ≤ 2^w) (host width : Fin np → ℕ)

/-- Endpoint pointers are the actual selected parallel positions. The masked
widths and the grouped external headers use the same common pins. -/
noncomputable def fields : Fields sites rows np 1 w 0 w (Pin σ rows w) where
  sites := Fin.castLEEmb fit
  cells := Fin.castLEEmb (by decide)
  owner _ _ := .inr (.inr false)
  ptr
    | .inl (.inl r),j => .inl (col.endpoint r true j)
    | .inl (.inr r),j => .inl (col.endpoint r false j)
    | .inr r,j => .inr (.inr ((host r).testBit (w-1-j.val)))
  edgeWidth r j := .inr (.inl (r,j))
  auxWidth _ _ := .inr (.inr false)
  portWidth r j := .inr (.inr ((width r).testBit (w-1-j.val)))

variable [NeZero D] {K P A : Type} [Field K] [Fintype P] [Fintype A] {bits : P → ℕ} {n : ℕ}
    (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (positive : p.layout.Edge → Bool) (code : A ↪ Fin (2^b)) (seed : A ≃ Fin n)
    (site : p.layout.Site ↪ Fin sites) (slot : p.layout.Edge ↪ Fin rows) (port : P ↪ Fin np)
    (dummy : Fin (StaticRows.edgeCapacity e rows n) → StaticRows.SiteShape e (densePack p slot) A)

omit [NeZero D] [Fintype P] [Fintype A] in
/-- Every real endpoint, including every original grouped port, and every
unused physical width are represented in the old virtual incidence frame. -/
theorem represented (x : σ → Bool) (ready : Ready e pop col code seed p bin positive site slot dummy x)
    (attach : ∀ a,host (port a) = (site (p.layout.attach a)).val) (sizes : ∀ a,width (port a) = bits a)
    (fits : ∀ i,width i < 2^w) (holes : ∀ i,i ∉ Set.range port → width i = 0) :
    Views.EndpointData p.layout (fields col fit host width) site slot port ((frame pop col).eval x) := by
  constructor
  · intro z
    simpa only [fields,Function.comp_def,original,Fin.castLEEmb_apply,Fin.val_castLE] using (ready.endpoints z).1
  · intro z
    simpa only [fields,Function.comp_def,original,Fin.castLEEmb_apply,Fin.val_castLE] using (ready.endpoints z).2
  · intro a
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [attach,Nat.mod_eq_of_lt ((site (p.layout.attach a)).isLt.trans_le fit)]
  · intro z
    have live := (ready.occupied (slot z)).2 ⟨z,rfl⟩
    simpa only [fields,Function.comp_def,masked,live,Bool.true_and] using ready.widths z
  · intro a
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),sizes]
  · intro i hi
    have gone : x (col.occupied i) = false := Bool.eq_false_iff.mpr fun on => hi ((ready.occupied i).1 on)
    simp only [fields,Function.comp_def,masked,gone,Bool.false_and]
    exact zero_value w
  · intro i hi
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),holes i hi]

end Packing.Inherited.FrozenTape.OldFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSharedNode.lean
section

/-! # One native node for geometry, work, clipped intervals and the complete row tape

The measured selector and checked successor are run on the same old words. The
actual histogram, earlier immutable rows and the new geometry remain accessible
to the record writers. Vacant old widths are masked once before all writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Shared

open Crossing Shortening Shortening.PublicDenseReceipt Shortening.SeedIntervals Shortening.StaticRows
open DirectoryCircuit CellAddressCircuit PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

/-- Source, measured old fields, returned widths and guard before masking. -/
abbrev Front (Input Measured Widths : Type) := Input ⊕ (Measured ⊕ (Widths ⊕ Unit))
/-- The whole shared assignment after computing the old-width mask. -/
abbrev Context (Input Measured Widths : Type) (rows w : ℕ) := OldFields.Pin (Front Input Measured Widths) rows w

/-- The measured old operand in the unmasked source. -/
def operand {X Y Z : Type} (y : Y) : Front X Y Z := .inr (.inl y)
/-- An original child or histogram bit in the masked shared source. -/
def input {X Y Z : Type} {rows w : ℕ} (x : X) : Context X Y Z rows w := .inl (.inl x)
/-- A selected measurement bit in the masked shared source. -/
def selected {X Y Z : Type} {rows w : ℕ} (y : Y) : Context X Y Z rows w := .inl (operand y)
/-- A returned geometry or width bit in the masked shared source. -/
def widths {X Y Z : Type} {rows w : ℕ} (z : Z) : Context X Y Z rows w := .inl (.inr (.inr (.inl z)))
/-- The bank acceptance flag emitted by the checked width and geometry pass. -/
def guard {X Y Z : Type} {rows w : ℕ} : Context X Y Z rows w := .inl (.inr (.inr (.inr ())))
/-- One of the two shared Boolean constant wires. -/
def literal {X Y Z : Type} {rows w : ℕ} (b : Bool) : Context X Y Z rows w := .inr (.inr b)

variable {D rows w : ℕ} {Input MeasuredInput A Widths : Type}
    [Fintype Input] [Fintype MeasuredInput] [Fintype Widths] (O : Operands MeasuredInput A D rows w)
    (fromGeo : MeasuredInput → Input) (next : Frame Input (Widths ⊕ Unit))

/-- Run both selected passes and keep every original histogram and child tape wire. -/
noncomputable def front : Frame Input (Front Input O.Pin Widths) :=
  (parallelFrame (O.frame.subst (Frame.initial fromGeo)) next).withInput

/-- The sole preparatory mask for old holes and the two shared literal wires. -/
noncomputable def source : Frame Input (Context Input O.Pin Widths rows w) :=
  (OldFields.frame (mapPins (operand (X := Input) (Z := Widths)) O.pop) (mapColumns operand O.col)).subst
    (front O fromGeo next)

theorem source_size : (source O fromGeo next).size ≤ O.frame.size+next.size+(rows*w+2)*3 := by
  simp only [source,front,Frame.subst_size,Frame.initial_size,zero_add,Frame.withInput_size,parallelFrame_size]
  exact Nat.add_le_add_left (OldFields.frame_size _ _) _

theorem source_input (x : Input → Bool) (z : Input) :
    (source O fromGeo next).eval x (input z) = x z := by
  simp only [source,input,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inl]

theorem source_selected (x : Input → Bool) (z : O.Pin) :
    (source O fromGeo next).eval x (selected z) = O.frame.eval (x ∘ fromGeo) z := by
  simp only [source,selected,operand,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,
    parallelFrame_eval_inl]
  exact congrArg (fun y => O.frame.eval y z) (funext fun j => Frame.initial_eval fromGeo x j)

theorem source_widths (x : Input → Bool) (z : Widths) :
    (source O fromGeo next).eval x (widths z) = next.eval x (.inl z) := by
  simp only [source,widths,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,parallelFrame_eval_inr]

theorem source_guard (x : Input → Bool) :
    (source O fromGeo next).eval x guard = next.eval x (.inr ()) := by
  simp only [source,guard,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,parallelFrame_eval_inr]

theorem source_literal (x : Input → Bool) (b : Bool) :
    (source O fromGeo next).eval x (literal b) = b := by
  simp only [source,literal,Frame.subst_eval,OldFields.literal]

variable {Tape : Type} [Fintype Tape] (emit : Frame (Context Input O.Pin Widths rows w) Tape)

/-- The width-augmented geometry and guard keep their checked outputs; the complete
tape is installed next to them in the very same returned node. -/
noncomputable def install : Frame Input ((Widths ⊕ Tape) ⊕ Unit) :=
  (emit.withInput.select (Sum.elim (Sum.elim (Sum.inl ∘ widths) Sum.inr) (fun _ => .inl guard))).subst
    (source O fromGeo next)

theorem install_size : (install O fromGeo next emit).size ≤
    O.frame.size+next.size+(rows*w+2)*3+emit.size := by
  simp only [install,Frame.subst_size,Frame.select_size,Frame.withInput_size]
  exact Nat.add_le_add_right (source_size O fromGeo next) _

theorem install_widths (x : Input → Bool) (z : Widths) :
    (install O fromGeo next emit).eval x (.inl (.inl z)) = next.eval x (.inl z) := by
  simp [install,source_widths]

theorem install_guard (x : Input → Bool) :
    (install O fromGeo next emit).eval x (.inr ()) = next.eval x (.inr ()) := by
  simp [install,source_guard]

theorem install_tape (x : Input → Bool) (z : Tape) :
    (install O fromGeo next emit).eval x (.inl (.inr z)) = emit.eval ((source O fromGeo next).eval x) z := by
  simp [install]

end Packing.Inherited.FrozenTape.Shared

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNamedEmit.lean
section

/-! # The complete native record kernel for an inner shortening node

All pins, clipping and count circuits, shared endpoint fields, old record
rekeying and fresh row writers are fixed by the schedule and node before
the selected children or histogram are known.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)

local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "ports" => (header.nested k V i.val).parallel k (V i.val)

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)

/-- Projection of the true old child geometry, before any histogram. -/
def geoPin (z : Fin k × geo i.val) : input := .inl (z.1,.inl (.inl z.2))

/-- The complete shared prepared context used by the record emitters. -/
noncomputable def sourceWith (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit)) : Frame input ctx :=
  Shared.source (O) (geoPin (path := path) (last := last) (high := high) (V := V) (E := E) (w := w) (k := k) i S)
    next

/-- The merged old site rectangle is a literal initial interval of the current physical sites. -/
theorem rawFit {D m old seeds output w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (rect : output = siteCapacity e old seeds) (fit : output ≤ 2^w) : old ≤ 2^w :=
  (Nat.le_add_right old (seeds*Fintype.card (TemplateSite e))).trans (rect.symm.le.trans fit)

/-- The true old work width or complete staged extent at the flattened child row. -/
noncomputable def oldWord (extent : Bool) : Fin (k*V i.val) → Fin w → ctx :=
  fun row j =>
    let a := finProdFinEquiv.symm row
    Shared.input (.inl (a.1,.inl (.inr (a.2,extent,j))))

/-- The exposed selected populations and the checked histogram digits drive the one fixed pass. -/
noncomputable def operands := selectedPass e (O) (Shared.selected (X := input) (Z := ww (i.val+1)) (rows := k*E i.val) (w := w))
  (fun a u j => Shared.input (.inr (a,u,j))) hm

/-- Every old local record is routed from its genuine child tape and old physical owner key. -/
noncomputable def carry : Frame ctx (FrozenTape.Pins (Fin k × S.Rows) (Fin k × S.Payload) w) :=
  let fit := rawFit e (rect i) (fits i)
  carryFrame ((Nat.le_mul_of_pos_left _ hk).trans fit) fit (fun z => Shared.input (.inl (z.1,.inr z.2)))

/-- The old widths are masked by measured occupancy and the fixed ports use their true grouped headers. -/
noncomputable def oldFields : Fields (k*V i.val) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) 1 w 0 w ctx := OldFields.fields
  (mapColumns (Shared.operand (X := input) (Z := ww (i.val+1))) (O).col)
  (rawFit e (rect i) (fits i)) (ports).host (ports).width

/-- Select the actually returned geometry or the shared constant bit. -/
def resultPin : ((geo (i.val+1)) ⊕ Bool) → ctx := Sum.elim (Shared.widths ∘ Sum.inl) Shared.literal

/-- Successor incidence fields in the exact fixed site/cable rectangles. -/
noncomputable def newFields : Fields (siteCapacity e (k*V i.val) (Fintype.card (A i)))
    (edgeCapacity e (k*E i.val) (Fintype.card (A i))) (Parallel.nestedCapacity k np (i.val+1)) 1 w 0 w ctx :=
  let pin := fun z : Shortening.PublicEndpoints.Inputs
    (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
    (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : geo (i.val+1))
  @Ports.sharedResultFields (Parallel.nestedCapacity k np (i.val+1)) (V (i.val+1)) (E (i.val+1))
    (siteCapacity e (k*V i.val) (Fintype.card (A i))) (edgeCapacity e (k*E i.val) (Fintype.card (A i))) w
    (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
    (geo (i.val+1)) ctx ports (fits i) pin (rect i) (edgeRect i) (resultPin r i S)

/-- Actual output-present wire for each slot of the static sewn cable rectangle. -/
noncomputable def newOccupied (a : Fin (edgeCapacity e (k*E i.val) (Fintype.card (A i)))) : ctx :=
  let row : Fin (E (i.val+1)) := Fin.cast (edgeRect i).symm a
  let pin : geo (i.val+1) := Sum.inl row
  let get : ((geo (i.val+1)) ⊕ Bool) → ctx := resultPin r i S
  get (Sum.inl pin)

/-- Static membership of a grouped exterior port in the occupied physical directory. -/
noncomputable def portUsed (u : Fin (Parallel.nestedCapacity k np (i.val+1))) :=
  decide (u ∈ Set.range (Parallel.nestedPorts k leaf (i.val+1)))

/-- Select the scheduled output coordinates using the native frame's existing finite enumeration. -/
noncomputable def keepPins {I Old New : Type} {fi : Fintype I} {fo : Fintype Old} [fn : Fintype New]
    (f : @Frame I Old fi fo) (wire : New → Old) : @Frame I New fi fn := @Frame.select I Old New fi fo fn f wire

/-- The four actual chronological record writers operating on one prepared assignment. -/
noncomputable def emit : Frame ctx (FrozenTape.Pins
    (ProgramSchemas.innerRound path last high k E np w i S).Rows (ProgramSchemas.innerRound path last high k E np w i S).Payload w) :=
  let raw := FrozenTape.Node.frame (D := D) (m := m) (s := k*V i.val) (old := k*E i.val) (n := Fintype.card (A i))
    (np := Parallel.nestedCapacity k np (i.val+1)) (C := 1) (C' := siteCapacity e (k*V i.val) (Fintype.card (A i)))
    (d := w) (d' := w) (k := 0) (k' := w) (w := w) («A» := A i) (σ := ctx)
    (R := Fin k × S.Rows) (B := Fin k × S.Payload) e (0,false) hm (r.directorySeed i).toEmbedding (carry r i S rect fits)
    (oldFields r i S header rect fits) (Views.literalFields (newFields r i S header rect edgeRect fits) Shared.literal)
    (operands r i S hm).cut (operands r i S hm).counts (oldWord r i S false) (oldWord r i S true)
    (Shared.selected ∘ (O).col.occupied) (portUsed (k := k) i leaf) (newOccupied r i S edgeRect)
  keepPins raw (fun z => z)


/-- Full checked inner step, including every saved public geometry/work bit, all frozen
record bits and the very same bank acceptance flag. -/
noncomputable def nodeWith (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit)) : Frame input
    ((ProgramSchemas.innerRound path last high k E np w i S).Output (geo (i.val+1)) (V (i.val+1)) w w ⊕ Unit) :=
  Shared.install (O) (geoPin (path := path) (last := last) (high := high) (V := V) (E := E) (w := w) (k := k) i S)
    next (emit r i S header leaf rect edgeRect fits hm)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNamedEmitReadback.lean
section

/-! # Gate count and bit values under reindexing of the frozen node's output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open VPVNP.VerifierNetwork

variable {I Old New : Type} {fi : Fintype I} {fo : Fintype Old} [fn : Fintype New]
    (f : @Frame I Old fi fo) (wire : New → Old)

/-- Selecting the chronological format's output wires preserves the gate count. -/
@[simp] theorem keepPins_size : @Frame.size I New fi fn (keepPins f wire) = @Frame.size I Old fi fo f :=
  @Frame.select_size I Old New fi fo fn f wire

/-- The selected wire is the computed bit of the actual emitter, using its source enumeration. -/
theorem keepPins_eval (x : I → Bool) :
    @Frame.eval I New fi fn (keepPins f wire) x = (@Frame.eval I Old fi fo f x) ∘ wire :=
  funext (@Frame.select_eval I Old New fi fo fn f wire x)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNamedKernel.lean
section

/-! # Installing the actual native geometry and work pass into the full named tape node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)

local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "ports" => (header.nested k V i.val).parallel k (V i.val)

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)

/-- The actual width-augmented geometric step on the old geometry, work and guessed digits. -/
noncomputable def widthStep : Frame input ((ww (i.val+1)) ⊕ Unit) :=
  (r.widthNode header rect fits i).subst (Frame.initial (Sum.map (fun z => (z.1,Sum.inl z.2)) id))

/-- Prepared measured words, successor geometry and earlier work/tape on their physical pins. -/
noncomputable def source : Frame input ctx := sourceWith r i S (widthStep r i S header rect fits)

/-- The complete selected geometry, work, record tape and bank flag on the genuine step. -/
noncomputable def node : Frame input
    ((ProgramSchemas.innerRound path last high k E np w i S).Output (geo (i.val+1)) (V (i.val+1)) w w ⊕ Unit) :=
  nodeWith r i S header leaf rect edgeRect fits hm (widthStep r i S header rect fits)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNamedSteps.lean
section

/-! # Scheduling the complete native tape on the named inner history

The native node takes the current cumulative format and the actual histogram
digits. Reindexing its outputs to the successor format and its guess pins to
the named codec adds no gates. All inner children use their own history bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
local notation3 (prettyPrint := false) "guesses" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin)
  (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "native" i => node r i (fmt (Fin.val i)) header leaf rect edgeRect fits hm

/-- Reuse the node's gates on the named codec's count pins and the recursively
specified successor format. -/
noncomputable def steps : Steps k b (fun j => pins j) guesses := fun j hj =>
  let i : Fin b := ⟨j,hj⟩
  let same := ProgramSchemas.inner_next src last high k E np w base i
  let back := cast (congrArg (fun F : Format => F.Output (geo (j+1)) (V (j+1)) w w) same)
  scheduled (native i) (pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
    (depth := src.asPath.depth last high) (e := e) (fun _ => w) i) back

/-- Neither change of names adds a gate to the actual full node. -/
theorem steps_size (i : Fin b) :
    (steps r base header leaf rect edgeRect fits hm i.val i.isLt).size = (native i).size :=
  scheduled_size ..

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativeGuard.lean
section

/-! # Guard and geometry of the native tape node on arbitrary histograms

The work-width and record writers retain the geometric circuit's outputs
for every child array and every guessed histogram. On admissible child
geometry the retained guard therefore recognizes the named run's codec.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows PackedHistoryCircuit VPVNP.VerifierNetwork
open private shape from OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
open scoped Classical

private theorem jointAt_project {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K]
    {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]
    (e : Crossing.PaidIdentity K D m) (seed : A ↪ Fin n) (p : Ports np)
    (eq : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
    (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))
    (y : Fin k → WithWidths Old V w → Bool) (g : A × Fin e.count × Fin w → Bool)
    (z : SavedPins B V' E w ⊕ Unit) :
    (jointAt e seed p eq fit geom).eval (Sum.elim (fun t => y t.1 t.2) g) (Sum.map Sum.inl id z) =
      geom.eval (Sum.elim (fun t => y t.1 (.inl t.2)) g) z := by
  subst V'
  let x := Sum.elim (fun t : Fin k × WithWidths Old V w => y t.1 t.2) g
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  have projected : (shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := A) (B := B) (Old := Old) e geom).eval x =
      geom.eval (Sum.elim (fun t => y t.1 (.inl t.2)) g) := by
    funext z
    rw [shape, Frame.subst_eval]
    congr 1
    funext t
    cases t <;> exact Frame.initial_eval _ x _
  change (jointNode e seed (p.parallel k V).host (p.parallel k V).width fit geom).eval x _ = _
  rcases z with z | u
  · simp only [Sum.map_inl, jointNode, Retained.joint_geometry, hx, projected]
  · cases u
    simp only [Sum.map_inr, id_eq, jointNode, Retained.joint_flag, hx, projected]

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.Inherited Packing.Inherited.FrozenTape
open Packing.Inherited.WorkWords NamedKernel Physical VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)

local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
    (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
    (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (g : Words (ProgramSchemas.Seeds path last high i) e.count w → Bool)

local notation3 (prettyPrint := false) "result" => node r i S header leaf rect edgeRect fits hm
local notation3 (prettyPrint := false) "full" => Sum.elim (fun t : Fin k × child => y t.1 t.2) g
local notation3 (prettyPrint := false) "prior" => fun t : Fin k × geo i.val => y t.1 (.inl (.inl t.2))

private theorem widthStep_project (z : (geo (i.val+1)) ⊕ Unit) :
    (widthStep r i S header rect fits).eval full (Sum.map Sum.inl id z) = (nodes i).eval (Sum.elim prior g) z := by
  let select := Sum.map (fun t : Fin k × ww i.val => ((t.1,Sum.inl t.2) : Fin k × child)) (id : Words (A i) e.count w → _)
  let old := fun (j : Fin k) (t : ww i.val) => y j (.inl t)
  have assigned : (Frame.initial select).eval full = Sum.elim (fun t => old t.1 t.2) g := by
    funext t
    cases t <;> exact Frame.initial_eval select full _
  unfold widthStep
  rw [Frame.subst_eval, assigned]
  exact WorkWords.jointAt_project e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i)
    (nodes i) old g z

/-- The native node tests every guess with the named geometric circuit's own guard. -/
theorem node_guard : (result).eval full (.inr ()) = (nodes i).eval (Sum.elim prior g) (.inr ()) := by
  unfold node nodeWith
  rw [Shared.install_guard]
  exact widthStep_project r i S header rect fits y g (.inr ())

/-- Every geometry output of the native node agrees with the named geometric circuit
on the projected children and the same guessed histogram. -/
theorem node_geometry (z : geo (i.val+1)) :
    (result).eval full (.inl (.inl (.inl z))) = (nodes i).eval (Sum.elim prior g) (.inl z) := by
  unfold node nodeWith
  rw [Shared.install_widths]
  exact widthStep_project r i S header rect fits y g (.inl z)

local notation3 (prettyPrint := false) "pins" => Pin (Cube D) (fun t => (path.pattern t).bins.Bin)
  (path.asPath.depth last high) e.count (fun _ => w) i.val
local notation3 (prettyPrint := false) "pin" => pinEquiv (I := Cube D) (B := fun t => (path.pattern t).bins.Bin)
  (depth := path.asPath.depth last high) (e := e) (fun _ => w) i

/-- On represented child geometry, the native guard accepts exactly the named
program's canonical histogram words in the scheduler's coordinates. -/
theorem node_guard_iff (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (guess : pins → Bool) (rep : ∀ j : Fin k, (fun z : geo i.val => y j (.inl (.inl z))) = (c j).val.words) :
    (result).eval (Sum.elim (fun t : Fin k × child => y t.1 t.2) (guess ∘ pin)) (.inr ()) = true ↔
      ∃ q, guess = (r.program.codec r.fits).word i.val i.isLt c q := by
  rw [node_guard r i S header leaf rect edgeRect fits hm y]
  have h := congrFun (scheduled_eval (nodes i) pin id prior guess) (.inr ())
  have valid := r.correct.valid i.val i.isLt c (fun j z => y j (.inl (.inl z))) guess rep
  change (scheduled (nodes i) pin id).eval (Sum.elim prior guess) (.inr ()) = true ↔ _ at valid
  exact (congrArg (· = true) h.symm).to_iff.trans valid

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNamedHistory.lean
section

/-! # Transporting complete native reads onto the scheduled histogram pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
local notation3 (prettyPrint := false) "guesses" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin)
  (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "native" i => node r i (fmt (Fin.val i)) header leaf rect edgeRect fits hm

private theorem read_cast (bound : ℕ → ℕ) (j : ℕ) (a : NamedState.Admissible (src.NamedGood last high V E w cap keep) j)
    (p : Site.Programs a.val.placed.pack.layout) {F G : Format} (same : F = G)
    (y : G.Output (geo j) (V j) w w → Bool) (read : Read header leaf bound j G a p y) :
    Read header leaf bound j F a p (y ∘ cast (congrArg (fun S : Format => S.Output (geo j) (V j) w w) same)) := by
  cases same
  exact read

/-- After transporting the physical output pins to the equal cumulative
format, the same complete read is available on its new numbering. -/
theorem Read.of_reindex (bound : ℕ → ℕ) (j : ℕ) (a : NamedState.Admissible (src.NamedGood last high V E w cap keep) j)
    (p : Site.Programs a.val.placed.pack.layout) {F G : Format} (same : F = G)
    (y : G.Output (geo j) (V j) w w → Bool)
    (read : Read header leaf bound j F a p (y ∘ cast (congrArg (fun S : Format => S.Output (geo j) (V j) w w) same))) :
    Read header leaf bound j G a p y := by cases same; exact read

variable (seeds : ∀ i : Fin b, ProgramSchemas.Seeds src last high i → ℕ) (number : e.Entry → ℕ)
variable (bound : ℕ → ℕ) (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)
variable (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
variable (y : Fin k → (ProgramSchemas.inner src last high k E np w base i.val).Output
    (src.StatePins last high V E w i.val) (V i.val) w w → Bool)
local notation3 (prettyPrint := false) "saved" => r.program.savePrivatePrograms r.saveNames
  (r.privateSiteRows leaf seeds) number i c q old
local notation3 (prettyPrint := false) "g" => (r.program.codec r.fits).word i.val i.isLt c q
local notation3 (prettyPrint := false) "localWord" => NamedReceipt.word (r.program.stage i c) (r.fits i c) q
local notation3 (prettyPrint := false) "assign" => Sum.elim (fun z : Fin k × pins i.val => y z.1 z.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
/-- A genuine local histogram is read on the scheduled pins at exactly its
canonical count word. This transports the full physical read through the
successor-format equality. -/
theorem steps_read_of_node
    (checked : Read header leaf bound (i.val+1) (ProgramSchemas.innerRound src last high k E np w i (fmt i.val))
      (r.program.advance i c q) saved (((native i).eval (assign localWord)) ∘ Sum.inl)) :
    Read header leaf bound (i.val+1) (fmt (i.val+1)) (r.program.advance i c q) saved
      (((steps r base header leaf rect edgeRect fits hm i.val i.isLt).eval (assign g)) ∘ Sum.inl) := by
  let guess := pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
    (depth := src.asPath.depth last high) (e := e) (fun _ => w) i
  let same := ProgramSchemas.inner_next src last high k E np w base i
  let back := cast (congrArg (fun F : Format => F.Output (geo (i.val+1)) (V (i.val+1)) w w) same)
  have hw : g ∘ guess = localWord := word_at_pin (B := fun t => (src.pattern t).bins.Bin)
    (lev := src.asPath.depth last high) (w := fun _ => w) i (r.program.stage i c) (r.fits i c) q
  have eval := scheduled_eval (native i) guess back (fun z : Fin k × pins i.val => y z.1 z.2) g
  rw [hw] at eval
  have eqn : ((steps r base header leaf rect edgeRect fits hm i.val i.isLt).eval (assign g)) ∘ Sum.inl =
      ((native i).eval (assign localWord) ∘ Sum.inl) ∘ back := funext fun z => congrFun eval (.inl z)
  rw [eqn]
  exact read_cast header leaf bound (i.val+1) (r.program.advance i c q) saved same _ checked

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativeInputs.lean
section

/-! # Actual child wires, clipping operands and normalized old incidence fields of the joint native node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool) (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

/-- Canonical old child arrays and actual histogram words used in the physical node. -/
noncomputable def assignment : input → Bool :=
  Sum.elim (fun z => y z.1 z.2) (NamedReceipt.word (st) (r.fits i c) q)

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "x₀" => (Shared.front (O) basePin next).eval a₀

include previous in
/-- The projection used by the selected front reads exactly the child's certified geometric output. -/
theorem input_geometry : a₀ ∘ basePin = words := funext fun z => congrFun (previous z.1).widths.geometry z.2

include previous in
/-- The complete shared input contains the very selected population frame for these true children. -/
theorem selected_image : x ∘ Shared.selected = (O).frame.eval words := by
  have hg := input_geometry r i S header leaf c q old y bound previous
  funext z
  exact (Shared.source_selected (O) basePin next a₀ z).trans (congrArg (fun u => (O).frame.eval u z) hg)

include previous in
/-- The native pre-stage has one represented old endpoint directory. All old
holes now read as zero-width rows, including those with an arbitrary unused
population width in the measured frame. -/
theorem old_endpoints (base : (PortTable.mk np leaf header).Widths bits w) :
    Views.EndpointData (p).layout (oldFields r i S header rect fits) site slot port x := by
  have hg := input_geometry r i S header leaf c q old y bound previous
  have read : x₀ ∘ Shared.operand = (O).frame.eval words := by
    funext z
    change (Shared.front (O) basePin next).eval a₀ (.inr (.inl z)) = _
    simp only [Shared.front,Frame.withInput_eval_inr,parallelFrame_eval_inl,Frame.subst_eval]
    have h := funext fun u => Frame.initial_eval basePin a₀ u
    rw [show (Frame.initial basePin).eval a₀ = a₀ ∘ basePin from h,hg]
  obtain ⟨_,dummy,ready⟩ := r.frozen_ready i c Shared.operand x₀ read
  let oldPorts := Parallel.nestedPorts k leaf i.val
  have widths₀ := header.nested_widths leaf k V base i.val
  have before := Ports.raw_parallel (fun j => (c j).val.placed) (fun j => (c j).val.names.sites) oldPorts oldHeader
    (fun j => (previous j).widths.ports) widths₀
  have got := OldFields.represented (mapPins Shared.operand (O).pop) (mapColumns Shared.operand (O).col)
    (rawFit e (rect i) (fits i))
    (nextHeader).host (nextHeader).width e p (st).bin (st).positive (O).code (r.directorySeed i) site slot port
    dummy x₀ ready before.attach before.size (widths₀.parallel k (V i.val)).fit before.hole
  have mask : x = (OldFields.frame (mapPins Shared.operand (O).pop) (mapColumns Shared.operand (O).col)).eval x₀ := by
    funext z; exact Frame.subst_eval _ _ _ _
  rw [mask]
  exact got

include previous in
/-- On these actual inputs the selected counts give both the measured block
number and the separate multiplicity of each entry of the true histogram. -/
theorem count_words (a : A i) (u : Option (Fin e.count)) :
    value (fun j => (operands r i S hm).counts.eval x (a,u,j)) = u.elim ((st).matched a) (q a).val := by
  have read := selected_image r i S header leaf c q old y next bound previous
  obtain ⟨perm,_,ready⟩ := r.frozen_ready i c Shared.selected x read
  have mul : 0 < widthMultiplier e := by unfold widthMultiplier; omega
  have hits := (operands r i S hm).histogram (p).layout (st).bin slot x ready.population
    (fun b => (Nat.le_mul_of_pos_left _ mul).trans_lt (ready.room b))
  cases u with
  | none => simpa only [Option.elim_none,Stage.matched_eq,perm] using hits.1 a
  | some u =>
    have eqn : (fun j => (operands r i S hm).counts.eval x (a,some u,j)) =
        fun j => NamedReceipt.word (st) (r.fits i c) q (a,u,j) := by
      funext j
      exact (hits.2 a u j).trans (Shared.source_input (O) basePin next a₀ (.inr (a,u,j)))
    rw [eqn]
    exact (NamedReceipt.word_value (st) (r.fits i c) q a u).symm

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativeReturn.lean
section

/-! # Returning the physical endpoint and occupancy columns from a named shortening step -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val)
    (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val)
    (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (next : Frame ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
      Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "sID" => siteRows e (st).input site (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim words (NamedReceipt.word (st) (r.fits i c) q)) ∘ Sum.inl
/-- The successor's checked routed fields and the two constant references
are exactly the corresponding pins in the shared gate list. -/
theorem returned_wires (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    x ∘ resultPin r i S = (Diagonal.ExternalSew.FieldExport.constants _).eval geom := by
  funext z
  rcases z with z|z
  · rw [Diagonal.ExternalSew.FieldExport.constants_eval]
    exact (Shared.source_widths (O) basePin next a₀ (.inl z)).trans
      ((congrFun returned.geometry z).trans (congrFun (r.geometry_words i c q).symm z))
  · rw [Diagonal.ExternalSew.FieldExport.constants_eval]
    exact Shared.source_literal (O) basePin next a₀ z

include previous in
/-- Every live cable and external port of the returned stage has its true
endpoint and width in the chosen source. Empty cable and port slots read zero. -/
theorem new_endpoints (base : (PortTable.mk np leaf header).Widths bits w)
    (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    Views.EndpointData ((st).result e q).pack.layout (newFields r i S header rect edgeRect fits)
      sID (r.resultCableRows i c q) port x := by
  have wires := returned_wires r i S header leaf c q old y next names position bound returned
  have small := header.nested_widths leaf k V base i.val
  exact r.sharedResultEndpoints i c q oldHeader (Parallel.nestedPorts k leaf i.val)
    (fun j => (previous j).widths.ports) small (fits i) (rect i) (edgeRect i) (resultPin r i S) x wires

/-- An enabled slot is exactly one of the physical output cables before
the second dense save of the selected stage. -/
theorem new_occupied (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl))
    (a : Fin (edgeCapacity e (k*E i.val) (Fintype.card (A i)))) :
    x (newOccupied r i S edgeRect a) = true ↔ a ∈ Set.range (r.resultCableRows i c q) :=
  r.sharedResultOccupied i c q (edgeRect i) (resultPin r i S) x
    (returned_wires r i S header leaf c q old y next names position bound returned) a

/-- The actual returned owner code uses the site's scheduled numeric row. -/
theorem site_keys :
    (sID).trans ((newFields r i S header rect edgeRect fits).sites.trans Fin.valEmbedding) =
      (sID).trans Fin.valEmbedding := by
  apply DFunLike.ext
  intro v
  exact Ports.sharedResultSite ..

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativeImage.lean
section

/-! # Complete record readback on the genuine selected, measured inner node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

private theorem keepPins_image {I R B V : Type} {fi : Fintype I} {w : ℕ} {f₁ f₂ : Fintype (Pins R B w)}
    {raw : @Frame I (Pins R B w) fi f₁} {schema : Schema R B} {x : I → Bool} {key : V ↪ ℕ} {program : V → Site}
    (image : schema.Image (@Frame.eval I _ fi f₁ raw x) key program) :
    schema.Image (@Frame.eval I _ fi f₂ (keepPins raw (fun z => z)) x) key program := by
  rw [keepPins_eval]
  exact image

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool) (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "result" => nodeWith r i S header leaf rect edgeRect fits hm next
local notation3 (prettyPrint := false) "format₁" => ProgramSchemas.innerRound path last high k E np w i S
local notation3 (prettyPrint := false) "sID" => siteRows e (st).input site (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim words (NamedReceipt.word (st) (r.fits i c) q)) ∘ Sum.inl
local notation3 (prettyPrint := false) "factor" => (path.pattern i).record
local notation3 (prettyPrint := false) "T" => bound i.val
local notation3 (prettyPrint := false) "M" => InheritedBank.loadMultiplier e*factor*k*T
local notation3 (prettyPrint := false) "U" => (measured_population_cap (I := Cube D) (B := (path.pattern i).bins.Bin) e H).choose*(factor*k*T)

attribute [local irreducible] FrozenTape.Node.frame FrozenTape.Node.schema keepPins selectedPass carryFrame
  VPVNP.VerifierNetwork.Frame.eval roundSites siteRows

include previous in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The returned program's full sparse tape is installed on its physical site
names, together with the checked geometry, private widths and exact child bank
histories. The shared masked source and the emitted records are actual gates. -/
theorem readWith (base : (PortTable.mk np leaf header).Widths bits w) (positive : 0<T)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w)
    (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    Read header leaf bound (i.val+1) format₁ current pr ((result).eval a₀ ∘ Sum.inl) := by
  have projections : ((result).eval a₀ ∘ Sum.inl) ∘ Sum.inl = next.eval a₀ ∘ Sum.inl :=
    funext (Shared.install_widths (O) basePin next (emit r i S header leaf rect edgeRect fits hm) a₀)
  constructor
  · rw [projections]
    exact returned
  have read := selected_image r i S header leaf c q old y next bound previous
  obtain ⟨perm,dummy,ready⟩ := r.frozen_ready i c Shared.selected x read
  have incoming := old_endpoints r i S header leaf rect fits c q old y next bound previous base
  have gotCounts := count_words r i S header leaf hm c q old y next bound previous
  have childPin (j : Fin k) (z : ww i.val) : x (Shared.input (.inl (j,.inl z))) = y j (.inl z) :=
    Shared.source_input (O) basePin next a₀ (.inl (j,.inl z))
  have childProof (j : Fin k) : WidthRead header leaf bound i.val (c j) (old j)
      (x ∘ (fun z : ww i.val => Shared.input (.inl (j,.inl z)))) := by
    rw [show (x ∘ (fun z : ww i.val => Shared.input (.inl (j,.inl z)))) = y j ∘ Sum.inl from funext (childPin j)]
    exact (previous j).widths
  obtain ⟨_,hw,he,hi⟩ := frozen_node_widths i c old header leaf bound x
    (fun j z => Shared.input (.inl (j,.inl z))) childProof
  have ends := new_endpoints r i S header leaf rect edgeRect fits c q old y next names position bound previous base returned
  have used := new_occupied r i S header leaf edgeRect c q old y next names position bound returned
  let fit₁ : siteCapacity e (k*V i.val) (Fintype.card (A i)) ≤ 2^w := (rect i).symm.le.trans (fits i)
  let fit₀ : V i.val ≤ 2^w := (Nat.le_mul_of_pos_left _ hk).trans
    (rawFit e (rect i) (fits i))
  let tapePin := fun z : Fin k × FrozenTape.Pins S.Rows S.Payload w => (Shared.input (.inl (z.1,.inr z.2)) : ctx)
  have childTape (j : Fin k) : S.schema.Image (fun z => x (tapePin (j,z))) ((c j).val.names.sites.trans Fin.valEmbedding)
      (fun v => (old j v).program) := by
    rw [show (fun z => x (tapePin (j,z))) = y j ∘ Sum.inr from funext fun z =>
      Shared.source_input (O) basePin next a₀ (.inl (j,.inr z))]
    exact (previous j).tape
  have carryOk := r.carried_tape i c q S.schema fit₀ fit₁ tapePin x old childTape
  have keys := site_keys r i S header rect edgeRect fits c
  have oldKeys : (sID).trans ((Fin.castLEEmb fit₁).trans Fin.valEmbedding) = (sID).trans Fin.valEmbedding :=
    DFunLike.ext _ _ fun _ => rfl
  rw [oldKeys,← keys] at carryOk
  let pass := operands r i S hm
  have clip : InheritedHook.ComputesCuts (m := m) (mapPins Shared.selected (O).pop) (O).code (st).perm pass.cut :=
    perm.symm ▸ pass.clips
  have hp (u) : portUsed (k := k) i leaf u = true ↔ u ∈ Set.range port := decide_eq_true_iff
  let selectedStage : Stage m (path.pattern i).bins.Bin (path.asPath.depth last high (i.val+1))
      (fun j => (c j).val.placed) := st
  have image := selectedStage.frozen_node_fixed (rows := k*E i.val) (sites := k*V i.val) (n := Fintype.card (A i))
    (np := Parallel.nestedCapacity k np (i.val+1)) e q (fun j => (old j).bankFields) (S.schema.parallel k) (r.installed i c).capacity
    (mapPins Shared.selected (O).pop) (mapColumns Shared.selected (O).col) (O).code (r.directorySeed i)
    site port dummy (oldFields r i S header rect fits) (newFields r i S header rect edgeRect fits)
    Shared.literal pass.counts pass.cut (carry r i S rect fits) (oldWord r i S false) (oldWord r i S true)
    (portUsed (k := k) i leaf) (newOccupied r i S edgeRect) (fun z => (old z.1 z.2).program) (names i) position
    hm H hk (r.installed i c).measure.some x (Shared.source_literal (O) basePin next a₀) ready clip incoming ends
    used gotCounts carryOk hw he hi (fun _ => Nat.le_add_right _ _) hp (r.installed i c).records positive
    (fun j => (previous j).widths.capacity) le_rfl le_rfl room
  dsimp only [selectedStage] at image
  rw [keys] at image
  dsimp only [pass,mapColumns] at image
  have final := r.fixed_installed_tape i c q leaf names position old (format₁).schema ((emit r i S header leaf rect edgeRect fits hm).eval x)
    (rect i) (edgeRect i) (by
      unfold emit
      apply keepPins_image
      have schemaEq : (format₁).schema = FrozenTape.Node.schema e (0,false) («A» := A i)
          (S.schema.parallel k) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) w := by
        dsimp only [ProgramSchemas.innerRound,Format.round,Format.ofSchema,ProgramSchemas.Seeds]
        exact congrArg (fun ft : Fintype (A i) => @FrozenTape.Node.schema D m K _ e (0,false) (A i) ft _ _
          (S.schema.parallel k) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) w) (Subsingleton.elim _ _)
      rw [schemaEq]
      dsimp only [SourcePath.namedView,SourcePath.NamedRun.resultCableRows]
      exact FrozenTape.Node.image_enumeration (l := (operands r i S hm).counts) (r := (operands r i S hm).counts) HEq.rfl image)
  have out : ((result).eval a₀ ∘ Sum.inl) ∘ Sum.inr = (emit r i S header leaf rect edgeRect fits hm).eval x :=
    funext (Shared.install_tape (O) basePin next (emit r i S header leaf rect edgeRect fits hm) a₀)
  rw [out]
  exact final

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativeRead.lean
section

/-! # The complete saved state of the native geometry, work and record-tape node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "result" => node r i S header leaf rect edgeRect fits hm
local notation3 (prettyPrint := false) "format₁" => ProgramSchemas.innerRound path last high k E np w i S
local notation3 (prettyPrint := false) "sID" => siteRows e (st).input site (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim words (NamedReceipt.word (st) (r.fits i c) q)) ∘ Sum.inl
local notation3 (prettyPrint := false) "factor" => (path.pattern i).record
local notation3 (prettyPrint := false) "T" => bound i.val
local notation3 (prettyPrint := false) "M" => InheritedBank.loadMultiplier e*factor*k*T
local notation3 (prettyPrint := false) "U" => (measured_population_cap (I := Cube D) (B := (path.pattern i).bins.Bin) e H).choose*(factor*k*T)

include previous in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Every attained histogram receives the actual geometry, both physical width
columns, and every ordered row of each true saved private program. -/
theorem node_read (base : (PortTable.mk np leaf header).Widths bits w)
    (positive : ∀ j : Fin b,0<bound j.val)
    (growth : ∀ j : Fin b, InheritedBank.loadMultiplier e*(path.pattern j).record*k*bound j.val ≤ bound (j.val+1))
    (word : ∀ j : Fin b,2*bound (j.val+1)<2^w)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    Read header leaf bound (i.val+1) format₁ current pr ((result).eval a₀ ∘ Sum.inl) := by
  let prior := fun j : Fin k => y j ∘ Sum.inl
  have hw := r.widthNode_read header leaf rect fits names position bound base positive growth word i c q old prior
    (fun j => (previous j).widths)
  let select : ((Fin k × ww i.val) ⊕ Words (A i) e.count w) → input :=
    Sum.map (fun z => (z.1,Sum.inl z.2)) id
  let oldWords := Sum.elim (fun z : Fin k × ww i.val => prior z.1 z.2) (NamedReceipt.word (st) (r.fits i c) q)
  have assigned : (Frame.initial select).eval a₀ = oldWords := by
    funext z
    cases z <;> exact Frame.initial_eval select a₀ _
  have equal : (widthStep r i S header rect fits).eval a₀ ∘ Sum.inl = (r.widthNode header rect fits i).eval oldWords ∘ Sum.inl := by
    funext z
    exact (Frame.subst_eval _ _ _ _).trans (congrArg (fun y => (r.widthNode header rect fits i).eval y (.inl z)) assigned)
  apply readWith r i S header leaf rect edgeRect fits hm c q old y (widthStep r i S header rect fits)
    names position bound previous base (positive i) room
  rw [equal]
  exact hw

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end
