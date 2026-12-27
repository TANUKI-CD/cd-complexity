-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedFinalTieTerminal
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.ShortenPublicRelativeBatch
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.PackedSubdivisionGateRows
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedBottomScalarWiring
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.PackedSubdivisionCompilerRows
import OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
import OAI.Computability.BorderVNP.PackedBottomGridBank
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
import OAI.Computability.BorderVNP.PackedSewnTileFragments
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
import OAI.Computability.BorderVNP.PackedChoiceMux
import OAI.Computability.BorderVNP.PackedBottomGridRowSize
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows

-- OAI/Computability/BorderVNP/PackedFrozenVirtualSource.lean
section

/-! # Immutable seed and hook source with literal singleton-cell metadata

Two shared Boolean literal pins name each virtual cell by its stable site
ordinal and give every auxiliary region width zero. The physical endpoint
columns and actual expanded tile records alone supply the entire virtual
owner/width input required by the seed and hook section compilers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork
open private zero_value from OAI.Computability.BorderVNP.ShortenPublicRelative
open scoped Classical

variable {D s ne np C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s ne np C d k w σ) (literal : Bool → σ)

/-- The virtual fields use only the successor's actual endpoint pins and two shared literal pins. -/
noncomputable def literalFields : Fields s ne np s d d w σ where
  sites := F.sites
  cells := F.sites
  owner r j := literal ((numberWords d).symm (F.sites r) j)
  ptr := F.ptr
  edgeWidth := F.edgeWidth
  auxWidth _ _ := literal false
  portWidth := F.portWidth

variable {P : Type*} {bits : P → ℕ} (N : Network D P bits) (siteID : N.Site ↪ Fin s)
  (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

omit [Fintype σ] in
/-- A real represented endpoint directory supplies all the virtual-cell fields in the
same Boolean assignment, even for unoccupied sparse site, wire, and exterior slots. -/
theorem literal_represents (x : σ → Bool) (hl : ∀ b,x (literal b) = b)
    (h : EndpointData N F siteID edgeID portID x) :
    Represents N siteID (fun _ => 0) siteID edgeID portID (literalFields F literal) x := by
  constructor
  · intro v
    simpa only [literalFields,Function.comp_def,hl] using value_encode (F.sites (siteID v))
  · exact h.src
  · exact h.dst
  · exact h.attach
  · exact h.edge
  · intro _; simpa only [literalFields,Function.comp_def,hl] using zero_value w
  · exact h.port
  · exact h.edgeHole
  · intro _ _; simpa only [literalFields,Function.comp_def,hl] using zero_value w
  · exact h.portHole

end Packing.Inherited.Views

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit InheritedBank
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open private localRecords_mono from OAI.Computability.BorderVNP.ShortenEpochSampleMean
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {ns : ℕ} (siteID : N.Site ↪ Fin ns)

/-- Increasing the per-site program metadata only increases the total expanded
records on any tested physical region. -/
private theorem fields_mono (prior payload prior' payload' : N.Site → ℕ)
    (hp : ∀ v, prior v ≤ prior' v) (hw : ∀ v, payload v ≤ payload' v) (test : N.Site → Prop) :
    localRecords N true prior payload test ≤ localRecords N true prior' payload' test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · simp only [h,ite_true,boxCost,recordCost]
    exact Nat.add_le_add (hp _) (Nat.add_le_add_left (hw _) 1)
  · simp [h]

/-- Every singleton virtual cell is contained in its actual owner's tile; a reserved
hole has no records. This applies even when many other sites share the true tile. -/
theorem virtual_capacity {T : Type*} (tile : N.Site → T) (M : ℕ) (prior payload : N.Site → ℕ)
    (cap : ∀ t,localRecords N true prior payload (fun v => tile v = t) ≤ M) (r : Fin ns) :
    localRecords N true prior payload (fun v => siteID v = r) ≤ M := by
  by_cases hr : r ∈ Set.range siteID
  · obtain ⟨v,rfl⟩ := hr
    exact (localRecords_mono N true prior payload (fun u hu => congrArg tile (siteID.injective hu))).trans (cap (tile v))
  · have empty (v : N.Site) : siteID v ≠ r := fun h => hr ⟨v,h⟩
    simp [localRecords,testedWidth,empty]

variable {m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits)) (perm : Fin D → Equiv.Perm S)
variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ) (literal : Bool → σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old) (bin : p.layout.Edge → Option S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
private noncomputable abbrev dense := densePack p slot
private noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev priorID := CutCircuit.denseRows p.layout slot
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense p slot) (which p slot bin) perm)
private noncomputable abbrev G := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => G perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- The per-site fields used by the seed packet compiler are covered by the
genuine inherited and newly paid record fields of the geometric successor. -/
theorem successor_capacity {T : Type*} (tile : (G₀).Site → T) (prior payload : (p₀).layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords G₀ true (nextPrior e p₀ b₀ perm or₀ first q prior)
      (nextPayload e p₀ b₀ perm or₀ first q payload) (fun v => tile v = t) ≤ M) :
    ∀ r,localRecords G₀ true (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks (p₀).layout b₀ perm m z.1) (q z.1).val z.2))
      (fun v => sID v = r) ≤ M := by
  apply virtual_capacity G₀ sID tile M
  intro t
  apply (fields_mono G₀ _ _ _ _ ?_ ?_ _).trans (cap t)
  · rintro (oldV | ⟨a,v⟩)
    · exact Nat.le_add_right _ _
    · exact Nat.zero_le _
  · rintro (oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩)
    · exact Nat.le_add_right _ _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.le_mul_of_pos_right _ (by omega)

/-- The actual endpoint directory and true expanded physical tile cap give
the complete seed/hook receipt using only shared literal pins for virtual
ownership and auxiliary widths. -/
theorem virtualSourceData {T : Type*} (tile : (G₀).Site → T) (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (widths : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (bins : ∀ a,count p.layout bin a ≤ B) (ends : Views.EndpointData G₀ F sID eID portID x)
    (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (blocks (p₀).layout b₀ perm m a) (q a).val)
    (cap : ∀ t,localRecords G₀ true (nextPrior e p₀ b₀ perm or₀ first q prior)
      (nextPayload e p₀ b₀ perm or₀ first q payload) (fun v => tile v = t) ≤ M)
    (room : sourceRoom e first M B < 2^w) :
    SourceData pop binCode perm e seed (Views.literalFields F literal) counts occupied p slot bin positive first q
      oldSite portID sID (fun _ => 0) x prior payload M B :=
  ⟨hpop,widths,bins,Views.literal_represents F literal G₀ sID eID portID x lit ends,enabled,hist,
    successor_capacity perm e seed p slot bin positive first q oldSite tile prior payload M cap,room⟩

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenVirtualStage.lean
section

/-! # Real normalized-stage record and public endpoint inputs for the virtual source

Each selected normalized combining stage obtains its expanded singleton cap from
the children's true geometric record-factor certificate. Its public predecessor
receipt supplies the old bins and widths, and its successor endpoint directory
supplies the actual fixed virtual-site pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Epoch Epoch.Round
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
private abbrev Seed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed I Bin d' ↪ Fin (2^bbits)) (seed : Seed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed I Bin d'))
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed I Bin d' × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 "G₀" => (s.result e q).pack.layout

/-- The true per-stage certificate and old child bounds give the whole singleton-cell
source receipt. All current owner and auxiliary-width fields use only two literal pins. -/
theorem frozenVirtualSourceData (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (old : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (ends : Views.EndpointData G₀ F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    {factor T B : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (pool : ∀ a,count s.input.layout s.label a ≤ B)
    (room : HookTape.sourceRoom e (0,false) (loadMultiplier e*factor*k*T) B < 2^w) :
    HookTape.SourceData pop code s.perm e seed.toEmbedding (Views.literalFields F literal) counts occupied
      (raw child) s.slot s.bin s.positive (0,false) q oldSite portID sID (fun _ => 0) x
      (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) (loadMultiplier e*factor*k*T) B := by
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  refine HookTape.virtualSourceData pop code s.perm e seed.toEmbedding F literal counts occupied
    (raw child) s.slot s.bin s.positive (0,false) q oldSite portID
    (fun v => productAddress d' ((s.result e q).site v)) x lit _ _ _ B old.population old.widths ?_
    ends enabled hist ?_ room
  · intro a
    exact (CutCircuit.dense_count (raw child).layout s.slot s.bin a).symm.le.trans (pool a)
  · intro t
    exact (Nat.le_add_left _ 1).trans (cap t)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedPlacementBoxes.lean
section

/-! # Relative one-copy factors in all physically generated site programs

Bottom staging replaces weighted unary tests by relative truth tables and
explicit incidence checks. Paid births use a gadget table, and selector
births have an empty one-copy list. Retention adds only compressed equalities.
These constructors justify leaving all private table bytes in place when
the actual site programs are relocated into the merged cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing Shortening Shortening.StaticRows Shortening.CombiningStep

/-- Every table in this persistent site uses only factor-relative addresses. -/
def Site.RelativeBoxes (s : Site) : Prop :=
  ∀ fs ∈ s.boxes, ∀ f ∈ fs, ∀ off, f.shift off = f

/-- Relative stored factors supply the relocation law for every visited copy and local entry. -/
theorem Site.RelativeBoxes.reachable {s : Site} (h : s.RelativeBoxes) (off : ℕ) :
    ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor := by
  intro o ho
  obtain ⟨r,_,hread⟩ := List.mem_flatMap.mp ho
  cases r with
  | box id base copies stride =>
    change o ∈ (List.range copies).flatMap (fun i => (s.boxes.getD id []).map
      (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hread
    obtain ⟨_,_,hin⟩ := List.mem_flatMap.mp hread
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hin
    by_cases hi : id < s.boxes.length
    · rw [List.getD_eq_getElem s.boxes [] hi] at hf
      exact h _ (List.getElem_mem hi) f hf off
    · rw [List.getD_eq_default s.boxes [] (Nat.le_of_not_gt hi)] at hf
      cases hf
  | _ => cases hread

/-- Moving an existing site through another cut layer reuses its original relative factors. -/
theorem Site.RelativeBoxes.retain {s : Site} (h : s.RelativeBoxes) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).RelativeBoxes := h

/-- The sparse birth constructors preserve the relative-address property across each selected round. -/
theorem roundSites_relative {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) (binName : S → ℕ) (position : e.Entry → ℕ)
    {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice) (rel : ∀ v, (old v).RelativeBoxes)
    (v : (output e p bin perm positive first q).layout.Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).RelativeBoxes := by
  change SiteShape e p S at v
  rcases v with v|⟨a,(_|t|⟨i,v⟩)⟩
  · exact rel v
  · intro fs hf; cases hf
  · intro fs hf; cases hf
  · intro fs hf f hmem off
    change fs ∈ [[PaidBox.tableFactor e position i v]] at hf
    obtain rfl := List.mem_singleton.mp hf
    obtain rfl := List.mem_singleton.mp hmem
    rfl

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- Every bottom birth uses only relative factor tables after staging all weighted sources. -/
theorem born_relative (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).RelativeBoxes := by
  intro fs hfs f hf off
  obtain rfl := List.mem_singleton.mp hfs
  exact stored_shift N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
    rules capFine capReport off f hf

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnFieldSchema.lean
section

/-! # Exterior sewing preserves the site's private compiler formats -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing CellSparse Inherited

/-- Relative factor addresses at every true birth are retained verbatim. -/
theorem stage_relativeBoxes (s : Site) (n : ℕ) (runs : List Interval) (relative : s.RelativeBoxes) :
    (stage s n runs).RelativeBoxes := relative

/-- Every newly appended zero or equality interval meets the existing row
and profile-width schema, without adding any box reference. -/
theorem stage_schema (s : Site) (n : ℕ) (runs : List Interval) (schema : s.Schema) :
    (stage s n runs).Schema := by
  intro r hr
  rw [stage_rows] at hr
  rcases List.mem_append.mp hr with old | extra
  · exact schema r old
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp extra
    cases h : p.source <;> simp only [Interval.record,h] <;> exact ⟨trivial,trivial⟩

/-- The longest new exterior staging row is one nine-word equality.
All prior row/table/code/relative-address bounds therefore continue
to hold on the complete exterior-sewn compiler input. -/
theorem stage_compilerFields {D m : ℕ} {F : Type*} [Field F] (e : PaidIdentity F D m)
    (s : Site) (n : ℕ) (runs : List Interval) (L U : ℕ) (before : s.CompilerFields e L U) :
    (stage s n runs).CompilerFields e L U := by
  refine ⟨⟨stage_schema s n runs before.1.1,?_,before.1.2.2⟩,before.2⟩
  intro r hr
  rw [stage_rows] at hr
  rcases List.mem_append.mp hr with old | extra
  · exact before.1.2.1 r old
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp extra
    cases h : p.source with
    | none =>
      rw [Interval.record,h]
      change 6 ≤ 16*(e.count+1)
      omega
    | some j =>
      rw [Interval.record,h]
      change 9 ≤ 16*(e.count+1)
      omega

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnBirthGuards.lean
section

/-! # Guard invariants after replay and the final exterior incidence stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {F : Type} [Field F] {P : Type} [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity F D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ t ht, (M t ht).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)
    (q : (packHistory bottom M.epoch T).Index)

omit [NeZero D] in
private theorem fresh_relative (p : Site) (h : FreshBoxes e number p) : p.RelativeBoxes := by
  intro fs mem f hf off
  rcases h with empty | ⟨a,v,eq⟩
  · simp [empty] at mem
  · rw [eq] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := List.mem_singleton.mp hf
    rfl

/-- Sparse boxes, guard locality, sign and row schema hold at each true
retained, paid and relay vertex after the exterior rows have been appended. -/
theorem terminal_sewn_guard {L U : ℕ} (hL : tableLimit e ≤ L) (hu : ∀ z, number z ≤ U)
    (h : ∀ v, (base v).birth.Local ∧ (base v).birth.RelativeBoxes ∧
      (base v).program.CompilerFields e L U ∧ (base v).program.SignFree)
    (v : (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site)
    (width : ℕ) (intervals : List SewnField.Interval) :
    let lineage := M.terminalPrivatePrograms rows number bottom base q v
    let p := SewnField.stage lineage.program width intervals
    lineage.birth.Local ∧ p.Schema ∧ p.RelativeBoxes ∧ p.SignFree := by
  intro lineage p
  have birth : lineage.birth.Local ∧ lineage.birth.RelativeBoxes := by
    rcases M.terminalPrivateBirthInfo rows number bottom base q v with ⟨⟨i,u⟩,rfl⟩ | fresh
    · dsimp only [lineage]
      rw [M.terminalPrivatePrograms_birth rows number bottom base q i u]
      exact ⟨(h u).1,(h u).2.1⟩
    · exact ⟨fresh.1,fresh_relative number _ fresh.2⟩
  have relative : lineage.program.RelativeBoxes := by
    unfold Site.RelativeBoxes
    rw [lineage.boxes_eq_birth]
    exact birth.2
  have fields := M.historyPrivatePrograms_compilerFields rows number bottom base hL hu
    (fun u => (h u).2.2.1) T le_rfl q v
  exact ⟨birth.1,SewnField.stage_schema _ _ _ fields.1.1,SewnField.stage_relativeBoxes _ _ _ relative,
    M.terminalPrivatePrograms_signFree rows number bottom base q (fun u => (h u).2.2.2) v⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomReportAcceptance.lean
section

/-! # Exact acceptance of an original weighted box and its report supplement

The local native reader and the sparse use links accept precisely the original
fine guards on the completed work assignment and the public channel zero tests.
This statement treats every false use and every unused lane explicitly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "ord" => sourceOrder G channelID groupID v
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "rows₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "padAddr" => channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "Pad" => publicPad N cell position pack width owner channelID groupID v

omit [Fintype C] in
private theorem namedPass (bank : ℕ → Bool) (boxes : List (List Factor)) (use : Port → Bool)
    (copies stride next cursor : ℕ) (i : Fin copies)
    (linksPass : ∀ r ∈ links 0 stride copies cursor (sidecar next fs), r.Valid boxes bank)
    (names : NamedAt bank use copies i.val cursor (sidecar next fs)) :
    (∀ f ∈ stage next fs, (f.observe bank (i.val*stride) i.val).isSome = true) ↔
      ∀ w : {u : N.Site // cell u = v}, (rules w).passes
        (fun l => bank (i.val*stride+(GridBoxes.lane N cell v edgeID portID w l).val)) use = true := by
  have hh := staged_grid_reads N cell v siteID edgeID portID rules bank boxes use 0 stride copies
    i.val next cursor i.isLt linksPass names
  simp only [Nat.zero_add] at hh
  let pred := fun (a : Option (Bool × Option ℕ)) => a.isSome = true
  have hp := congrArg (fun xs => ∀ x ∈ xs, pred x) hh
  simp only [List.forall_mem_map,pred,mem_siteList,forall_true_left] at hp
  rw [hp]
  apply forall_congr'
  intro w
  cases he : (rules w).passes (fun l => bank (i.val*stride+(GridBoxes.lane N cell v edgeID portID w l).val)) use <;>
    simp

/-- Reading the immutable staged factors at each physical offset is equivalent to
the intended original fine checks, provided the native use reports resolve the
actual names. All three classes of private wiring/padding factors are also tested. -/
theorem complete_acceptance (copies capFine capReport cursor : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (bank : ℕ → Bool) (boxes : List (List Factor)) (use : Fin copies → Port → Bool) :
    let s := s₀ capFine capReport hf hc
    let input := slice₀ copies s.stride bank
    let supp := ∀ r ∈ reportRows 0 s.orig capReport copies cursor fs, r.Valid boxes bank
    (∀ i : Fin copies, NamedAt bank (use i) copies i.val cursor (sidecar s.orig fs)) →
    (( ((birth copies capFine capReport).observe bank).isSome = true ∧ supp) ↔
      ((∀ i : Fin copies, s.Checks (fun k => bank (i.val*s.stride+k))
        (fun k => input i (fineIndex k)) (input i) (fun k => bank (cursor+k.val*copies+i.val))) ∧
       (∀ i : Fin copies, Pad (input i)) ∧
       ∀ (i : Fin copies) (w : {u : N.Site // cell u = v}), (rules w).passes
         (fun l => bank (i.val*s.stride+(GridBoxes.lane N cell v edgeID portID w l).val)) (use i) = true)) := by
  intro s input supp names
  let box := rows₀ capFine capReport
  have hs : s.stride = bottomStride s.orig capReport := rfl
  have su : s.used = count fs := rfl
  have sc : s.capFine = capFine := rfl
  have hbase := BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride box bank
  have ht := public_ties_iff (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID
    v copies capFine s.stride [box] bank
  have hl (h : supp) : ∀ r ∈ links 0 s.stride copies cursor (sidecar s.orig fs), r.Valid boxes bank := by
    rw [hs]
    exact fun r hr => h r (List.mem_append_left _ hr)
  have hn (h : supp) (i : Fin copies) := namedPass N cell siteID edgeID portID v rules bank boxes (use i)
    copies s.stride s.orig cursor i (hl h) (names i)
  have pd (i : Fin copies)
      (hpub : ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = input i j) :
      (∀ f ∈ GridPadding.factors pack v (padAddr capFine), (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
        Pad (input i) := by
    rw [← List.all_eq_true]
    apply GridPadding.factors_pass
    intro l
    simpa only [channelAddress,Nat.add_assoc] using hpub (ord (.inl ⟨l.1,l.2⟩))
  constructor
  · rintro ⟨ok,h⟩
    have hb := hbase.mp ok
    have hp := ht.mp hb.1
    refine ⟨fun i => accepted_checks N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport cursor hf hc bank boxes i ok h,?_,?_⟩
    · intro i
      apply (pd i (hp i)).mp
      intro f hm
      exact hb.2 i i.isLt f (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hm)))
    · intro i
      apply (hn h i).mp
      intro f hm
      exact hb.2 i i.isLt f (List.mem_append_left _ (List.mem_append_left _ hm))
  · rintro ⟨checks,hpad,hfine⟩
    have hp (i : Fin copies) (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input i j := by
      simpa only [sc,Nat.add_assoc] using (checks i).2.2.1 j
    have h : supp := by
      apply (reportRows_valid bank boxes 0 s.orig capReport copies cursor fs s.reportFits).mpr
      intro i hi t htc
      by_cases hw : t < count fs
      · have hh := (checks ⟨i,hi⟩).2.2.2.1 ⟨t,hw⟩
        simpa only [stageValue,ite_eq_left hw,Nat.zero_add,hs,Nat.add_assoc] using hh
      · have htc' : t-count fs < capReport-count fs := by omega
        have hh := (checks ⟨i,hi⟩).2.2.2.2 (t-count fs) htc'
        have add : count fs+(t-count fs) = t := Nat.add_sub_of_le (Nat.le_of_not_lt hw)
        simpa only [stageValue,ite_eq_right hw,Nat.zero_add,hs,su,Nat.add_assoc,add] using hh
    refine ⟨hbase.mpr ⟨ht.mpr hp,?_⟩,h⟩
    intro i hi
    let c : Fin copies := ⟨i,hi⟩
    change ∀ f ∈ rows₀ capFine capReport, (f.observe bank (i*s.stride) i).isSome = true
    simp only [stored,wiring,List.forall_mem_append]
    refine ⟨⟨(hn h c).mpr (hfine c),⟨⟨?_,?_⟩,(pd c (hp c)).mpr (hpad c)⟩⟩,?_⟩
    · rw [← List.all_eq_true,fineTies_pass]
      intro j
      exact ((checks c).1 j).trans (by simpa only [Nat.add_assoc] using (hp c (fineIndex j)).symm)
    · rw [← List.all_eq_true,fineZeros_pass]
      exact (checks c).2.1
    · rw [← List.all_eq_true,reportZeros_pass]
      exact (checks c).2.2.2.2

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomPhysicalReads.lean
section

/-! # Recovering the true conditioned fine-site inputs from a passing bottom box

The original fine-wire guesses occupy the first interval of each copy. The
remaining fine bits are the subwords selected by the concrete channel packing
and grouped external slot map. A verifier's named rule then reads exactly its
conditioned original table row, without interpreting a source name as a local
RAM address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes Inherited Diagonal.CellEntries
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "ord" => sourceOrder G channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Physical one-copy public channel word at the site's canonical incidence positions. -/
noncomputable def channelRead (input : Fin (incoming G v) → Bool)
    (q : {q : Q // src q = v ∨ dst q = v}) (k : Fin H) := input (ord (.inl ⟨q,k⟩))

/-- The live original port reads its actual lane in the site's grouped exterior word. -/
noncomputable def argumentRead (input : Fin (incoming G v) → Bool)
    (p : {p : P // cell (N.attach p) = v}) (_ : Fin 1) :=
  input (ord (.inr ⟨⟨(lane p.val).1,(aligned p.val).trans p.property⟩,(lane p.val).2⟩))

local notation "a₀" => channelRead (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "x₀" => argumentRead (src := src) (dst := dst) (H := H) N cell position width owner lane aligned channelID groupID v

/-- The fine supplied vector on the physical grouped input is exactly the
canonical decoder of the subwords needed by the fine cell. -/
theorem supplied_decoder (input : Fin (incoming G v) → Bool) :
    (fun k => input (fineIndex k)) =
      (suppliedWords N cell v edgeID portID).symm
        (publicWords cell position pack v (a₀ input) (x₀ input)) := by
  apply (suppliedWords N cell v edgeID portID).injective
  rw [Equiv.apply_symm_apply]
  funext u k
  change input (fineIndex (suppliedOrdinal N cell v edgeID portID u k)) = _
  rw [publicIndex_supplied]
  cases u <;> rfl

/-- Exact fine prefix of the old physical word array, after recovering the
free internal wire vector and the forced external subwords. -/
theorem prefix_physical (input : Fin (incoming G v) → Bool) (hidden : ∀ u, N.InsideAssignment cell u)
    (bank : ℕ → Bool) (off : ℕ)
    (guess : ∀ k : Fin (guessedSize N cell v), bank (off+k.val) = ((guessedWords N cell v edgeID).symm (hidden v)) k)
    (supply : ∀ k : Fin (suppliedSize N cell v), bank (off+(guessedSize N cell v+k.val)) = input (fineIndex k)) :
    ∀ k : Fin (GridBoxes.stride N cell v), bank (off+k.val) =
      physicalBits cell position hidden pack edgeID portID v (a₀ input) (x₀ input) k := by
  intro k
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := guessedSize N cell v) (n := suppliedSize N cell v)).surjective k
  cases j with
  | inl j =>
    simp only [physicalBits,copyBits,Equiv.symm_apply_apply,Sum.elim_inl]
    exact guess j
  | inr j =>
    simp only [physicalBits,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    exact (supply j).trans (congrFun (supplied_decoder N cell position pack width owner lane aligned edgeID portID
      channelID groupID v input) j)

/-- Reading a named report from a source-major sidecar does not require any report
label to be a local RAM pointer. At each passing copy its original fine guard is
the genuine cell read for the extracted private wire assignment. -/
theorem named_guard_read (rules : ∀ u, Rule N u) (use : Port → Bool) (u : {u : N.Site // cell u = v})
    (input : Fin (incoming G v) → Bool) (hidden : ∀ c, N.InsideAssignment cell c)
    (bank : ℕ → Bool) (off : ℕ)
    (hread : ∀ k : Fin (GridBoxes.stride N cell v), bank (off+k.val) =
      physicalBits cell position hidden pack edgeID portID v (a₀ input) (x₀ input) k) :
    (rules u.val).passes (fun l => bank (off+(GridBoxes.lane N cell v edgeID portID u l).val)) use =
      cellRead cell position hidden pack (guard rules use) v u (a₀ input) (x₀ input) :=
  accepts_cellRead cell position hidden pack edgeID portID
    (fun u => .truth (fun r => (rules u).passes r use)) v u (a₀ input) (x₀ input) bank off 0 hread

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnTileEnumeration.lean
section

/-! # Grouping the physical six-slot tile directory by attached port and copy -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open Crossing Inherited Diagonal.ExternalSew.GridHosts
open scoped Classical

/-- Grouping the physical row directory by original grouped port and copy permutes
the rows. Each of the six slots keeps the ordinal of its actual team and tile. -/
theorem ordinal_grouped_perm {R groups copies : ℕ} (V : ℕ) (count : groups*copies = R+1) :
    (List.finRange (6*(R+1)*V)).Perm
      ((Finset.univ.toList : List (Fin groups × Fin V)).flatMap fun p =>
        (Finset.univ.toList : List (Fin copies)).flatMap fun i =>
          (List.finRange 6).map fun j => ordinal R V ((teamBlocks groups copies count).symm (p.1,i),p.2,j)) := by
  apply List.Subperm.perm_of_length_le
  · apply (List.nodup_finRange _).subperm
    intro q _
    obtain ⟨⟨u,v,j⟩,rfl⟩ := (ordinal R V).surjective q
    let z := teamBlocks groups copies count u
    apply List.mem_flatMap.mpr
    refine ⟨(z.1,v),by simp,List.mem_flatMap.mpr ⟨z.2,by simp,?_⟩⟩
    exact List.mem_map.mpr ⟨j,List.mem_finRange j,by simp [z]⟩
  · simp [List.length_flatMap,List.map_const']
    rw [← count]
    exact le_of_eq (by ring)

/-- Filtering a global port directory by the original host gives precisely that
host's attached-port directory, with each port retaining its original name. -/
theorem attached_port_perm {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) :
    ((Finset.univ.toList : List P).filter fun p => decide (N.attach p = v)).Perm
      ((Finset.univ.toList : List (Attached N v)).map Subtype.val) := by
  apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
    ((Finset.nodup_toList _).map Subtype.val_injective)).mpr
  intro p
  simp [Attached]

/-- Reindex a guarded pass over all original ports by the attached-port subtype.
The emitted rows may depend on the proof that a port belongs to the chosen host. -/
theorem grouped_attached_flatMap_perm {D : ℕ} {P α : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (emit : Attached N v → List α) :
    ((Finset.univ.toList : List P).flatMap fun p =>
      if h : N.attach p = v then emit ⟨p,h⟩ else []).Perm
      ((Finset.univ.toList : List (Attached N v)).flatMap emit) := by
  let f (p : P) := if h : N.attach p = v then emit ⟨p,h⟩ else []
  have skip (l : List P) : l.flatMap f = (l.filter fun p => decide (N.attach p = v)).flatMap f := by
    induction l with
    | nil => rfl
    | cons a as ih => by_cases h : N.attach a = v <;> simp [f,h,ih]
  change (Finset.univ.toList.flatMap f).Perm _
  rw [skip]
  have reindex := (attached_port_perm N v).flatMap_right f
  rw [List.flatMap_map] at reindex
  have onPort (a : Attached N v) : f a.val = emit a := by simp only [f,dite_eq_left a.property]
  simpa only [Function.comp_apply,onPort] using reindex

/-- Reading the physical six-slot rows through an owner-selecting partial decoder gives
the complete attached-port and copy roster, including all multiplicities. -/
theorem selected_slot_image {D R V groups copies : ℕ} {α : Type*} {bits : Fin groups × Fin V → ℕ}
    (count : groups*copies = R+1) (N : Network D (Fin groups × Fin V) bits) (v : N.Site)
    (read : Fin (6*(R+1)*V) → Option α) (emit : Attached N v → Fin copies → List α)
    (each : ∀ (p : Fin groups × Fin V) (i : Fin copies),
      (List.finRange 6).filterMap (fun j => read (ordinal R V ((teamBlocks groups copies count).symm
        (p.1,i),p.2,j))) = if h : N.attach p = v then emit ⟨p,h⟩ i else []) :
    ((List.finRange (6*(R+1)*V)).filterMap read).Perm
      ((Finset.univ.toList : List (Attached N v)).flatMap fun a =>
        (Finset.univ.toList : List (Fin copies)).flatMap (emit a)) := by
  have perm := (ordinal_grouped_perm V count).filterMap read
  simp only [List.filterMap_flatMap,List.filterMap_map,Function.comp_def,each] at perm
  apply perm.trans
  let chunks (a : Attached N v) := (Finset.univ.toList : List (Fin copies)).flatMap (emit a)
  have guard (p : Fin groups × Fin V) :
      ((Finset.univ.toList : List (Fin copies)).flatMap fun i =>
        if h : N.attach p = v then emit ⟨p,h⟩ i else []) =
        if h : N.attach p = v then chunks ⟨p,h⟩ else [] := by
    by_cases h : N.attach p = v <;> simp [h,chunks]
  simp only [guard]
  exact grouped_attached_flatMap_perm N v chunks

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnTileViews.lean
section

/-! # Real singleton incidence columns for the six tile fragment slots

The two public site-local address scans run on the shared previous and
sewn endpoint columns. The owner is read through the old port pointer,
including zero extension to the common scalar width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open CellAddressCircuit CellAddressViews Inherited Crossing ParseBatchSort VPVNP.VerifierNetwork

variable {γ σ τ : Type*} [Fintype γ] [Fintype σ] [Fintype τ]
variable {s old p m n C C' d d' k k' w : ℕ}

/-- Shared upstream pins followed by the two virtual singleton-cell view tables. -/
abbrev Banks (γ : Type*) (s old p m n w : ℕ) :=
  γ ⊕ ((View s old p s × Fin w) ⊕ (View s m n s × Fin w))

variable (F : Fields s old p C d k w σ) (B : Fields s m n C' d' k' w τ)
variable (oldPin : σ → γ) (newPin : τ → γ)

/-- Gather both virtual singleton-cell passes on the same shared upstream pins. -/
noncomputable def physicalBase : Frame γ (Banks γ s old p m n w) :=
  (parallelFrame ((Views.frame F).subst (Frame.initial oldPin)) ((Views.frame B).subst (Frame.initial newPin))).withInput

/-- Actual physical sources of the four frozen fragment words. -/
def physicalFields (hd : d≤w) (zero : γ) : Inputs (Banks γ s old p m n w) p m n w where
  owner a j := .inl (widthPins hd zero (oldPin ∘ F.ptr (.inr a)) j)
  oldStart a j := .inr (.inl (.inl (.inr a),j))
  newStart e j := .inr (.inr (.inl e,j))

/-- The old owner word on the actual joined input. -/
theorem physical_owner (hd : d≤w) (zero : γ) (x : γ → Bool) (hz : x zero=false) (a : Fin p) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).owner a) =
      value (x ∘ oldPin ∘ F.ptr (.inr a)) := by
  have e : ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).owner a) =
      x ∘ widthPins hd zero (oldPin ∘ F.ptr (.inr a)) := by funext j; simp [physicalFields,physicalBase]
  rw [e,widthPins_value hd zero _ x hz]

/-- The old slot is an address in the original site's one-copy slab. -/
theorem physical_oldStart (hd : d≤w) (zero : γ) (x : γ → Bool) (a : Fin p) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).oldStart a) =
      value (fun j => (Views.frame F).eval (x ∘ oldPin) (.inl (.inr a),j)) := by
  apply congrArg value
  funext j
  simp [physicalBase,physicalFields,Frame.subst_eval]
  rw [show (Frame.initial oldPin).eval x = x ∘ oldPin from funext (Frame.initial_eval oldPin x)]

/-- Every chosen new source uses its true singleton-cell incidence column. -/
theorem physical_newStart (hd : d≤w) (zero : γ) (x : γ → Bool) (e : End m n) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).newStart e) =
      value (fun j => (Views.frame B).eval (x ∘ newPin) (.inl e,j)) := by
  apply congrArg value
  funext j
  simp [physicalBase,physicalFields,Frame.subst_eval]
  rw [show (Frame.initial newPin).eval x = x ∘ newPin from funext (Frame.initial_eval newPin x)]

/-- The complete source of frozen tile fragments after the common geometry
state. Old and new coordinate fields may be wired to different subbanks. -/
noncomputable def physicalFrame {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n)) :
    Frame γ (Pin slots w) :=
  (frame (physicalFields F oldPin hd zero) rows).subst (physicalBase F B oldPin newPin)

theorem physicalFrame_eval {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) :
    (physicalFrame F B oldPin newPin hd zero rows).eval x =
      (frame (physicalFields F oldPin hd zero) rows).eval ((physicalBase F B oldPin newPin).eval x) :=
  funext (Frame.subst_eval _ _ x)

/-- Both public singleton scans are shared across all tile slots. -/
theorem physicalFrame_size {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n)) :
    (physicalFrame F B oldPin newPin hd zero rows).size ≤
      (Views.frame F).size+(Views.frame B).size+slots*(2+4*w)*(16*w+22) := by
  simp only [physicalFrame,Frame.subst_size,physicalBase,Frame.withInput_size,parallelFrame_size,Frame.initial_size,zero_add]
  have bound := frame_size (physicalFields F oldPin hd zero) rows
  omega

/-- Exactly the genuine positive intervals survive the fixed rectangle. -/
theorem physicalFrame_active {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) (i : Fin slots) :
    active ((physicalFrame F B oldPin newPin hd zero rows).eval x) i = true ↔ ∃ a, rows i=some a ∧ 0<a.span := by
  rw [physicalFrame_eval,active_iff]

/-- A populated physical row reads the parsed data of its actual input banks. -/
theorem physicalFrame_parse {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) {i : Fin slots} {a : Item p m n} (row : rows i=some a)
    (fits : (physicalFields F oldPin hd zero).Fits ((physicalBase F B oldPin newPin).eval x) a) :
    parse ((physicalFrame F B oldPin newPin hd zero rows).eval x) i =
      (physicalFields F oldPin hd zero).parsed ((physicalBase F B oldPin newPin).eval x) a := by
  rw [physicalFrame_eval]
  exact parse_eq _ _ _ row fits

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnTileSemantic.lean
section

/-! # Scalar meaning of the emitted reconstruction row of a real terminal tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
include hV in
private theorem tile_room : r*(2*w₀+R*link) ≤ V*g := gridRoom G hV
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

/-- The appended physical row ID is the sparse exterior slot selected by the fixed four-slot naming. -/
theorem tile_piece_id (c : Cables R r w₀ link g) :
    (edge) (.inr c) = FourSlot.pieceOrdinal old V hg small (by omega) room c := rfl

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

/-- Values of the physical endpoint columns consumed by the tile fragment frame. -/
structure TileColumns : Prop where
  /-- The name of the site that originally hosts the grouped input port. -/
  site : ∀ p, value (x ∘ f.owner (finProdFinEquiv p)) = owner (N.attach p)
  /-- The old site-local input offset of the entire grouped port. -/
  original : ∀ v (a : Attached N v), value (x ∘ f.oldStart (finProdFinEquiv a.val)) =
    portStart N oldEdge oldPort v a
  /-- The new site-local offset of each remaining port. -/
  live : ∀ v (a : Attached out v), value (x ∘ f.newStart (.inr (port a.val))) =
    portStart out edge port v a
  /-- The new site-local offset of the low endpoint, including a shared loop. -/
  source : ∀ c : Cables R r w₀ link g, value (x ∘ f.newStart (Layer.edgeEnd (edge (.inr c)) true)) =
    wireStart out edge port ((out).src (.inr c)) ⟨.inr c,Or.inl rfl⟩
  /-- The new site-local offset of the high endpoint, including a shared loop. -/
  dest : ∀ c : Cables R r w₀ link g, value (x ∘ f.newStart (Layer.edgeEnd (edge (.inr c)) false)) =
    wireStart out edge port ((out).dst (.inr c)) ⟨.inr c,Or.inr rfl⟩

variable (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "runspec" => TileRuns.Run R r w₀ link g u a.val.2.val
local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "itemAt" => item count u a.val.2 old hg small room

include hg in
private theorem endpoint_at (s : Bool) (c : Cables R r w₀ link g) (j : Fin (cableWidth c)) (k : Fin g)
    (hk : TileRuns.lookup u a.val.2.val k = some (.inr (s,⟨c,j⟩))) :
    (if s then (out).dst (.inr c) else (out).src (.inr c)) = v := by
  have eq := (lookup_grouped_iff G hV count hg a.val i k (.inr (s,⟨c,j⟩))).mp hk
  have ht := (congrArg (fun p : Σ _ : Fin groups × Fin V, Fin (copies*g) => N.attach p.1) eq).trans a.property
  have endSite := (h.bundle.atEnd c s j).symm.trans ht
  cases s <;> exact endSite

/-- The live endpoint operand in a positive physical range is the source of the real affine `Grid.fragment`. -/
theorem tile_source (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) :
    (itemAt q).endpoint.map (fun e => value (x ∘ f.newStart e)+(itemAt q).displacement) = (fr q).source := by
  have fit := q.fit
  have low : q.first < g := by omega
  let k : Fin g := ⟨q.first,low⟩
  have live := q.read 0 pos k (Nat.add_zero _).symm
  simp only [fragment,dite_eq_left low]
  change _ = (readAt k).map Fin.val
  cases kind : q.kind with
  | zero =>
    rw [kind] at live
    rw [copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i k live]
    simp [item,kind]
  | «free» =>
    rw [kind] at live
    obtain ⟨z,hz⟩ := live
    obtain ⟨p,eq,rd⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i k z hz
    have dest := cols.live v p
    change value (x ∘ f.newStart (.inr (finProdFinEquiv p.val))) = _ at dest
    rw [eq] at dest
    simp only [item,kind,Option.map_some,rd,dest,k]
    rfl
  | cable side c =>
    rw [kind] at live
    obtain ⟨j,hj,hj'⟩ := live
    obtain ⟨e,eq,rd⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i k side c j hj'
    simp only [hj,Nat.add_zero] at rd
    rw [rd]
    have vt := endpoint_at G hV count N h hg v a i side c j k hj'
    obtain ⟨z,inc⟩ := e
    change z = Sum.inr c at eq
    subst z
    have named : (edge) (.inr c) = FourSlot.pieceOrdinal old V hg small (by omega) room c := rfl
    cases side
    · change (out).src (.inr c) = v at vt
      subst v
      have hs := cols.source c
      rw [named] at hs
      simp only [item,kind,Bool.not_false,Option.map_some,Nat.add_zero]
      exact congrArg some hs
    · change (out).dst (.inr c) = v at vt
      subst v
      have hs := cols.dest c
      rw [named] at hs
      simp only [item,kind,Bool.not_true,Option.map_some,Nat.add_zero]
      exact congrArg some hs

/-- A parsed public tile item is the scalar-valued site name and the true old-port fragment after its two old offsets are added. -/
theorem tileItem_parsed (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) :
    f.parsed x (itemAt q) = ⟨owner v,⟨portStart N oldEdge oldPort v a+(i.val*g+q.first),q.width,(fr q).source⟩⟩ := by
  have team := (tm).apply_symm_apply (a.val.1,i)
  have previous := cols.original v a
  have site := (cols.site a.val).trans (congrArg owner a.property)
  have target := tile_source G hV count N h hg small oldEdge oldPort f x owner v a i cols q pos
  change Fragment.Parsed.mk _ (Interval.mk _ _ _) = _
  congr 1
  · simpa only [item,team,Prod.mk.eta] using site
  · congr 1
    · simpa only [item,team,Prod.mk.eta] using congrArg (·+(i.val*g+q.first)) previous

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnTileItemFits.lean
section

/-! # Address and width bounds of positive frozen tile operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count

local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

variable (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "runspec" => TileRuns.Run R r w₀ link g u a.val.2.val
local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "itemAt" => item count u a.val.2 old hg small room


/-- The enabled public operands fit the word width whenever the two true site inputs fit. -/
theorem tileItem_fits (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) (oldFit : incoming N v < 2^W) (newFit : incoming out v < 2^W) :
    f.Fits x (itemAt q) := by
  have team := (tm).apply_symm_apply (a.val.1,i)
  have oldSlot := cols.original v a
  have endOld := portEnd_le N oldEdge oldPort v a
  change portStart N oldEdge oldPort v a+copies*g ≤ incoming N v at endOld
  have nextCopy := Nat.mul_le_mul_right g (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at nextCopy
  have fit := q.fit
  have low : q.first < g := by omega
  have target := tile_source G hV count N h hg small oldEdge oldPort f x owner v a i cols q pos
  refine ⟨?_,?_,?_⟩
  · simp only [item,team,Prod.mk.eta,oldSlot]
    omega
  · change q.width < 2^W
    omega
  · intro e he
    rw [he,Option.map_some] at target
    change some _ = (if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none) at target
    rw [dite_eq_left low] at target
    cases re : readAt ⟨q.first,low⟩ with
    | none => rw [re] at target; contradiction
    | some j =>
      rw [re,Option.map_some,Option.some.injEq] at target
      exact target ▸ j.isLt.trans newFit

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnTilePhysicalSemantic.lean
section

/-! # Actual old and new singleton-site columns of the sewn tile candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count

local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {γ σ τ : Type*} [Fintype γ] [Fintype σ] [Fintype τ] {s C C' d d' k k' W : ℕ}
    (F : Fields s old (groups*V) C d k W σ)
    (B : Fields s (old+4*(R+1)*V) ((R+1)*V) C' d' k' W τ)
    (oldPin : σ → γ) (newPin : τ → γ) (hd : d ≤ W) (zero : γ) (x : γ → Bool)
    (oldName : N.Site ↪ Fin s) (newName : N.Site ↪ Fin s)
local notation "z" => (physicalBase F B oldPin newPin).eval x
local notation "fields" => physicalFields (m := old+4*(R+1)*V) (n := (R+1)*V) F oldPin hd zero
local notation "siteCode" => fun v => (F.sites (oldName v)).val

/-- Both singleton-cell scans and the old port pointer implement all columns used by the scalar fragment proof. -/
theorem TileColumns.of_physical (hz : x zero = false)
    (rowMajor : ∀ p, oldPort p = finProdFinEquiv p)
    (before : Views.EndpointData N F oldName oldEdge oldPort (x ∘ oldPin))
    (after : Views.EndpointData out B newName edge port (x ∘ newPin))
    (oldRoom : ∀ v, incoming N v < 2^W) (newRoom : ∀ v, incoming out v < 2^W) :
    TileColumns G hV count N h hg small oldEdge oldPort fields z siteCode := by
  constructor
  · intro p
    rw [physical_owner F B oldPin newPin hd zero x hz,← rowMajor p]
    exact before.attach p
  · intro v a
    rw [physical_oldStart F B oldPin newPin hd zero x,← rowMajor a.val]
    exact Views.attached_value N F oldName oldEdge oldPort before oldRoom v a
  · intro v a
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.attached_value out B newName edge port after newRoom v a
  · intro c
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.source_from_endpoints out B newName edge port after newRoom (.inr c)
  · intro c
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.dest_from_endpoints out B newName edge port after newRoom (.inr c)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnTileRoster.lean
section

/-! # Decoding the six genuine exterior-sewing probes at an original port

Each physical copy contributes the occupied intervals of its tile, in the
tile's original order. The two old offsets are applied separately, first for
the original copy and then for its physical port inside the site's input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

/-- What one physical fragment contributes at the requested site. -/
def pick {n w : ℕ} (y : Pin n w → Bool) (v : ℕ) (j : Fin n) : Option Interval :=
  if active y j then if (parse y j).site=v then some (parse y j).run else none else none

theorem siteRuns_eq_pick {n w : ℕ} (y : Pin n w → Bool) (v : ℕ) :
    siteRuns v (list y) = (List.finRange n).filterMap (pick y v) := by
  rw [siteRuns,list,List.filterMap_filterMap]
  apply List.filterMap_congr
  intro j _
  cases h : active y j <;> simp [pick,h]

/-- Reading all the reserved addresses once discards only the unused suffix. -/
theorem readSlots {α : Type*} (n : ℕ) (xs : List α) (fits : xs.length≤n) :
    (List.finRange n).filterMap (fun i => xs[i.val]?) = xs := by
  induction n generalizing xs with
  | zero => have h := List.eq_nil_of_length_eq_zero (by omega : xs.length=0); subst xs; rfl
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      rw [List.finRange_succ]
      rw [List.filterMap_cons_some (b:=a) (by rfl),List.filterMap_map]
      exact congrArg (a::·) (ih xs (by simpa using fits))

/-- Retaining positive members of a list after applying their true interval coordinates. -/
theorem positiveMap {α : Type*} (xs : List α) (f : α → Interval) :
    xs.filterMap (fun a => if 0<(f a).width then some (f a) else none) =
      (xs.map f).filter (fun z => decide (0<z.width)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : 0<(f a).width <;> simp [h,ih]

end Packing.SewnField.Fragment.Tile

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t

local notation "room" => tile_room G hV
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} [Fintype σ] {w : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) w)
    (x : σ → Bool) (owner : N.Site → ℕ) (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "tile" => a.val.2
local notation "tileRows" => TileRuns.runs (r:=r) (w:=w₀) u (tile).val hg small
local notation "runspec" => TileRuns.Run R r w₀ link g u (tile).val
local notation "rangeOf" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "shiftRun" => fun q : runspec => atOffset (portStart N oldEdge oldPort v a) (atOffset (i.val*g) (rangeOf q))
local notation "itemAt" => item count u tile old hg small room
local notation "y" => (frame f (slot count old hg small room)).eval x

include cols in
/-- One addressed probe either contributes its authentic shifted interval at
the old site or contributes no output, including the tail of a padded tile. -/
theorem tile_pick (fits : ∀ q : runspec, 0<q.width → f.Fits x (itemAt q)) (requested : ℕ) (j : Fin 6) :
    pick y requested (ordinal R V (u,tile,j)) =
      (tileRows[j.val]?).bind (fun q => if 0<q.width ∧ owner v=requested then some (shiftRun q) else none) := by
  let key := ordinal R V (u,tile,j)
  have sl : slot count old hg small room key = (tileRows[j.val]?).map itemAt := by
    unfold key Fragment.Tile.slot
    rw [Equiv.symm_apply_apply]
  have active := active_iff f (slot count old hg small room) x key
  rw [sl] at active
  change pick y requested key = _
  cases get : tileRows[j.val]? with
  | none =>
    rw [get] at active
    have off : Fragment.active y key = false := Bool.eq_false_iff.mpr (by simpa using active)
    simp [pick,off]
  | some q =>
    rw [get] at sl active
    have enabled : Fragment.active y key = true ↔ 0<q.width := by simpa [item] using active
    by_cases positive : 0<q.width
    · have fields := (parse_eq f (slot count old hg small room) x (by simpa using sl) (fits q positive)).trans
          (tileItem_parsed G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive)
      simp only [pick,enabled.mpr positive,ite_true,fields,Option.bind_some,positive,true_and]
      rfl
    · have off := Bool.eq_false_iff.mpr (fun on => positive (enabled.mp on))
      simp [pick,off,positive]

include cols in
/-- All six probes at an original copy produce exactly its positive
site-local intervals. Filtering at any other site yields the empty list. -/
theorem tile_picks (fits : ∀ q : runspec, 0<q.width → f.Fits x (itemAt q)) (requested : ℕ) :
    (List.finRange 6).filterMap (fun j => pick y requested (ordinal R V (u,tile,j))) =
      if owner v = requested then ((tileRows).map shiftRun).filter (fun z => decide (0<z.width)) else [] := by
  have lookup := readSlots 6 tileRows (TileRuns.runs_length (r:=r) (w:=w₀) u (tile).val hg small)
  simp_rw [tile_pick G hV count N h hg small oldEdge oldPort f x owner cols v a i fits requested]
  rw [← List.filterMap_filterMap,lookup]
  by_cases same : owner v=requested
  · simp only [same,and_true,ite_true]
    refine Eq.trans ?_ (positiveMap tileRows shiftRun)
    apply List.filterMap_congr
    intro q _
    have size : ((shiftRun) q).width=q.width := rfl
    by_cases pos : 0<q.width <;> simp [size,pos]
  · simp [same]

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnTileImage.lean
section

/-! # Exact positive fragment list of each old physical port directory

The emitted tile frame reindexes real row-major team and tile slots into
the attached original ports at the requested site. Each copy retains all
its genuine affine ranges and omits its unused reservations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t

local notation "room" => tile_room G hV
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h))
  (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner
    (N := FineView.layout N (groupedLane G V hV groups copies count)) (V := V) h)

variable {σ : Type*} [Fintype σ] {w : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) w)
    (x : σ → Bool) (owner : N.Site ↪ ℕ)
local notation "copiesAt" => copyRoster G hV count N h hg oldEdge oldPort edge port
local notation "y" => (frame f (slot count old hg small room)).eval x

/-- On the real endpoint columns, the active rows at each physical site
are precisely its old grouped-port intervals after both ordinal shifts. -/
theorem tileFrame_siteRuns (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (oldRoom : ∀ v, incoming N v < 2^w) (newRoom : ∀ v, incoming out v < 2^w) (v : N.Site) :
    (Fragment.siteRuns (owner v) (Fragment.list y)).Perm
      ((Finset.univ.toList.flatMap (fun a : Attached N v =>
        (copyIntervals copies g (copiesAt v small a)).map (atOffset (portStart N oldEdge oldPort v a)))).filter
          (fun z => decide (0<z.width))) := by
  let emit (a : Attached N v) (i : Fin copies) :=
    (((copiesAt v small a i).map (atOffset (i.val*g))).map (atOffset (portStart N oldEdge oldPort v a))).filter
      (fun z => decide (0<z.width))
  rw [siteRuns_eq_pick]
  have same (a : Attached N v) (i : Fin copies) :
      (List.finRange 6).filterMap (fun j =>
        pick y (owner v) (ordinal R V ((tm).symm (a.val.1,i),a.val.2,j))) = emit a i := by
    have fits q pos := tileItem_fits G hV count N h hg small oldEdge oldPort f x owner v a i cols q pos
      (oldRoom v) (newRoom v)
    have got := tile_picks G hV count N h hg small oldEdge oldPort f x owner cols v a i fits (owner v)
    simpa only [ite_true,emit,copyRoster,List.map_map,Function.comp_def] using got
  have each (p : Fin groups × Fin V) (i : Fin copies) :
      (List.finRange 6).filterMap (fun j =>
        pick y (owner v) (ordinal R V ((tm).symm (p.1,i),p.2,j))) =
        if hh : N.attach p=v then emit ⟨p,hh⟩ i else [] := by
    split
    next eq => exact same ⟨p,eq⟩ i
    next diff =>
      let a : Attached N (N.attach p) := ⟨p,rfl⟩
      have fits q pos := tileItem_fits G hV count N h hg small oldEdge oldPort f x owner _ a i cols q pos
        (oldRoom _) (newRoom _)
      have got := tile_picks G hV count N h hg small oldEdge oldPort f x owner cols _ a i fits (owner v)
      have ne : owner (N.attach p)≠owner v := fun eq => diff (owner.injective eq)
      simpa only [ite_eq_right ne] using got
  have rows := selected_slot_image count N v (pick y (owner v)) emit each
  simpa only [emit,copyIntervals,List.map_flatMap,List.filter_flatMap] using rows

variable {γ τ : Type*} [Fintype γ] [Fintype τ] {s C C' d d' k k' : ℕ}
    (F : Fields s old (groups*V) C d k w σ)
    (B : Fields s (old+4*(R+1)*V) ((R+1)*V) C' d' k' w τ)
    (oldPin : σ → γ) (newPin : τ → γ) (hd : d ≤ w) (zero : γ) (word : γ → Bool)
    (oldName : N.Site ↪ Fin s) (newName : N.Site ↪ Fin s)

/-- The actual combined Boolean frame returns the mathematical positive port
roster at every original site, including ports with coincident endpoints. -/
theorem physicalTile_siteRuns (hz : word zero=false)
    (rowMajor : ∀ p, oldPort p=finProdFinEquiv p)
    (before : Views.EndpointData N F oldName oldEdge oldPort (word ∘ oldPin))
    (after : Views.EndpointData out B newName edge port (word ∘ newPin))
    (oldRoom : ∀ v, incoming N v < 2^w) (newRoom : ∀ v, incoming out v < 2^w) (v : N.Site) :
    (Fragment.siteRuns (F.sites (oldName v)).val
      (Fragment.list ((physicalFrame F B oldPin newPin hd zero (slot count old hg small room)).eval word))).Perm
      ((Finset.univ.toList.flatMap (fun a : Attached N v =>
        (copyIntervals copies g (copiesAt v small a)).map (atOffset (portStart N oldEdge oldPort v a)))).filter
          (fun z => decide (0<z.width))) := by
  let name : N.Site ↪ ℕ := (oldName.trans F.sites).trans Fin.valEmbedding
  have col := TileColumns.of_physical G hV count N h hg small oldEdge oldPort F B oldPin newPin hd zero word
    oldName newName hz rowMajor before after oldRoom newRoom
  rw [physicalFrame_eval]
  exact tileFrame_siteRuns G hV count N h hg small oldEdge oldPort _ _ name col oldRoom newRoom v

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end
