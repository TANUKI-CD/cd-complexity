-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.PackedBottomScalarWiring
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
import OAI.Computability.BorderVNP.PackedFrozenOldPorts
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedSubdivisionCompilerRows
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.PackedFrozenLayerTape

-- OAI/Computability/BorderVNP/PackedFrozenHookSaved.lean
section

/-! # Physical image of the frozen hook schema on the actual dense saved run -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit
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

/-- On every actually represented old saved pack, the source order is the real
sparse cable order and the cut operands are supplied by the shared live cut pass.
The immutable hook schema recovers the complete tagged terminal block. -/
theorem saved_at_terminal (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (rep : Represents G₀ cell aux sID eID portID F x) (room : ∀ v,incoming G₀ v < 2^w)
    (mask : ∀ k,x (occupied k) = true ↔ k ∈ Set.range eID)
    (a : S) (t : Fin D × Bool) (hone : 1 < 2^w)
    (hcount : value (fun k => counts.eval x (a,none,k)) = blocks (p₀).layout b₀ perm m a)
    (fit : ∀ z : {z : (p₀).layout.Edge // b₀ z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks (p₀).layout b₀ perm m a +
        incoming G₀ ((G₀).dst (seedHook e p₀ b₀ perm a t.1 z (decide (or₀ z.val = t.2)))) +
        count (p₀).layout b₀ (perm t.1 a) < 2^w) :
    (schema old D w).atSite ((asTape (native e seed F counts cut occupied)).eval x)
      (F.sites (sID (seedSite e p₀ b₀ perm or₀ first q a (.inr (.inl t))))).val =
      (InheritedProfile.hookRows e p₀ b₀ perm or₀ first q a sID eID portID (fun a => (binCode a).val) t).map marked :=
  at_terminal e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux rep mask room
    (fun a => (binCode a).val) a t (eligible_sparse_order p bin perm slot a t.1) hone hcount
    (fun z col => saved_cut pop binCode perm cut p slot bin hc x hpop htotal hwidth _ z _ col) fit

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteBottomGridTables.lean
section

/-! # Reindexing an actual finite grid cell's supplied inputs

The compact supplied word reads each crossing cable at its packed lane and
each exterior bit at the slot owned by its group. Summing the private fine
guesses at these inputs evaluates the original cell contraction with the
physical channel padding test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped Classical BigOperators

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [CommSemiring F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "grid" => Network.uniformGrid (Network.cellNetwork N cell position) src dst H
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

/-- One copy of the packed, grouped physical table is exactly the sum of the
private original-wire choices when all its public cable padding tests pass. -/
theorem oneCopy_entry (T : N.Tables F)
    (z : ∀ e : Incident G v, Fin ((G).width e.val) → Bool)
    (x : ∀ p : Attached G v, Fin (width p.val) → Bool) :
    (if pad (inputWords G channelID groupID v z x) then
      ∑ g, factor N cell v edgeID portID T g (fun k => inputWords G channelID groupID v z x (fineIndex k))
     else 0) =
      (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T)) v z x := by
  let w (e : Boundary N cell v) (k : Fin (N.width e.val.val)) := z
    ⟨pack.channel e.val,e.property.imp ((pack.src_eq e.val).trans) ((pack.dst_eq e.val).trans)⟩
    (pack.address ⟨e.val,k⟩).2
  let args (p : {p : P // cell (N.attach p) = v}) (_ : Fin 1) :=
    x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2
  let values : ∀ u : Supplied N cell v, Fin (suppliedWidth N cell v u) → Bool := fun u =>
    match u with | .inl e => w e | .inr p => args p
  have pull : (fun k => inputWords G channelID groupID v z x (fineIndex k)) =
      (suppliedWords N cell v edgeID portID).symm values := by
    apply (suppliedWords N cell v edgeID portID).injective
    rw [Equiv.apply_symm_apply]
    funext u k
    change inputWords G channelID groupID v z x (fineIndex (suppliedOrdinal N cell v edgeID portID u k)) = _
    rw [publicIndex_supplied]
    cases u with
    | inl e => exact inputWords_wire G channelID groupID v z x _ _
    | inr p => exact inputWords_port G channelID groupID v z x _ _
  have guard : pad (inputWords G channelID groupID v z x) ↔
      ∀ q : {q : Q // src q = v ∨ dst q = v}, pack.ZeroPad q.val (z q) := by
    simp only [publicPad,inputWords_wire]
  rw [pull,Network.externalTables,Network.ChannelPacking.tables,propext guard]
  split
  · convert! sum_factor N cell v edgeID portID position T w args using 2
    congr 2
    funext u
    cases u <;> rfl
  · rfl

omit [Fintype P] [Fintype A] in
/-- Grouping the physical repeated external port words commutes with reading
each copy's own channel and external subwords in the original grouped grid. -/
theorem repeated_entry (copies : ℕ) (T : N.Tables F)
    (z : Incident (BottomRepeat.wide G copies) v → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) v, Fin (copies*width p.val) → Bool) :
    (∏ i : Fin copies, (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T))
      v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k)))) =
    ((grid).repeatGrid copies).externalTables _ (Network.repeatLane width lane copies) owner
      (fun p => aligned p.2) ((grid).repeatTables copies (pack.tables (N.cellTables cell position T))) v z x := rfl

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSignFreeGrid.lean
section

/-! # Positive sparse factors in the original physically routed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- Every factor physically stored in this site's private boxes has positive sign. -/
def Site.SignFree (s : Site) : Prop := ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.SignFree

/-- Retaining a site for a new cut changes its public wiring and preserves its factors. -/
theorem Site.SignFree.retain {s : Site} (hs : s.SignFree) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).SignFree := hs

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

/-- Replacing each unary source factor with its physical staged-use equality preserves positive sign. -/
theorem stage_signFree (rows : List Factor) (n : ℕ) (h : ∀ f ∈ rows, f.SignFree) :
    ∀ f ∈ stage n rows, f.SignFree := by
  induction rows generalizing n with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    cases f <;> simp only [stage,List.forall_mem_cons]
    all_goals exact ⟨head,ih _ tail⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- The real one-copy grid metadata has positive observations for source gates,
staged use equalities, both kinds of padded incidence, and unused report bits. -/
theorem stored_signFree (capFine capReport : ℕ) :
    ∀ f ∈ stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport,
      f.SignFree := by
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_signFree _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases rule : rules u <;> simp [ruleFactor,Factor.SignFree]
  · intro f hf
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hf
    trivial
  all_goals
    intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    trivial

/-- All copies of the actual bottom grid bank use the same sign-free factor table. -/
theorem born_signFree (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).SignFree := by
  change ∀ fs ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    ∀ f ∈ fs, f.SignFree
  rw [List.forall_mem_singleton]
  exact stored_signFree N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSignFreeSites.lean
section

/-! # Positive private factors after paid rounds and sorted cell-directory assembly -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

omit [NeZero D] in
/-- A paid entry is stored by its genuine table position, so reading it contributes
the positive factor observation even if its eventual field value is zero. -/
theorem paid_signFree (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidBox.tableFactor e position a v).SignFree := trivial

variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- Each physical paid site emits exactly its own one-copy position lookup. -/
theorem PaidSite.physical_signFree (symbol : S) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidSite.physical e p bin perm positive first q symbol a v edgeID portID position).SignFree := by
  change ∀ fs ∈ [[PaidBox.tableFactor e position a v]], ∀ f ∈ fs, f.SignFree
  simpa only [List.forall_mem_singleton] using paid_signFree e position a v

/-- One actual shortening round keeps old site factors, inserts only the real paid
position table, and adds empty private directories for origins and terminals. -/
theorem roundSites_signFree (prior : ∀ v, (old v).SignFree) (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).SignFree := by
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (prior v).retain _ _
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.SignFree
    simp
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.SignFree
    simp
  · exact PaidSite.physical_signFree e p bin perm positive first q position edgeID portID a i v

/-- Every private table read by the final cell remains sign-free in the actual
stable public order, including cells whose filtered list of resident sites is empty. -/
theorem sortedDirectory_signFree {D ns ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (owner : Fin ns → ℕ) (state : N.Site → Site) (c : ℕ) (reports : List (List ℕ))
    (allSites : ∀ v, (state v).SignFree) :
    (FinalCell.directory owner N cell siteID edgeID portID state c reports).SignFree := by
  intro fs member f selected
  change fs ∈ (FinalCell.sites siteID owner c).flatMap (fun v => (state v).boxes) at member
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp member
  exact allSites v fs hv f selected

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySignFree.lean
section

/-! # Sign-free private factors along the true selected histories

The crossing identity's scalar is read through its reported entry ID. No
negative local multiplier is introduced by retaining a source program,
installing a paid site, subdividing a cable, or flattening the selected banks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n)
    (portID : P ↪ Fin np)

/-- The selected original sites retain their one-copy factors, and each new
hop is a pure equality with an empty factor list. -/
theorem subdividePrivatePrograms_signFree (prior : Site.Programs N) (h : ∀ v, (prior v).program.SignFree)
    (z : (N.subdivide routes).Site) :
    (subdividePrivatePrograms N routes oldID newID portID prior z).program.SignFree := by
  rcases z with v | j
  · exact h v
  · intro fs hs
    exact False.elim (List.not_mem_nil hs)

end Packing.Inherited.Subdivision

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

/-- At each retained or fresh site, the executable program on this attained
histogram uses only sign-free factors. -/
theorem privatePrograms_signFree (prior : ∀ j v, (old j v).program.SignFree)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program.SignFree := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_signFree e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ (fun u => prior u.1 u.2) v

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Every site of the true selected dense replay preserves the absence of a
local sign factor from the original independent banks. -/
theorem replayPrivatePrograms_signFree (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.SignFree) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.SignFree :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.SignFree)
    (fun i c q old h => (F.stage i c).privatePrograms_signFree e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn a initial bottom q

/-- Flattening the actual bank histories in their copy order retains sign-free
private factors at every returned site. -/
theorem flatPrivatePrograms_signFree (flat : Fin (k^rounds) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)
    (base : ∀ i v, (initial i v).program.SignFree) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.SignFree :=
  F.replayPrivatePrograms_signFree store rows number rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) Site.SignFree _ flat initial base) q

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedSignFree.lean
section

/-! # The initial physical verifier batch stores only positive factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- All private factors emitted by the prewired original seed bank at a genuine
Cayley cell, for any copy count, have a positive local observation. -/
theorem seedBorn_signFree (copies : ℕ) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).SignFree := by
  apply born_signFree

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutedBirthCompilerRows.lean
section

/-! # Compiler row bounds for the routed fine verifier at birth

Both original Boolean vertices and equality relays obey the same trivalence
bound. Staging and padding then give the initial row bounds for the concrete
box whose rules read the wired witness and its designated report positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse GridBoxes Inherited Shortening
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val) (copies capFine capReport : ℕ)
variable {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)

/-- Trivalence supplies the full initial invariant of the actual stored site.
Its range includes the padding, staged unary checks and report sources. -/
theorem born_compilerRows (tri : N.Trivalent) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v rules copies capFine capReport).CompilerRows e := by
  obtain ⟨hs,hr⟩ := born_schema_rowBound N cell position pack width owner lane aligned
    siteID edgeID portID channelID groupID v rules copies capFine capReport
  apply Site.CompilerRows.of_initial e hs hr
  exact born_tableBound N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
    v rules copies capFine capReport (fun u => (N.lane_count_le tri.1 u).trans (tri.2 u))

end Packing.BottomGridBank

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction Shortening
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Equality of deck positions used by the wired verifier's path subdivision. -/
noncomputable local instance routedCompilerDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- The input to the concrete bottom box remains trivalent at every site
after subdivision along the paths of the chosen verifier witness. -/
theorem routedFine_trivalent : (W.routedFine position).Trivalent :=
  (wiredFine G d D W.trees).trivalent_subdivide
    (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d))
    (wireRoutes position W.route)

variable {C Q A : Type} [Fintype C] [Fintype Q] [Fintype A] {H : ℕ} {src dst : Q → C}
variable (N : Network D (Fin r × Fin (publicWidth G)) (fun _ => 1))
    (atSite : N.Site → C) (pos : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (pack : (N.cellNetwork atSite pos).ChannelPacking src dst H)
    (width : A → ℕ) (owner : A → C) (lane : (Fin r × Fin (publicWidth G)) ↪ (a : A) × Fin (width a))
    (aligned : ∀ p, owner (lane p).1 = atSite (N.attach p))
    {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa)
    (v : C) (rules : ∀ u : {u : N.Site // atSite u = v}, Rule N u.val)
    {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)

/-- A bottom bank on the true routed verifier obeys the fixed compiler bounds
for every chosen cell, rule list, and multiplicity. The network parameter lets
callers use the definitionally identical network in their physical layout. -/
theorem seedBorn_compilerRows (hN : N = W.routedFine position) (copies capFine capReport : ℕ) :
    (BottomGridBank.born N atSite pos pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport).CompilerRows e :=
  BottomGridBank.born_compilerRows N atSite pos pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules copies capFine capReport e (hN.symm ▸ W.routedFine_trivalent position)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedBornCompilerFields.lean
section

/-! # Compiler fields of the physical prewired batch at the initial history

Every emitted seed uses its selected Boolean verifier, actual Cayley cables
and grouped external lanes. The published one-copy box capacity bounds every
relative field independently of the number of copies or the global ID range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
    {K : Type*} [Field K] {b : ℕ} (e : PaidIdentity K D b)

/-- Equality of the finite deck positions used in the prewired batch's physical bank. -/
noncomputable local instance seedFieldsDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation3 "V₀" => GridHosts.tileCount q depth
local notation3 "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation3 "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation3 "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation3 "S₀" => seedSiteCapacity n r q depth
local notation3 "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation3 "rules₀" => fun v => W.routedRules position (sidecarReport code) (Subtype.val v)

set_option maxHeartbeats 2000000 in
/-- The genuine initial program satisfies the complete compiler invariant at any
relative scale containing its eight-row Boolean tables and public one-copy
capacity. Its private input includes the actual report suffix and every zero row. -/
theorem seedBorn_compilerFields (copies V U : ℕ) (h8 : 8 ≤ V) (room : K₀ ≤ V) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).CompilerFields e V U := by
  have tri := W.routedFine_trivalent position
  have extent := W.seedBorn_room position c
  have relative : 3*S₀ + incoming (W.seedGrouped position) c + S₀ ≤ V :=
    ((Nat.le_add_left _ _).trans extent).trans room
  refine ⟨born_compilerRows (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀ e tri,?_⟩
  exact born_splitFields (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀ V U
    (fun v => ((W.routedFine position).lane_count_le tri.1 v).trans (tri.2 v)) h8
    (W.seed_stride_le position c) (W.seed_sites_le position c) relative

/-- The published seed capacity, enlarged only to accommodate an eight-entry
gate, gives the invariant without a field-size assumption on the caller. -/
theorem seedBorn_compilerFields_canonical (copies U : ℕ) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).CompilerFields e (max 8 K₀) U :=
  W.seedBorn_compilerFields position code siteID edgeID portID channelID groupID c e copies (max 8 K₀) U
    (le_max_left ..) (le_max_right ..)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedOuterCompilerRows.lean
section

/-! # Compiler rows of every attained outer history

The selected epoch first subdivides its real child networks, then executes
the chosen normalized histories and returns their flat private banks.
Throughout the outer recursion the public row count, one-copy table size,
relative field scale and global ID scale retain their initial uniform bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing

namespace Subdivision

open Shortening

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n)
    (portID : P ↪ Fin np)

/-- Subdivision leaves inherited box tables in place, and its newly born
equality relays have empty box lists. -/
theorem subdividePrivatePrograms_splitFields {V U : ℕ} (prior : Site.Programs N)
    (h : ∀ v, (prior v).program.SplitFields V U) (z : (N.subdivide route).Site) :
    (subdividePrivatePrograms N route oldID newID portID prior z).program.SplitFields V U := by
  rcases z with v | j
  · exact h v
  · intro fs hs
    exact False.elim (List.not_mem_nil hs)

end Subdivision

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 2500
set_option maxHeartbeats 1800000

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Transporting the actual site family to an equal stored layout preserves
every pointwise property of its executable programs. -/
theorem samePrivatePrograms_forall (Q : Site → Prop) {N M : Network D P bits} (h : N = M) (old : Site.Programs N)
    (good : ∀ v, Q (old v).program) : ∀ v, Q (samePrivatePrograms h old v).program := by
  subst M
  exact good

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- Every physically subdivided child enters its actual inner epoch with
the same fixed row bounds and local/global scalar scales. -/
theorem installedPrivatePrograms_compilerFields {L U : ℕ}
    (h : ∀ j v, (old j v).program.CompilerFields e L U) (i : Fin (fan S)) :
    ∀ v, (E.installedPrivatePrograms rows c old i v).program.CompilerFields e L U := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let Q := fun s : Site => s.CompilerFields e L U
  have priorBound := samePrivatePrograms_forall Q orig (old i) (h i)
  let src : Site.Programs (P := Port S.fanIn (Port (fan S) P t) 0) a.pack.layout :=
    changePrivateInstance a.pack.layout prior
  let sub := Subdivision.subdividePrivatePrograms (P := Port S.fanIn (Port (fan S) P t) 0)
    a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src
  have localBound (v) : Q (src v).program := priorBound v
  have subBound (z) : Q (sub z).program :=
    ⟨Subdivision.subdividePrivatePrograms_compilerRows (P := Port S.fanIn (Port (fan S) P t) 0)
        a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) e src (fun v => (localBound v).1) z,
      Subdivision.subdividePrivatePrograms_splitFields (P := Port S.fanIn (Port (fan S) P t) 0)
        a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src (fun v => (localBound v).2) z⟩
  exact samePrivatePrograms_forall (P := Port S.fanIn (Port (fan S) P t) 0) Q saved sub subBound

/-- Actual output at a selected outer histogram, after the independent child
subdivisions, the entire inner history and the final flat port transport. -/
theorem privatePrograms_compilerFields {L U : ℕ} (number : e.Entry → ℕ)
    (hL : tableLimit e ≤ L) (ids : ∀ z, number z ≤ U) (h : ∀ j v, (old j v).program.CompilerFields e L U)
    (q : E.F.Hist (E.run c).flat) : ∀ v, (E.privatePrograms rows c old number q v).program.CompilerFields e L U := by
  let src := E.installedPrivatePrograms rows c old
  let flat := (E.run c).flat
  have ini := E.installedPrivatePrograms_compilerFields rows c old h
  have shapes := E.F.flatPrivatePrograms_compilerRows E.saveNames rows number flat src q (fun i v => (ini i v).1)
  have fields := E.F.flatPrivatePrograms_splitFields E.saveNames rows number flat src q hL ids (fun i v => (ini i v).2)
  exact fun v => ⟨shapes v,fields v⟩

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

omit [∀ t, Fintype (W t)] in
private theorem choice_forall {n : ℕ} (Q : Site → Prop) {Z Y : ProfileSum (Admissible good (n+1))}
    (h : Z = Y) (prog : ∀ q : Y.Index, Site.Programs (Y.term q).val.pack.layout)
    (ok : ∀ q v, Q (prog q v).program) :
    ∀ q v, Q ((Eq.mpr (congrArg (fun z => ∀ q : z.Index, Site.Programs (z.term q).val.pack.layout) h) prog) q v).program := by
  subst Z
  exact ok

/-- The public branch at a live outer depth is the selected epoch's
concrete histogram. Any pointwise property proved on that epoch's output
holds on the transported private program. -/
theorem stepPrivatePrograms_forall (Q : Site → Prop) {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (step : ∀ q v, Q ((M n hn).privatePrograms (rows n hn) c old number q v).program) :
    ∀ (q : (M.epoch n c).Index) v, Q ((M.stepPrivatePrograms rows number hn c old q v).program) := by
  let E := M n hn
  have live : M.epoch n c = E.choice c := dite_eq_left hn
  exact choice_forall Q live (E.privatePrograms (rows n hn) c old number) step

/-- The selected live branch of one outer step preserves all compiler field
bounds on its actual returned site programs. -/
theorem stepPrivatePrograms_compilerFields {n L U : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (hL : tableLimit e ≤ L)
    (ids : ∀ z, number z ≤ U) (prior : ∀ j v, (old j v).program.CompilerFields e L U) :
    ∀ (q : (M.epoch n c).Index) v, (M.stepPrivatePrograms rows number hn c old q v).program.CompilerFields e L U := by
  exact M.stepPrivatePrograms_forall rows number (fun s => s.CompilerFields e L U) hn c old
    ((M n hn).privatePrograms_compilerFields (rows n hn) c old number hL ids prior)

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Induction through the actual outer epoch ordinals. Every independent
child supplies its own previous site program at its own selected history. -/
theorem historyPrivatePrograms_forall (Q : ℕ → Site → Prop)
    (step : ∀ (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
      (old : ∀ j, Site.Programs (c j).val.pack.layout), (∀ j v, Q n (old j v).program) →
      ∀ q v, Q (n+1) ((M n hn).privatePrograms (rows n hn) c old number q v).program)
    (initial : ∀ v, Q 0 (base v).program) (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, Q n ((M.historyPrivatePrograms rows number bottom base n hn q v).program) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    exact M.stepPrivatePrograms_forall rows number (Q (n+1)) (Nat.lt_of_succ_le hn) _ _
      (step n (Nat.lt_of_succ_le hn) _ _ (fun j => ih (Nat.le_of_succ_le hn) (q.1 j))) q.2

/-- All sites in all actual attained outer histories receive the uniform
bounds of the input family. The width and table constants precede the depth,
the histogram choices, and the final site. -/
theorem historyPrivatePrograms_compilerFields {L U : ℕ} (hL : tableLimit e ≤ L) (ids : ∀ z, number z ≤ U)
    (initial : ∀ v, (base v).program.CompilerFields e L U) (n : ℕ) (hn : n ≤ T)
    (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, (M.historyPrivatePrograms rows number bottom base n hn q v).program.CompilerFields e L U := by
  exact M.historyPrivatePrograms_forall rows number bottom base (fun _ s => s.CompilerFields e L U)
    (fun n hn c old prior => (M n hn).privatePrograms_compilerFields (rows n hn) c old number hL ids prior)
    initial n hn q

/-- On the owner-sorted directory of any attained outer history, the
public profile checker, record serializer, and private box serializer all
receive the bounds proved for that very history. Final incidence bindings
and arbitrary physical placement offsets are included in the statement. -/
theorem historyDirectory_compilerFields {L U : ℕ} (hL : tableLimit e ≤ L) (ids : ∀ z, number z ≤ U)
    (initial : ∀ v, (base v).program.CompilerFields e L U) (n : ℕ) (hn : n ≤ T)
    (q : (packHistory bottom M.epoch n).Index) :
    let N := ((packHistory bottom M.epoch n).term q).val.pack.layout
    let state := fun v => (M.historyPrivatePrograms rows number bottom base n hn q v).program
    ∀ {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
      (portID : Port (fan S) P n ↪ Fin np) (owner : Fin ns → ℕ) (cell : N.Site → ℕ)
      (c : ℕ) (reports : List (List ℕ)),
      let dir := FinalCell.directory owner N cell siteID edgeID portID state c reports
      dir.ProfileWidths ∧ (∀ r ∈ dir.records, (CellSparse.Packet.record r).length ≤ 16*(e.count+1)) ∧
        ∀ fs ∈ dir.boxes, ∀ f ∈ fs, f.TableBound (tableLimit e) ∧ f.FieldBound L ∧ f.IDBound U := by
  intro N state ns ne np siteID edgeID portID owner cell c reports dir
  have h := M.historyPrivatePrograms_compilerFields rows number bottom base hL ids initial n hn q
  have ht := sortedDirectory_tableBound N cell siteID edgeID portID owner state c reports (fun v => (h v).1.2.2)
  have hf := sortedDirectory_splitFields N cell siteID edgeID portID owner state c reports (fun v => (h v).2)
  exact ⟨FinalCell.directory_profileWidths owner N cell siteID edgeID portID state c reports
      (fun v _ => (h v).1.1),
    FinalCell.directory_rowBound owner N cell siteID edgeID portID state c reports (by omega)
      (fun v _ => (h v).1.2.1),fun fs hx f hy => ⟨ht fs hx f hy,hf fs hx f hy⟩⟩

end Machine

end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedOuterSignFree.lean
section

/-! # Positive weights of private assignments in the attained terminal cells

All actual original, subdivision, crossing and paid private factors have
positive observation signs. The source coefficients travel as reported
field entries. The terminal private assignment therefore contributes one
exactly when the box observations, wiring records and count words agree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 2500
set_option maxHeartbeats 1600000

universe u

variable {D m start T : ℕ} [NeZero D] {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1200000 in
/-- The actual physical subdivision and dense stored child layouts retain
positive observations at the start of each selected epoch. -/
theorem installedPrivatePrograms_signFree (h : ∀ j v, (old j v).program.SignFree) (i : Fin (fan S)) :
    ∀ v, (E.installedPrivatePrograms rows c old i v).program.SignFree := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  have hp := samePrivatePrograms_forall Site.SignFree orig (old i) (h i)
  let src : Site.Programs (P := Port S.fanIn (Port (fan S) P t) 0) a.pack.layout :=
    changePrivateInstance a.pack.layout prior
  let sub := Subdivision.subdividePrivatePrograms (P := Port S.fanIn (Port (fan S) P t) 0)
    a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src
  have hs (v) : (src v).program.SignFree := hp v
  have hz := Subdivision.subdividePrivatePrograms_signFree (P := Port S.fanIn (Port (fan S) P t) 0)
    a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src hs
  exact samePrivatePrograms_forall (P := Port S.fanIn (Port (fan S) P t) 0) Site.SignFree saved sub hz

/-- Each genuine returned histogram carries positive private observation
signs, independently of the numerical values of the paid entries. -/
theorem privatePrograms_signFree (number : e.Entry → ℕ) (h : ∀ j v, (old j v).program.SignFree)
    (q : E.F.Hist (E.run c).flat) : ∀ v, (E.privatePrograms rows c old number q v).program.SignFree :=
  E.F.flatPrivatePrograms_signFree E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q
    (E.installedPrivatePrograms_signFree rows c old h)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Every site on every selected outer history has positive private
observation signs. -/
theorem historyPrivatePrograms_signFree (h : ∀ v, (base v).program.SignFree)
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, (M.historyPrivatePrograms rows number bottom base n hn q v).program.SignFree :=
  M.historyPrivatePrograms_forall rows number bottom base (fun _ => Site.SignFree)
    (fun n hn c old prior => (M n hn).privatePrograms_signFree (rows n hn) c old number prior) h n hn q

variable (q : (packHistory bottom M.epoch T).Index)
/-- The physically flattened terminal host retains the positive signs of its
current program on the selected outer history. -/
theorem terminalPrivatePrograms_signFree (h : ∀ v, (base v).program.SignFree) :
    ∀ v, (M.terminalPrivatePrograms rows number bottom base q v).program.SignFree :=
  M.historyPrivatePrograms_signFree rows number bottom base h T le_rfl q

/-- The actual final owner-sorted cell directory has no private sign toggle,
including all original site tables and all selected paid tables. -/
theorem terminalDirectory_signFree (h : ∀ v, (base v).program.SignFree) :
    let N := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    let state := fun v => (M.terminalPrivatePrograms rows number bottom base q v).program
    ∀ {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
      (portID : Fin ((fan S)^T) × P ↪ Fin np) (owner : Fin ns → ℕ) (cell : N.Site → ℕ)
      (c : ℕ) (reports : List (List ℕ)),
      (FinalCell.directory owner N cell siteID edgeID portID state c reports).SignFree := by
  intro N state ns ne np siteID edgeID portID owner cell c reports
  exact sortedDirectory_signFree N cell siteID edgeID portID owner state c reports
    (M.terminalPrivatePrograms_signFree rows number bottom base q h)

/-- For the actual complete bit assignment, the local signed contribution
is exactly the indicator of the passing observations, wiring and counts. -/
theorem terminalDirectory_weight_eq (h : ∀ v, (base v).program.SignFree) :
    let N := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    let state := fun v => (M.terminalPrivatePrograms rows number bottom base q v).program
    ∀ {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
      (portID : Fin ((fan S)^T) × P ↪ Fin np) (owner : Fin ns → ℕ) (cell : N.Site → ℕ)
      (c : ℕ) (reports : List (List ℕ)) (bank : ℕ → Bool),
      let dir := FinalCell.directory owner N cell siteID edgeID portID state c reports
      dir.weight bank = if ∃ os, dir.observations bank = some os ∧
        (∀ r ∈ dir.records, r.Valid dir.boxes bank) ∧ CellSparse.countsValid bank reports os then 1 else 0 := by
  intro N state ns ne np siteID edgeID portID owner cell c reports bank dir
  exact (M.terminalDirectory_signFree rows number bottom base q h siteID edgeID portID owner cell c reports).weight_eq bank

end Machine

end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPrivateScalarHistory.lean
section

/-! # Scalar fields on every attained outer site program

A fixed cover-neighborhood bound controls the old bin population even on empty
hooks. Every birth fits the current expanded tile budget and every retention
fits its site's new extent. The site extent is also charged to the expanded
tile of the actual returned route.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.SeedIntervals Packing Packing.Inherited
  InheritedProfile InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The number of nearby tile names needed by any one inner stage, fixed by the schedule. -/
noncomputable def SiteSchedule.populationFactor : ℕ :=
  ∑ i : Fin S.rounds, (measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose

private theorem programFactor_pos : 0 < S.publicProgramFactor := by
  unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor
  positivity

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w)

/-- The geometry certificate on the installed crossing stages of an enriched epoch. -/
abbrev Measures : Prop := ∀ i c, Nonempty ((E.F.stage i c).Measurements S.positiveFanIn S.saving S.tolerance
  (S.source.pattern i).mean (S.source.pattern i).motion)

variable (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- All records in the actual program returned by this epoch meet the scalar invariant.
The bound L covers the full expanded epoch starting from the supplied child cap. -/
theorem privatePrograms_scalarBound (hm : 0 < m) (measured : E.Measures) (B L U : ℕ)
    (large : S.publicProgramFactor*B ≤ L) (limit : birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hchild : ∀ j, SiteCap (c j).val.route (old j).bankFields true B)
    (hscalar : ∀ j v, let s := (old j v).program
      s.ScalarBound (max U (max 1 s.size))) (q : E.F.Hist (E.run c).flat) :
    ∀ v, let s := (E.privatePrograms rows c old number q v).program
         s.ScalarBound (max U (max 1 s.size)) := by
  let run := E.run c
  let leaf := E.installedPrivatePrograms rows c old
  let data := fun i => (leaf i).bankFields
  let subdiv := 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
  let init := 1040*subdiv*B
  let C := fun i => (S.source.pattern i).record
  let stages := (1+∑ i, loadMultiplier e*C i*S.fanIn)^S.rounds
  let f := stages*init
  have fanPos : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0<1) _).trans_le (hchild ⟨0,fanPos⟩ 1)
  have hi : 0 < init := by dsimp [init,subdiv]; positivity
  have eq : (1+S.finalCap)*f = S.publicProgramFactor*B := by
    change (1+S.finalCap)*(stages*(1040*subdiv*B)) = 1040*((1+S.finalCap)*stages*subdiv)*B
    ring
  have hbig : f ≤ L := ((Nat.le_mul_of_pos_left f (show 0 < 1+S.finalCap by omega)).trans_eq eq).trans large
  have leafCap := E.installedPrivatePrograms_bank_within rows c old true B hchild
  have initial := nestedPrivatePrograms_forall (fun x => (E.view 0 x).pack) (fun s => s.ScalarBound (max U (max 1 s.size)))
    _ run.flat leaf (E.installedPrivatePrograms_scalarBound rows c old U hscalar)
  apply E.F.replayPrivatePrograms_scalarBound E.saveNames rows number hm C E.records init hi L S.populationFactor U hbig
    ?_ limit S.rounds le_rfl run.flat data leafCap _ initial q
  intro i states hist prior payload s cap a
  have N := measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving
  have found := N.choose_spec S.positiveFanIn (fun j => E.view i.val (states j)) s (measured i states).some hist prior payload L cap a
  have card : N.choose ≤ S.populationFactor := Finset.single_le_sum
    (f := fun j => (measured_population_cap (I := Cube D) (B := (S.source.pattern j).bins.Bin) e S.saving).choose)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact found.trans (Nat.mul_le_mul_right L card)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

private theorem step_scalarBound (hm : 0 < m) {n : ℕ} (hn : n<T) (measured : (M n hn).Measures)
    (c : Fin (fan S) → Admissible good n) (old : ∀ j, Site.Programs (c j).val.pack.layout) (B L U : ℕ)
    (large : S.publicProgramFactor*B ≤ L) (limit : birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hchild : ∀ j, SiteCap (c j).val.route (old j).bankFields true B)
    (hscalar : ∀ j v, let s := (old j v).program
      s.ScalarBound (max U (max 1 s.size))) (q : (M.epoch n c).Index) :
    ∀ v, let s := (M.stepPrivatePrograms rows number hn c old q v).program
         s.ScalarBound (max U (max 1 s.size)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let Q := fun s : Site => s.ScalarBound (max U (max 1 s.size))
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z = y) (f : family y) (h : ∀ j v, Q (f j v).program) :
      ∀ j : z.Index, ∀ v, Q (((Eq.mpr (congrArg family he) f) j) v).program := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    ((M n hn).privatePrograms_scalarBound (rows n hn) number c old hm measured B L U large limit hchild hscalar) q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Uniform raw scalar bound through every attained outer epoch. The sole numerical
growth in the tile budget is the schedule's fixed exponential factor. -/
theorem historyPrivatePrograms_scalarBound (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B)
    (limit : let L := S.publicProgramFactor^T*B
      birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U (max 1 s.size))) (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, let s := (M.historyPrivatePrograms rows number bottom base n hn q v).program
         s.ScalarBound (max U (max 1 s.size)) := by
  induction n with
  | zero => exact hbase
  | succ n ih =>
    let hn' := Nat.le_of_succ_le hn
    let child := fun j => (packHistory bottom M.epoch n).term (q.1 j)
    let old := fun j => M.historyPrivatePrograms rows number bottom base n hn' (q.1 j)
    have large : S.publicProgramFactor*(S.publicProgramFactor^n*B) ≤ S.publicProgramFactor^T*B := by
      rw [←Nat.mul_assoc,←pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (programFactor_pos S) hn)
    exact M.step_scalarBound rows number hm (Nat.lt_of_succ_le hn) (measured _ _) child old (S.publicProgramFactor^n*B)
      (S.publicProgramFactor^T*B) U large limit
      (fun j => M.historyPrivatePrograms_bankCap rows number bottom base true B hcap n hn' (q.1 j)) (fun j => ih hn' (q.1 j)) q.2

/-- Every numerical word actually printed by a terminal program fits the maximum
of the scalar limit and its final expanded tile budget, before final cell relocation. -/
theorem terminalPrivatePrograms_scalarBound (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B)
    (limit : let L := S.publicProgramFactor^T*B
      birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U (max 1 s.size))) (q : (packHistory bottom M.epoch T).Index) (v) :
    (M.terminalPrivatePrograms rows number bottom base q v).program.ScalarBound (max U (S.publicProgramFactor^T*B)) := by
  let state := ((packHistory bottom M.epoch T).term q).val
  let pr := M.historyPrivatePrograms rows number bottom base T le_rfl q
  let tile := fun u => reduceMove (depth S start T) (state.route.origin u)
  have h := M.historyPrivatePrograms_scalarBound rows number bottom base hm measured B U hcap limit hbase T le_rfl q v
  have cap := M.historyPrivatePrograms_bankCap rows number bottom base true B hcap T le_rfl q (tile v)
  have loaded := payload_incoming_le state.pack.layout pr.bankFields.prior pr.bankFields.payload v (fun u => tile u = tile v) rfl
  have extent : (pr v).program.size ≤ pr.bankFields.payload v+incoming state.pack.layout v :=
    Nat.add_le_add (Nat.le_add_right _ _) (pr v).size.le
  have bound : max 1 (pr v).program.size ≤ S.publicProgramFactor^T*B :=
    max_le ((Nat.le_add_right 1 _).trans cap) (extent.trans (loaded.trans ((Nat.le_add_left _ 1).trans cap)))
  exact fun a ha => (h a ha).trans (max_le_max_left _ bound)

/-- A closed local scalar limit from the physical bottom word limit and the routed
expanded budget. Its coefficient is fixed before the number of outer epochs. -/
theorem terminalPrivatePrograms_localScalars_of_extent (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U₀ (max 1 s.size)))
    (q : (packHistory bottom M.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let C := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (M.terminalPrivatePrograms rows number bottom base q v).program.ScalarBound (max U₀ (C*(L+1))) := by
  intro L C
  let U := max U₀ (C*(L+1))
  have budget : L+S.populationFactor*L+1 ≤ (S.populationFactor+2)*(L+1) := by ring_nf; omega
  have scaled : birthScalarLimit e L (S.populationFactor*L) ≤ C*(L+1) :=
    (birthScalarLimit_le e L (S.populationFactor*L)).trans
      ((Nat.mul_le_mul_left _ budget).trans_eq (by dsimp [C]; ring))
  have bound : L ≤ C*(L+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by dsimp [C]; positivity))
  have h := M.terminalPrivatePrograms_scalarBound rows number bottom base hm measured B U hcap
    (scaled.trans (le_max_right ..)) (fun v a ha => (hbase v a ha).trans (max_le_max_right _ (le_max_left ..))) q v
  exact fun a ha => (h a ha).trans (max_le le_rfl (bound.trans (le_max_right ..)))

/-- A uniform scalar bound on the bottom itself suffices for the same terminal word limit. -/
theorem terminalPrivatePrograms_localScalars (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, (base v).program.ScalarBound U₀)
    (q : (packHistory bottom M.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let C := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (M.terminalPrivatePrograms rows number bottom base q v).program.ScalarBound (max U₀ (C*(L+1))) :=
  M.terminalPrivatePrograms_localScalars_of_extent rows number bottom base hm measured B U₀ hcap
    (fun v a ha => (hbase v a ha).trans (le_max_left ..)) q v

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankCompiledScalars.lean
section

/-! # Terminal scalar fields on the selected physical machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing Inherited PublicCapacity EnrichedOuter
  PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w)

/-- Every active epoch of the selected processor obtains its measurement from
the original installed normalized node and its actual input tuple. -/
theorem Compiled.machine_measures (t : ℕ) (ht : t<T) : (C.machine t ht).Measures :=
  fun i c => ((C.atLevel t ht).program.installed i c).measure

variable (leaf : P ↪ Fin np) (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (bottom : Admissible
      (Boundary.Good (S := S) (start := start) (bits := bits) (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)

/-- Raw local fields of the terminal private program using the selected machine's
native site, cable, and port numbering. The tile and scalar caps at the bottom
are the sole data-dependent premises. -/
theorem Compiled.terminalPrivatePrograms_localScalars (hm : 0 < m) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, (base v).program.ScalarBound U₀)
    (q : (packHistory bottom C.machine.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q v).program.ScalarBound
      (max U₀ (coeff*(L+1))) :=
  C.machine.terminalPrivatePrograms_localScalars (C.privateSiteRows leaf seeds) number bottom base hm C.machine_measures
    B U₀ hcap hbase q v

/-- The extent-sensitive finite-grid bottom invariant also gives the same terminal
word bound on the actual selected machine. -/
theorem Compiled.terminalPrivatePrograms_localScalars_of_extent (hm : 0 < m) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U₀ (max 1 s.size)))
    (q : (packHistory bottom C.machine.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q v).program.ScalarBound
      (max U₀ (coeff*(L+1))) :=
  C.machine.terminalPrivatePrograms_localScalars_of_extent (C.privateSiteRows leaf seeds) number bottom base hm C.machine_measures
    B U₀ hcap hbase q v

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankTerminalSiteCaps.lean
section

/-! # The three terminal compiler bounds from a selected machine's bottom programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Inherited PhysicalEpochs EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : SiteSchedule e} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w) (leaf : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (bottom : Admissible
      (Boundary.Good (S := S) (start := start) (bits := bits) (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)

/-- The selected terminal compiler has a small public load, a separate full stored
load and a local scalar limit on every actual site. -/
theorem Compiled.terminalCompilerCaps (hm : 0 < m) (Bpub Bfull U₀ : ℕ)
    (pub : SiteCap bottom.val.route base.bankFields false Bpub)
    (full : SiteCap bottom.val.route base.fullFields true Bfull)
    (scalar : ∀ v, let s := (base v).program
      s.ScalarBound (max U₀ (max 1 s.size))) (q : (packHistory bottom C.machine.epoch T).Index)
    (code : (Cube D → Deck (depth S start T+1)) ↪ ℕ) (c : ℕ) :
    let state := ((packHistory bottom C.machine.epoch T).term q).val
    let N := (flattenPack T state.pack).layout
    let pr := C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q
    let owner := fun v => code (reduceMove (depth S start T) (state.route.origin v))
    let L := S.publicProgramFactor^T*Bfull
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    1+FinalCell.publicLoad N owner (fun v => (pr v).program) c ≤ S.publicProgramFactor^T*Bpub ∧
    (∀ ex, 1+localRecords N ex (fun v => (pr v).program.staticNodes) (fun v => (pr v).program.expandedLoad)
      (fun v => owner v=c) ≤ L) ∧
    ∀ v, (pr v).program.ScalarBound (max U₀ (coeff*(L+1))) := by
  intro state N pr owner L coeff
  have expanded : SiteCap bottom.val.route base.bankFields true Bfull := by
    intro tile
    have fit := bankRecords_le bottom.val.pack.layout base base.fullFields true (fun v => ⟨(base v).program.publicNodes_le_staticNodes,le_rfl⟩)
      (fun v => reduceMove (depth S start 0) (bottom.val.route.origin v) = tile)
    exact (Nat.add_le_add_left fit 1).trans (full tile)
  exact ⟨C.machine.terminalPrivatePrograms_publicLoad (C.privateSiteRows leaf seeds) number bottom base Bpub pub q code c,
    fun ex => C.machine.terminalPrivatePrograms_fullLoad (C.privateSiteRows leaf seeds) number bottom base Bfull full q code c ex,
    C.terminalPrivatePrograms_localScalars_of_extent leaf seeds number bottom base hm Bfull U₀ expanded scalar q⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSelectedHistoryBoxRoster.lean
section

/-! # The padded box roster on the selected schedule

Starting from the initial factor tables, each epoch extends the site array
with relay slots and appends the scheduled template rectangles. Every private
history of the selected machine realizes this array at its physical site rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited PublicCapacity EnrichedOuter CellSparse Diagonal.ExternalSew
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (start : ℕ) (number : e.Entry → ℕ)
    (initialRoster : Fin (boundaryShape S start 0).sites → List (List Factor))

/-- Fixed table bodies on the full outer site rectangle, including every unused slot. -/
noncomputable def historyRoster : (t : ℕ) → Fin (boundaryShape S start t).sites → List (List Factor)
  | 0 => initialRoster
  | t+1 => BoxRoster.steps (b := S.rounds) (k := S.fanIn) (V := fun j => (before S start t j).sites)
      e number (fun i => seedCount S start t i.val) (fun _ => rfl)
      (BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
        (historyRoster t)) S.rounds

omit [NeZero D] in
private theorem steps_congr {b k : ℕ} {V : ℕ → ℕ} {n₁ n₂ : Fin b → ℕ} (h : n₁ = n₂)
    (r₁ : ∀ i, V (i.val+1) = StaticRows.siteCapacity e (k*V i.val) (n₁ i))
    (r₂ : ∀ i, V (i.val+1) = StaticRows.siteCapacity e (k*V i.val) (n₂ i))
    (base : Fin (V 0) → List (List Factor)) :
    BoxRoster.steps e number n₁ r₁ base = BoxRoster.steps e number n₂ r₂ base := by
  subst n₂
  rfl

variable {S start} {P : Type} [Fintype P] {bits : P → ℕ} {T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

/-- Every attained history realizes the same scheduled table roster as the initial
tables propagate through the actual private programs and returned site directories. -/
theorem Compiled.historyBoxRoster (C : Compiled bits deep budget cap w)
    (rows : ∀ n hn, (C.machine n hn).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)
    (initialRoster : Fin (boundaryShape S start 0).sites → List (List Factor))
    (initial : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) initialRoster)
    (t : ℕ) (ht : t ≤ T) (q : (packHistory bottom C.machine.epoch t).Index) :
    BoxRoster.Realizes ((packHistory bottom C.machine.epoch t).term q).val.rows.site
      (fun v => (C.machine.historyPrivatePrograms rows number bottom base t ht q v).program.boxes)
      (historyRoster S start number initialRoster t) := by
  refine C.machine.historyPrivatePrograms_roster rows number (historyRoster S start number initialRoster)
    bottom base initial ?_ t ht q
  intro n hn c old previous z
  let oldRoster := historyRoster S start number initialRoster n
  let extended := BoxRoster.subdivided (s := boundaryShape S start n) (interiors S) oldRoster
  let native := SourcePath.NamedRun.rosterSeeds S.source S.last (S.high (offset S start n))
  have counts : native = fun i => seedCount S start n i.val := funext (stageSeeds_offset S deep hn)
  have rect (i : Fin S.rounds) : (before S start n (i.val+1)).sites =
      StaticRows.siteCapacity e (S.fanIn*(before S start n i.val).sites) (native i) := by
    rw [congrFun counts i]
    rfl
  have step := (C.atLevel n hn).epochBoxRoster (rows n hn) number rect c old oldRoster previous z
  have agree := steps_congr (k := S.fanIn) (V := fun j => (before S start n j).sites)
    number counts rect (fun _ => rfl) extended
  change BoxRoster.Realizes _ _ (BoxRoster.steps (k := S.fanIn) (V := fun j => (before S start n j).sites)
    e number (fun i : Fin S.rounds => seedCount S start n i.val) (fun _ => rfl) extended S.rounds)
  rw [← agree]
  exact step

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenTapePreTransport.lean
section

/-! # The complete subdivision tape at the named input of the first inner node

The named directory, the routed leaf, and the inherited private program carry
separate equalities of their physical layout. This transport identifies their
true owner numbers and complete row lists with the raw subdivision writer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Shortening.PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

private theorem tape_at_names {D d j V E np w : ℕ} {P K R B : Type} [Field K]
    {bits : P → ℕ} (fin outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (hl : j = d)
    (hp : init.pack = p) (hr : HEq init.routes r) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    (dir : Directory z V E) (hv : V = (s.subdivide ⌈L/δ⌉₊).sites) (he : E = (s.subdivide ⌈L/δ⌉₊).edges)
    (hd : HEq dir (RouteRows.initialDirectory p r row dummy hδ))
    (old : @Site.Programs D P fin bits p.layout) (port : P ↪ Fin np)
    (tape : FrozenTape.Schema R B) (x : FrozenTape.Pins R B w → Bool)
    (rawImage : tape.Image x ((row.siteRoutes r δ).site.trans Fin.valEmbedding)
      (fun v => (@Subdivision.subdividePrivatePrograms D _ _ np P fin bits p.layout
        (r.routes δ) row.edge (row.siteRoutes r δ).edge port old v).program)) :
    let orig := congrArg Pack.layout hp.symm
    let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
    let raw := RowTrace.sameRows orig row
    let new := raw.siteRoutes init.routes δ
    let prior := @samePrivatePrograms D P fin bits _ _ orig old
    let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
      (init.routes.routes δ) raw.edge new.edge port (changePrivateInstance _ prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
    tape.Image x (dir.sites.trans Fin.valEmbedding) (fun v => (actual v).program) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p; subst V; subst E
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  obtain rfl := eq_of_heq hd
  exact rawImage

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

/-- The raw child image compiled from its true route is precisely the full private tape of
the named installed child passed to the next node. Both the physical keys and the rows are
transported through the compilation's stored equalities. -/
theorem installedTape_image (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (i : Fin (fan S))
    (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites)
    {R B : Type} (tape : FrozenTape.Schema R B) (x : FrozenTape.Pins R B w → Bool)
    (rawImage : let p := (c i).val.pack
      let r := routes deep ht c i
      let row := (c i).val.rows
      let new := row.siteRoutes r S.radius
      tape.Image x (new.site.trans Fin.valEmbedding)
        (fun v => (Subdivision.subdividePrivatePrograms p.layout (r.routes S.radius) row.edge new.edge
          (rows.ports 0) (old i) v).program)) :
    tape.Image x (((A.epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => (A.epoch.installedPrivatePrograms rows c old i v).program) := by
  let run := (A.returned c).run
  let dir := (run.flat i).val.names
  let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows
    (c i).val.dummy S.radius_pos
  have names : HEq dir raw := by
    dsimp only [dir,run]
    rw [(A.returned c).leaves]
    exact (A.input c).names i
  exact tape_at_names (portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) (run.flat i).val.placed
    (run.initialSites i) (c i).val.pack (routes deep ht c i) (S.start_level (offset S start t))
    (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy dir hv
    (A.input c).edgeWidth names (old i) (rows.ports 0) tape x rawImage

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end
