-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ShortenPublicParallelNames
import OAI.Computability.BorderVNP.PackedGridWidthBudget
import OAI.Computability.BorderVNP.ShortenPublicEndpointDense
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.BorderVNP.ShortenDenseFitted
import OAI.Computability.BorderVNP.BranchChart
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.PackedHistoryRectangleRange
import OAI.Computability.BorderVNP.ShortenPublicEndpoint
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM

-- OAI/Computability/BorderVNP/ShortenPublicParallelStage.lean
section

/-!
# Feeding independently compiled successor packs into the next stage

All child outputs are constructed once on the shared input. The merge adds
the rectangle offsets to their endpoint words. Its joined table supplies the
actual fields required by the next round's catalog reader. The stable names
also remain valid for the densely ranked layout used by the interval allocator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog Cover
open PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

universe u
variable {B X : Type*} [Fintype B] [Fintype X] {copies V E w : ℕ}

/-- Compile the parallel child frames and the pointer-offset circuit with one
copy of each child gate list. The semantics preserve every input bit of the
merge, including opaque site data outside the geometric field selection. -/
theorem children_frames (child : Fin copies → Frame X (Raw B V E w w)) :
    ∃ (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
      (out : Frame X (Raw B (copies*V) (copies*E) w w)),
      MergeRows merge ∧ out.size ≤ 2 + (∑ i, (child i).size) + copies*E*600*(w+1)^2 ∧
      ∀ x, out.eval x = merge.eval (fun z => (child z.1).eval x z.2) := by
  obtain ⟨merge,hsize,hread⟩ := merge_frames B copies V E w
  obtain ⟨f,hs,he⟩ := exists_parallelFrames child
  let bank := f.select (fun j : Fin copies × Raw B V E w w => ⟨j.1,j.2⟩)
  refine ⟨merge,merge.subst bank,hread,?_,?_⟩
  · simp only [bank,Frame.subst_size,Frame.select_size]
    omega
  · intro x
    have hbank : bank.eval x = fun z => (child z.1).eval x z.2 := by
      funext j; simp only [bank,Frame.select_eval,he]
    funext j
    rw [Frame.subst_eval,hbank]

variable {D q lev : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} {P : Type} {bits : P → ℕ} {R : Type u}

/-- The next catalog's reader now applies to the actual parallel pack,
without any new assumption on the combined stable pointer or site arrays. -/
theorem reconstruct_children (catalog : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (input : Fin copies → Pack D P bits R) (sites : ∀ i, (input i).layout.Site ↪ Fin V)
    (rows : ∀ i, (input i).layout.Edge ↪ Fin E) (dummy : ∀ i, Fin E → (input i).layout.Site)
    (pos : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1))
    (field : FieldBit (↥S) (Cube D) (lev+1) → B) (mask : ∀ i, (input i).layout.Edge → Bool)
    (x : Fin copies → Raw B V E w w → Bool)
    (child : ∀ i, SegmentReady S (input i).layout (sites i) (rows i) (dummy i) (pos i) field (mask i) (x i))
    (fit : copies*V ≤ 2^w) {merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)}
    (ready : MergeRows merge) {reader : Frame (Raw B (copies*V) (copies*E) w w)
      (Classified B (↥catalog.types) (copies*V) (copies*E) w w)}
    (recovers : Reconstructs.{_,u} catalog enum (Nat.zero_lt_succ lev) field reader)
    (short : ∀ i e, mask i e = true → dist (pos i ((input i).layout.src e)) (pos i ((input i).layout.dst e)) ≤ 2*h) :
    let y := merge.eval (fun z => x z.1 z.2)
    ∃ L : Labels catalog input (positiveMask input pos mask) pos,
      PhysicalReads catalog enum (Nat.zero_lt_succ lev) field input (positiveMask input pos mask)
        pos L (parallelName rows) (reader.eval y) := by
  intro y
  have g := merge_ready input sites rows dummy pos field mask x child fit ready
  exact recovers input pos (fun i => (child i).valid) mask (parallelName sites) (parallelName rows)
    (parallelDummy dummy) y g.names g.payload g.charge short

variable {N : Network D P bits} {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
variable {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
variable {mask : N.Edge → Bool} {x : Raw B V E w w → Bool}

omit [Fintype B] in
/-- Dense allocator order keeps the same public source bits, widths, geometry
and charge bits. A physically occupied edge is still read at its sparse ID. -/
theorem dense_ready (g : SegmentReady S N sites rows dummy pos field mask x) :
    SegmentReady S (denseLayout N rows) sites (densePublicRows N rows) dummy pos field
      (fun i => mask ((denseSlot N rows).symm i)) x := by
  refine ⟨g.valid,represents_denseLayout N sites rows dummy g.names,g.payload,?_,?_⟩
  · intro e
    exact g.charge ((denseSlot N rows).symm e)
  · intro i hi
    exact g.hole i ((densePublicRows_range N rows) ▸ hi)

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryDenseReady.lean
section

/-! # Reading the complete saved cable directory at a normalized physical node

The physical table carries both the segment fields and a separate presence
column. Dense saving preserves the sparse public queries at their exact row
numbers, including the queries for zero-width occupied cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Epoch Catalog StaticRows PublicRelative PublicSegments
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E w : ℕ} {K : Type*} {P Data : Type} {bits : P → ℕ}

/-- The public site and cable addresses and the site reserved for each virtual row. -/
structure Directory (p : PlacedPack D P bits K (Cube D) lev) (V E : ℕ) where
  /-- Injective site names in the prepared rectangle. -/
  sites : p.pack.layout.Site ↪ Fin V
  /-- Injective cable names in the prepared rectangle. -/
  cables : p.pack.layout.Edge ↪ Fin E
  /-- Site used by the dummy loop at each vacant cable slot. -/
  dummy : Fin E → p.pack.layout.Site

namespace Directory

variable {p : PlacedPack D P bits K (Cube D) lev} (a : Directory p V E)
    (S : Finset (HyperbolicHost (Cube D)))
    (field : PublicSegments.FieldBit (↥S) (Cube D) (lev+1) → Data)

/-- The charged geometry and the independently readable presence column of a stored pack. -/
structure Reads (x : Fin E ⊕ Raw Data V E w w → Bool) : Prop where
  /-- Catalog membership, exact site payload, pointers, widths and charge for the next classifier. -/
  geometry : SegmentReady S p.pack.layout a.sites a.cables a.dummy p.site field p.charged (x ∘ Sum.inr)
  /-- Presence is read independently of charge and width. -/
  present : ∀ j, x (.inl j) = true ↔ j ∈ Set.range a.cables

/-- The same physical rows after saving the pack in dense cable order. -/
noncomputable def dense : Directory (p.dense a.cables) V E :=
  ⟨a.sites,PublicEndpoints.densePublicRows p.pack.layout a.cables,a.dummy⟩

/-- Saving the cable order preserves every actual site name. -/
theorem dense_sites : a.dense.sites = a.sites := rfl

/-- The densely saved cable retains precisely its original stable sparse row. -/
theorem dense_cable (z : p.pack.layout.Edge) :
    a.dense.cables (Names.denseSlot p.pack.layout a.cables z) = a.cables z :=
  PublicEndpoints.densePublicRows_slot p.pack.layout a.cables z

/-- On every assignment the ready table continues to describe the densely stored successor. -/
theorem reads_dense {x : Fin E ⊕ Raw Data V E w w → Bool} (h : a.Reads S field x) :
    a.dense.Reads S field x := by
  refine ⟨PublicParallel.dense_ready h.geometry,?_⟩
  intro j
  exact (h.present j).trans (by
    change j ∈ Set.range a.cables ↔ j ∈ Set.range (PublicEndpoints.densePublicRows p.pack.layout a.cables)
    rw [PublicEndpoints.densePublicRows_range])

end Directory

private noncomputable def sewnRows {D m nEdges nSeeds : ℕ} [NeZero D] {K : Type*} [Field K]
    {P A : Type} [Fintype A] {bits : P → ℕ} (e : PaidIdentity K D m) (N : Pack D P bits K)
    (label : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (orient : N.layout.Edge → Bool)
    (hist : CombiningStep.Counts e N label perm) (old : N.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    (CombiningStep.output e N label perm orient (0,false) hist).layout.Edge ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  outputRows e N label perm orient (0,false) hist old seed

namespace Stage

variable {m copies d d' nSeeds nSites : ℕ} [NeZero D] [Field K] {B : Type} [Fintype B]
    {child : Fin copies → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m)

set_option maxHeartbeats 1600000 in
/-- Exact saved directory at a histogram of the densely sorted physical stage.
Its cable rows are the actual old-band, hook, residual and bank candidates of
the successor serializer. -/
noncomputable def directory (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) →
      SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) :
    Directory (s.result e hist) (siteCapacity e nSites nSeeds) (edgeCapacity e s.rowCount nSeeds) :=
  by
    let N := s.input
    let out := CombiningStep.output e N s.label s.perm s.orient (0,false) hist
    let cols : N.layout.Edge ↪ Fin s.rowCount := CutCircuit.denseRows (raw child).layout s.slot
    refine ⟨?_,?_,?_⟩
    · change SiteShape e N _ ↪ Fin _
      exact siteRows e N old seed
    · change out.layout.Edge ↪ Fin _
      exact sewnRows e N s.label s.perm s.orient hist cols seed
    · exact dummy

/-- The old vertices and new bank sites are stored at exactly the row numbers
computed by the public site directory. These names are unaffected by the
subsequent dense cable save. -/
theorem directory_sites (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) → SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) : (s.directory e old seed dummy hist).sites = siteRows e s.input old seed := rfl

/-- Stable numeric cable row, with the actual sorted old cable, cut band,
or seed-template cable used by the native serializer. -/
noncomputable def cableNumber (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (hist : s.Index e) (z : (s.result e hist).pack.layout.Edge) : ℕ :=
  (outputRows e s.input s.label s.perm s.orient (0,false) hist
    (CutCircuit.denseRows (raw child).layout s.slot) seed z).val

/-- The actual saved directory uses the serializer's numeric cable rows. -/
theorem directory_cableNumber (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) → SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) (z : (s.result e hist).pack.layout.Edge) :
    ((s.directory e old seed dummy hist).cables z).val = s.cableNumber e seed hist z := rfl

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNamedState.lean
section

/-! # Canonical physical state of the shared shortening traversal

At a given node the program can examine only the bits stored by its child
frames. The semantic state therefore retains all of those assigned bits, the
actual sparse row names of its pack, and the accompanying local records.
This makes a motion tie depend on the same concrete arrays in the circuit
and in the tensor history, including values in unused payload positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Packing Shortening Shortening.Adaptive Epoch Physical VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

/-- A placed pack, the actual sparse names used to read it, all assigned public
pins, and the per-node metadata needed for its local site computations. -/
structure NamedState (D : ℕ) (P : Type) (bits : P → ℕ) (K : Type*) (lev V E : ℕ)
    (Pins : Type) (Payload : Type*) where
  /-- Actual layout and field tables at this node. -/
  placed : PlacedPack D P bits K (Cube D) lev
  /-- The stable rows, including the site of each padded cable slot. -/
  names : Directory placed V E
  /-- The entire bit assignment emitted by the shared program. -/
  words : Pins → Bool
  /-- Retained local computation and any further site data. -/
  payload : Payload

namespace NamedState

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {lev V E : ℕ → ℕ} {W : ℕ → Type} {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] [∀ j, Fintype (W j)]
    {w : ℕ → ℕ} (e : PaidIdentity K D m)

/-- An arbitrary level of the named public history. -/
abbrev At (j : ℕ) := NamedState D (Port k P j) (width bits k j) K (lev j) (V j) (E j) (W j) (Extra j)

variable {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E)
    (W := W) (Extra := Extra) (k := k) (bits := bits) j → Prop}

/-- Admissible stored rows. An invariant is imposed only on states used in the physical traversal. -/
abbrev Admissible (good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E)
    (W := W) (Extra := Extra) (k := k) (bits := bits) j → Prop) (j : ℕ) := {x // good j x}

variable (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val),
    Stage m (B i) (lev (i.val+1)) (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (hist : (stage i c).Index e),
      Directory ((stage i c).result e hist) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))

/-- Exact input guess assignment of one selected physical histogram. -/
noncomputable def guess (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    Pin (Cube D) B lev e.count w i.val → Bool :=
  (fields (I := Cube D) (B := B) (depth := lev) (e := e) w i).symm
    ((BankCircuit.branches e (stage i c).matched (room i c)).symm hist).val

/-- Evaluate the actual kernel on the child pin assignments, and save the resulting
array together with the physical network and sparse names on that histogram. -/
noncomputable def save (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    At (D := D) (K := K) (lev := lev) (V := V) (E := E) (W := W) (Extra := Extra)
      (k := k) (bits := bits) (i.val+1) :=
  let d := names i c hist
  let x := Sum.elim (fun p : Fin k × W i.val => (c p.1).val.words p.2) (guess e stage room i c hist)
  ⟨((stage i c).result e hist).dense d.cables,d.dense,(kernel i.val i.isLt).eval x ∘ Sum.inl,extra i c hist⟩

/-- The saved pin array is the actual output of this kernel evaluation at the child
arrays and histogram bits. A consumer may read any of its indices, including padding. -/
theorem save_words (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    (save e stage room kernel names extra i c hist).words =
      (kernel i.val i.isLt).eval (Sum.elim (fun p : Fin k × W i.val => (c p.1).val.words p.2)
        (guess e stage room i c hist)) ∘ Sum.inl := rfl

/-- The saved site injection is exactly the site injection computed on this branch. -/
theorem save_sites (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    (save e stage room kernel names extra i c hist).names.sites = (names i c hist).sites := rfl

variable (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

/-- The admissible normalized program that advances the same assigned words as the circuit.
Its sole closure requirement concerns the exact output just computed at this histogram. -/
noncomputable def program : Normalized.Program (B := B) e
    (fun n (x : Admissible good n) => x.val.placed) where
  stage := stage
  advance i c q := ⟨save e stage room kernel names extra i c q,closed i c q⟩
  sound i c q :=
    let s := (stage i c).result e q
    let d := names i c q
    ⟨s.dense_tensor d.cables,s.dense_length d.cables,s.dense_concentration d.cables⟩

/-- Every actual physical histogram of the named program fits the supplied word widths. -/
theorem fits : (program e stage room kernel names extra closed).Fits w := room

/-- Equality to the actual stored pin vector enforces every payload bit,
including the unspecified entries of the sparse mathematical row relation. -/
def represents : Represents (Admissible good) W := fun _ y x => y = x.val.words

/-- Once the actual occupied reconstruction kernel checks the profile counts on these
named admissible inputs, its successor semantics on the full assigned state is exact by
construction. In particular this does not require deterministic motion selection on any
other representative of the same physical pack. -/
theorem correct (guards : ∀ (i : Fin b) (c : Fin k → Admissible good i.val)
    (g : Pin (Cube D) B lev e.count w i.val → Bool),
    ((kernel i.val i.isLt).eval (Sum.elim (fun p : Fin k × W i.val => (c p.1).val.words p.2) g) (.inr ()) = true
      ↔ BankCircuit.Accepted e (stage i c).matched (fields (e := e) w i g))) :
    let F := program e stage room kernel names extra closed
    LocalCorrect (F.codec (fits e stage room kernel names extra closed)) (represents (good := good)) kernel := by
  let F := program e stage room kernel names extra closed
  let hF : F.Fits w := room
  constructor
  · intro j hj c y g hy
    have he : y = fun a => (c a).val.words := funext hy
    subst y
    exact (guards ⟨j,hj⟩ c g).trans (F.word_image hF ⟨j,hj⟩ c g).symm
  · intro j hj c y g q hy hq
    have he : y = fun a => (c a).val.words := funext hy
    subst y
    subst g
    rfl

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalRowStages.lean
section

/-! # Original site numbers in the actual old-row and seed-row rectangles

The stable serializer numbers children in disjoint rectangles, appends the
paid seed template, and retains the same site rows on a dense cable save.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing CellEntries PublicParallel StaticRows
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Numeric site rows follow the physical renumbering on save. -/
def carry {N M : Network D P bits} (s : Storage N M) {n : ℕ} (row : N.Site ↪ Fin n) :
    M.Site ↪ Fin n := s.site.symm.toEmbedding.trans row

/-- The saved address of any external port is its actual prior site row. -/
theorem carry_attach {N M : Network D P bits} (s : Storage N M) {n : ℕ} (row : N.Site ↪ Fin n) (p : P) :
    carry s row (M.attach p) = row (N.attach p) := by
  change row (s.site.symm (M.attach p)) = _
  rw [s.attach,s.site.symm_apply_apply]

variable {m k b : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m)

/-- Public site-row capacities at every inner step of one physical epoch. -/
noncomputable def capacities (k base : ℕ) (seeds : ℕ → ℕ) : ℕ → ℕ
  | 0 => base
  | n+1 => siteCapacity e (k*capacities k base seeds n) (seeds n)

variable {I : Type} [Fintype I] {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (base : ℕ) (seeds : ℕ → ℕ)
    (seed : ∀ i : Fin b, ((I → Deck (depth (i.val+1)+1)) × B i) ↪ Fin (seeds i.val))

/-- Replay the actual ordinary combining step's site directory at every
physical histogram, starting from its true child row embeddings. -/
noncomputable def placed (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) :
    Step F.system (fun n a => (view n a).pack.layout) (capacities e k base seeds)
      (fun n j => j.val * capacities e k base seeds n) where
  emit n hn c ids q :=
    carry (save ⟨n,hn⟩ c q) (siteRows e (parallelPacks fun j => (view n (c j)).pack)
      (parallelName ids) (seed ⟨n,hn⟩))
  atPort n hn c ids q j p := by
    refine (congrArg Fin.val (carry_attach (save ⟨n,hn⟩ c q) _ (j,p))).trans ?_
    change (ids j ((view n (c j)).pack.layout.attach p)).val + capacities e k base seeds n*j.val =
      j.val*capacities e k base seeds n + (ids j ((view n (c j)).pack.layout.attach p)).val
    ac_rfl

/-- Replay the public stable row operations of a normalized stage, using
the true dense input before appending the fixed seed site rectangle. -/
noncomputable def normalized (F : PackedHistoryCircuit.Normalized.Program (B := B) e view)
    (save : DenseReplay.Saved F) :
    Step F.system (fun n a => (view n a).pack.layout) (capacities e k base seeds)
      (fun n j => j.val * capacities e k base seeds n) where
  emit n hn c ids q :=
    carry (save ⟨n,hn⟩ c q) (siteRows e (F.stage ⟨n,hn⟩ c).input
      (parallelName ids) (seed ⟨n,hn⟩))
  atPort n hn c ids q j p := by
    refine (congrArg Fin.val (carry_attach (save ⟨n,hn⟩ c q) _ (j,p))).trans ?_
    change (ids j ((view n (c j)).pack.layout.attach p)).val + capacities e k base seeds n*j.val =
      j.val*capacities e k base seeds n + (ids j ((view n (c j)).pack.layout.attach p)).val
    ac_rfl

section Directory

open PackedHistoryCircuit.Normalized

variable {d d' s ne : ℕ} {Bin : Type} [Fintype Bin] {child : Fin k → PlacedPack D P bits K (Epoch.Cube D) d}
    (stage : Stage m Bin d' child) (ids : ∀ j, (child j).pack.layout.Site ↪ Fin s)
    (seedID : ((Epoch.Cube D → Deck (d'+1)) × Bin) ↪ Fin ne)
    (dummy : Fin (edgeCapacity e stage.rowCount ne) → SiteShape e stage.input ((Epoch.Cube D → Deck (d'+1)) × Bin))

/-- These are definitionally the site IDs produced by the public sparse
directory and preserved by its next dense save. -/
theorem directory_rows (q : stage.Index e) :
    (stage.directory e (parallelName ids) seedID dummy q).dense.sites =
      siteRows e stage.input (parallelName ids) seedID := rfl

end Directory

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalRowExecution.lean
section

/-! # Sparse row transport through a real site epoch

The initial equality subdivision, every selected shortening histogram and
the final flattening carry the exact rows of the padded public serializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Epoch Epoch.Round CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ} {s : Shape}

/-- Change only the recorded presentation of an identical layout. -/
def sameRows {N M : Network D P bits} (h : N = M) (old : Rows s N) : Rows s M := h ▸ old

/-- The row of every external attachment agrees across this identity. -/
theorem sameRows_attach {N M : Network D P bits} (h : N = M) (old : Rows s N) (p : P) :
    (sameRows h old).site (M.attach p) = old.site (N.attach p) := by subst M; rfl

variable {m rounds k : ℕ} [NeZero D] {E : Type} [Field E] [Fintype P] {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

/-- Install the actual sparse rows at the machine's starting states after
reserving the full equality-subdivision stripe for each original cable. -/
noncomputable def installedRows (i : Fin (k^rounds)) (old : Rows s (input i).layout) :
    Rows (s.subdivide ⌈L/h⌉₊) (run.flat i).val.pack.layout := by
  let a := run.initialSites i
  let original := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  let subdivided := original.siteRoutes a.routes h
  exact sameRows (congrArg (fun p => p.pack.layout) a.realizes.symm) subdivided

/-- Even an original tile with many attached port bits keeps its same public
site number through the true equality subdivision. -/
theorem installedRows_attach (i : Fin (k^rounds)) (old : Rows s (input i).layout) (p : P) :
    ((installedRows run i old).site ((run.flat i).val.pack.layout.attach p)).val =
      (old.site ((input i).layout.attach p)).val := by
  let a := run.initialSites i
  let original := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  let sub := original.siteRoutes a.routes h
  refine (congrArg Fin.val (sameRows_attach (congrArg (fun p => p.pack.layout) a.realizes.symm) sub p)).trans ?_
  exact congrArg Fin.val (sameRows_attach (congrArg Pack.layout (run.originalPack i).symm) old p)

section ProgramRows

variable {b : ℕ} {I : Type} [Fintype I] {State : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, State n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}
    (F : Adaptive.Program (B := B) e view)
    (stored : ∀ i c q, (view (i.val+1) (F.advance i c q)).pack.layout = ((F.step i c).result e q).pack.layout)
    (base : Shape) (seeds : ℕ → ℕ)
    (seed : ∀ i : Fin b, ((I → Deck (depth (i.val+1)+1)) × B i) ↪ Fin (seeds i.val))

/-- Generate both row arrays by the real parallel and sewn operations at
each attained histogram. These include the old-band, hook and bank edge IDs. -/
noncomputable def executedRows :
    (n : ℕ) → (hn : n ≤ b) → (flat : Fin (k^n) → State 0) →
    (∀ i, Rows base (view 0 (flat i)).pack.layout) →
    (q : (F.system.histories n hn (leavesEquiv k (State 0) n flat)).Index) →
    Rows (combineRows e k seeds base n) (view n (state F.system n hn (leavesEquiv k (State 0) n flat) q)).pack.layout
  | 0, _, _, bottom, _ => bottom 0
  | n+1, hn, flat, bottom, q => by
    let hl := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,hl⟩
    let f := fun j : Fin k => fun x => flat (copyIndex k n (j,x))
    let c := fun j : Fin k => state F.system n hl.le (leavesEquiv k (State 0) n (f j)) (q.1 j)
    let old := Rows.parallel (p := fun j => (view n (c j)).pack)
      (fun j => executedRows n hl.le (f j) (fun x => bottom (copyIndex k n (j,x))) (q.1 j))
    let node := F.step i c
    let out := Rows.sew e _ node.bin node.perm node.positive q.2 (0,false) old (seed i)
    exact sameRows (stored i c q.2).symm out

omit [Fintype P] in
/-- The original port's row in these specific directories is a function only
of its fixed bottom row, the flat leaf ordinal and the public capacities. -/
theorem executedRows_attach (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → State 0)
    (bottom : ∀ i, Rows base (view 0 (flat i)).pack.layout)
    (q : (F.system.histories n hn (leavesEquiv k (State 0) n flat)).Index) (p : Port k P n) :
    let z := portEquiv k P n p
    ((executedRows F stored base seeds seed n hn flat bottom q).site
      ((view n (state F.system n hn (leavesEquiv k (State 0) n flat) q)).pack.layout.attach p)).val =
      flatOffset (fun level j => j.val*(combineRows e k seeds base level).sites) n z.1 +
        ((bottom z.1).site ((view 0 (flat z.1)).pack.layout.attach z.2)).val := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rcases p with ⟨j,p⟩
    let hl := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,hl⟩
    let f := fun u : Fin k => fun x => flat (copyIndex k n (u,x))
    let c := fun u : Fin k => state F.system n hl.le (leavesEquiv k (State 0) n (f u)) (q.1 u)
    let child := fun u : Fin k => executedRows F stored base seeds seed n hl.le (f u)
      (fun x => bottom (copyIndex k n (u,x))) (q.1 u)
    let old := Rows.parallel (p := fun u => (view n (c u)).pack) child
    let node := F.step i c
    let out := Rows.sew e _ node.bin node.perm node.positive q.2 (0,false) old (seed i)
    refine (congrArg Fin.val (sameRows_attach (stored i c q.2).symm out (j,p))).trans ?_
    let rows := (combineRows e k seeds base n).sites
    change ((child j).site ((view n (c j)).pack.layout.attach p)).val + rows*j.val = _
    rw [portEquiv_succ,flatOffset_succ]
    have hc := ih hl.le (f j) (fun x => bottom (copyIndex k n (j,x))) (q.1 j) p
    change ((child j).site ((view n (c j)).pack.layout.attach p)).val = _ at hc
    rw [hc]
    ac_rfl

end ProgramRows
end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEnrichedStages.lean
section

/-!
# Installing selected physical stages on enriched public states

An admissible state may retain its full public words and sparse directories.
The geometric view of those states suffices to install the prescribed
selection. A receipt from a particular Boolean kernel supplies the same
properties for that kernel's own stage, without selecting the placement again.
Every attained histogram remains in the next source catalog after dense saving.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Cover.Frame Epoch Hecke Shortening Shortening.Adaptive Shortening.Framed Packing Catalog Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m b k d old : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

namespace SourceTemplate

/-- Quantitative and geometric consequences of the very receipt returned by
the node. Eliminating the scheduled depth equality preserves the input rows,
the particular stage and all of its successor histograms. -/
theorem receiptAt_spec (src : SourceTemplate e h H ν S) {he : old = d+2*src.word}
    {child : Fin k → PlacedPack D P bits K (Cube D) old} {hk : 0 < k}
    {sel : src.SelectionAt he child hk} {dir : CableSlots (raw child)} {s : Stage m src.bins.Bin d child}
    (receipt : src.ReceiptAt he child hk sel dir s) :
    s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
    Nonempty (Stage.Measurements s hk H ν src.mean src.motion) ∧ s.RecordFactor e src.record ∧
    ∀ q : s.Index e, PlacedAt (src.bins.successorSites src.word e) h (s.result e q) := by
  subst old
  obtain ⟨r⟩ := receipt
  exact ⟨by rw [r.trace.realizes]; rfl,fun x => by rw [r.trace.realizes]; rfl,
    ⟨r.measure⟩,r.records,r.closure⟩

end SourceTemplate

namespace SourcePath

variable (p : SourcePath b e h H ν) (last high : ℕ) {A : ℕ → Type*}
    (view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K (Cube D) (p.asPath.depth last high j))
    (hk : 0 < k)

/-- Consequences for the same stage computed on an enriched child tuple.
The destination names may be those chosen by the serializer on each branch. -/
structure InstalledStage (i : Fin b) (c : Fin k → A i.val)
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : CableSlots (raw fun j => view i.val (c j)))
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j))) : Prop where
  /-- Literal selection, input cable names, placement and estimates. -/
  receipt : (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk sel dir s
  /-- The public input rectangle has the prescribed size. -/
  capacity : s.rowCount = dir.rows
  /-- The input row of every occupied cable is preserved. -/
  slots : ∀ x, (s.slot x).val = (dir.number x).val
  /-- Measured shortening on the actual selected step. -/
  measure : Nonempty (Stage.Measurements s hk H ν (p.pattern i).mean (p.pattern i).motion)
  /-- Local record growth on each attainable histogram. -/
  records : s.RecordFactor e (p.pattern i).record
  /-- The actual dense cable order stays in the successor catalog. -/
  saved : ∀ (q : s.Index e) (rows : ℕ) (slot : (s.result e q).pack.layout.Edge ↪ Fin rows),
    PlacedAt (p.catalog (i.val+1)) h ((s.result e q).dense slot)

/-- Recover every geometric stage property directly from a supplied physical
receipt. The stage can be the particular one produced by the named kernel. -/
theorem installed_of_receipt (i : Fin b) (c : Fin k → A i.val)
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : CableSlots (raw fun j => view i.val (c j)))
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j)))
    (r : (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk sel dir s) :
    p.InstalledStage last high view hk i c sel dir s := by
  obtain ⟨capacity,slots,measure,records,closed⟩ := (p.pattern i).receiptAt_spec r
  refine ⟨r,capacity,slots,measure,records,?_⟩
  intro q rows slot
  rw [p.next i]
  exact placedAt_dense _ (closed q) slot

/-- Install prescribed circuit selections and original cable slots for every
tuple of enriched admissible states of the finite source schedule. -/
theorem enrichedStages
    (floors : ∀ i : Fin b, (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1))
    (ready : ∀ (i : Fin b) (c : A i.val), PlacedAt (p.catalog i.val) h (view i.val c))
    (sel : ∀ (i : Fin b) (c : Fin k → A i.val),
      (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : ∀ (i : Fin b) (c : Fin k → A i.val), CableSlots (raw fun j => view i.val (c j))) :
    ∃ stage : ∀ (i : Fin b) (c : Fin k → A i.val),
        Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j)),
      ∀ i c, p.InstalledStage last high view hk i c (sel i c) (dir i c) (stage i c) := by
  have run (i : Fin b) (c : Fin k → A i.val) : ∃ s, p.InstalledStage last high view hk i c (sel i c) (dir i c) s := by
    obtain ⟨s,_,_,_,⟨r,_⟩,_⟩ := (p.pattern i).installAt (p.stepDepth last high i) (floors i) hk
      (fun j => view i.val (c j)) (fun j => ready i (c j)) (sel i c) (dir i c)
    exact ⟨s,p.installed_of_receipt last high view hk i c (sel i c) (dir i c) s r⟩
  choose stage receipt using run
  exact ⟨stage,receipt⟩

end SourcePath

namespace NamedState

variable {lev V E w : ℕ → ℕ} {W : ℕ → Type} [∀ j, Fintype (W j)] {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)]
    {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E) (W := W)
      (Extra := Extra) (k := k) (bits := bits) j → Prop}
    (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val), Stage m (B i) (lev (i.val+1))
      (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (q : (stage i c).Index e), Directory ((stage i c).result e q) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))
    (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

/-- The sparse destination cables used by the actual named save satisfy the
full directory contract for enriched execution and physical record replay. -/
noncomputable def savedDirectory : (program e stage room kernel names extra closed).SaveNames where
  capacity := fun i _ _ => E (i.val+1)
  number := fun i c q => (names i c q).cables
  stored := fun _ _ _ => rfl

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEnrichedRecordClosure.lean
section

/-!
# Per-tile record bounds for named dense saves

The installed histogram determines the prior and payload fields of its
successor before any program-wide traversal is chosen. Sorting the result
under the actual destination cable names preserves these fields and their
charges on each tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Packing
open scoped Classical BorderVNP.Epoch.Cube

namespace Stage

variable {D m k d d' V E C : ℕ} [NeZero D] {K : Type*} [Field K]
    {B P : Type} [Fintype B] [Fintype P] {bits : P → ℕ}
    {child : Fin k → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m) (hist : s.Index e) (dir : Directory (s.result e hist) V E)

/-- The record fields actually sewn from the children and saved under the
selected destination cable directory. -/
noncomputable def namedSaveFields (data : ∀ i, RecordData (child i).pack.layout) :
    RecordData ((s.result e hist).dense dir.cables).pack.layout where
  prior := s.resultPrior e hist (fun i => (data i).prior)
  payload := s.resultPayload e hist (fun i => (data i).payload)

/-- Both record modes preserve the stage's factor under its named dense save.
The bound holds for the specific sewn fields, including every retained prior
record and private payload charged by the selected histogram. -/
theorem namedSaveFields_within (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ)
    (data : ∀ i, RecordData (child i).pack.layout) (old : ∀ i, RecordsWithin (child i) (data i) ex T) :
    RecordsWithin ((s.result e hist).dense dir.cables) (s.namedSaveFields e hist dir data) ex (C*k*T) := by
  let out := s.result e hist
  let prior := s.resultPrior e hist (fun i => (data i).prior)
  let payload := s.resultPayload e hist (fun i => (data i).payload)
  have bounded := cert hist ex (fun i => (data i).prior) (fun i => (data i).payload) (T-1) (fun i t => by
    have ht := old i t
    change localRecords (child i).pack.layout ex _ _ (fun v => productAddress d ((child i).site v) = t) ≤ T-1
    omega)
  have hc : C*k*(1+(T-1)) = C*k*T := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have ht := old ⟨0,hk⟩ 1
      have : 1+(T-1) = T := by omega
      rw [this]
  intro t
  let test (v : out.pack.layout.Site) := productAddress d' (out.site v) = t
  have he := Names.localRecords_denseLayout out.pack.layout dir.cables ex prior payload test
  exact (congrArg (1+·) he).le.trans ((bounded t).trans_eq hc)

/-- Existence form of the local record invariant for arbitrary admissible
children and the literal destination directory selected at this histogram. -/
theorem namedSave_records (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ)
    (old : ∀ i, ∃ data, RecordsWithin (child i) data ex T) :
    ∃ data, RecordsWithin ((s.result e hist).dense dir.cables) data ex (C*k*T) := by
  choose data within using old
  exact ⟨_,s.namedSaveFields_within e hist dir cert ex T data within⟩

end Stage

/-- Expanded records over the true product tiles pay for every occupied cable
bit. This bound applies also to uncharged and zero-width cables. -/
theorem widths_of_recordsWithin {D lev cap : ℕ} {P I : Type} [Fintype P] [Fintype I]
    {bits : P → ℕ} {K : Type*} (p : PlacedPack D P bits K I lev) (data : RecordData p.pack.layout)
    (within : RecordsWithin p data true cap) :
    (∑ c, p.pack.layout.width c) ≤ Fintype.card (I → Deck (lev+1))*cap :=
  PublicCapacity.totalWidth_le_records p.pack.layout (fun v => productAddress lev (p.site v))
    data.prior data.payload cap fun t => (Nat.le_add_left _ 1).trans (within t)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalRowDenseEpoch.lean
section

/-! # Physical sparse row arrays on the sorted site factory's exact histograms -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Epoch Epoch.Round CellEntries PublicCapacity
open PackedHistoryCircuit
open scoped Classical BorderVNP.Epoch.Cube

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {M : Normalized.SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : Normalized.SiteExecution S M input route)

omit [NeZero D] in
/-- The capacity of the site-only lookup is exactly the site component of
the public recurrence that also reserves the cable bands. -/
theorem capacities_eq (fan : ℕ) (seeds : ℕ → ℕ) (base : Shape) (n : ℕ) :
    capacities e fan base.sites seeds n = (combineRows e fan seeds base n).sites := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change StaticRows.siteCapacity e (fan*capacities e fan base.sites seeds n) (seeds n) =
      StaticRows.siteCapacity e (fan*(combineRows e fan seeds base n).sites) (seeds n)
    rw [ih]

variable {s : Shape}

/-- Actual rows of an installed leaf, including the equality sites inserted
by the dense site schedule's initial routes. -/
noncomputable def denseInstalledRows (i : Fin (S.fanIn^S.rounds)) (old : Rows s (input i).layout) :
    Rows (s.subdivide ⌈S.budget/S.radius⌉₊) (run.flat i).val.pack.layout := by
  let a := run.initialSites i
  let orig := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  exact sameRows (congrArg (fun p => p.pack.layout) a.realizes.symm) (orig.siteRoutes a.routes S.radius)

/-- Initial subdivision in the actual dense execution keeps an original
attachment's integer row. -/
theorem denseInstalledRows_attach (i : Fin (S.fanIn^S.rounds)) (old : Rows s (input i).layout) (p : P) :
    ((denseInstalledRows run i old).site ((run.flat i).val.pack.layout.attach p)).val =
      (old.site ((input i).layout.attach p)).val := by
  let a := run.initialSites i
  let orig := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  let sub := orig.siteRoutes a.routes S.radius
  refine (congrArg Fin.val (sameRows_attach (congrArg (fun p => p.pack.layout) a.realizes.symm) sub p)).trans ?_
  exact congrArg Fin.val (sameRows_attach (congrArg Pack.layout (run.originalPack i).symm) old p)

variable (base : Shape) (seeds : ℕ → ℕ)
    (seed : ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level d (i.val+1)+1)) × (S.source.asPath.pattern i).Bin) ↪ Fin (seeds i.val))

/-- The stable sparse edge IDs through both physical sorts of a normalized
stage. Old-band, hook and seed edges use the actual sorted allocator. -/
noncomputable def denseEdges :
    (n : ℕ) → (hn : n ≤ S.rounds) → (flat : Fin (S.fanIn^n) → S.State d P bits 0) →
    (∀ i, (flat i).val.pack.layout.Edge ↪ Fin base.edges) →
    (q : (M.F.system.histories n hn (leavesEquiv S.fanIn _ n flat)).Index) →
    (state M.F.system n hn (leavesEquiv S.fanIn _ n flat) q).val.pack.layout.Edge ↪
      Fin (combineRows e S.fanIn seeds base n).edges
  | 0, _, _, rows, _ => rows 0
  | n+1, hn, flat, rows, q => by
    let hl := Nat.lt_of_succ_le hn
    let i : Fin S.rounds := ⟨n,hl⟩
    let f := fun j : Fin S.fanIn => fun x => flat (copyIndex S.fanIn n (j,x))
    let c := fun j : Fin S.fanIn => state M.F.system n hl.le (leavesEquiv S.fanIn _ n (f j)) (q.1 j)
    let st := M.F.stage i c
    let old := PublicParallel.parallelName
      (fun j => denseEdges n hl.le (f j) (fun x => rows (copyIndex S.fanIn n (j,x))) (q.1 j))
    let actual := (Names.denseSlot (Normalized.raw fun j => (c j).val).layout st.slot).symm.toEmbedding.trans old
    let out := StaticRows.outputRows e st.input st.label st.perm st.orient (0,false) q.2 actual (seed i)
    let after := (M.after i c st q.2).number
    change (M.F.advance i c q.2).val.pack.layout.Edge ↪ _
    rw [M.stored i c q.2]
    exact (Names.denseSlot (st.result e q.2).pack.layout after).symm.toEmbedding.trans out

/-- The public site's exact row and the true cable's stable sparse ID at
every terminal histogram of the normalized site epoch. -/
noncomputable def denseEpochDirectory (rows : ∀ i, Rows base (input i).layout) (q : Fin run.expansion.terms) :
    Rows (combineRows e S.fanIn seeds (base.subdivide ⌈S.budget/S.radius⌉₊) S.rounds)
      (run.expansion.pack q).layout := by
  let sub := base.subdivide ⌈S.budget/S.radius⌉₊
  let initial := fun i => denseInstalledRows run i (rows i)
  let step := normalized e sub.sites seeds seed M.F (DenseSiteReplay.storage M)
  exact ⟨(historyRows step S.rounds le_rfl run.flat (fun i => (initial i).site) (run.enum q)).trans
    (finCongr (capacities_eq (e := e) S.fanIn seeds sub S.rounds)).toEmbedding,
    denseEdges (M := M) sub seeds seed S.rounds le_rfl run.flat (fun i => (initial i).edge) (run.enum q)⟩

/-- Every public port in the attained sorted epoch is at the original row
plus the predetermined offsets of its row-major leaf digits. -/
theorem denseEpochDirectory_attach (rows : ∀ i, Rows base (input i).layout) (q : Fin run.expansion.terms)
    (u : Fin (S.fanIn^S.rounds)) (p : P) :
    ((denseEpochDirectory run base seeds seed rows q).site ((run.expansion.pack q).layout.attach (u,p))).val =
      flatOffset (fun level j => j.val * capacities e S.fanIn
        (base.subdivide ⌈S.budget/S.radius⌉₊).sites seeds level) S.rounds u +
        ((rows u).site ((input u).layout.attach p)).val := by
  let sub := base.subdivide ⌈S.budget/S.radius⌉₊
  let initial := fun i => denseInstalledRows run i (rows i)
  let step := normalized e sub.sites seeds seed M.F (DenseSiteReplay.storage M)
  exact (flat_attach step S.rounds le_rfl run.flat (fun i => (initial i).site) (run.enum q) u p).trans
    (congrArg (_ + ·) (denseInstalledRows_attach run u (rows u) p))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalRowOuter.lean
section

/-! # Fixed numeric host lookup through all outer sorted site epochs

The row allocated to an original public port is computed from the initial
site row and the leaf digits in each epoch's padded schedule. The complete
site and cable directories use the measured dense factory's own branch index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Epoch Epoch.Round CellEntries PublicCapacity
open PackedHistoryCircuit
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Actual seed rectangle size for a given outer level and inner round. -/
noncomputable def seedCount (start t n : ℕ) :=
  if hi : n < S.rounds then
    Fintype.card ((Cube D → Deck (S.level (start-S.drop*(t+1)-1) (n+1)+1)) ×
      (S.source.asPath.pattern ⟨n,hi⟩).Bin)
  else 0

/-- The seed names are fixed before the profile, in the full public rectangle. -/
noncomputable def seedNumber (start t : ℕ) (i : Fin S.rounds) :
    ((Cube D → Deck (S.level (start-S.drop*(t+1)-1) (i.val+1)+1)) ×
      (S.source.asPath.pattern i).Bin) ↪ Fin (seedCount S start t i.val) :=
  (Fintype.equivFin _).toEmbedding.trans (finCongr (by simp only [seedCount,dite_eq_left i.isLt])).toEmbedding

/-- The scheduled padded site and cable dimensions at an outer boundary. -/
noncomputable abbrev outerShape (start : ℕ) (initial : Shape) :=
  epochRows e S.fanIn S.rounds ⌈S.budget/S.radius⌉₊ (seedCount S start) initial

/-- Fixed child offset of a given outer epoch, computed from the inner child
digits and the same public row capacities used by the dense program. -/
noncomputable def outerOffset (start : ℕ) (initial : Shape) (t : ℕ) (u : Fin (S.fanIn^S.rounds)) :=
  let base := (outerShape S start initial t).subdivide ⌈S.budget/S.radius⌉₊
  flatOffset (fun j (i : Fin S.fanIn) => i.val*capacities e S.fanIn base.sites (seedCount S start t) j) S.rounds u

variable {S} (program : Factory.Dense.Programs S) {start T : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (initial : Shape)

/-- The actual rows produced by one physical sorted epoch, together with its
numeric lookup for every supplied original port. -/
noncomputable def stageRows {t : ℕ} (ht : t < T)
    (c : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t)
    (rows : ∀ j, Rows (outerShape S start initial t) (c j).pack.layout) :
    ∀ q : ((Factory.ofDenseSchedule program).epoch deep t c).Index,
      {s : Rows (outerShape S start initial (t+1))
          (((Factory.ofDenseSchedule program).epoch deep t c).term q).pack.layout //
        ∀ i p, (s.site ((((Factory.ofDenseSchedule program).epoch deep t c).term q).pack.layout.attach (i,p))).val =
          outerOffset S start initial t i + ((rows i).site ((c i).pack.layout.attach p)).val} := by
  unfold Factory.epoch
  rw [dite_eq_left ht]
  intro q
  let run := DenseTerminal.execution program deep ht c
  exact ⟨denseEpochDirectory run _ (seedCount S start t) (seedNumber S start t) rows q,
    denseEpochDirectory_attach run _ (seedCount S start t) (seedNumber S start t) rows q⟩

variable (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (rows : Rows initial bottom.pack.layout)

/-- Replay all selected sparse row embeddings along the actual outer history. -/
noncomputable def outerDirectory :
    (n : ℕ) → n ≤ T → (q : ((Factory.ofDenseSchedule program).histories deep bottom n).Index) →
    Rows (outerShape S start initial n) (((Factory.ofDenseSchedule program).histories deep bottom n).term q).pack.layout
  | 0, _, _ => rows
  | n+1, hn, q =>
    (stageRows program deep initial (Nat.lt_of_succ_le hn)
      (fun j => ((Factory.ofDenseSchedule program).histories deep bottom n).term (q.1 j))
      (fun j => outerDirectory n (Nat.le_of_succ_le hn) (q.1 j)) q.2).val

/-- Arithmetic evaluation of the original port row in the true attained
terminal directory. All quantities on the right precede the history index. -/
theorem outerDirectory_attach (n : ℕ) (hn : n ≤ T)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom n).Index)
    (p : Port (Factory.ofDenseSchedule program).fan P n) :
    let F := Factory.ofDenseSchedule program
    let z := portEquiv F.fan P n p
    ((outerDirectory program deep initial bottom rows n hn q).site
      (((F.histories deep bottom n).term q).pack.layout.attach p)).val =
      flatOffset (outerOffset S start initial) n z.1 + (rows.site (bottom.pack.layout.attach z.2)).val := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rcases p with ⟨i,p⟩
    let F := Factory.ofDenseSchedule program
    let H := F.histories deep bottom n
    let hl := Nat.lt_of_succ_le hn
    let c := fun j : Fin F.fan => H.term (q.1 j)
    let old := fun j : Fin F.fan => outerDirectory program deep initial bottom rows n hl.le (q.1 j)
    have he := (stageRows program deep initial hl c old q.2).property i p
    have hi := ih hl.le (q.1 i) p
    dsimp only at hi ⊢
    refine he.trans ((congrArg (outerOffset S start initial n i + ·) hi).trans ?_)
    let z := portEquiv F.fan P n p
    let f := outerOffset S start initial
    let leaf := (rows.site (bottom.pack.layout.attach z.2)).val
    change f n i + (flatOffset f n z.1 + leaf) = flatOffset f (n+1) (copyIndex F.fan n (i,z.1)) + leaf
    exact (Nat.add_assoc ..).symm.trans (congrArg (· + leaf) (flatOffset_succ f n i z.1).symm)

/-- The numeric ID of the retained original attachment can be computed
without reading a history bit. The left side follows the true compressed
host map and the real sparse row table for that history. -/
theorem retained_name (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin ((Factory.ofDenseSchedule program).fan^T)) (p : P) :
    let host := denseOuterHosts program deep bottom q
    ((outerDirectory program deep initial bottom rows T le_rfl q).site (host.site ⟨u,bottom.pack.layout.attach p⟩)).val =
      flatOffset (outerOffset S start initial) T u + (rows.site (bottom.pack.layout.attach p)).val := by
  let F := Factory.ofDenseSchedule program
  let lookup (z : Fin (F.fan^T) × P) :=
    flatOffset (outerOffset S start initial) T z.1 + (rows.site (bottom.pack.layout.attach z.2)).val
  let host := denseOuterHosts program deep bottom q
  let dir := outerDirectory program deep initial bottom rows T le_rfl q
  exact (congrArg (fun v => (dir.site v).val) (host.attach (u,p)).symm).trans
    ((outerDirectory_attach program deep initial bottom rows T le_rfl q ((portEquiv F.fan P T).symm (u,p))).trans
      (congrArg lookup ((portEquiv F.fan P T).apply_symm_apply (u,p))))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNamedEndpointTransport.lean
section

/-! # Recovering the pre-save endpoints from the real node output

The stable sparse cable name travels with each cable through the second
dense sort. The saved pointer and width words therefore describe the
original combining step as well as its stored presentation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

/-- Select the endpoint and metadata pins of a physical field table from a
common source that also exposes the old operands and histogram. -/
def Fields.mapPins {s e p c d k w : ℕ} {σ τ : Type*} (F : Fields s e p c d k w σ) (select : σ → τ) :
    Fields s e p c d k w τ where
  sites := F.sites
  cells := F.cells
  owner i := select ∘ F.owner i
  ptr i := select ∘ F.ptr i
  edgeWidth i := select ∘ F.edgeWidth i
  auxWidth i := select ∘ F.auxWidth i
  portWidth i := select ∘ F.portWidth i

/-- Change only the types of the scheduled site and cable rectangles. -/
def Fields.castRect {V E np C d k w V' E' : ℕ} {σ : Type*}
    (f : Fields V E np C d k w σ) (hv : V = V') (he : E = E') : Fields V' E' np C d k w σ := by
  subst V'; subst E'
  exact f

/-- Scheduled rectangle transport preserves the numeric site key at every
row, including the unused site rows. -/
theorem Fields.castRect_site {V E np C d k w V' E' : ℕ} {σ : Type*}
    (f : Fields V E np C d k w σ) (hv : V = V') (he : E = E') (i : Fin V') :
    ((f.castRect hv he).sites i).val = (f.sites (Fin.cast hv.symm i)).val := by
  subst V'; subst E'; rfl

end Packing.CellAddressCircuit

namespace Packing.Inherited.Views

open Crossing Shortening Shortening.PublicEndpoints Cover Epoch PackedHistoryCircuit.Normalized CellAddressCircuit ParseBatchSort
open scoped Classical BorderVNP.Epoch.Cube

variable {D V E np C d k w lev : ℕ} {P K σ : Type} {bits : P → ℕ}
variable (p saved : PlacedPack D P bits K (Cube D) lev) (dir : Directory p V E) (names : Directory saved V E)
variable (F : Fields V E np C d k w σ) (port : P ↪ Fin np)

/-- Reading the selected public operands in a combined frame gives the same
endpoint receipt on the combined input assignment. -/
theorem EndpointData.mapPins {N : Network D P bits} {v : N.Site ↪ Fin V} {a : N.Edge ↪ Fin E}
    {τ : Type*} {x : σ → Bool} (select : σ → τ) (y : τ → Bool) (same : y ∘ select = x)
    (h : EndpointData N F v a port x) : EndpointData N (F.mapPins select) v a port y := by
  subst x
  exact ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

/-- Undo the actual dense save, preserving every cable's sparse name,
endpoints and width, all attached ports, and every unoccupied row. -/
theorem EndpointData.of_named_save {x : σ → Bool} (stored : saved = p.dense dir.cables) (hs : HEq names dir.dense)
    (h : EndpointData saved.pack.layout F names.sites names.cables port x) :
    EndpointData p.pack.layout F dir.sites dir.cables port x := by
  subst saved
  cases eq_of_heq hs
  let N := p.pack.layout
  let old (z : N.Edge) := Names.denseSlot N dir.cables z
  have same (z : N.Edge) : dir.dense.cables (old z) = dir.cables z := dir.dense_cable z
  constructor
  · intro z
    have src : (p.dense dir.cables).pack.layout.src (old z) = N.src z := Names.src_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.ptr (.inl (.inl a)))) (same z).symm).trans
      ((h.src (old z)).trans (congrArg (fun a => (F.sites (dir.sites a)).val) src))
  · intro z
    have dst : (p.dense dir.cables).pack.layout.dst (old z) = N.dst z := Names.dst_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.ptr (.inl (.inr a)))) (same z).symm).trans
      ((h.dst (old z)).trans (congrArg (fun a => (F.sites (dir.sites a)).val) dst))
  · exact h.attach
  · intro z
    have width : (p.dense dir.cables).pack.layout.width (old z) = N.width z := Names.width_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.edgeWidth a)) (same z).symm).trans ((h.edge (old z)).trans width)
  · exact h.port
  · intro i hi
    apply h.edgeHole i
    rintro ⟨a,rfl⟩
    obtain ⟨z,rfl⟩ := (Names.denseSlot N dir.cables).surjective a
    exact hi ⟨z,(same z).symm⟩
  · exact h.portHole

/-- Numeric agreement of the two row assignments transports every physical
endpoint to the original emitter's static rectangles. -/
theorem EndpointData.castRect {N : Network D P bits} {V' E' : ℕ} {v : N.Site ↪ Fin V} {a : N.Edge ↪ Fin E}
    {v' : N.Site ↪ Fin V'} {a' : N.Edge ↪ Fin E'} {x : σ → Bool} (hv : V = V') (he : E = E')
    (hnv : ∀ i, (v i).val = (v' i).val) (hne : ∀ i, (a i).val = (a' i).val)
    (h : EndpointData N F v a port x) : EndpointData N (F.castRect hv he) v' a' port x := by
  subst V'; subst E'
  have eqv : v = v' := DFunLike.ext _ _ fun i => Fin.ext (hnv i)
  have eqa : a = a' := DFunLike.ext _ _ fun i => Fin.ext (hne i)
  subst v'; subst a'; exact h

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewNumericName.lean
section

/-! # History-independent numeric site names in the exterior field writer

The team selects a bottom group by division by the copy count. The block number
is the original row in that group's deck enumeration. Each enclosing public
epoch adds the fixed offsets of its child rectangles. Encoding that sum with
the original site column gives the pointer bits of the actual sewn fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open PackedHistoryCircuit Epoch Epoch.Round CellEntries PublicCapacity TeamContraction
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} (program : Factory.Dense.Programs S)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ)
    (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (count : (Factory.ofDenseSchedule program).fan^T*copies = R+1)

/-- The fixed reserved rectangles of the actual grouped deck grid. -/
noncomputable abbrev bottomShape (axes gridDepth : ℕ) :=
  gridShape (GridHosts.tileCount axes gridDepth) (Fintype.card (Direction axes))

/-- The actual grouped bottom grid uses the supplied tile order for its site
names and the tile/direction product for its cable names. -/
noncomputable def groupedGridRows (copies : ℕ) :
    Rows (bottomShape axes gridDepth) ((wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies) where
  site := order.symm.toEmbedding
  edge := ((Equiv.prodCongr order.symm (Fintype.equivFin (Direction axes))).trans finProdFinEquiv).toEmbedding

variable (bottom : (Factory.ofDenseSchedule program).State
    (fun _ : Fin (GridHosts.tileCount axes gridDepth) => copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies)

/-- The initial public row of a supplied tile is exactly its tile ordinal. -/
theorem bottom_row (i : Fin (GridHosts.tileCount axes gridDepth)) :
    (sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)).site (bottom.pack.layout.attach i) = i :=
  (sameRows_attach installed.symm _ i).trans (order.symm_apply_apply i)

/-- The complete final site and cable row embeddings on a selected branch
above the actual installed deck grid. -/
noncomputable def gridDirectory (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :=
  outerDirectory program deep (bottomShape axes gridDepth) bottom
    (sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)) T le_rfl q

/-- The concrete block-host map used by the normalized factory's sewn term. -/
noncomputable def gridHosts (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :=
  let F := Factory.ofDenseSchedule program
  let L := (flattenPack T ((F.histories deep bottom T).term q).pack).layout
  let retained := (Retains.parallel fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm).trans
    (denseOuterHosts program deep bottom q)
  GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained

/-- The numeric row of every true original block host is computed from
the initial block ordinal and the fixed outer child digits, independently
of the selected motions and histograms. -/
theorem grid_host_row (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin (R+1)) (i : Fin (GridHosts.tileCount axes gridDepth)) :
    ((gridDirectory program G axes gridDepth order position deep bottom installed q).site
      ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i.val))).val =
      flatOffset (outerOffset S start (bottomShape axes gridDepth)) T
        (GridHosts.teamBlocks ((Factory.ofDenseSchedule program).fan^T) copies count u).1 + i.val := by
  let F := Factory.ofDenseSchedule program
  let group := (GridHosts.teamBlocks (F.fan^T) copies count u).1
  let base := sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)
  let ret := Retains.ofEq installed.symm
  let final := denseOuterHosts program deep bottom q
  let code := (gridDirectory program G axes gridDepth order position deep bottom installed q).site
  have hb : ret.site (GridHosts.baseHost (S := Fin axes → Deck (gridDepth+2)) order i.val) = bottom.pack.layout.attach i :=
    (congrArg ret.site (GridHosts.baseHost_val order i)).trans (ret.attach i).symm
  refine (congrArg (fun v => (code (final.site ⟨group,v⟩)).val) hb).trans ?_
  exact (retained_name program deep (bottomShape axes gridDepth) bottom base q group i).trans
    (congrArg (_ + ·) (congrArg Fin.val (bottom_row program G axes gridDepth order position bottom installed i)))

/-- The public integer code used by the exterior pointer columns. It has
no history argument. Indices beyond the address rectangles receive zero. -/
noncomputable def originalNumericName (S : Normalized.SiteSchedule e) (start T copies : ℕ)
    (initial : Shape) {d : ℕ} (codes : Fin (outerShape S start initial T).sites ↪ Fin (2^d))
    (team block : ℕ) : ℕ :=
  if hu : team/copies < (S.fanIn^S.rounds)^T then
    let row := flatOffset (outerOffset S start initial) T ⟨team/copies,hu⟩ + block
    if hr : row < (outerShape S start initial T).sites then (codes ⟨row,hr⟩).val else 0
  else 0

/-- Exact host-name agreement required by the Boolean sewn-field representation
on every original team and block. The site code table is fixed in advance. -/
theorem originalNumericName_host {d : ℕ} (codes :
    Fin (outerShape S start (bottomShape axes gridDepth) T).sites ↪ Fin (2^d))
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin (R+1)) (i : ℕ) (hi : i < GridHosts.tileCount axes gridDepth) :
    originalNumericName S start T copies (bottomShape axes gridDepth) codes u.val i =
      (codes ((gridDirectory program G axes gridDepth order position deep bottom installed q).site
        ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i)))).val := by
  let F := Factory.ofDenseSchedule program
  let group := (GridHosts.teamBlocks (F.fan^T) copies count u).1
  let initial := bottomShape axes gridDepth
  let v := (gridDirectory program G axes gridDepth order position deep bottom installed q).site
    ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i))
  have hv : v.val = flatOffset (outerOffset S start initial) T group + i :=
    grid_host_row program G axes gridDepth order position deep count bottom installed q u ⟨i,hi⟩
  have hu : u.val/copies < (S.fanIn^S.rounds)^T := group.isLt
  have hr : flatOffset (outerOffset S start initial) T group+i < (outerShape S start initial T).sites :=
    hv ▸ v.isLt
  unfold originalNumericName
  rw [dite_eq_left hu]
  change (if h : flatOffset (outerOffset S start initial) T group+i < _ then
    (codes ⟨flatOffset (outerOffset S start initial) T group+i,h⟩).val else 0) = (codes v).val
  rw [dite_eq_left hr]
  exact congrArg (fun z => (codes z).val) (Fin.ext hv.symm)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSelectedRecordRanges.lean
section

/-! # Record capacities of the assigned public arrays before each selector

The input subdivision, every measured combining step, and final site motion
use their own factors from the selected schedule. Their product is bounded
by its single calibrated epoch factor. This supplies the selector count
range for any admissible input carrying the stated true local record bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Packing Shortening Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The local record multiplier incurred by the actual input subdivision. -/
noncomputable def subdivisionRecords :=
  1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))

/-- Common per-stage multiplier in the prepared path's calibrated epoch bound. -/
noncomputable def combiningRecords := 1+∑ i, (S.source.pattern i).record*S.fanIn

private theorem record_pos : 1 ≤ S.recordFactor := by
  unfold SiteSchedule.recordFactor Epoch.Round.epochRecordFactor
  change 0 < _
  positivity

/-- Bound on localRecords in the outer boundary state, which omits the extra unit used by RecordsWithin. -/
noncomputable def boundaryBudget (base t : ℕ) := S.recordFactor^t*(1+base)-1

/-- Per-tile RecordsWithin capacity at a physical inner state. -/
noncomputable def innerCap (base t j : ℕ) := (combiningRecords S)^j*subdivisionRecords S*(1+boundaryBudget S base t)

/-- The outer budget counts the preceding local cap with the epoch factor. -/
theorem boundary_add (base t : ℕ) : 1+boundaryBudget S base t = S.recordFactor^t*(1+base) := by
  have pos : 0 < S.recordFactor^t*(1+base) := Nat.mul_pos (Nat.one_le_pow _ _ (record_pos S)) (by omega)
  unfold boundaryBudget
  omega

/-- The initial rectangle uses exactly the starting tile's assigned budget. -/
theorem boundary_zero (base : ℕ) : boundaryBudget S base 0 = base := by simp [boundaryBudget]

/-- The same outer budget supplies the terminal motion's record factor. -/
theorem boundary_next (base t : ℕ) :
    S.recordFactor*(1+boundaryBudget S base t) = 1+boundaryBudget S base (t+1) := by
  rw [boundary_add,boundary_add,pow_succ']; ring

/-- The input subdivision starts the combining recurrence on the actual prior budget. -/
theorem inner_zero (base t : ℕ) : innerCap S base t 0 = subdivisionRecords S*(1+boundaryBudget S base t) := by
  simp [innerCap]

/-- The expanded child record bound is closed under every actual prepared-stage factor. -/
theorem inner_next (base t : ℕ) (i : Fin S.rounds) :
    (S.source.pattern i).record*S.fanIn*innerCap S base t i.val ≤ innerCap S base t (i.val+1) := by
  have stage := Finset.single_le_sum (f := fun j => (S.source.pattern j).record*S.fanIn)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have cap : (S.source.pattern i).record*S.fanIn ≤ combiningRecords S :=
    stage.trans (Nat.le_add_left _ 1)
  apply (Nat.mul_le_mul_right _ cap).trans_eq
  unfold innerCap
  rw [pow_succ']; ring

/-- Even the final inner table remains within the next outer capacity with its unit included. -/
theorem inner_le_boundary (base t j : ℕ) (hj : j ≤ S.rounds) :
    innerCap S base t j ≤ 1+boundaryBudget S base (t+1) := by
  rw [←boundary_next]
  have pos : 1 ≤ combiningRecords S := by unfold combiningRecords; omega
  have cap : combiningRecords S^j * subdivisionRecords S ≤ S.recordFactor := by
    calc
      _ ≤ combiningRecords S^S.rounds * subdivisionRecords S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos hj)
      _ ≤ (1+S.finalCap)*(combiningRecords S^S.rounds*subdivisionRecords S) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by
        unfold SiteSchedule.recordFactor Epoch.Round.epochRecordFactor combiningRecords subdivisionRecords
        ring
  exact Nat.mul_le_mul_right _ cap

/-- Every inner expanded record capacity fits one processor word scale once
the one-copy bundle plus all its initial private payload fits the square-root scale. -/
theorem caps_le_length {a x : ℕ} (s : EpochScales S a x) {base n : ℕ} (hn : 1 ≤ n)
    (hb : 1+base ≤ TeamScales.width n (1/2:ℝ)) :
    (∀ t ≤ epochs s.τ n, 1+boundaryBudget S base t ≤ n) ∧
    ∀ t < epochs s.τ n, ∀ j ≤ S.rounds, innerCap S base t j ≤ n := by
  have rate := s.rate (record_pos S) (epochGrowth_bounds S x).2.2.2.1
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have hg := epoch_growth_le (by exact_mod_cast record_pos S : 1 ≤ (S.recordFactor:ℝ)) hn τ rate
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb' : ((1+base:ℕ):ℝ) ≤ (n:ℝ)^(1/2:ℝ) :=
    (by exact_mod_cast hb : ((1+base:ℕ):ℝ) ≤ (TeamScales.width n (1/2:ℝ):ℝ)).trans
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have bound (t : ℕ) (ht : t ≤ epochs s.τ n) : 1+boundaryBudget S base t ≤ n := by
    rw [boundary_add]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_pow]
    have power := Nat.pow_le_pow_right (record_pos S) ht
    have hpow : (S.recordFactor:ℝ)^t ≤ (n:ℝ)^((s.α:ℝ)/10) :=
      (by exact_mod_cast power : (S.recordFactor:ℝ)^t ≤ (S.recordFactor:ℝ)^epochs s.τ n).trans hg
    calc
      _ ≤ (n:ℝ)^((s.α:ℝ)/10)*(n:ℝ)^(1/2:ℝ) := mul_le_mul hpow hb' (Nat.cast_nonneg _) (by positivity)
      _ = (n:ℝ)^((s.α:ℝ)/10+1/2) := (Real.rpow_add (zero_lt_one.trans_le hn') _ _).symm
      _ ≤ (n:ℝ)^1 := Real.rpow_le_rpow_of_exponent_le hn' (by linarith [s.alpha_small])
      _ = n := Real.rpow_one _
  exact ⟨bound,fun t ht j hj => (inner_le_boundary S base t j hj).trans (bound (t+1) ht)⟩

/-- The geometric product tile count and the calibrated capacity bound the
actual total cable width presented to each selected kernel's comparator. -/
theorem eventually_record_words {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ t < T, ∀ j ≤ S.rounds,
        Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) j+1))*innerCap S base t j ≤ (2*n*r)^2 := by
  filter_upwards [eventually_offsets S s,eventually_ge_atTop 1] with n offsets hn
  intro r hr base hb T start t ht j hj
  let d := EnrichedOuter.offset S start t
  obtain ⟨deep,vol⟩ := offsets r hr
  have old := EnrichedOuter.levels S deep ht
  let word := fun i => (S.source.pattern i).word
  have high := Adaptive.Levels.le_start word (S.high d-S.drop) S.last j
  change S.level d j ≤ S.level d 0 at high
  rw [S.start_level,old.2.2] at high
  have shallow : S.level d j ≤ start := high.trans (Nat.sub_le ..)
  have tile := PublicCapacity.tiles_mono (Cube D) (Nat.succ_le_succ shallow)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have expo : (n:ℝ)^(9/10:ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ) ≤ 1)
  have vnat : CoverScale.sites (Cube D) start ≤ r*n := by
    exact_mod_cast vol.trans (mul_le_mul_of_nonneg_left expo (Nat.cast_nonneg r))
  have vsize : Fintype.card (Cube D → Deck (S.level d j+1)) ≤ 2*n*r :=
    tile.trans (vnat.trans (by nlinarith))
  have count := (caps_le_length S s hn hb).2 t ht j hj
  have nfit : n ≤ 2*n*r := by nlinarith [Nat.mul_le_mul_left n hr]
  exact (Nat.mul_le_mul vsize (count.trans nfit)).trans_eq (sq _).symm

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
