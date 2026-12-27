-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CoverDeckPackRunData
import OAI.Computability.BorderVNP.ShortenPublicEndpointIndex
import OAI.Computability.BorderVNP.ShortenStaticOldRows
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
import OAI.Computability.BorderVNP.DiagonalExternalSewVolume
import OAI.Computability.BorderVNP.BranchChart
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.ShortenEpochRoundClosure
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.BorderVNP.PackedHistogram

-- OAI/Computability/BorderVNP/PackedOldDirectory.lean
section

/-! # Producing the old-cable part of the successor directory

The incoming site pointers and charge/orientation bits are read at stable cable IDs.
Spans and inverse-seed numbers are computed in batches from the physical inputs. Together
they form the actual source of the old-band, hook and residual serializers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows
open VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

/-- Relabel only the actual cables before allocating their intervals in public row order. -/
noncomputable def densePack {D M : ℕ} {P R : Type*} {bits : P → ℕ} (p : Pack D P bits R)
    (slot : p.layout.Edge ↪ Fin M) : Pack D P bits R :=
  ⟨Names.denseLayout p.layout slot, Names.tables p.layout (Names.denseRank p.layout slot).toEmbedding
    (fun i => p.layout.src ((Names.denseRank p.layout slot).symm i)) p.2⟩

/-- Bit pins copied from the old site/edge table. Padding sites only enter virtual rows. -/
structure Columns (σ : Type*) (M D w : ℕ) where
  /-- True precisely when a sparse old ID carries a cable. -/
  occupied : Fin M → σ
  /-- Orientation of the old cable in the selected bin. -/
  positive : Fin M → σ
  /-- Stable names of its source and target sites. -/
  endpoint : Fin M → Bool → Fin w → σ
  /-- Stable destination site of a virtual slot. -/
  padding : Serializer.Row M D → Fin w → σ

private abbrev Stage (σ : Type*) (M D w : ℕ) :=
  σ ⊕ (((Fin M × Band D) × CutCircuit.Result × Fin w) ⊕ (Fin M × Fin D × Fin w))

private def select {σ : Type*} {M D k w : ℕ} [NeZero D] (p : PublicPopulation.Pins (Fin M) σ k w)
    (col : Columns σ M D w) (z : Serializer.Row M D × Serializer.DirectoryInput w) : Stage σ M D w :=
  let r := z.1
  match z.2 with
  | .inl .occupied => .inl (col.occupied r.1)
  | .inl .charged => .inl (p.active r.1)
  | .inl .positive => .inl (col.positive r.1)
  | .inr (.oldSrc,j) => .inl (col.endpoint r.1 true j)
  | .inr (.oldDst,j) => .inl (col.endpoint r.1 false j)
  | .inr (.pad,j) => .inl (col.padding r j)
  | .inr (.span,j) => .inr (.inl ((r.1,r.2.1),.span,j))
  | .inr (.seed,j) => .inr (.inr (r.1,r.2.1.elim 0 Prod.fst,j))

private theorem span_eq {D m M : ℕ} [NeZero D] {K : Type*} {P : Type*} {bits : P → ℕ}
    (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin M) {A : Type} (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (names : A → ℕ) (c : p.layout.Edge) (b : Band D) :
    (CutCircuit.liveDescriptor p.layout slot bin perm m names c b).span =
      (layout (densePack p slot).layout (CutCircuit.denseBin p.layout slot bin) perm m).width
        (Names.denseSlot p.layout slot c,b) := by
  cases hb : bin c with
  | none =>
    rw [CutCircuit.live_frozen p.layout slot bin perm m names c hb b]
    apply Eq.symm
    apply frozen_width
    simpa only [CutCircuit.denseBin,Function.comp_apply,Equiv.symm_apply_apply] using hb
  | some a =>
    rw [CutCircuit.live_charged p.layout slot bin perm m names c a hb b]
    exact (descriptor_width _ _ _ _ _ _ _).symm

/-- Assemble every row required by the old-band serializer on the same physical dense pack.
The frame is selected before the old layout, its table entries, bins and orientations. -/
theorem old_directory_frames {D m : ℕ} [NeZero D] {K : Type*} [Field K]
    (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (nSites M nSeeds k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w) (code : A ↪ Fin (2^k))
      (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A), nSeeds ≤ 2^w →
      ∃ f : Frame σ (Serializer.Row M D × Serializer.DirectoryInput w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C E k w +
          M*Fintype.card (Band D)*(48*w) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) +
          (1 + D * (2*(Fintype.card A+M+1)*PublicPopulation.laneCost
            (Nat.clog 2 (Fintype.card A+M)) k w)) ∧
        ∀ {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A)
          (positive : pack.layout.Edge → Bool) (oldSite : pack.layout.Site ↪ Fin nSites)
          (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          PublicPopulation.Represents p pack.layout bin slot code x →
          (∀ a, count pack.layout bin a < 2^w) →
          (∀ c, value (x ∘ p.width (slot c)) = pack.layout.width c) →
          (∀ u, x (col.occupied u) = true ↔ u ∈ Set.range slot) →
          (∀ c, x (col.positive (slot c)) = positive c) →
          (∀ c, value (x ∘ col.endpoint (slot c) true) = (oldSite (pack.layout.src c)).val ∧
            value (x ∘ col.endpoint (slot c) false) = (oldSite (pack.layout.dst c)).val) →
          (∀ r, value (x ∘ col.padding r) = (siteRows e (densePack pack slot) oldSite seed.toEmbedding
            (dummy (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val) →
          ∀ r, Serializer.DirectoryRepresents e (densePack pack slot)
            (CutCircuit.denseBin pack.layout slot bin) perm (positive ∘ (Names.denseSlot pack.layout slot).symm)
            oldSite (CutCircuit.denseRows pack.layout slot) seed.toEmbedding dummy r
            (fun t => f.eval x (r,.inl t)) (fun t => value (fun j => f.eval x (r,.inr (t,j)))) := by
  obtain ⟨C,E,sc⟩ := CutCircuit.live_cut_frames D m hm
  refine ⟨C,E,fun nSites M nSeeds k w A σ _ _ p col code seed perm hn => ?_⟩
  obtain ⟨cuts,hc,ec⟩ := sc M k w p code perm
  obtain ⟨inv,hi,ei⟩ := PoolCircuit.inverse_seed_frames D k w p code
    (fun a => (seed a).castLE hn) perm
  let raw := parallelFrame (Frame.initial (id : σ → σ)) (parallelFrame cuts inv)
  let out := raw.select (select p col)
  refine ⟨out,?_,?_⟩
  · simp only [out,Frame.select_size,raw,parallelFrame_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add hc (by simpa only [Fintype.card_fin] using hi)
  · intro P bits pack bin positive oldSite slot x dummy hx fit widths occupied orient endpoints pad r
    let L := (densePack pack slot).layout
    let f := CutCircuit.denseBin pack.layout slot bin
    let old := CutCircuit.denseRows pack.layout slot
    let q := Names.denseSlot pack.layout slot
    have hrow (c : pack.layout.Edge) : old (q c) = slot c := by simp [old,q,CutCircuit.denseRows]
    have hbin (c : pack.layout.Edge) : f (q c) = bin c := by simp [f,q,CutCircuit.denseBin]
    constructor
    · simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,occupied]
      constructor
      · rintro ⟨c,h⟩
        exact ⟨q c,(hrow c).trans h⟩
      · rintro ⟨z,h⟩
        obtain ⟨c,rfl⟩ := q.surjective z
        exact ⟨c,(hrow c).symm.trans h⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,← h]
      exact ⟨(hx.active c).trans (congrArg Option.isSome (hbin c).symm),
        (orient c).trans (congrArg positive (q.symm_apply_apply c).symm)⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,parallelFrame_eval_inr,
        Frame.initial_eval,id_eq,← h]
      have hsrc : L.src (q c) = pack.layout.src c := Names.src_slot _ _ _ c
      have hdst : L.dst (q c) = pack.layout.dst c := Names.dst_slot _ _ _ c
      refine ⟨(endpoints c).1.trans (congrArg (fun z => (oldSite z).val) hsrc.symm),
        (endpoints c).2.trans (congrArg (fun z => (oldSite z).val) hdst.symm),?_⟩
      exact (ec pack.layout bin slot x hx fit widths c r.2.1 .span).trans
        ((span_eq pack slot bin perm _ c r.2.1).trans (Serializer.emittedSpan_eq _ _ _ _ _ _).symm)
    · simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,Function.comp_def] using pad r
    · intro z hz d hband a ha
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      have key := hx.address c a ((hbin c).symm.trans ha)
      simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inr,← h,hband,
        Option.elim_some,Fin.val_castLE,Equiv.toEmbedding_apply] using ei x (slot c) a key d

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTaggedHistoryDense.lean
section

/-! # Saving an adaptive physical step in stable public row order

The directory stores only live cable rows, ordered by their public
addresses. A row permutation carries its charge and midpoint with it.
The tensor, total charged length and the full vector of tile populations
are consequently preserved before preparing the next round.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open Crossing Cover Epoch Packing CombiningStep
open scoped BigOperators Classical

variable {D d r : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*}
    (p : PlacedPack D P bits K I d) (number : p.pack.layout.Edge ↪ Fin r)

/-- Save the placed pack in the same live row order used by the public
directory, retaining the host site, charge and midpoint of each real cable. -/
noncomputable def dense : PlacedPack D P bits K I d where
  pack := DirectoryCircuit.densePack p.pack number
  site := p.site
  charged := p.charged ∘ (Names.denseSlot p.pack.layout number).symm
  midpoint := p.midpoint ∘ (Names.denseSlot p.pack.layout number).symm

/-- Every external tensor entry survives the actual dense save. -/
theorem dense_tensor [CommSemiring K] (x : Ports bits) :
    (p.dense number).pack.tensor x = p.pack.tensor x :=
  Names.value_denseLayout p.pack.layout number p.pack.table x

/-- Original endpoint coordinates at the stable live row. -/
theorem dense_endpoints (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.src (Names.denseSlot p.pack.layout number c) = p.pack.layout.src c ∧
    (p.dense number).pack.layout.dst (Names.denseSlot p.pack.layout number c) = p.pack.layout.dst c :=
  ⟨Names.src_slot p.pack.layout _ _ c, Names.dst_slot p.pack.layout _ _ c⟩

/-- The dense row keeps the original integral bit width. -/
theorem dense_width (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.width (Names.denseSlot p.pack.layout number c) = p.pack.layout.width c :=
  Names.width_slot p.pack.layout _ _ c

/-- The physical charge and chosen midpoint are carried at the saved row. -/
theorem dense_marks (c : p.pack.layout.Edge) :
    (p.dense number).charged (Names.denseSlot p.pack.layout number c) = p.charged c ∧
    (p.dense number).midpoint (Names.denseSlot p.pack.layout number c) = p.midpoint c := by
  exact ⟨congrArg p.charged ((Names.denseSlot p.pack.layout number).symm_apply_apply c),
    congrArg p.midpoint ((Names.denseSlot p.pack.layout number).symm_apply_apply c)⟩

/-- The charged length on the quotient host is preserved cable by cable. -/
theorem dense_length : (p.dense number).length = p.length := by
  unfold length chargedLength
  refine (Fintype.sum_equiv (Names.denseSlot p.pack.layout number) _ _ fun c => ?_).symm
  rw [(p.dense_marks number c).1, p.dense_width number c,
    (p.dense_endpoints number c).1, (p.dense_endpoints number c).2]
  rfl

/-- The positive-length and charged test with the actual chosen midpoint
selects exactly the old cable at each tile. -/
theorem dense_occupies (t : I → Deck (d+1)) (c : p.pack.layout.Edge) :
    (p.dense number).occupies t (Names.denseSlot p.pack.layout number c) ↔ p.occupies t c := by
  unfold occupies
  rw [(p.dense_marks number c).1, (p.dense_endpoints number c).1,
    (p.dense_endpoints number c).2, (p.dense_marks number c).2]
  rfl

/-- Each tile retains its exact integral population of positive-length
charged widths, including all boundary midpoint choices. -/
theorem dense_population (t : I → Deck (d+1)) :
    testedWidth (p.dense number).pack.layout.width ((p.dense number).occupies t) =
      testedWidth p.pack.layout.width (p.occupies t) := by
  unfold testedWidth
  refine (Fintype.sum_equiv (Names.denseSlot p.pack.layout number) _ _ fun c => ?_).symm
  rw [p.dense_occupies number t c, p.dense_width number c]

/-- The physical concentration read by the next round is identical. -/
theorem dense_concentration : (p.dense number).concentration = p.concentration := by
  unfold concentration
  simp_rw [p.dense_population number]

end Shortening.PlacedPack

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (size : ∀ (i : Fin b) (c : Fin k → Prepared good i.val), (step i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      ((step i c).result e q).pack.layout.Edge ↪ Fin (size i c q))
    (closed : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      good (i.val+1) (((step i c).result e q).dense (number i c q)))

/-- The actual successor is the densely saved output, using the live row
numbers derived at this histogram. Geometric closure only specifies the
admissible prepared states for the following step. -/
noncomputable def ofDenseClosed : Program (B := B) e (fun n (p : Prepared good n) => p.val) where
  step := step
  advance i c q := ⟨((step i c).result e q).dense (number i c q), closed i c q⟩
  tensor i c q x := ((step i c).result e q).dense_tensor (number i c q) x
  length i c q := ((step i c).result e q).dense_length (number i c q)
  concentration i c q := ((step i c).result e q).dense_concentration (number i c q)

/-- The saved successor of this concrete program supplies its tagged
history adapter at every node and histogram. -/
noncomputable def denseClosedStorage :
    Diagonal.CellEntries.ProgramStorage (ofDenseClosed e good step size number closed) :=
  fun i c q => Diagonal.CellEntries.Storage.dense ((step i c).result e q).pack.layout (number i c q)

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryDenseStep.lean
section

/-! # A physical combining step on the stable public cable order

Before choosing blocks the public machine orders the disjoint input cables
by their sparse row IDs. Its actual placed crossing therefore acts on this
reindexed input. A different order can choose different cable ends for a
given histogram. Tensor preservation uses the exact crossing identity on the
reindexed input itself.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening CombiningStep
open scoped Classical

variable {D k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Type} [Fintype B] {m : ℕ}

/-- All disjoint child cable names before stable sorting. -/
noncomputable abbrev raw (child : Fin k → PlacedPack D P bits K I d) :=
  parallelPacks fun i => (child i).pack

/-- Physical source for a shortening node after the input names are sorted.
The endpoint lifts belong to the slots actually selected in this order. -/
structure Stage (m : ℕ) (B : Type) [Fintype B] (d' : ℕ) (child : Fin k → PlacedPack D P bits K I d) where
  /-- Number of public input cable rows, including padding. -/
  rowCount : ℕ
  /-- Stable occupied row of each disjoint input cable. -/
  slot : (raw child).layout.Edge ↪ Fin rowCount
  /-- Measured bin name of an original cable after the chosen motions. -/
  bin : (raw child).layout.Edge → Option ((I → Deck (d'+1)) × B)
  /-- Direction permutation of the seed bins. -/
  perm : Fin D → Equiv.Perm ((I → Deck (d'+1)) × B)
  /-- Sign orientation of every old cable. -/
  positive : (raw child).layout.Edge → Bool
  /-- The canonical placement and lifts on the actual sorted interval decomposition. -/
  placed : Placement (m := m) (DirectoryCircuit.densePack (raw child) slot)
    (CutCircuit.denseBin (raw child).layout slot bin) perm I (SurfaceHost I (d'+1))

namespace Stage

variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m B d' child) (e : PaidIdentity K D m)

/-- Input actually presented to the interval allocator. -/
noncomputable abbrev input := DirectoryCircuit.densePack (raw child) s.slot

/-- The measured label read by each real cable in stable order. -/
noncomputable abbrev label := CutCircuit.denseBin (raw child).layout s.slot s.bin

/-- Source orientation at the sorted row. -/
noncomputable abbrev orient := s.positive ∘ (Names.denseSlot (raw child).layout s.slot).symm

/-- The count of full blocks at each seed in the true, sorted input layout. -/
noncomputable abbrev matched := SeedIntervals.blocks s.input.layout s.label s.perm m

omit [Field K] in
/-- Count words do not change under the stable reordering of the input cables. -/
theorem matched_eq (a : (I → Deck (d'+1)) × B) :
    s.matched a = SeedIntervals.blocks (raw child).layout s.bin s.perm m a := by
  unfold matched SeedIntervals.blocks
  simp only [input,label,DirectoryCircuit.densePack,CutCircuit.dense_count]

/-- Actual attained histograms on the sorted physical network. -/
abbrev Index := Counts e s.input s.label s.perm

/-- This successor uses the real old-band, hook, bank and residual rows
produced by the public serializer. -/
noncomputable def result (q : s.Index e) : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' where
  pack := CombiningStep.output e s.input s.label s.perm s.orient (0,false) q
  site := s.placed.postSites s.input s.label s.perm e s.orient q
  charged := postMask s.input s.label s.perm e s.orient q
  midpoint := s.placed.outputMidpoint s.input s.label s.perm e s.orient q

set_option maxHeartbeats 1200000 in
/-- All histogram successors together equal the original disjoint input tensor.
The first equality is a permutation of input wires and the second is the
sewn crossing identity for the publicly ordered allocator. -/
theorem tensor_sum (x : Ports (fun z : Fin k × P => bits z.2)) :
    (raw child).tensor x = ∑ q : s.Index e, (s.result e q).pack.tensor x := by
  apply (Names.value_denseLayout (raw child).layout s.slot (raw child).table x).symm.trans
  apply (exact_sum e s.input s.label s.perm s.orient (0,false) x).trans
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Finset.univ (s.Index e)) (Subsingleton.elim _ _)

/-- The per-profile charged length is measured on this very output. -/
theorem result_length (q : s.Index e) :
    (s.result e q).length = s.placed.result e s.input s.label s.perm s.orient q := rfl

/-- The per-profile midpoint population is measured on this very output. -/
theorem result_concentration (q : s.Index e) :
    (s.result e q).concentration = s.placed.outputConcentration s.input s.label s.perm e s.orient q := rfl

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSpecializedDenseStep.lean
section

/-! # Specialized profile expansion in the serializer's actual row order

The native stage sorts all incoming cables by stable row ID before choosing
interval endpoints. Apply the crossing on that very layout, then reindex
the successor by its physical output storage. All layouts and history
indices belong to the reference field, whereas the scalar entries used by
the private tables can lie in the finite field of the chosen branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Adaptive Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k d next exp : ℕ} [NeZero D] {I P B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param]
    [Field K] [Field E] {child : Fin k → PlacedPack D P bits K I d}

variable (s : Stage m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)

/-- Merge the child tags with the child index retained on every power position. -/
noncomputable def merged : Tracked (Fin k × Team) Param Gadget exp (raw child).layout :=
  ⟨Network.parallelTables (fun i => (child i).pack.layout) (fun i => (input i).tags),
    PowerWords.parallel (fun i => (input i).tags) (fun i => (input i).words)⟩

/-- The tagged input at the slots where the public interval allocator reads it. -/
noncomputable def ordered : Tracked (Fin k × Team) Param Gadget exp s.input.layout :=
  (Storage.dense (raw child).layout s.slot).tracked (merged input)

variable (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The tags and full power words on the sorted-stage output at this public profile. -/
noncomputable def stageOutput (q : s.Index e) :
    Tracked (Fin k × Team) Param Gadget exp (s.result e q).pack.layout := by
  let tags := ordered s input
  let src : Pack D (Fin k × P) (fun z => bits z.2) (Entry Param Gadget) := ⟨s.input.layout,tags.tags⟩
  exact ⟨(roundTags src s.label s.perm (e.specialize y hy) pos s.orient (0,false) q).table,
    roundWords src s.label s.perm (e.specialize y hy) pos s.orient (0,false) tags.words q⟩

/-- Sum of the actual sorted-profile outputs over the specialized field. -/
theorem stage_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : s.Index e, ((stageOutput s input e y hy pos q).valued values).tensor x := by
  let tags := ordered s input
  let src : Pack D (Fin k × P) (fun z => bits z.2) (Entry Param Gadget) := ⟨s.input.layout,tags.tags⟩
  refine (Network.parallel_value (fun i => (child i).pack.layout)
    (fun i v z p => interpret values ((input i).tags v z p)) x).symm.trans ?_
  refine ((Storage.dense (raw child).layout s.slot).tracked_tensor (merged input) values x).symm.trans ?_
  refine (roundTags_sum src s.label s.perm (e.specialize y hy) pos s.orient (0,false) values lookup x).trans ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Fintype.elems (s.Index e)) (Subsingleton.elim _ _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenDenseMeasurements.lean
section

/-!
# The measured shortening rows for the publicly sorted input

Reordering the disjoint input preserves its full bin count vector and
charged length. The record and motion estimates therefore use the same
input mean, while the output length and midpoint population are evaluated
on the actual stable-order partition and its newly fitted hooks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Packing Shortening CombiningStep Epoch SeedIntervals Finset
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}

/-- Input measurements on the physical union sorted by public cable rows. -/
structure Measurements (s : Stage m B d' child) (hk : 0 < k) (h ν u v : ℝ) where
  /-- The same expected bin population as before reindexing. -/
  mean : ((I → Deck (d'+1)) × B) → ℝ
  /-- Source midpoint attached to each sorted cable. -/
  oldMid : s.input.layout.Edge → SurfaceHost I (d'+1)
  /-- Address attached to each sorted cable. -/
  addr : s.input.layout.Edge → ((I → Deck (d'+1)) × B)
  /-- Total length of the measured, moved, reordered input. -/
  keeps : s.placed.input s.input s.label s.perm = ∑ i, (child i).length
  /-- Actual endpoint hooks in the stable-order allocation fit their own charts. -/
  fits : s.placed.fits s.input s.label s.perm s.orient h ν
  /-- Each sorted address and midpoint describe the actual moved input cable. -/
  midpoint : ∀ c a, s.label c = some a → addr c = a ∧ a.1 = productTileName d' (oldMid c) ∧
    dist (oldMid c) (s.placed.old (s.input.layout.src c)) ≤
      dist (s.placed.old (s.input.layout.src c)) (s.placed.old (s.input.layout.dst c))/2
  /-- Every seed retains its own midpoint tile under the direction permutations. -/
  center : ∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)
  /-- Coverage by the actual sampled mean before matching. -/
  half : (s.placed.input s.input s.label s.perm / k) / 2 ≤
    matchedLength s.perm (fun a => 2*(s.placed.chart a).radius) mean
  /-- Tile-normalized Euclidean norm of that mean. -/
  norm : Real.sqrt (Fintype.card (I → Deck (d'+1))) * Real.sqrt (binEnergy mean) ≤
    u * (s.placed.input s.input s.label s.perm / k)
  /-- Equation (6.2) for the very same samples on the sorted bin counts. -/
  deviation : Real.sqrt (Fintype.card (I → Deck (d'+1))) *
    Real.sqrt (binEnergy fun a => count s.input.layout s.label a / k - mean a) ≤
      v * PlacedStep.childMaximum child hk / Real.sqrt k

variable (s : Stage m B d' child) (r : PlacedStep m B d' child)

omit [Field K] in
set_option maxHeartbeats 1200000 in
/-- Transport only the input measurements. The fit for the actual dense
allocation is supplied by its independently rebuilt canonical placement. -/
theorem measurements_dense {hk : 0 < k} {h ν u v : ℝ}
    (M : PlacedStep.Measurements r hk h ν u v) (hbin : s.bin = r.bin) (hperm : s.perm = r.perm)
    (hold : s.placed.old = r.placed.old) (hchart : s.placed.chart = r.placed.chart)
    (hproject : s.placed.project = r.placed.project) (fit : s.placed.fits s.input s.label s.perm s.orient h ν) :
    Nonempty (Measurements s hk h ν u v) := by
  let ep := Names.denseSlot (raw child).layout s.slot
  let moved : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' :=
    ⟨raw child,r.placed.old,fun c => (r.bin c).isSome,M.oldMid⟩
  have len : s.placed.input s.input s.label s.perm = r.placed.input (raw child) r.bin r.perm := by
    unfold Placement.input
    rw [hold]
    change chargedLength (DirectoryCircuit.densePack (raw child) s.slot).layout r.placed.old
      (fun c => (s.bin (ep.symm c)).isSome) = _
    rw [hbin]
    exact moved.dense_length s.slot
  have src (x : (raw child).layout.Edge) : s.input.layout.src (ep x) = (raw child).layout.src x :=
    Names.src_slot _ _ _ x
  have dst (x : (raw child).layout.Edge) : s.input.layout.dst (ep x) = (raw child).layout.dst x :=
    Names.dst_slot _ _ _ x
  refine ⟨{
    mean := M.mean
    oldMid := M.oldMid ∘ ep.symm
    addr := M.addr ∘ ep.symm
    keeps := len.trans (r.input_length M.keeps)
    fits := fit
    midpoint := ?_
    center := ?_
    half := ?_
    norm := ?_
    deviation := ?_ }⟩
  · intro c a hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    have htag : r.bin x = some a := by
      change s.bin (ep.symm (ep x)) = some a at hc
      simpa only [Equiv.symm_apply_apply,hbin] using hc
    change M.addr (ep.symm (ep x)) = a ∧ a.1 = productTileName d' (M.oldMid (ep.symm (ep x))) ∧
      dist (M.oldMid (ep.symm (ep x))) (s.placed.old (s.input.layout.src (ep x))) ≤
        dist (s.placed.old (s.input.layout.src (ep x))) (s.placed.old (s.input.layout.dst (ep x)))/2
    rw [ep.symm_apply_apply,src,dst,hold]
    exact M.midpoint x a htag
  · simpa only [hperm,hproject,hchart] using M.center
  · simpa only [len,hperm,hchart] using M.half
  · simpa only [len] using M.norm
  · change Real.sqrt _ * Real.sqrt (binEnergy fun a =>
      count (Names.denseLayout (raw child).layout s.slot) (CutCircuit.denseBin _ s.slot s.bin) a / k - M.mean a) ≤ _
    simp only [CutCircuit.dense_count,hbin]
    exact M.deviation

/-- Both physical rows, with a single coefficient per prepared bin and motion
catalog, valid for every chosen stable row order and attained histogram. -/
theorem measured_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (B : Type) [Fintype B] (u v : ℝ), 0 ≤ u → 0 ≤ v →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k d d' : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K I d) (s : Stage m B d' child), Measurements s hk h ν u v →
      ∀ V : ℝ, (Fintype.card (I → Deck (d'+1)) : ℝ) ≤ V → ∀ q : s.Index e,
      let W := (∑ i, (child i).length) / k
      let X := PlacedStep.childMaximum child hk
      (s.result e q).length / k ≤ max 0 (1-(ν/2)/2)*W + C*(Real.sqrt k)⁻¹*X + C*V ∧
      (s.result e q).concentration / k ≤ C*(W+(Real.sqrt k)⁻¹*X) := by
  obtain ⟨ν,hν,h,hh,uniform⟩ := physical_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨C,hC,bound⟩ := uniform (B := B) u v hu hv
  refine ⟨C,hC,?_⟩
  intro k d d' hk P bits child s M V hv q W X
  let z : Fin k := ⟨0,hk⟩
  have hX : 0 ≤ PlacedStep.childMaximum child hk := by
    unfold PlacedStep.childMaximum
    exact (PlacedPack.nonneg (child z)).2.trans
      (Finset.le_sup' (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (mem_univ z))
  have h := bound d' k hk s.input s.label s.perm s.orient s.placed M.fits M.oldMid M.addr M.midpoint M.center
    M.mean _ V hX hv M.half M.norm M.deviation q
  rw [M.keeps] at h
  exact h

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryDenseProgram.lean
section

/-! # Adaptive physical histories with sorting before every cut

The system performs the actual dense-input step on every selected child
tuple. Saving the result under new sparse names is a distinct operation.
The tensor sum below retains the public histogram enumeration of this
two-sided use of stable cable rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Shortening.Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- The physical choice type at a node, before storage in the adaptive state. -/
def Choice (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a))) := s.Index e

/-- The attained physical output before it is saved in the next state. -/
noncomputable def physicalOutput (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
    (hist : Choice (B := B) e view i c s) :
    PlacedPack D (Port k P (i.val+1)) (width bits k (i.val+1)) K I (depth (i.val+1)) :=
  s.result e hist

/-- A finite-height state machine with dependent branch indices and a certified save. -/
structure StateProgram (A : ℕ → Type*) (k b : ℕ)
    (Action : ∀ (i : Fin b), (Fin k → A i.val) → Type*)
    (Index : ∀ i c, Action i c → Type*)
    (Saved : ∀ i c s, Index i c s → A (i.val+1) → Prop) where
  /-- The public operation for the given tuple of actual child states. -/
  stage : ∀ i c, Action i c
  /-- New state of each attained branch. -/
  advance : ∀ i c, Index i c (stage i c) → A (i.val+1)
  /-- Physical storage correctness on that branch. -/
  sound : ∀ i c q, Saved i c (stage i c) q (advance i c q)

/-- A stored pack has the tensor, charged length, and concentration of the actual output. -/
def Saved (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
    (q : Choice (B := B) e view i c s) (x : A (i.val+1)) : Prop :=
  let y := physicalOutput (B := B) e view i c s q
  (∀ a, (view (i.val+1) x).pack.tensor a = y.pack.tensor a) ∧
    (view (i.val+1) x).length = y.length ∧ (view (i.val+1) x).concentration = y.concentration

/-- The finite-height adaptive state machine for physical cuts after input normalization. -/
abbrev Program := StateProgram A k b
  (fun (i : Fin b) (c : Fin k → A i.val) => Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
  (Choice (B := B) e view) (Saved (B := B) e view)

namespace Program

variable {e view} (F : Program (B := B) e view)

/-- The saved state retains the physical successor tensor pointwise. -/
theorem tensor (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    ∀ x, (view (i.val+1) (F.advance i c q)).pack.tensor x = ((F.stage i c).result e q).pack.tensor x :=
  (F.sound i c q).1

/-- The saved state retains the physical successor's charged length. -/
theorem length (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    (view (i.val+1) (F.advance i c q)).length = ((F.stage i c).result e q).length :=
  (F.sound i c q).2.1

/-- The saved state retains the physical successor's midpoint concentration. -/
theorem concentration (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    (view (i.val+1) (F.advance i c q)).concentration = ((F.stage i c).result e q).concentration :=
  (F.sound i c q).2.2

/-- Adaptive state transitions enumerate exactly the dense-input crossing choices. -/
noncomputable def system : System k b A where
  choose j hj c := ⟨(F.stage ⟨j,hj⟩ c).Index e,inferInstance,F.advance ⟨j,hj⟩ c⟩

/-- The step identity and the actual storage adapter prove the adaptive tensor invariant. -/
theorem exact : F.system.Exact (fun n a => (view n a).pack) := by
  intro j hj c x
  let i : Fin b := ⟨j,hj⟩
  apply ((F.stage i c).tensor_sum e x).trans
  exact Finset.sum_congr (congrArg (@Finset.univ ((F.stage i c).Index e)) (Subsingleton.elim _ _))
    fun q _ => (F.tensor i c q x).symm

/-- Reconstructing and summing every adaptive histogram on the sorted layouts computes
the tensor product of the original leaves with their original free ports. -/
theorem tensor_histories (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) (x : Ports (width bits k n)) :
    (parallelLeaves (fun a => (view 0 a).pack) n a).tensor x =
      ∑ q, (view n ((F.system.layer n).state ((F.system.histories n hn a).term q))).pack.tensor x :=
  F.system.tensor_histories _ F.exact n hn a x

/-- Concrete sorted-layout program with an additional dense save of each attained output.
The second sort is purely a storage reindexing and does not change the first allocation. -/
noncomputable def ofDenseClosed
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (stage : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val),
      Stage m (B i) (depth (i.val+1)) (fun a => (c a).val))
    (capacity : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val), (stage i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val) (q : (stage i c).Index e),
      ((stage i c).result e q).pack.layout.Edge ↪ Fin (capacity i c q))
    (closed : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val) (q : (stage i c).Index e),
      good (i.val+1) (((stage i c).result e q).dense (number i c q))) :
    Program (B := B) e (fun n (a : Adaptive.Program.Prepared good n) => a.val) where
  stage := stage
  advance i c q := ⟨((stage i c).result e q).dense (number i c q),closed i c q⟩
  sound i c q := ⟨((stage i c).result e q).dense_tensor (number i c q),
    ((stage i c).result e q).dense_length (number i c q),
    ((stage i c).result e q).dense_concentration (number i c q)⟩

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSpecializedDense.lean
section

/-! # Specializing a full history on the true sorted physical layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Adaptive Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k exp : ℕ} [NeZero D] {I P : Type} [Fintype I]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param]
    [Field K] [Field E]


variable {steps : ℕ} {A : ℕ → Type*} {Bin : Fin steps → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : PackedHistoryCircuit.Normalized.Program (B := Bin) e view)

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance denseReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

/-- Site, cable, external port and assignment bijections of the actual output save. -/
def Saved :=
  ∀ (i : Fin steps) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    Storage ((F.stage i c).result e q).pack.layout (view (i.val+1) (F.advance i c q)).pack.layout

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
    (save : Saved F)

/-- Apply the allocator in its sorted input order and store its actual output. -/
noncomputable def move :
    Replay.PublicTransition F.system (fun n a => (view n a).pack.layout) Team Param Gadget exp :=
  fun n hn c tags q => (save ⟨n,hn⟩ c q).tracked (stageOutput (F.stage ⟨n,hn⟩ c) tags e y hy pos q)

/-- The public sorted program and the independently specialized scalar tables
compute the same expansion on the same public histogram indices. -/
theorem move_exact (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) :
    Replay.PublicTransition.Exact F.system (fun n a => (view n a).pack.layout)
      (move (Team := Team) (Param := Param) (exp := exp) F y hy pos save) values := by
  intro n hn c tags x
  let i : Fin steps := ⟨n,hn⟩
  refine (stage_sum (F.stage i c) tags e y hy pos values lookup x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (Storage.tracked_tensor (save i c q)
    (stageOutput (F.stage i c) tags e y hy pos q) values x).symm)
  exact congrArg (@Fintype.elems ((F.stage i c).Index e)) (Subsingleton.elim _ _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenDenseEpoch.lean
section

/-!
# The quantitative epoch for stable-order input sorting and physical storage

These are the actual histories of the publicly ordered allocator. Both
coordinates are taken on its true output networks, and the error term
uses the concentrations of those histories' K predecessor networks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Filter Topology Shortening Adaptive PlacedStep
open scoped Classical

universe u

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
variable {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

namespace Program

variable (F : Program (B := B) e view)

/-- Physical length and concentration on the exact normalized histories. -/
noncomputable def batch : Batch k :=
  F.system.batch (fun j p => (view j p).length) (fun j p => (view j p).concentration)

/-- Each measured sorted child tuple and its actual saved histogram satisfy
the stage inequalities on the same node used in the tensor expansion. -/
theorem stageBounds {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
      let W := (∑ j, (view i.val (c j)).length) / k
      let X := childMaximum (fun j => view i.val (c j)) hk
      ((F.stage i c).result e q).length / k ≤ r*W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
      ((F.stage i c).result e q).concentration / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)) :
    F.batch.StageBounds hk r V C := by
  intro i z
  let c := fun j => (F.system.layer i.val).state (z.1 j)
  let q : (F.stage i c).Index e := z.2.2
  change (view (i.val+1) (F.advance i c q)).length / k ≤ _ ∧
    (view (i.val+1) (F.advance i c q)).concentration / k ≤ _
  rw [F.length i c q,F.concentration i c q]
  exact rows i c q

end Program

/-- The normalized length and concentration of every actual adaptive history.
The initial coefficients L and A are independent of the number of rounds.
The measurements are on the chosen input motions, before any matching or
profile expansion, and the bound is on the installed output networks. -/
theorem exists_physical_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (L A : ℝ), 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ) (Cin Cout : ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ n, states n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
      (F : Program (B := B) e view) (M V : ℝ), 0 ≤ M → 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk h ν (u i) (v i))) →
      ∀ a : Leaves k (states 0) b,
      allLeaves (fun z => (view 0 z).length ≤ M * L ∧ (view 0 z).concentration ≤ M * (Cin/weight)) b a →
      ∀ q : (F.system.histories b le_rfl a).Index,
        let p := view b ((F.system.layer b).state ((F.system.histories b le_rfl a).term q))
        (A*p.length + weight*Cout*p.concentration) / (k : ℝ)^b ≤ M/2 + E*V := by
  obtain ⟨ν,hν,h,hh,calibrate⟩ := Stage.measured_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,bound⟩ := exists_epoch_of_stage_bounds hν hL hA
  refine ⟨b,hb,?_⟩
  intro B _ u v Cin Cout hu hv hin hout
  choose C hC rows using fun i : Fin b => calibrate (B i) (u i) (v i) (hu i) (hv i)
  obtain ⟨weight,hw,E,hE,late⟩ := bound C Cin Cout hC hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k atK
  obtain ⟨hk,atK⟩ := atK
  refine ⟨hk,?_⟩
  intro P bits states depth view F M V hM hV htiles measure a ha q
  let W := fun n x => (view n x).length
  let X := fun n x => (view n x).concentration
  let test := fun z : states 0 => W 0 z ≤ M*L ∧ X 0 z ≤ M*(Cin/weight)
  let T := F.system.batchFrom W X test
  have stage := F.stageBounds (hk := hk) (C := C) (V := V)
    (r := max 0 (1-(ν/2)/2)) (fun i c q => rows i hk (fun j => view i.val (c j))
      (F.stage i c) (measure i c).some V (htiles i) q)
  have restricted := F.system.stageBounds_batchFrom W X test stage
  let t := (F.system.histories b le_rfl a).term q
  let node : T.Packs b := ⟨t,F.system.fromInputs_histories test b le_rfl a ha q⟩
  exact atK T M V hM hV (fun j _ z => (view j ((F.system.layer j).state z.val)).nonneg)
    restricted (fun z => z.property) node

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryDenseCodec.lean
section

/-! # Actual public histogram words on the sorted adaptive layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Packing BankCircuit Shortening Shortening.Adaptive Physical
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Normalized.Program (B := B) e view) {w : ℕ → ℕ}

/-- Every sorted interval allocator can represent its matched block count in its public word. -/
def Fits (w : ℕ → ℕ) : Prop := ∀ i c a, (F.stage i c).matched a < 2^w i.val

/-- Counts measured before stable sorting suffice for the same word room. -/
theorem fits_of_counts (hm : 0 < m) (room : ∀ i c a, SeedIntervals.count
    (raw (fun j => view i.val (c j))).layout (F.stage i c).bin a < 2^w i.val) : F.Fits w := by
  intro i c a
  rw [Stage.matched_eq]
  exact (CombiningStep.blocks_le_donor _ _ _ hm a).trans_lt (room i c _)

/-- An accepted histogram on the sorted physical source names precisely one attained term. -/
noncomputable def indices (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val) :
    {u : HistogramBits e (A := Seed I B depth i) (w i.val) // Accepted e (F.stage i c).matched u} ≃
      (F.system.choose i.val i.isLt c).Index :=
  branches e (F.stage i c).matched (room i c)

/-- The fixed-slot local encoder of the dense-before-cut system. -/
noncomputable def codec (room : F.Fits w) : Codec F.system (Pin I B depth e.count w) where
  word j h c q := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,h⟩).symm
    ((F.indices room ⟨j,h⟩ c).symm q).val
  injective j h c := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,h⟩).symm.injective.comp
    (Subtype.val_injective.comp (F.indices room ⟨j,h⟩ c).symm.injective)

/-- The static encoded count at every seed and identity term is the physical count used
by the selected replacement. This equality drives every successor serializer. -/
theorem word_count (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val)
    (q : (F.system.choose i.val i.isLt c).Index) (a : Seed I B depth i) (t : Fin e.count) :
    (q a).val t = ParseBatchSort.value (fields (e := e) w i ((F.codec room).word i.val i.isLt c q) a t) := by
  let E := F.indices room i c
  let u := E.symm q
  have hq := branches_count e (F.stage i c).matched (room i c) u a t
  change (E u a).val t = _ at hq
  rw [show E u = q from E.apply_symm_apply q] at hq
  let f := fields (e := e) (B := B) (depth := depth) (I := I) w i
  change (q a).val t = ParseBatchSort.value (f (f.symm u.val) a t)
  rwa [f.apply_symm_apply]

/-- The exact image of the public count encoder is the predicate tested by the physical
bank circuit after the disjoint input cable rows are sorted. -/
theorem word_image (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val) (g : Pin I B depth e.count w i.val → Bool) :
    (∃ q, g = (F.codec room).word i.val i.isLt c q) ↔
      Accepted e (F.stage i c).matched (fields (e := e) w i g) := by
  let E := F.indices room i c
  let f := fields (e := e) (B := B) (depth := depth) (I := I) w i
  constructor
  · rintro ⟨q,rfl⟩
    change Accepted e (F.stage i c).matched (f (f.symm (E.symm q).val))
    rw [f.apply_symm_apply]
    exact (E.symm q).property
  · intro h
    let u : {v // Accepted e (F.stage i c).matched v} := ⟨f g,h⟩
    refine ⟨E u,?_⟩
    change g = f.symm (E.symm (E u)).val
    rw [E.symm_apply_apply]
    exact (f.symm_apply_apply g).symm

/-- Local correctness of a checked physical pass is reduced to its real bank guard and
its physical row representation under the matching count values. No equality of layouts
from different interval orders is required. -/
theorem checked_local {W : ℕ → Type} [∀ j, Fintype (W j)] (room : F.Fits w)
    (rep : Represents A W) (steps : Steps k b W (Pin I B depth e.count w))
    (guard : ∀ (i : Fin b) (c : Fin k → A i.val) (y : Fin k → W i.val → Bool)
      (g : Pin I B depth e.count w i.val → Bool), (∀ j, rep i.val (y j) (c j)) →
      ((steps i.val i.isLt).eval (Sum.elim (fun p => y p.1 p.2) g) (.inr ()) = true ↔
        Accepted e (F.stage i c).matched (fields (e := e) w i g)))
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (y : Fin k → W i.val → Bool)
      (g : Pin I B depth e.count w i.val → Bool) (q : (F.stage i c).Index e),
      (∀ j, rep i.val (y j) (c j)) →
      (∀ a t, (q a).val t = ParseBatchSort.value (fields (e := e) w i g a t)) →
      rep (i.val+1) ((steps i.val i.isLt).eval (Sum.elim (fun p => y p.1 p.2) g) ∘ Sum.inl)
        (F.advance i c q)) :
    LocalCorrect (F.codec room) rep steps where
  valid j h c y g hy := (guard ⟨j,h⟩ c y g hy).trans (F.word_image room ⟨j,h⟩ c g).symm
  next j h c y g q hy he := by
    subst g
    exact rows ⟨j,h⟩ c y _ q hy (F.word_count room ⟨j,h⟩ c q)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenDenseCatalog.lean
section

/-!
# Successor catalog for interval allocation in the public dense order

The merged cables are reindexed by their stable public slots before intervals
are allocated. The actual profile inserted on these selected endpoints has
the finite canonical site catalog and preserves the same short-radius cap.
The proof tracks retained sites through their original whole-pack motion
and installed sites through the local projection of their own seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Framed Packing PackMotions CombiningStep
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m d k n : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (s : Stage m B.Bin d child)
    (ω : Fin k → Hecke.PackSample (lattice 1) elliptic (Cube D) (d+1) n)

private theorem projection_levelCast {I : Type} {a l : ℕ} (hl : a = l) (x : HyperbolicHost I) :
    levelCast hl (productProjection a x) = productProjection l x := by cases hl; rfl

/-- The dense directory preserves the actual positions of old sites. Thus each
retained site uses its original word number, even when its incident cables
have different sorted ordinals in the merged pack. -/
noncomputable def densePublicPlacement (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern (fun t : B.types => t.val.radius) B.chart n) S
      s.input s.label s.perm d s.placed := by
  let r := fun t : B.types => t.val.radius
  choose lifts hlifts hmem using fun i => exists_catalog_site_lifts (d+2*n) S ((child i).site) (sitesMem i)
  have hl (i) (v : (child i).pack.layout.Site) : productProjection ((d+1)+2*n) (lifts i v) = childSites child i v := by
    change _ = levelCast (Nat.add_right_comm d (2*n) 1) ((child i).site v)
    rw [←hlifts i v,projection_levelCast]
  exact {
    copyMotion := fun v => publicMoveCode r B.chart n ((ω v.1).1,(ω v.1).2.1)
    oldLift := fun v => lifts v.1 v.2
    oldDeck := fun v => deckRep (ω v.1).2.2
    oldType := fun v => hmem v.1 v.2
    moved := fun v => by
      rw [hold]
      change sampleMove (ω v.1) (childSites child v.1 v.2) = _
      rw [←hl,publicMoveCode_perm,publicMoveCode_matrix]
      exact sampleMove_projection (ω v.1) (lifts v.1 v.2)
    code := seedCode r B.chart n
    chartEq := fun a => hchart ▸ (publicPattern_chart r B.chart a).symm
    deck := fun a => deckRep a.1
    projects := fun a z => by rw [hproject]; rfl }

/-- Each output profile in the publicly ordered interval allocation has all
its relative sites in the same finite successor catalog and all its charged
cables within the common cap. The tracked output center is its true quotient
midpoint on this very sewn network. -/
theorem dense_result_catalog (e : PaidIdentity K D m)
    (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1) {ν : ℝ} (hν : ν ≤ 4)
    (fits : s.placed.fits s.input s.label s.perm s.orient h ν) (q : s.Index e) :
    Catalog.PlacedAt (B.successorSites n e) h (s.result e q) := by
  let r := fun t : B.types => t.val.radius
  let pat := publicPattern r B.chart n
  let pub := B.densePublicPlacement child s ω sitesMem hold hchart hproject
  have sites := Catalog.actual_sites e s.input s.label s.perm s.orient d pat S s.placed q
    pub.copyMotion pub.oldLift pub.oldDeck pub.oldType pub.moved pub.code pub.chartEq pub.deck pub.projects
  have short (c : s.input.layout.Edge) (hc : (s.label c).isSome = true) :
      dist (s.placed.old (s.input.layout.src c)) (s.placed.old (s.input.layout.dst c)) ≤ 2*h := by
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hc
    rw [s.placed.bin_length c a ha]
    exact mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)
  have bound := preserved_wire_cap e s.input s.label s.perm s.orient s.placed hν fits short q
  refine ⟨sites,bound,?_⟩
  intro c _
  let out := s.result e q
  exact (surfaceMidpoint_dist (out.site (out.pack.layout.src c)) (out.site (out.pack.layout.dst c))).1.le

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenDenseTemplates.lean
section

/-!
# Prepared geometry on the stable public cable order

Every possible sparse row embedding names the merged input before interval
allocation. A prepared stage returns its actual matched crossing, including
the given row capacity and names. The next relative catalog also survives
reindexing the attained output by the public storage directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K]
    {I P : Type} [Fintype I] {bits : P → ℕ} {e : PaidIdentity K D m}

/-- Finite geometric constants and motion tables at one publicly sorted stage. -/
structure StageTemplate (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ)
    (S : Finset (HyperbolicHost I)) where
  /-- Relative bin names inside one tile. -/
  Bin : Type
  /-- All such names have a fixed finite enumeration. -/
  [finite : Fintype Bin]
  /-- The uniformly valid next list of relative sites. -/
  nextSites : Finset (HyperbolicHost I)
  /-- Hecke word cutoff for this round. -/
  word : ℕ
  /-- Lowest admissible output level. -/
  floor : ℕ
  /-- Bound for the normalized ideal bin mean. -/
  meanFactor : ℝ
  /-- Bound for the chosen whole-pack motion deviation. -/
  motionFactor : ℝ
  /-- Both quantitative coefficients are nonnegative. -/
  nonneg : 0 ≤ meanFactor ∧ 0 ≤ motionFactor
  /-- Realize the stage on any actual ordered input, with closure on every histogram. -/
  run : ∀ (d : ℕ), floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*word)), (∀ i, PlacedAt S hCap (child i)) →
    ∀ (rows : ℕ) (slot : (raw child).layout.Edge ↪ Fin rows),
      ∃ s : Stage m Bin d child, s.rowCount = rows ∧ (∀ x, (s.slot x).val = (slot x).val) ∧
        Nonempty (Stage.Measurements s hk hSaving ν meanFactor motionFactor) ∧
        ∀ q : s.Index e, PlacedAt nextSites hCap (s.result e q)

attribute [instance] StageTemplate.finite

variable {hCap hSaving ν : ℝ}

/-- Ordered sequence of preparations, fixed before the fan-in and absolute level. -/
abbrev StagePath (b : ℕ) (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ) :=
  Adaptive.PreparedPath b (StageTemplate e I hCap hSaving ν) (fun _ t => t.nextSites)

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν)

/-- Cover level at stage j, including the final site-rounding drop. -/
def depth (last high j : ℕ) :=
  let word := fun i => (path.pattern i).word
  Adaptive.Levels.level word (high - Adaptive.Levels.totalDrop word last) last j

/-- A sufficient uniform starting depth for all rounds. -/
def threshold (last lastFloor : ℕ) :=
  Adaptive.Levels.totalDrop (fun i => (path.pattern i).word) last + (lastFloor + ∑ i, (path.pattern i).floor)

/-- The physical states, each accompanied by its prepared geometric validity. -/
abbrev State (P : Type) (bits : P → ℕ) (k last high j : ℕ) :=
  {p : PlacedPack D (Adaptive.Port k P j) (Adaptive.width bits k j) K I (path.depth last high j) //
    PlacedAt (path.catalog j) hCap p}

end StagePath

variable {d : ℕ} (p : PlacedPack D P bits K I d)

omit [NeZero D] [Field K] in
/-- Reindexing all cables at their public stored row preserves the geometric
input predicate, including every distinct charged midpoint and the common cap. -/
theorem placedAt_dense {S : Finset (HyperbolicHost I)} (hp : PlacedAt S hCap p)
    {rows : ℕ} (slot : p.pack.layout.Edge ↪ Fin rows) : PlacedAt S hCap (p.dense slot) := by
  let f := Names.denseSlot p.pack.layout slot
  refine ⟨hp.sites,?_,?_⟩
  · intro e he
    obtain ⟨x,rfl⟩ := f.surjective e
    have hs := p.dense_endpoints slot x
    have ha := (p.dense_marks slot x).1
    rw [hs.1,hs.2]
    exact hp.short x (ha ▸ he)
  · intro e he
    obtain ⟨x,rfl⟩ := f.surjective e
    have hs := p.dense_endpoints slot x
    have ha := p.dense_marks slot x
    obtain ⟨hc,hne⟩ := ((p.dense slot).active_iff _).mp he
    rw [hs.1,hs.2] at hne
    rw [ha.2,hs.1,hs.2]
    exact hp.midpoint x ((p.active_iff x).mpr ⟨ha.1 ▸ hc,hne⟩)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenDensePath.lean
section

/-!
# Installing a prepared program on the requested public row names

The input and saved-output directories supply their stable sparse row slots.
Any certificate carried by the selected measured stage, such as its exact
frame samples or a physical record bound, remains attached to that stage in
the program. All stored successor networks are the dense reindexing of the
particular profile reached in that public row order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {hCap hSaving ν : ℝ} {e : PaidIdentity K D m}

/-- A sparse public cable directory records the entire slot rectangle and the
stable occupied row of every real cable, including zero-width cables. -/
structure CableSlots {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (p : Pack D P bits K) where
  /-- Total number of rows, including padding. -/
  rows : ℕ
  /-- The occupied row of each real cable. -/
  number : p.layout.Edge ↪ Fin rows

/-- Canonical finite slots when an external consumer does not prescribe a directory. -/
noncomputable def CableSlots.all {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (p : Pack D P bits K) : CableSlots p :=
  ⟨Fintype.card p.layout.Edge,(Fintype.equivFin _).toEmbedding⟩

variable {S : Finset (HyperbolicHost I)}

/-- Move from the calculated input level of a stage to the level in its schedule. -/
theorem StageTemplate.atLevel (t : StageTemplate e I hCap hSaving ν S) {old next : ℕ}
    (he : old = next+2*t.word) (hf : t.floor ≤ next) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K I old) (hc : ∀ i, PlacedAt S hCap (child i))
    (dir : CableSlots (raw child)) :
    ∃ s : Stage m t.Bin next child, s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
      Nonempty (Stage.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
      ∀ q : s.Index e, PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact t.run next hf hk child hc dir.rows dir.number

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν) (last high : ℕ)
variable (before : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
  CableSlots (raw (fun j => (c j).val)))
variable (after : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val)
  (s : Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val))
  (q : s.Index e), CableSlots (s.result e q).pack)

/-- A program on the prepared levels and relative states of this exact path. -/
abbrev ProgramAt (P : Type) (bits : P → ℕ) (k last high : ℕ) :=
  Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val)

set_option maxHeartbeats 1200000 in
/-- Install each selected measured stage along with any additional local
certificate. This chooses the stable input and storage directories before
reading the corresponding profile index. -/
theorem exists_program_with (hk : 0 < k)
    (cert : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val) → Prop)
    (choose : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      ∃ s : Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val),
        s.rowCount = (before i c).rows ∧ (∀ x, (s.slot x).val = ((before i c).number x).val) ∧
        Nonempty (Stage.Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧
        cert i c s ∧ ∀ q : s.Index e, PlacedAt (path.pattern i).nextSites hCap (s.result e q)) :
    ∃ F : path.ProgramAt P bits k last high,
      (∀ i c, (F.stage i c).rowCount = (before i c).rows ∧ ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val) ∧
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor)) ∧
      (∀ i c, cert i c (F.stage i c)) ∧
      ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number) := by
  choose s cap slot M extra closed using choose
  let good := fun j (p : PlacedPack D (Adaptive.Port k P j) (Adaptive.width bits k j) K I (path.depth last high j)) =>
    PlacedAt (path.catalog j) hCap p
  let size := fun i c q => (after i c (s i c) q).rows
  let number := fun i c q => (after i c (s i c) q).number
  have hc (i : Fin b) (c : Fin k → path.State P bits k last high i.val) (q : (s i c).Index e) :
      good (i.val+1) (((s i c).result e q).dense (number i c q)) := by
    change PlacedAt (path.catalog (i.val+1)) hCap _
    rw [path.next i]
    exact placedAt_dense _ (closed i c q) _
  exact ⟨Program.ofDenseClosed good s size number hc,fun i c => ⟨cap i c,slot i c⟩,M,extra,fun _ _ _ => rfl⟩

/-- A sufficient starting threshold supplies the calculated stage depths,
including the final site motion. -/
theorem levels_at_start (lastFloor : ℕ) (hh : path.threshold last lastFloor ≤ high) :
    path.depth last high 0 = high ∧
      lastFloor ≤ high - Adaptive.Levels.totalDrop (fun i => (path.pattern i).word) last ∧
      (∀ i : Fin b, (path.pattern i).floor ≤ path.depth last high (i.val+1)) ∧
      (∀ j, Fintype.card (I → Deck (path.depth last high j+1)) ≤ Fintype.card (I → Deck (high+1))) := by
  let w := fun i => (path.pattern i).word
  let l := high - Adaptive.Levels.totalDrop w last
  obtain ⟨hs,hl,hf⟩ := Adaptive.Levels.of_start w last lastFloor (fun i => (path.pattern i).floor) hh
  exact ⟨hs,hl,hf,fun j => (Adaptive.Levels.tiles_le_start w I l last j).trans_eq
    (congrArg (fun v => Fintype.card (I → Deck (v+1))) hs)⟩

end StagePath
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenDenseFitted.lean
section

/-!
# Canonical crossings on the publicly sorted disjoint input

The public allocator sorts the merged input cables by occupied stable rows.
Only the endpoint data and bin tags are transported from the original
cables. The physical placement is rebuilt on the resulting interval
partition, so its hooks refer to precisely the slots selected in that order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive Hecke Packing CombiningStep PackMotions
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

namespace CanonicalPlacement

variable {D : ℕ} [NeZero D] {S T P : Type} [Fintype S] [Fintype T]
    {bits : P → ℕ} {K Q : Type*} [PseudoMetricSpace Q] {window : Set (HyperbolicHost (Cube D))}
    {rows : ℕ} (r : S → ℝ) (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin rows)
    (data : p.layout.Edge → Option (Segment T S window)) (old : p.layout.Site → Q)
    (project : T → HyperbolicHost (Cube D) → Q)

omit [NeZero D] [Fintype S] [Fintype T] in
/-- Relabeling every physical cable transports its two exact endpoint
realizations and true length, before selecting any sorted interval. -/
theorem Realizes.dense (realized : Realizes r p data old project) :
    Realizes r (DirectoryCircuit.densePack p slot) (data ∘ (Names.denseSlot p.layout slot).symm) old project := by
  let ep := Names.denseSlot p.layout slot
  have src (x : p.layout.Edge) : (Names.denseLayout p.layout slot).src (ep x) = p.layout.src x :=
    Names.src_slot p.layout _ _ x
  have dst (x : p.layout.Edge) : (Names.denseLayout p.layout slot).dst (ep x) = p.layout.dst x :=
    Names.dst_slot p.layout _ _ x
  constructor
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.src (ep x) = p.layout.src x from src x]
    exact realized.src x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.dst (ep x) = p.layout.dst x from dst x]
    exact realized.dst x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.src (ep x) = p.layout.src x from src x,
      show (DirectoryCircuit.densePack p slot).layout.dst (ep x) = p.layout.dst x from dst x]
    exact realized.length x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)

end CanonicalPlacement

namespace PreparedBins

variable {D m d n k rows : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows)

/-- Carried tags from the actual sampled children, before stable row sorting. -/
noncomputable abbrev publicBin :=
  jointBin (fun i => (child i).pack)
    (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω

/-- Exact type of the installation on the publicly reordered merged pack. -/
abbrev DensePlacement (m : ℕ) := Placement (m := m) (DirectoryCircuit.densePack (raw child) slot)
  (CutCircuit.denseBin (raw child).layout slot (B.publicBin child L ω))
  (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1))

/-- The physical stage selected by the public motion and the actual stable
input row injection. The permutation ranks the entire merged pack. -/
noncomputable def densePlacedStep (g : B.DensePlacement child L ω slot m) :
    Stage m B.Bin d child where
  rowCount := rows
  slot := slot
  bin := B.publicBin child L ω
  perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart
  positive := fun _ => true
  placed := g

omit [Field K] in
set_option maxHeartbeats 1000000 in
/-- At every sufficiently deep quotient and every sampled motion, the
actually sorted interval allocator has a fitted physical placement. Its
endpoint lifts are constructed from its own selected edges. -/
theorem dense_fitted {θ : ℝ} (hh : 0 ≤ h) (hη : η ≤ θ/4) :
    ∃ floor : ℕ, ∀ d ≥ floor, ∀ {n m k rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows), ∃ g : B.DensePlacement child L ω slot m,
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) ∧
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
      g.project = (fun a => tileProject a.1) ∧
      let s := B.densePlacedStep child L ω slot g
      g.fits s.input s.label s.perm s.orient h θ := by
  obtain ⟨floor,realizes⟩ := parallel_realizes (D := D) (K := K) (S := B.types) (2*h) (by linarith)
  refine ⟨floor,?_⟩
  intro d hd n m k rows P bits child L ω slot
  let input := fun i => (child i).pack
  let active := fun i => (child i).active
  let shape := fun w : Active input active => (L.kind w).val
  let r := fun t : B.types => t.val.radius
  let old := movedOld input ω (childSites child)
  let data := parallelData input active L.kind shape L.lift ω
  let p := raw child
  let ep := Names.denseSlot p.layout slot
  have re := realizes (d+1) (by omega) n k input active L.kind shape L.lift ω r (childSites child)
    (fun _ => rfl) (fun w => mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num))
    L.src L.dst
  have rd := re.dense r p slot data old tileProject
  have hbin : CanonicalPlacement.bin r B.chart (DirectoryCircuit.densePack p slot) (data ∘ ep.symm) =
      CutCircuit.denseBin p.layout slot (B.publicBin child L ω) :=
    congrArg (fun tag => tag ∘ ep.symm) (parallel_bin input active L.kind shape L.lift ω r B.chart)
  have fitted := CanonicalPlacement.exists_placement (m := m) r B.chart (DirectoryCircuit.densePack p slot)
    (data ∘ ep.symm) old tileProject tileProject_nonexpanding rd
    (fun t => ⟨t.val.positive.le,B.short _ t.property⟩) hη
  rw [hbin] at fitted
  obtain ⟨g,hg,hc,hp,hfit⟩ := fitted
  exact ⟨g,hg,hc,hp,hfit⟩

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI

end
