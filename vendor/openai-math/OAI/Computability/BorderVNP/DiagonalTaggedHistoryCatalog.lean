-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalSpecializedFlatReplay
import OAI.Computability.BorderVNP.ShortenDenseFitted
import OAI.Computability.BorderVNP.ShortenEpochRoundClosure
import OAI.Computability.BorderVNP.PackedHistogram
import OAI.Computability.BorderVNP.PackedSiteEpochs
import OAI.Computability.BorderVNP.DiagonalPayloadBound
import OAI.Computability.BorderVNP.ShortenStaticOldRows
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.PackedBankProfiles
import OAI.Computability.BorderVNP.CoverDeckChildFrames
import OAI.Computability.BorderVNP.CoverMotionProgram
import OAI.Computability.BorderVNP.PackedChoiceMux
import OAI.Computability.BorderVNP.CoverLorentzSiteLoad

-- OAI/Computability/BorderVNP/DiagonalExternalSewNormalized.lean
section

/-! # Host retention when sorting the incoming cables before every cut -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing CellEntries PackedHistoryCircuit.Normalized
open scoped Classical

variable {k D m d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (e : PaidIdentity K D m)

/-- The input sort, cut, and sewn profile keep every old host and port.
The sorted cable order affects which bits are cut but not the attachment
of an external port. -/
noncomputable def normalizedStage (s : Stage m B d' child) (q : s.Index e) :
    Retains (raw child).layout (s.result e q).pack.layout :=
  (Retains.store (Storage.dense (raw child).layout s.slot)).trans
    (⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => rfl⟩ : Retains s.input.layout (s.result e q).pack.layout)

variable {steps : ℕ} {A : ℕ → Type*} {Bin : Fin steps → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : PackedHistoryCircuit.Normalized.Program (B := Bin) e view) (save : DenseReplay.Saved F)

private noncomputable def savedState (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (q : (F.system.histories n hn a).Index) := (F.system.layer n).state ((F.system.histories n hn a).term q)

/-- Every prior sort and every actual public histogram in the normalized
history contributes its own real vertex address map. -/
noncomputable def normalizedAncestry :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
    (q : (F.system.histories n hn a).Index) →
    Retains (parallelLeaves (fun x => (view 0 x).pack) n a).layout (view n (savedState F n hn a q)).pack.layout
  | 0, _, _, _ => Retains.id _
  | n+1, hn, a, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => savedState F n hj.le (a j) (q.1 j)
    exact (Retains.parallel fun j => normalizedAncestry n hj.le (a j) (q.1 j)).trans
      ((normalizedStage e (F.stage i c) q.2).trans (Retains.store (save i c q.2)))

/-- Flattened original vertex addresses on the actual densely saved
terminal layout of this normalized history. -/
noncomputable def normalizedHosts (a : Fin (k^steps) → A 0)
    (q : (F.system.histories steps le_rfl (leavesEquiv k (A 0) steps a)).Index) :
    Retains (parallelPacks fun i => (view 0 (a i)).pack).layout
      (flattenPack steps (view steps (savedState F steps le_rfl (leavesEquiv k (A 0) steps a) q)).pack).layout :=
  (flatOriginal (fun x => (view 0 x).pack) steps a).trans
    (normalizedAncestry F save steps le_rfl (leavesEquiv k (A 0) steps a) q).flat

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenDenseSiteHistory.lean
section

/-!
# Exact terminal histograms after dense storage

A normalized program returns the publicly stored layout, with the same
external ports and valued tensor as the attained sorted crossing. Its
terminal history directly enumerates these stored networks. When storage
is a dense reindexing, their tracked midpoints remain canonical.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

omit [NeZero D] [Field K] in
/-- Saving the output in its sparse public slots preserves the canonical midpoint convention. -/
theorem canonical_dense {d rows : ℕ} (p : PlacedPack D P bits K I d)
    (slot : p.pack.layout.Edge ↪ Fin rows) (hc : p.canonical) : (p.dense slot).canonical := by
  intro e
  obtain ⟨x,rfl⟩ := (Names.denseSlot p.pack.layout slot).surjective e
  rw [(p.dense_marks slot x).2,(p.dense_endpoints slot x).1,(p.dense_endpoints slot x).2]
  exact hc x

namespace Program

variable (F : Program (B := B) e view)

/-- Histograms attained above this actual tuple of publicly ordered leaves. -/
abbrev Hist (flat : Fin (k^b) → A 0) := (F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).Index

/-- The terminal public state and its site placement, after the actual dense save. -/
noncomputable def terminal (flat : Fin (k^b) → A 0) (i : F.Hist flat) :=
  view b ((F.system.layer b).state ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term i))

/-- All attained terminal layouts, flattened on the public free labels, preserve the full input tensor. -/
theorem terminal_tensor (flat : Fin (k^b) → A 0) (x : Ports fun z : Fin (k^b) × P => bits z.2) :
    (parallelPacks (fun i => (view 0 (flat i)).pack)).tensor x =
      ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x :=
  F.system.tensor_flatHistories _ F.exact b le_rfl flat x

/-- A positive-stage saved state obtained by reindexing the selected sorted output
has the canonical midpoint used in the final rounded-width theorem. -/
theorem saved_canonical
    (slots : ∀ (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e),
      Σ r : ℕ, ((F.stage j c).result e q).pack.layout.Edge ↪ Fin r)
    (store : ∀ j c q, view (j.val+1) (F.advance j c q) =
      ((F.stage j c).result e q).dense (slots j c q).2)
    (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e) :
    (view (j.val+1) (F.advance j c q)).canonical := by
  exact (congrArg PlacedPack.canonical (store j c q)).mpr (canonical_dense _ _ (fun _ => rfl))

/-- Every attained final history has its canonical geometric midpoint if the last
state was saved by reindexing its true sorted profile. -/
theorem terminal_canonical (hb : 0 < b)
    (store : ∀ (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e),
      (view (j.val+1) (F.advance j c q)).canonical)
    (flat : Fin (k^b) → A 0) (i : F.Hist flat) : (F.terminal flat i).canonical := by
  cases b with
  | zero => omega
  | succ j =>
    let z := (F.system.histories (j+1) le_rfl (leavesEquiv k (A 0) (j+1) flat)).term i
    exact store ⟨j,z.2.1.down⟩ (fun a => (F.system.layer j).state (z.1 a)) z.2.2

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenDenseSiteCalibration.lean
section

/-!
# Site potential and exact flat tensor on the publicly sorted histories

Calibrate the number of rounds before selecting their finite catalogs, and
the common fan-in after the catalogs and final motion multiplier are fixed.
The conclusion applies to any specified family of valid final site motions
on these very terminal networks. It can therefore use the motions computed
by the public rounding circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Shortening Adaptive Packing Catalog Filter
open scoped Classical Topology
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]

/-- The site-to-site quantitative calibration on the dense public program.
Its width coefficient and initial move budget precede the height. Its error,
potential weight and fan-in follow the finite per-stage and final motion
constants. The bound uses the actual leaf maximum on the given input tuple. -/
theorem site_calibration (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν > (0:ℝ), ∃ H > (0:ℝ), ∀ L A : ℝ, 0 ≤ L → 0 ≤ A →
    ∃ b : ℕ, 0 < b ∧ ∀ {δ : ℝ} (hδ : 0 < δ) (B : Fin b → Type) [∀ i, Fintype (B i)]
      (u v : Fin b → ℝ) (Cout : ℝ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cout →
    ∃ weight > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
      (F : Program (B := B) e view) (V : ℝ), 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk H ν (u i) (v i))) →
      ∀ (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
        {d cap : ℕ} (out : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) d L A Cout cap),
        (∀ i, (out i).routes.potential weight / (k : ℝ)^b ≤
          maximumLeaf hk id (fun j => (sites j).routes.potential weight)/2 + E*V) ∧
        ∀ x : Ports (fun z : Fin (k^b) × P => bits z.2),
          (parallelPacks (fun i => (sites i).pack)).tensor x =
            ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x := by
  obtain ⟨ν,hν,H,hH,cal⟩ := exists_physical_epoch (I := I) e hm
  refine ⟨ν,hν,H,hH,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,coeff⟩ := cal L A hL hA
  refine ⟨b,hb,?_⟩
  intro δ hδ B finite u v Cout hu hv hout
  obtain ⟨weight,hw,E,hE,late⟩ := coeff B u v (Fintype.card (Hop I L δ)) Cout hu hv (Nat.cast_nonneg _) hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k hk
  obtain ⟨hk,bound⟩ := hk
  refine ⟨hk,?_⟩
  intro P fp bits states depth view F V hV tiles measured flat sites d cap out
  let M := maximumLeaf hk id (fun j => (sites j).routes.potential weight)
  have hM : 0 ≤ M := by
    let i : Fin (k^b) := ⟨0,pow_pos hk _⟩
    obtain ⟨hn,hx⟩ := (sites i).routes.nonneg_width_concentration
    exact (add_nonneg hn (mul_nonneg hw.le hx)).trans (leaf_le_maximum hk id (fun j => (sites j).routes.potential weight) i)
  have initial (i : Fin (k^b)) : (view 0 (flat i)).length ≤ M*L ∧ (view 0 (flat i)).concentration ≤
      M*(Fintype.card (Hop I L δ)/weight) := by
    rw [(sites i).realizes]
    exact ((sites i).routes.initial_placed_bounds hδ hL hw (leaf_le_maximum hk id (fun j => (sites j).routes.potential weight) i)).2
  have est := bound depth view F M V hM hV tiles measured (leavesEquiv k (states 0) b flat)
    (allLeaves_of_flat _ b flat initial)
  refine ⟨?_,fun x => (input_tensor (fun j => view 0 (flat j)) sites x).trans (F.terminal_tensor flat x)⟩
  intro i
  apply le_trans _ (est i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold SiteRoutes.potential
  exact (add_le_add (out i).width_le (mul_le_mul_of_nonneg_left (out i).concentration_le hw.le)).trans_eq
    (by rw [mul_assoc]; rfl)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenDenseSiteInputs.lean
section

/-!
# Initial site routes and terminal catalogs for publicly sorted epochs

The zero-stage state subdivides the given site route with its original
valued pack. Terminal catalog membership comes from the actually stored
successor, including the dense ordering of its saved cable directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.StagePath

open Crossing Cover Epoch Round Shortening Catalog Packing
open scoped Classical

variable {I : Type} [Fintype I] {D m b : ℕ} [NeZero D] {K : Type*} [Field K]
    {e : PaidIdentity K D m} {h H ν L : ℝ} (path : StagePath b e I h H ν)

/-- Each flat leaf of the sorted program starts at the given input pack and
site routes, with their exact original potential. -/
theorem initial_leaves (hh : 0 < h) :
    ∃ floor : ℕ, ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (w : ℝ) last high,
    path.depth last high 0 = high → floor ≤ high+1 →
    path.catalog 0 = SiteRoutes.startingSites I L h →
    ∀ (input : Fin (k^b) → Pack D P bits K) (routes : ∀ i, SiteRoutes (input i) I high L),
      ∃ flat : Fin (k^b) → path.State P bits k last high 0,
      ∃ initial : ∀ i, InitialSites (flat i).val L hh,
        (∀ i, (initial i).pack = input i) ∧ (∀ i, (initial i).routes.potential w = (routes i).potential w) ∧
        ∀ i, HEq (initial i).routes (routes i) := by
  obtain ⟨floor,init⟩ := SiteRoutes.initial_placedAt (L := L) I hh
  refine ⟨floor,?_⟩
  intro k P bits w last high hstart hfloor hc input routes
  let before := path.depth last high 0
  let r (i) : SiteRoutes (input i) I before L := Adaptive.reindexRoutes hstart.symm (routes i)
  let f (i) : path.State P bits k last high 0 := ⟨(r i).initialPlacedPack hh,by
    rw [hc]
    exact init before (hfloor.trans_eq (congrArg (·+1) hstart.symm)) (r i)⟩
  exact ⟨f,fun i => ⟨input i,r i,rfl⟩,fun _ => rfl,fun i => Adaptive.reindexRoutes_potential _ _ w,
    fun i => Adaptive.reindexRoutes_heq _ _⟩

/-- The same finite segment catalog covers every attained stored terminal
state, uniformly before fan-in, absolute levels, input packs and histograms. -/
theorem terminal_catalog (hh : 2*h ≤ 1/4) :
    ∃ V : Set (SegmentType I), V.Finite ∧
      ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (last high : ℕ)
        (F : path.ProgramAt P bits k last high)
        (flat : Fin (k^b) → path.State P bits k last high 0) (i : F.Hist flat),
        FitsCatalog (F.terminal flat i) V (1/4) := by
  obtain ⟨V,hV,h⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  refine ⟨V,hV,?_⟩
  intro k P bits last high F flat i
  let z := (F.system.histories b le_rfl (Adaptive.leavesEquiv k (path.State P bits k last high 0) b flat)).term i
  let state := (F.system.layer b).state z
  change FitsCatalog state.val V (1/4)
  intro c
  obtain ⟨act,distinct⟩ := (state.val.active_iff c.val).mp c.property
  have short := state.property.short _ act
  exact ⟨short.trans hh,h _ _ _ (state.property.sites _) (state.property.sites _) distinct short⟩

end PackedHistoryCircuit.Normalized.StagePath

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicStageTrace.lean
section

/-!
# A publicly selected sample produces its own measured stable-order crossing

The labels and sample choices are inputs, as are the public sparse row
IDs. The witness returns the physical geometry for this very tuple. The
joint bin counts, means and old vertex motions are evaluated before
reordering; its output and hooks are the ones selected after reordering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)
variable {k m d n rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- The physical (6.2) test for the decoded endpoint labels and the selected
motions, in the exact true finite sample law used by the child count banks. -/
def SampleDeviation (hk : 0 < k) (v : ℝ) : Prop :=
  let input := fun i => (child i).pack
  let active := fun i => (child i).active
  Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
    SeedIntervals.count (raw child).layout (B.publicBin child L ω) a / k -
    binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n) a) ≤
    v * PlacedStep.childMaximum child hk / Real.sqrt k

variable (slot : (raw child).layout.Edge ↪ Fin rows)

/-- The traced actual step for prescribed labels, samples and public cable
rows. Its bin function and all new slot attachments are those of the
canonical installation on the publicly sorted merged network. -/
structure DenseTrace (s : Stage m B.Bin d child) where
  /-- Canonical placement with endpoint lifts for this sorted interval allocation. -/
  geometry : B.DensePlacement child L ω slot m
  /-- The chosen physical network step is exactly the installation from these data. -/
  realizes : s = B.densePlacedStep child L ω slot geometry
  /-- The old sites are the actual selected whole-pack motions. -/
  moved : geometry.old = movedOld (fun i => (child i).pack) ω (childSites child)
  /-- The fixed chart lookup uses the selected relative bins. -/
  chart : geometry.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart
  /-- Every inserted site uses the canonical tile deck projection. -/
  project : geometry.project = fun a => tileProject a.1

omit [Field K] in
set_option maxHeartbeats 1200000 in
/-- Fixed-sample geometry and measured (6.3) inputs for any actual public
row order. Only the measured deviation of the prescribed samples is
required. The shape, wire-width selection and moves never depend on local
field entries. -/
theorem eventually_dense_samples {θ : ℝ} (hh : 0 ≤ h) (hη : η ≤ θ/4) :
    ∀ᶠ n in atTop, ∃ floor : ℕ, ∃ u : ℝ, 0 ≤ u ∧ ∀ d ≥ floor, ∀ {k m rows : ℕ} (hk : 0 < k)
      {P : Type} {bits : P → ℕ} (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
      (slot : (raw child).layout.Edge ↪ Fin rows) (v : ℝ), B.SampleDeviation child L ω hk v →
      ∃ s : Stage m B.Bin d child, Nonempty (B.DenseTrace child L ω slot s) ∧
        Nonempty (Stage.Measurements s hk h θ u v) := by
  obtain ⟨l₂,dense⟩ := B.dense_fitted (K := K) hh hη
  filter_upwards [B.eventually_measured_samples (K := K) hh hη] with n run
  obtain ⟨l₁,u,hu,measured⟩ := run
  refine ⟨max l₁ l₂,u,hu,?_⟩
  intro d hd k m rows hk P bits child L ω slot v dev
  obtain ⟨rawG,old₁,chart₁,proj₁,⟨M⟩⟩ := measured d ((le_max_left ..).trans hd) (m := m) hk child L ω v dev
  obtain ⟨g,old₂,chart₂,proj₂,fit⟩ := dense d ((le_max_right ..).trans hd) (m := m) child L ω slot
  let s := B.densePlacedStep child L ω slot g
  let r := B.placedStep child L ω rawG
  refine ⟨s,⟨⟨g,rfl,old₂,chart₂,proj₂⟩⟩,?_⟩
  exact Stage.measurements_dense s r M rfl rfl (old₂.trans old₁.symm) (chart₂.trans chart₁.symm)
    (proj₂.trans proj₁.symm) fit

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundDenseRecords.lean
section

/-!
# Per-tile records of the publicly sorted dense physical step

The stable sorting of the merged real cable list preserves every moved
vertex record and both incident endpoint records. The dense midpoint
measurements feed the quotient sewing estimate on the selected dense
partition. The output records below are consequently those installed
on that same sorted histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Shortening.SeedIntervals
open BorderVNP.Shortening.CombiningStep BorderVNP.Packing
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)

/-- Prior record counts installed on the dense histogram's retained and new boxes. -/
noncomputable def resultPrior (prior : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  sewnPrior e s.matched (p := pieces (m := m) s.input s.label s.perm)
    (partition s.input.layout s.label s.perm m) (bundle s.input.layout s.label s.perm m s.orient) q
    (fun v => prior v.1 v.2)

/-- Retained private data and term-table uses for the actual selected dense histogram. -/
noncomputable def resultPayload (payload : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  sewnPayload e s.matched (p := pieces (m := m) s.input s.label s.perm)
    (partition s.input.layout s.label s.perm m) (bundle s.input.layout s.label s.perm m s.orient) q
    (fun v => payload v.1 v.2)

/-- The dense physical output's actual public or expanded records at a product tile. -/
noncomputable def resultLocalRecords [Fintype P] (expanded : Bool)
    (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (o : I → Deck (d'+1)) :=
  localRecords (s.result e q).pack.layout expanded (s.resultPrior e q prior) (s.resultPayload e q payload)
    (fun v => productTileName d' ((s.result e q).site v) = o)

/-- The uniform record-factor contract for the public-order normalized physical step. -/
def RecordFactor (C : ℕ) : Prop :=
  ∀ [Fintype P] (q : s.Index e) (ex : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
    (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
      (fun v => productTileName d ((child i).site v) = t) ≤ M) →
    ∀ o, 1+s.resultLocalRecords e q ex prior payload o ≤ C*k*(1+M)

end PackedHistoryCircuit.Normalized.Stage

namespace Shortening.PreparedBins

open BorderVNP.Cover BorderVNP.Cover.Frame BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Hecke
open BorderVNP.Packing Framed PackMotions CombiningStep BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (e : PaidIdentity K D m)

/-- For all sufficiently deep outputs, any physically measured stable-order step with the
chosen whole-pack motion satisfies the record certificate on its own installed histograms.
One factor works for all child layouts, row injections, fan-ins and original bit widths. -/
theorem dense_result_localRecords (n : ℕ) (hm : 0 < m) {ν : ℝ} (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ (d : ℕ), 0 < d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (s : Stage m B.Bin d child)
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
      s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      ∀ {u v : ℝ}, Stage.Measurements s hk h ν u v → s.RecordFactor e C := by
  obtain ⟨C,cap⟩ := physical_quotient_record_cap (I := Cube D) (B := B.Bin) e hm h ν hh hν
  obtain ⟨N,move⟩ := moved_children_localRecords D n
  refine ⟨C*(1+N),?_⟩
  intro d hd k hk P bits child s ω hold u v measured
  cases d with
  | zero => omega
  | succ d =>
    intro _ q ex prior payload M oldCap o
    have moved := move d child ω prior payload ex M oldCap
    have dense (t : Cube D → Deck (d+2)) : localRecords s.input.layout ex
        (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
        (fun v => productTileName (d+1) (s.placed.old v) = t) ≤ N*k*M := by
      apply (Names.localRecords_denseLayout (raw child).layout s.slot ex (fun v => prior v.1 v.2)
        (fun v => payload v.1 v.2) (fun v => productTileName (d+1) (s.placed.old v) = t)).le.trans
      rw [hold]
      exact moved t
    have out := cap (d+1) s.input s.label s.perm s.orient s.placed measured.fits measured.oldMid
      (fun c a hc => (measured.midpoint c a hc).2) measured.center q ex
      (fun v => prior v.1 v.2) (fun v => payload v.1 v.2) (N*k*M) dense o
    have hbase : 1 ≤ (1+N)*k := by simpa using Nat.mul_le_mul (show 1 ≤ 1+N by omega) hk
    have hinc : N*k ≤ (1+N)*k := Nat.mul_le_mul_right k (by omega)
    calc
      _ ≤ C*(1+N*k*M) := out
      _ ≤ C*((1+N)*k+(1+N)*k*M) := Nat.mul_le_mul_left C (Nat.add_le_add hbase (Nat.mul_le_mul_right M hinc))
      _ = _ := by ring

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenDenseSourceReceipts.lean
section

/-!
# Joint receipt for the actual public sorting and motion selection

For any decoded endpoint labels and any samples certified by the public
deviation test, the same installed sorted network carries the geometric
trace, quantitative row inputs, per-tile record bound and next catalog.
This holds uniformly before its fan-in, wire widths and quotient level
are supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (e : PaidIdentity K D m)
variable {k d n rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows)

/-- Evidence on one installed network for the exact source labels, Hecke
samples, and stable row names that produced it. -/
structure DenseReceipt (s : Stage m B.Bin d child) (hk : 0 < k) (H ν u v : ℝ) (C : ℕ) where
  /-- Public motion, old positions and canonical chart of this actual step. -/
  trace : B.DenseTrace child L ω slot s
  /-- Its physical row measurements at the common saving scale. -/
  measure : Stage.Measurements s hk H ν u v
  /-- One bound for all predecessor site payloads and all attained profiles. -/
  records : s.RecordFactor e C
  /-- Every actual output, including its midpoint positions, meets the successor catalog. -/
  closure : ∀ q : s.Index e, Catalog.PlacedAt (B.successorSites n e) h (s.result e q)

set_option maxHeartbeats 1400000 in
/-- After the catalog fixes the word cutoff, choose the depth, record and
mean constants once. Every computed sample satisfying (6.2) gives a joint
receipt on the sorted network, without choosing new labels or a new motion. -/
theorem eventually_dense_receipts {H ν θ : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H)
    (ht : 0 ≤ θ) (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    ∀ᶠ n in atTop, ∃ floor C : ℕ, ∃ u : ℝ, 0 ≤ u ∧ 0 < floor ∧ ∀ d ≥ floor,
      ∀ {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      (∀ i, Catalog.PlacedAt S h (child i)) →
      ∀ (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
      (slot : (raw child).layout.Edge ↪ Fin rows) (v : ℝ), B.SampleDeviation child L ω hk v →
      ∃ s : Stage m B.Bin d child, Nonempty (B.DenseReceipt e child L ω slot s hk H ν u v C) := by
  filter_upwards [B.eventually_dense_samples (K := K) hh hη] with n install
  obtain ⟨l,u,hu,run⟩ := install
  obtain ⟨C,records⟩ := B.dense_result_localRecords e n hm hh ht
  refine ⟨max 1 l,C,u,hu,(by omega),?_⟩
  intro d hd k rows hk P bits child hchild L ω slot v dev
  obtain ⟨s,⟨trace⟩,⟨small⟩⟩ := run d ((le_max_right ..).trans hd) (m := m) hk child L ω slot v dev
  have moved : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child) := by
    rw [trace.realizes]; exact trace.moved
  have chart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart := by
    rw [trace.realizes]; exact trace.chart
  have project : s.placed.project = fun a => tileProject a.1 := by
    rw [trace.realizes]; exact trace.project
  let wide : Stage.Measurements s hk H ν u v :=
    {small with fits := s.placed.fits_mono s.input s.label s.perm s.orient hH hθ small.fits}
  exact ⟨s,⟨⟨trace,wide,records d (by omega) hk child s ω moved small,fun q =>
    B.dense_result_catalog child s ω e (fun i => (hchild i).sites) moved chart project hsafe small.fits q⟩⟩⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundDenseReplay.lean
section

/-!
# Replaying actual retained records through a publicly normalized program

Each chosen dense histogram produces its own sewn fields on the actual
first, sorted input. Its saved result has a second specified public row
injection. The latter preserves every per-tile record count. Recursion
down the attained profile index uses its very child selectors, so separate
occurrences of a leaf may carry distinct input fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- The actual public destination row numbers and dense stored result at every histogram. -/
structure SaveNames where
  /-- Length of the actual public destination cable directory. -/
  capacity : ∀ (i : Fin b) (c : Fin k → A i.val), (F.stage i c).Index e → ℕ
  /-- Distinct actual physical cables have distinct directory rows. -/
  number : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    ((F.stage i c).result e q).pack.layout.Edge ↪ Fin (capacity i c q)
  /-- The saved physical state is precisely the sewn output reordered by these rows. -/
  stored : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    view (i.val+1) (F.advance i c q) = ((F.stage i c).result e q).dense (number i c q)

/-- Transfer the sewn fields through the second public ordering at save time. -/
noncomputable def saveData (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (r : ∀ j, RecordData (view i.val (c j)).pack.layout) :
    RecordData (view (i.val+1) (F.advance i c q)).pack.layout :=
  transferData (S.stored i c q).symm
    ⟨(F.stage i c).resultPrior e q (fun j => (r j).prior),
      (F.stage i c).resultPayload e q (fun j => (r j).payload)⟩

set_option maxHeartbeats 2000000 in
/-- One selected dense step, including the actual second row sort on its saved result,
inherits the per-tile cap with its prepared record factor times the fan-in. -/
theorem savedRecordFactor (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (r : ∀ j, RecordData (view i.val (c j)).pack.layout) (ex : Bool) {T C : ℕ}
    (hT : 0 < T) (cert : (F.stage i c).RecordFactor e C)
    (old : ∀ j, RecordsWithin (view i.val (c j)) (r j) ex T) :
    RecordsWithin (view (i.val+1) (F.advance i c q)) (F.saveData S i c q r) ex (C*k*T) := by
  let result := (F.stage i c).result e q
  let prior := (F.stage i c).resultPrior e q (fun j => (r j).prior)
  let payload := (F.stage i c).resultPayload e q (fun j => (r j).payload)
  have cap := cert q ex (fun j => (r j).prior) (fun j => (r j).payload) (T-1) (fun j t => by
    have ht := old j t
    have he : localRecords (view i.val (c j)).pack.layout ex (r j).prior (r j).payload
        (fun v => productAddress (depth i.val) ((view i.val (c j)).site v) = t) ≤ T-1 := by omega
    convert! he using 1)
  rw [show 1+(T-1) = T by omega] at cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  let test (v : result.pack.layout.Site) := productAddress (depth (i.val+1)) (result.site v) = t
  let f := portFintype (P := P) (k := k) (b := i.val+1)
  let counts (inst : Fintype (Fin k × Port k P i.val)) := 1+@localRecords D _ inst _ result.pack.layout ex prior payload test
  have same := congrArg counts (Subsingleton.elim f (instFintypeProd (Fin k) (Port k P i.val)))
  have raw : counts f ≤ C*k*T := same.le.trans (cap t)
  have sorted := @Names.localRecords_denseLayout D (S.capacity i c q) (Port k P (i.val+1)) (width bits k (i.val+1))
    result.pack.layout (S.number i c q) f ex prior payload test
  exact (congrArg (1+·) sorted).le.trans raw

/-- The actual ordinal in a normalized public profile tree above a flat input subarray. -/
abbrev FlatHist (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) :=
  (F.system.histories n hn (leavesEquiv k _ n flat)).Index

/-- Stored physical pack on the original history ordinal. -/
noncomputable def flatPack (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (q : F.FlatHist n hn flat) :=
  view n ((F.system.layer n).state ((F.system.histories n hn (leavesEquiv k _ n flat)).term q))

set_option maxHeartbeats 2000000 in
/-- Evaluate the sewn public and expanded record maps on the exact selected dense histogram,
then store them using that histogram's actual second row numbering. -/
noncomputable def replayRecords (S : F.SaveNames) :
    ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
      (_fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat),
      RecordData (F.flatPack n hn flat q).pack.layout
  | 0, _, _, fields, _ => fields 0
  | n+1, hn, flat, fields, q => by
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := replayRecords S n (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    exact F.saveData S i c q.2 r

set_option maxHeartbeats 2000000 in
/-- The actual record fields on every normalized histogram, including its saved second
sort, satisfy the finite tree bound in either counting mode. -/
theorem replayRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (fields i) ex T) (q : F.FlatHist n hn flat) :
    RecordsWithin (F.flatPack n hn flat q) (F.replayRecords S n hn flat fields q) ex
      ((1+∑ i, C i*k)^n*T) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,replayRecords]
    exact old 0
  | succ n ih =>
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := F.replayRecords S n (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    let A := 1+∑ i, C i*k
    have hchild (j : Fin k) : RecordsWithin (view n (c j)) (r j) ex (A^n*T) :=
      ih (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (fun x => old _) (q.1 j)
    have next := F.savedRecordFactor S i c q.2 r ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0 < 1) _) _) hT)
      (cert i c) hchild
    have hci : C i*k ≤ A := (single_le_sum (f := fun j => C j*k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)
    intro t
    apply (next t).trans
    exact (Nat.mul_le_mul_right (A^n*T) hci).trans_eq (by dsimp only [A]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundDenseSiteRecords.lean
section

/-!
# Original and returned site records for the normalized dense program

The initial equality subdivision installs records on the actual flat
leaves. Each true dense histogram replays its own normalized steps and
destination saves. Final site rounding and flat port labelling preserve the
per-tile cap with the same fixed factor as in the geometric epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- Actual sewn fields carried by a true dense terminal histogram above the original site leaves. -/
noncomputable def siteRecords (S : F.SaveNames) {L δ : ℝ} {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (q : F.Hist flat) :
    RecordData (F.terminal flat q).pack.layout :=
  F.replayRecords S b le_rfl flat (fun i => (sites i).installedData (fields i)) q

/-- The actual per-tile record certificate on the original terminal dense ordinal, for the
same final site motion as the length estimate and the same row-major flat port relabelling. -/
theorem siteRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) {d : ℕ} {L δ W X : ℝ} {H : ℕ} {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hin : ∀ i t, localRecords (sites i).pack.layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (q : F.Hist flat) (out : SiteOutput (F.terminal flat q) d L W X H) :
    let r := F.siteRecords S flat sites fields q
    ∀ t, 1+localRecords (flattenPack b (F.terminal flat q).pack).layout ex r.prior r.payload
        (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ epochRecordFactor I L δ (fun i => C i*k) H*(1+M) := by
  intro r t
  let factor := 1+∑ i, C i*k
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hinit : 0 < init := by dsimp only [init]; positivity
  have old := fun i => (sites i).installedData_within (fields i) ex M (hin i)
  have replay := F.replayRecords_bound S C cert ex init hinit b le_rfl flat (fun i => (sites i).installedData (fields i)) old q
  have hpos : 0 < factor^b*init := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hinit
  exact (flat_output_record_bound (F.terminal flat q) out r ex hpos replay t).trans_eq
    (by unfold epochRecordFactor; dsimp only [init,factor]; ring)

/-- Every intermediate normalized physical state has the same bound, for every choice of
a subarray of the original site leaves and every actual public profile of that subtree. -/
theorem intermediateSiteRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) {L δ : ℝ} (H : ℕ) {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hin : ∀ i t, localRecords (sites i).pack.layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ b) (pick : Fin (k^n) → Fin (k^b)) (q : F.FlatHist n hn (flat ∘ pick)) :
    RecordsWithin (F.flatPack n hn (flat ∘ pick) q)
      (F.replayRecords S n hn (flat ∘ pick) (fun i => (sites (pick i)).installedData (fields (pick i))) q)
      ex (epochRecordFactor I L δ (fun i => C i*k) H*(1+M)) := by
  let factor := 1+∑ i, C i*k
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hinit : 0 < init := by dsimp only [init]; positivity
  have hf : 0 < factor := Nat.add_pos_left (by decide) _
  have old := fun i => (sites (pick i)).installedData_within (fields (pick i)) ex M (hin (pick i))
  have replay := F.replayRecords_bound S C cert ex init hinit n hn (flat ∘ pick)
    (fun i => (sites (pick i)).installedData (fields (pick i))) old q
  intro t
  apply (replay t).trans
  calc
    factor^n*init ≤ factor^b*init := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hf hn)
    _ ≤ (1+H)*(factor^b*init) := Nat.le_mul_of_pos_left _ (by omega)
    _ = _ := by unfold epochRecordFactor; dsimp only [factor,init]; ring

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDenseStagePayload.lean
section

/-!
# Scalar multiplicities in a field-specialized dense crossing

The tag at a retained site is the child table at its reconstructed local
wires. Each new paid box contributes one scalar factor per selected copy,
exactly the population charged to that site's sewn payload. This bound
applies to every assignment of the local inputs of the actual tagged table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.SeedIntervals Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

variable {Param Gadget : Type*}

private theorem guarded_counter (ok : Prop) [Decidable ok] (g : Gadget) :
    (counters (if ok then (1 : Entry Param Gadget) else 0)).2 g ≤ 0 := by
  split <;> rfl

/-- Every copy contributes at most one occurrence of a fixed scalar
position, including when different addresses use the same position. -/
theorem gadget_product_count_le {n : ℕ} (position : Fin n → Gadget) (g : Gadget) :
    (counters (∏ i, gadget (Param := Param) (position i))).2 g ≤ n := by
  rw [counters_prod (fun i => gadget (Param := Param) (position i)) (fun _ => WithZero.coe_ne_zero),
    counters_passed,Finsupp.finsetSum_apply]
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum fun i _ => by
      simp only [gadget,counters_passed,Finsupp.single_apply]
      split <;> omega
    _ = _ := by simp

/-- The two Boolean guard types have zero scalar count. Each paid tensor
box has count bounded by the number of occurrences of its selected term. -/
theorem profileTags_payloadBound {D m : ℕ} {E : Type*} [Field E] (e : PaidIdentity E D m)
    (position : e.Entry → Gadget) (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) :
    PayloadBound (profileTags (Param := Param) e position j p first) (bankUses e j p) := by
  intro v z x g
  rcases v with ⟨⟩ | u | ⟨a,v⟩
  · exact guarded_counter _ g
  · exact guarded_counter _ g
  · exact gadget_product_count_le (n := p a) _ g

namespace DenseReplay

variable {D m k d next exp : ℕ} [NeZero D] {I P B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param] [Field K] [Field E]
    {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

omit [Field K] in
/-- The unaltered old-site counter bound after parallel joining and
sorting all sparse cable IDs into the interval allocator's order. -/
theorem ordered_payloadBound (payload : ∀ i, (child i).pack.layout.Site → ℕ)
    (old : ∀ i, PayloadBound (input i).tags (payload i)) :
    PayloadBound (ordered s input).tags (fun v => payload v.1 v.2) := by
  have mergedBound : PayloadBound (merged input).tags (fun v => payload v.1 v.2) :=
    fun v _ _ g => old v.1 v.2 _ _ g
  exact mergedBound.stored (Storage.dense (raw child).layout s.slot)

set_option maxHeartbeats 600000 in
/-- For every histogram of the reference-field physical stage, each scalar
count in the actual specialized tagged output is bounded by its particular
retained payload or paid term-copy charge. Different entries may use the same scalar position. -/
theorem stageOutput_payloadBound (q : s.Index e) (payload : ∀ i, (child i).pack.layout.Site → ℕ)
    (old : ∀ i, PayloadBound (input i).tags (payload i)) :
    PayloadBound (stageOutput s input e y hy pos q).tags (s.resultPayload e q payload) := by
  have h := ordered_payloadBound s input payload old
  intro v z x g
  rcases v with v | ⟨a,v⟩
  · dsimp only [stageOutput,roundTags,seedTags,Network.sewTables,Network.cutTables,roundPieces,
      Network.bandTables,Stage.resultPayload,sewnPayload,Sum.elim_inl]
    exact h v _ _ g
  · dsimp only [stageOutput,roundTags,seedTags,Network.sewTables,seedInner,AddressPartition.parallelTables,
      Bundle.exposeTables,Stage.resultPayload,sewnPayload,Sum.elim_inr]
    apply (profileTags_payloadBound (e.specialize y hy) pos (s.matched a) (q a).val (0,false) v _ _ g).trans_eq
    rcases v with v | v | ⟨term,v⟩ <;> rfl

end DenseReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankCircuit.lean
section

/-! # Writing the public cable rectangle for each paid profile bank

Only the three cable-width formulas depend on the matched size and histogram.
The row number and both site names are fixed arithmetic addresses in the rectangles
reserved by the combining step. All four columns are emitted on the same Boolean frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Word ParseBatchSort VPVNP.VerifierNetwork Shortening Shortening.StaticRows

/-- The four word columns of a bank cable in the public directory. -/
inductive Column where
  | row | source | destination | width
  deriving DecidableEq

instance : Fintype Column :=
  ⟨{.row,.source,.destination,.width}, by intro c; cases c <;> simp⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)

/-- Input field and fixed multiplier for a cable-width computation. The absent field
is the number of matched blocks; a present field is a particular histogram count. -/
def operand : TemplateEdge e → Option (Fin e.count) × ℕ
  | .inl _ => (none,Nat.clog 2 e.count)
  | .inr (.inl (a,_)) => (some a,m)
  | .inr (.inr ⟨a,z⟩) => (some a,(e.net a).width z)

variable {A : Type*} (seed : A → ℕ) (oldSites oldEdges : ℕ)

private noncomputable def siteAddress (a : A) (v : TemplateSite e) : ℕ :=
  oldSites + ((Fintype.equivFin (TemplateSite e) v).val + Fintype.card (TemplateSite e) * seed a)

private noncomputable def edgeAddress (a : A) (u : TemplateEdge e) : ℕ :=
  let r := oldEdges * (2*D+1)
  (r+r) + (r + ((Fintype.equivFin (TemplateEdge e) u).val + Fintype.card (TemplateEdge e)*seed a))

/-- The public name, endpoints and width of one bank edge. -/
noncomputable def read (a : A) (u : TemplateEdge e) (fields : Option (Fin e.count) → ℕ) : Column → ℕ
  | .row => edgeAddress e seed oldEdges a u
  | .source => siteAddress e seed oldSites a (templateSrc e u)
  | .destination => siteAddress e seed oldSites a (templateDst e u)
  | .width => templateWidth e (fields none) (fun t => fields (some t)) u

private noncomputable def expression (a : A) (u : TemplateEdge e) : Column → WidthExpr (Option (Fin e.count))
  | .row => .const (edgeAddress e seed oldEdges a u)
  | .source => .const (siteAddress e seed oldSites a (templateSrc e u))
  | .destination => .const (siteAddress e seed oldSites a (templateDst e u))
  | .width => PoolCircuit.scaleExpr (operand e u).1 (operand e u).2

private theorem product_width (u : TemplateEdge e) (x : Option (Fin e.count) → ℕ) :
    (operand e u).2 * x (operand e u).1 = templateWidth e (x none) (fun t => x (some t)) u := by
  rcases u with _ | ⟨_,_⟩ | ⟨_,_⟩ <;> exact Nat.mul_comm _ _

private theorem expression_eval (a : A) (u : TemplateEdge e) (c : Column) (x : Option (Fin e.count) → ℕ) :
    (expression e seed oldSites oldEdges a u c).eval x = read e seed oldSites oldEdges a u x c := by
  cases c <;> first | rfl | exact (PoolCircuit.scale_eval _ _ _).trans (product_width e u x)

private theorem expression_fits (a : A) (u : TemplateEdge e) (c : Column) (w : ℕ)
    (x : Option (Fin e.count) → ℕ) (hx : ∀ i, x i < 2^w) (hc : read e seed oldSites oldEdges a u x c < 2^w) :
    (expression e seed oldSites oldEdges a u c).Fits w x := by
  cases c <;> first | exact hc | exact PoolCircuit.scale_fits w x _ _ (hx _) ((product_width e u x).trans_lt hc)

/-- Static bound for the arithmetic expression of each output column. -/
def nodeBudget (u : TemplateEdge e) : ℕ :=
  (PoolCircuit.scaleExpr (operand e u).1 (operand e u).2).nodes + 1

private theorem expression_nodes (a : A) (u : TemplateEdge e) (c : Column) :
    (expression e seed oldSites oldEdges a u c).nodes ≤ nodeBudget e u := by
  cases c <;> dsimp only [expression,nodeBudget,WidthExpr.nodes] <;> omega

/-- All seeds share the producing frame. Its gates are paid once, and the remaining
gate count is linear in the number of seeds and quadratic in the binary word width.
The coefficient is determined by the fixed paid identity. -/
theorem exists_bankFrame [Fintype A] {σ : Type*} [Fintype σ] (w : ℕ)
    (source : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ (A × TemplateEdge e × Column × Fin w),
      f.size ≤ source.size + 1 + Fintype.card A *
        (4 * (∑ u : TemplateEdge e, nodeBudget e u) * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (a : A) (u : TemplateEdge e) (c : Column),
        let fields := fun i => value (fun j => source.eval x (a,i,j))
        read e seed oldSites oldEdges a u fields c < 2^w →
        value (fun j => f.eval x (a,u,c,j)) = read e seed oldSites oldEdges a u fields c := by
  classical
  let localFrame (t : A × TemplateEdge e × Column) :=
    ((expression e seed oldSites oldEdges t.1 t.2.1 t.2.2).frame w).subst
      (Frame.initial (fun i : Option (Fin e.count) × Fin w => (t.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames localFrame
  let pins (i : A × TemplateEdge e × Column × Fin w) : Σ _ : A × TemplateEdge e × Column, Fin w :=
    ⟨(i.1,i.2.1,i.2.2.1),i.2.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (t : A × TemplateEdge e × Column) : (localFrame t).size ≤ nodeBudget e t.2.1 * (100*(w+1)^2) := by
      simp only [localFrame,Frame.subst_size,Frame.initial_size,zero_add]
      exact ((expression e seed oldSites oldEdges t.1 t.2.1 t.2.2).frame_size w).trans
        (Nat.mul_le_mul_right _ (expression_nodes e seed oldSites oldEdges _ _ _))
    have hcard : Fintype.card Column = 4 := by decide
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have hreshape : (∑ t : A × TemplateEdge e × Column, nodeBudget e t.2.1 * (100*(w+1)^2)) =
        Fintype.card A * (4 * (∑ u : TemplateEdge e, nodeBudget e u) * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.sum_mul, Nat.mul_assoc 4]
      simp
    rw [hreshape] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x a u c fields h
    let z := fun i : Option (Fin e.count) × Fin w => source.eval x (a,i)
    have hf : (expression e seed oldSites oldEdges a u c).Fits w fields :=
      expression_fits e seed oldSites oldEdges a u c w fields (fun _ => value_lt _) h
    have hx : (fun j => ((joint.select pins).subst source).eval x (a,u,c,j)) =
        ((expression e seed oldSites oldEdges a u c).frame w).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,localFrame,z]
      congr 1
      funext i
      simp
    rw [hx]
    exact ((expression e seed oldSites oldEdges a u c).frame_value w z hf).trans
      (expression_eval e seed oldSites oldEdges a u c fields)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPhysical.lean
section

/-! # Physical correctness of the compiled seed bank

The public output words of the bank compiler are the names, endpoints and
widths of the actual cables entering the next combining step. Their address
bounds come directly from the rectangular capacities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening StaticRows CombiningStep SeedIntervals

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable (e : Crossing.PaidIdentity K D m) (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- Look up the column of a bank cable in the actual sewn network. -/
noncomputable def physical (a : A) (u : TemplateEdge e) : Column → ℕ :=
  let L := (output e p bin perm positive first q).layout
  let edge : L.Edge := .inr (.inr ⟨a,u⟩)
  let sites := siteRows e p oldSite seed
  fun c => match c with
    | .row => (outputRows e p bin perm positive first q oldEdge seed edge).val
    | .source => (sites (L.src edge)).val
    | .destination => (sites (L.dst edge)).val
    | .width => L.width edge

/-- The arithmetic formulas agree with the fields of the actual branch for every cable. -/
theorem read_physical (a : A) (u : TemplateEdge e) (c : Column) :
    read e (fun s => (seed s).val) nSites nEdges a u
      (fun f => f.elim (blocks p.layout bin perm m a) (q a).val) c =
    physical e p bin perm positive first q oldSite oldEdge seed a u c := by
  have hf := bank_fields e p bin perm positive first q a u
  cases c with
  | row => exact (bankRow e p bin perm oldEdge seed a u).symm
  | source =>
    change _ = (siteRows e p oldSite seed _).val
    rw [hf.1]
    exact (siteRow_seed e p oldSite seed a _).symm
  | destination =>
    change _ = (siteRows e p oldSite seed _).val
    rw [hf.2.1]
    exact (siteRow_seed e p oldSite seed a _).symm
  | width => exact hf.2.2.symm

/-- A single Boolean frame implements all the physical bank cable rows on every
accepted histogram branch. Word fit is expressed in terms of the physical capacities
and the actual branch cable widths. -/
theorem exists_physicalFrame {σ : Type*} [Fintype σ] (w : ℕ)
    (source : Frame σ (A × Option (Fin e.count) × Fin w))
    (siteFits : siteCapacity e nSites nSeeds ≤ 2^w)
    (edgeFits : edgeCapacity e nEdges nSeeds ≤ 2^w) :
    ∃ f : Frame σ (A × TemplateEdge e × Column × Fin w),
      f.size ≤ source.size + 1 + Fintype.card A *
        (4 * (∑ u : TemplateEdge e, nodeBudget e u) * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (q : Counts e p bin perm),
        (∀ a i, value (fun j => source.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
        (∀ a u, physical e p bin perm positive first q oldSite oldEdge seed a u .width < 2^w) →
        ∀ a u c, value (fun j => f.eval x (a,u,c,j)) =
          physical e p bin perm positive first q oldSite oldEdge seed a u c := by
  obtain ⟨f,hs,hf⟩ := exists_bankFrame e (fun s => (seed s).val) nSites nEdges w source
  refine ⟨f,hs,fun x q hx hwidth a u c => ?_⟩
  have hcolumns : read e (fun s => (seed s).val) nSites nEdges a u
        (fun i => value (fun j => source.eval x (a,i,j))) c =
      physical e p bin perm positive first q oldSite oldEdge seed a u c := by
    rw [funext (hx a)]
    exact read_physical e p bin perm positive first q oldSite oldEdge seed a u c
  have hfit : physical e p bin perm positive first q oldSite oldEdge seed a u c < 2^w := by
    cases c with
    | row => exact (outputRows e p bin perm positive first q oldEdge seed _).isLt.trans_le edgeFits
    | source | destination => exact (siteRows e p oldSite seed _).isLt.trans_le siteFits
    | width => exact hwidth a u
  exact (hf x a u c (hcolumns.trans_lt hfit)).trans hcolumns

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoundProfiles.lean
section

/-! # Matched-size and guessed-histogram words for a physical combining round

The same population used to cut the cables supplies the block number for every seed.
All other words come from the fixed guessed bits. The Boolean count checks and the tensor
summands therefore use exactly the same profile, including at seeds with zero blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- All input words of the paid-bank computation, evaluated on the real profile bits. -/
theorem histogram_frames (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A)
      (guess : A → Fin e.count → Fin w → σ),
      ∃ f : Frame σ (A × Option (Fin e.count) × Fin w),
        f.size ≤ (PublicPopulation.frame p code).size + 2 + Fintype.card A * (C*(w+1)^E) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ Fin M) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          let j := blocks (Names.denseLayout N slot) (CutCircuit.denseBin N slot bin) perm m
          (∀ a, value (fun i => f.eval x (a,none,i)) = j a) ∧
          (∀ a t i, f.eval x (a,some t,i) = x (guess a t i)) := by
  obtain ⟨C,E,hdir⟩ := PoolCircuit.directory_frames D m hm
  refine ⟨C,E,fun M k w A σ _ _ p code perm guess => ?_⟩
  obtain ⟨dir,hs,he⟩ := hdir w perm
  let pop := PublicPopulation.frame p code
  let result := parallelFrame (Frame.initial (id : σ → σ)) (dir.subst pop)
  let read (z : A × Option (Fin e.count) × Fin w) : σ ⊕ (A × PoolCircuit.LocalWord D × Fin w) :=
    z.2.1.elim (.inr (z.1,.inl 2,z.2.2)) (fun t => .inl (guess z.1 t z.2.2))
  refine ⟨result.select read,?_,?_⟩
  · simp only [Frame.select_size,result,parallelFrame_size,Frame.initial_size,zero_add,Frame.subst_size]
    exact (Nat.add_le_add_left hs _).trans_eq (by dsimp [pop]; omega)
  · intro P bits N bin slot x hx fit j
    let L := Names.denseLayout N slot
    let labels := CutCircuit.denseBin N slot bin
    have hp := PublicPopulation.frame_count p L labels (CutCircuit.denseRows N slot) code x
      (CutCircuit.dense_represents N slot bin p code x hx)
      (fun a => (CutCircuit.dense_count N slot bin a).trans_lt (fit a))
    constructor
    · intro a
      simpa [read,result,Frame.subst_eval,PoolCircuit.localWord,j,L,labels] using
        he L labels (pop.eval x) hp a (.inl 2)
    · intro a t i
      simp [read,result]

/-- A fixed multiplier bounds the word widths of every seed-bank cable at an accepted profile. -/
noncomputable def widthMultiplier : ℕ := 1 + ∑ u : TemplateEdge e, (BankCircuit.operand e u).2

/-- Every seed profile has at most as many blocks as the total incoming width of one of its bins. -/
theorem blocks_le_count {P : Type*} {bits : P → ℕ} (N : Network D P bits) {A : Type}
    (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (a : A) :
    blocks N bin perm m a ≤ count N bin (perm 0 a) := by
  let f := fun i : Fin D => count N bin (perm i a) / D
  have hmin : Epoch.leastCount f ≤ f 0 := Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ 0))
  exact (Nat.div_le_self _ _).trans (hmin.trans (Nat.div_le_self _ _))

/-- The physical cable widths of the successor fit a word if the fixed bank multiplier times
each input population fits. This bound is independent of the history's actual histogram. -/
theorem physical_width_fits {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) {nSites nEdges nSeeds w : ℕ}
    (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (room : ∀ a, widthMultiplier e * count p.layout bin a < 2^w) (a : A) (u : TemplateEdge e) :
    BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width < 2^w := by
  let j := blocks p.layout bin perm m a
  have hterm (t : Fin e.count) : (q a).val t ≤ j :=
    (Finset.single_le_sum (f := (q a).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans_eq
      (profileCounts_total e _ q a)
  let mul := (BankCircuit.operand e u).2
  have hm : mul ≤ widthMultiplier e :=
    (Finset.single_le_sum (f := fun z => (BankCircuit.operand e z).2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ u)).trans (Nat.le_add_left _ _)
  have hwidth : BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width ≤ mul*j := by
    rw [← BankCircuit.read_physical e p bin perm positive first q oldSite old seed a u .width]
    rcases u with u | ⟨t,v⟩ | ⟨t,z⟩
    · exact (Nat.mul_comm _ _).le
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
  exact hwidth.trans_lt ((Nat.mul_le_mul hm (blocks_le_count p.layout bin perm a)).trans_lt (room _))

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverPlacedTileFrame.lean
section

/-!
# Computing the tile of a moved relative pattern

Given the deep tile address, two parallel frames compute the motion correction and
the shallower residue used to select a displacement. Their product is the geometric
placement. The polynomial gate bound depends on the motion and its clearing exponent
and works for every displacement table at every depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Polynomial gate bound for the actual relative-pattern placement, uniform over
arbitrary fixed displacements on the finite low-residue domain. -/
theorem placedTile_frames {g : Cover.Frame.SL} {a : ℕ} (hg : Cover.Frame.Clears g a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (offset : Deck (1+2*a) → Deck (d+2*a)),
      ∃ f : Frame (Slots (width (d+2*a+2*a))) (Slots (width (d+2*a))),
        f.size ≤ C*(d+1)^e ∧ ∀ x, f.eval (deckWires _ x) =
          deckWires _ (Cover.Frame.placedTile hg hd offset x) := by
  obtain ⟨M,m,hM⟩ := motionDeck_frames hg
  obtain ⟨R,r,hR⟩ := deckReduction_frames
  obtain ⟨U,u,hU⟩ := deckMul_frames
  let k := 1+2*a
  let A := Fintype.card (Deck k)
  let out : TimeBound := TimeBound.variable + .const (2*a)
  let deep : TimeBound := out + .const (2*a)
  let lookup : TimeBound := .const (A*(9*width k+2)) + .const (90*(2*A+1)) * out
  let bound : TimeBound := (.const M * out^m + (.const R * deep^r + lookup)) + .const U * out^u
  obtain ⟨C,e,_,_,hC⟩ := bound.growth
  refine ⟨C,e,?_⟩
  intro d hd offset
  let l := d+2*a
  let z := l+2*a
  have hk : k ≤ z := by dsimp [k,z,l]; omega
  have hl : 1 ≤ l := by dsimp [l]; omega
  obtain ⟨move,hm,hmove⟩ := hM l
  obtain ⟨low,hr,hlow⟩ := hR z k hk
  obtain ⟨table,ht,htable⟩ := offsetFrame k l offset
  obtain ⟨mul,hu,hmul⟩ := hU l
  let pair := Crossing.parallelFrame move (table.subst low)
  refine ⟨mul.subst pair, ?_, ?_⟩
  · have ho : out.eval (d+1) = l+1 := by simp [out,l]; omega
    have hz : deep.eval (d+1) = z+1 := by simp [deep,ho,z]; omega
    have ht' : table.size ≤ lookup.eval (d+1) := by
      simp only [lookup,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,ho]
      exact ht.trans (by dsimp [width,A]; ring_nf; rfl)
    have h := Nat.add_le_add (Nat.add_le_add hm (Nat.add_le_add hr ht')) hu
    simp only [pair,Frame.subst_size,Crossing.parallelFrame_size]
    apply h.trans
    simpa only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,ho,hz]
      using hC (d+1) (by omega)
  · intro x
    have hpair : pair.eval (deckWires z x) = Sum.elim
        (deckWires l (Cover.Frame.motionDeck hg hl x))
        (deckWires l (offset (deckReduction hk x))) := by
      funext i
      cases i with
      | inl i => simpa only [pair,Crossing.parallelFrame_eval_inl,Sum.elim_inl] using congrFun (hmove hl x) i
      | inr i =>
        simp only [pair,Crossing.parallelFrame_eval_inr,Sum.elim_inr,Frame.subst_eval,hlow,htable]
    funext i
    rw [Frame.subst_eval,hpair]
    exact congrFun (hmul _ _) i

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverProductPlacementFrame.lean
section

/-! # Moving a row of product-tile addresses

For a fixed finite Hecke motion in each factor, a fixed permutation rewires the
factor inputs. Each factor computes the carry from its finite relative-type table
and the modular correction. A second variable deck operand translates each
result on the left, as in the product pack law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- The concatenated address wires of the surface factors. -/
abbrev ProductSlots (q l : ℕ) := Fin q × Slots (width l)

/-- The canonical simultaneous address of a tuple of deck elements. -/
def productWires {q : ℕ} (l : ℕ) (x : Fin q → Deck l) : ProductSlots q l → Bool :=
  fun j => deckWires l (x j.1) j.2

/-- The product-tile output of a common pack motion with a specified permutation,
displacement table per factor, and independently supplied left translations. -/
noncomputable def translatedProductPlacement {q a d : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) (hd : 1 ≤ d)
    (perm : Equiv.Perm (Fin q)) (offset : Fin q → Deck (1+2*a) → Deck (d+2*a))
    (shift : Fin q → Deck (d+2*a)) (x : Fin q → Deck (d+2*a+2*a)) : Fin q → Deck (d+2*a) :=
  fun i => shift i * Cover.Frame.placedTile (hg i) hd (offset i) (x (perm i))

/-- A genuine geometric table, built from the representative frame in each
factor, produces the carries of the moved frames. The left translations are
integral representatives of the output deck labels. -/
theorem translatedProductPlacement_geometric {q a d : ℕ} {g : Fin q → Cover.Frame.SL}
    (hg : ∀ i, Cover.Frame.Clears (g i) a) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
    (relative : Fin q → Cover.Frame.SL) (shift x : Fin q → gamma 1) :
    translatedProductPlacement hg hd perm
      (fun i low => (Cover.Frame.frameCarry (Cover.Frame.movedLowFrame (g i) low (relative (perm i))) :
        Deck (d+2*a))) (fun i => (shift i : Deck (d+2*a))) (fun i => (x i : Deck (d+2*a+2*a))) =
      fun i => (Cover.Frame.frameCarry (gammaSL 1 (shift i) *
        (g i * (gammaSL 1 (x (perm i)) * relative (perm i)))) : Deck (d+2*a)) := by
  funext i
  rw [Cover.Frame.frameCarry_translate, QuotientGroup.mk_mul, Cover.Frame.moved_carry_eq (hg i) hd]
  rfl

/-- Shared polynomial-size circuits for translated product placements. The
same bound works for every permutation, displacement table and input tuple. -/
theorem translatedProductPlacement_frames {q a : ℕ} {g : Fin q → Cover.Frame.SL}
    (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (offset : Fin q → Deck (1+2*a) → Deck (d+2*a)),
      ∃ f : Frame (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)) (ProductSlots q (d+2*a)),
      f.size ≤ C*(d+1)^e ∧ ∀ shift x,
        f.eval (Sum.elim (productWires _ shift) (productWires _ x)) =
          productWires _ (translatedProductPlacement hg hd perm offset shift x) := by
  classical
  choose M m hM using fun i => placedTile_frames (hg i)
  obtain ⟨U,u,hU⟩ := deckMul_frames
  let P := ∑ i, M i
  let e := Finset.univ.sup m
  let out : TimeBound := TimeBound.variable + .const (2*a)
  let bound : TimeBound := 1 + .const q * (.const P * TimeBound.variable^e + .const U * out^u)
  obtain ⟨C,k,_,_,hb⟩ := bound.growth
  refine ⟨C,k,?_⟩
  intro d hd perm offset
  let l := d+2*a
  let z := l+2*a
  let X := ProductSlots q l ⊕ ProductSlots q z
  choose place hp he using fun i => hM i d hd (offset i)
  obtain ⟨mul,hm,hmul⟩ := hU l
  let shiftInput (i : Fin q) : Frame X (Slots (width l)) := Frame.initial (fun j => .inl (i,j))
  let permInput (i : Fin q) : Frame X (Slots (width z)) := Frame.initial (fun j => .inr (perm i,j))
  let lane (i : Fin q) := mul.subst (Crossing.parallelFrame (shiftInput i) ((place i).subst (permInput i)))
  obtain ⟨p,hs,heval⟩ := Crossing.exists_parallelFrames lane
  refine ⟨p.select (fun j => ⟨j.1,j.2⟩), ?_, ?_⟩
  · have hm' (i : Fin q) : M i ≤ P := Finset.single_le_sum (f := M)
        (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i)
    have hlane (i : Fin q) : (lane i).size ≤ P*(d+1)^e + U*(l+1)^u := by
      simp only [lane,shiftInput,permInput,Frame.subst_size,Crossing.parallelFrame_size,
        Frame.initial_size,zero_add]
      exact Nat.add_le_add ((hp i).trans (Nat.mul_le_mul (hm' i)
        (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ i))))) hm
    have hs' := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlane i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs'
    have ho : out.eval (d+1) = l+1 := by simp [out,l]; omega
    have hb' := hb (d+1) (by omega)
    simp only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_numeral,ho] at hb'
    exact (hs.trans (Nat.add_le_add_left hs' 1)).trans hb'
  · intro shift x
    let input := Sum.elim (productWires _ shift) (productWires _ x)
    funext ⟨i,j⟩
    rw [Frame.select_eval,heval]
    have hi : (permInput i).eval input = deckWires z (x (perm i)) :=
      funext fun b => by simp [permInput,input,productWires,z,l]
    have ha : (Crossing.parallelFrame (shiftInput i) ((place i).subst (permInput i))).eval input =
        Sum.elim (deckWires l (shift i)) (deckWires l (Cover.Frame.placedTile (hg i) hd (offset i) (x (perm i)))) := by
      funext b
      cases b with
      | inl b => simp [shiftInput,input,productWires,l]
      | inr b =>
        rw [Crossing.parallelFrame_eval_inr,Frame.subst_eval,hi,Sum.elim_inr]
        exact congrFun (he i (x (perm i))) b
    change (mul.subst _).eval input j = _
    rw [Frame.subst_eval,ha]
    exact congrFun (hmul _ _) j

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTaggedHistoryCatalog.lean
section

/-! # Preserving a prepared catalog on the physical dense layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Cover Epoch

variable {D d r : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost I)} {h : ℝ} {p : PlacedPack D P bits K I d}

/-- Saving the live cable rows preserves catalog membership, the short
segment bound, and the chosen midpoint inequality at every active cable. -/
theorem PlacedAt.dense (hs : PlacedAt S h p) (number : p.pack.layout.Edge ↪ Fin r) :
    PlacedAt S h (p.dense number) where
  sites := hs.sites
  short c hc := by
    obtain ⟨a,rfl⟩ := (Packing.Names.denseSlot p.pack.layout number).surjective c
    rw [(p.dense_marks number a).1] at hc
    rw [(p.dense_endpoints number a).1, (p.dense_endpoints number a).2]
    exact hs.short a hc
  midpoint c hc := by
    obtain ⟨a,rfl⟩ := (Packing.Names.denseSlot p.pack.layout number).surjective c
    have ha := ((p.dense number).active_iff _).mp hc
    rw [(p.dense_marks number a).1, (p.dense_endpoints number a).1, (p.dense_endpoints number a).2] at ha
    rw [(p.dense_marks number a).2, (p.dense_endpoints number a).1, (p.dense_endpoints number a).2]
    exact hs.midpoint a ((p.active_iff a).mpr ha)

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end
