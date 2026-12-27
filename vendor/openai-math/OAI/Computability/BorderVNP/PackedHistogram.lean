-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ShortenEpochRoundClosure
import OAI.Computability.BorderVNP.ShortenPreparedMean
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.BorderVNP.ShortenEpochSampleMean
import OAI.Computability.BorderVNP.CrossingCellBoxRecords
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.SignedVerifier
import Mathlib.Order.Preorder.Finite

-- OAI/Computability/BorderVNP/ShortenSiteProgram.lean
section

/-!
# Initial states and the terminal catalog of a prepared site epoch

Site inputs enter the actual K-ary program by geodesic equality subdivision.
The output at each attained history is the same placed pack stored in the
prepared program. Its relative sites and short charged lengths consequently
supply the final finite segment catalog needed for the rounding motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Round Catalog Packing
open scoped Classical

variable {I P : Type} [Fintype I] {D m b k : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {h H ν L : ℝ}
    (path : StagePath b e I h H ν)

/-- Transporting the depth index retains the same site and move record. -/
def reindexRoutes {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) : SiteRoutes p I z L :=
  he ▸ routes

omit [NeZero D] [Field K] in
/-- Reindexing does not alter the underlying actual routes or sites. -/
theorem reindexRoutes_heq {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) :
    HEq (reindexRoutes he routes) routes := by cases he; rfl

omit [NeZero D] [Field K] in
/-- The initial site potential is invariant under this relabeling of the integer depth. -/
theorem reindexRoutes_potential {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) (w : ℝ) :
    (reindexRoutes he routes).potential w = routes.potential w := by cases he; rfl

/-- Realize the zero stage by subdividing each input's actual valued pack.
The sites and their original costs are retained on this same leaf tuple. -/
theorem StagePath.initial_leaves (hh : 0 < h) :
    ∃ floor : ℕ, ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (w : ℝ) last high, path.depths last high 0 = high → floor ≤ high+1 →
    path.catalog 0 = SiteRoutes.startingSites I L h →
    ∀ (input : Fin (k^b) → Pack D P bits K) (routes : ∀ i, SiteRoutes (input i) I high L),
      ∃ flat : Fin (k^b) → path.State P bits k last high 0,
      ∃ initial : ∀ i, InitialSites (flat i).val L hh,
        (∀ i, (initial i).pack = input i) ∧ (∀ i, (initial i).routes.potential w = (routes i).potential w) ∧
        (∀ i, HEq (initial i).routes (routes i)) := by
  obtain ⟨floor,init⟩ := SiteRoutes.initial_placedAt (L := L) I hh
  refine ⟨floor,?_⟩
  intro k P bits w last high hstart hfloor hc input routes
  let before := path.depths last high 0
  let r (i) : SiteRoutes (input i) I before L := reindexRoutes hstart.symm (routes i)
  let f (i) : path.State P bits k last high 0 := ⟨(r i).initialPlacedPack hh, by
    rw [hc]
    exact init before (hfloor.trans_eq (congrArg (·+1) hstart.symm)) (r i)⟩
  exact ⟨f,fun i => ⟨input i,r i,rfl⟩,fun _ => rfl,fun i => reindexRoutes_potential _ _ w,fun i => reindexRoutes_heq _ _⟩

/-- On a directly stored program the executed network is exactly the stored
network, including its site positions and charged midpoints. -/
theorem Program.executed_eq_state {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)
    (stored : ∀ i c q, view (i.val+1) (F.advance i c q) = (F.step i c).result e q)
    (n : ℕ) (z : (F.system.layer n).Name) : F.executed n z = view n ((F.system.layer n).state z) := by
  cases n with
  | zero => rfl
  | succ j => exact (stored ⟨j,z.2.1.down⟩ (fun i => (F.system.layer j).state (z.1 i)) z.2.2).symm

/-- The terminal relative catalog is selected before the fan-in, the absolute
levels, all leaf packs, and all their public histograms. -/
theorem StagePath.terminal_catalog (hh : 2*h ≤ 1/4) :
    ∃ V : Set (SegmentType I), V.Finite ∧
    ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (last high : ℕ)
      (F : Program (B := fun i => (path.pattern i).Bin) e
        (fun n (p : path.State P bits k last high n) => p.val)),
      (∀ i c q, (F.advance i c q).val = (F.step i c).result e q) →
      ∀ (flat : Fin (k^b) → path.State P bits k last high 0) (i : F.Hist flat), FitsCatalog (F.terminal flat i) V (1/4) := by
  obtain ⟨V,hV,h⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  refine ⟨V,hV,?_⟩
  intro k P bits last high F stored flat i
  let z := (F.system.histories b le_rfl (leavesEquiv k (path.State P bits k last high 0) b flat)).term i
  let state := (F.system.layer b).state z
  have he : F.terminal flat i = state.val := F.executed_eq_state stored b z
  rw [he]
  have hs := state.property
  intro c
  obtain ⟨act,distinct⟩ := (state.val.active_iff c.val).mp c.property
  have short := hs.short _ act
  exact ⟨short.trans hh,h _ _ _ (hs.sites _) (hs.sites _) distinct short⟩

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundFlatSites.lean
section

/-!
# Flattening the external ports of an actual output at sites

The row-major port equivalence gives the ordinary site pack for the next
epoch. Its entire integral site routing, width and endpoint populations
are transported exactly. In the record count the only relabelled summands
are the external port descriptors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D k b d : ℕ} {L : ℝ} {bits : P → ℕ} {R : Type*}
variable {p : Pack D (Port k P b) (width bits k b) R} (s : SiteRoutes p I d L)

/-- Integral routes on the ordinary flat external port list of this site pack. -/
noncomputable def flatten : SiteRoutes (flattenPack b p) I d L where
  origin := s.origin
  active := s.active
  step := s.step
  aligned := s.aligned

/-- Source and destination addresses and incident widths are the original ones. -/
theorem flatten_width_incidence :
    s.flatten.nonlocalWidth = s.nonlocalWidth ∧ s.flatten.incidence = s.incidence ∧
    s.flatten.incidenceConcentration = s.incidenceConcentration := ⟨rfl,rfl,rfl⟩

/-- Flattening the external labels preserves the exact site potential. -/
theorem flatten_potential (weight : ℝ) : s.flatten.potential weight = s.potential weight := rfl

/-- A free port labelled by its flat row-major index still attaches to the same site. -/
theorem flatten_port_site (z : Port k P b) :
    s.flatten.site ((flattenPack b p).layout.attach (portEquiv k P b z)) = s.site (p.layout.attach z) := by
  change s.site (p.layout.attach ((portEquiv k P b).symm ((portEquiv k P b) z))) = _
  rw [Equiv.symm_apply_apply]

/-- All descriptor and expanded record counts agree, even for an arbitrary set of sites. -/
theorem flatten_records [Fintype P] [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R)
    (ex : Bool) (prior payload : p.layout.Site → ℕ) (test : p.layout.Site → Prop) :
    localRecords (flattenPack b p).layout ex prior payload test = localRecords p.layout ex prior payload test := by
  classical
  unfold localRecords testedWidth
  apply congrArg₂ Nat.add rfl
  rw [← Equiv.sum_comp (portEquiv k P b) (fun z => if test ((flattenPack b p).layout.attach z)
    then recordCost ex (bits z.2) else 0)]
  apply sum_congr rfl
  intro z _
  change (if test (p.layout.attach ((portEquiv k P b).symm ((portEquiv k P b) z))) then
      recordCost ex (bits ((portEquiv k P b z).2)) else 0) = _
  rw [Equiv.symm_apply_apply,← width_portEquiv bits k b z]

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundRecordTree.lean
section

/-!
# Per-tile public and expanded record bounds on an actual epoch

The same physical histories used for the tensor and site-potential estimate
carry the actual prior and payload records at each vertex. The fixed
subdivision factor, each of the finitely many measured-step factors, and the
final bounded motion give a uniform per-tile bound through the entire tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

/-- Retained descriptor histories and extra expanded data associated with each physical box. -/
structure RecordData {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) where
  /-- Number of earlier public descriptor records at this box. -/
  prior : N.Site → ℕ
  /-- Extra expanded data carried by this box. -/
  payload : N.Site → ℕ

/-- Reindexing the input level and the underlying pack transports a site-cap hypothesis
through the exact heterogeneous equality of the original integral route records. -/
theorem RecordData.transfer_site_cap {D d₁ d₂ : ℕ} {P I : Type} [Fintype P] [Fintype I]
    {K : Type*} {bits : P → ℕ} {L : ℝ} {p y : Pack D P bits K} {r₁ : SiteRoutes p I d₁ L}
    {r₂ : SiteRoutes y I d₂ L} (hd : d₁ = d₂) (hp : p = y) (hr : HEq r₁ r₂)
    (data : RecordData y.layout) (ex : Bool) (M : ℕ)
    (hm : ∀ t, localRecords y.layout ex data.prior data.payload (fun v => reduceMove d₂ (r₂.origin v) = t) ≤ M) :
    let stored := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) hp.symm) data
    ∀ t, localRecords p.layout ex stored.prior stored.payload (fun v => reduceMove d₁ (r₁.origin v) = t) ≤ M := by
  subst d₂; subst y
  obtain rfl := eq_of_heq hr
  exact hm

/-- The per-tile bound on one physical placed pack, including the additive unit. -/
def RecordsWithin {D d : ℕ} {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {R : Type*}
    (p : PlacedPack D P bits R I d) (data : RecordData p.pack.layout) (ex : Bool) (cap : ℕ) : Prop :=
  ∀ t, 1+localRecords p.pack.layout ex data.prior data.payload (fun v => productAddress d (p.site v) = t) ≤ cap

namespace InitialSites

variable {D d : ℕ} {P I : Type} [Fintype I] {R : Type*} [CommSemiring R] {bits : P → ℕ}
  {p : PlacedPack D P bits R I d} {L δ : ℝ} {hδ : 0 < δ}

/-- Subdivision retains the original vertex records and places zero extra records on each new equality box. -/
def installedData (s : InitialSites p L hδ) (data : RecordData s.pack.layout) : RecordData p.pack.layout :=
  cast (congrArg (fun z : PlacedPack D P bits R I d => RecordData z.pack.layout) s.realizes.symm)
    ⟨Sum.elim data.prior (fun _ => 0),Sum.elim data.payload (fun _ => 0)⟩

/-- Every retained input record remains controlled after the actual site subdivision. -/
theorem installedData_within [Fintype P] (s : InitialSites p L hδ) (data : RecordData s.pack.layout) (ex : Bool)
    (M : ℕ) (hM : ∀ t, localRecords s.pack.layout ex data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (s.installedData data) ex
      ((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)) := by
  rcases s with ⟨input,r,rfl⟩
  exact (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex M hM

end InitialSites

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- The full record-bound induction, with the actual additive input unit, uniform over every
depth and every physical profile history above the specified original tuple. -/
theorem record_tree {L δ : ℝ} {hδ : 0 < δ} (flat : Fin (k^b) → states 0)
    (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (input : ∀ i, RecordData (sites i).pack.layout)
    (data : ∀ j (z : (F.system.layer j).Name), RecordData (F.executed j z).pack.layout)
    (initial : ∀ i, data 0 (flat i) = (sites i).installedData (input i))
    (ex : Bool) (M : ℕ) (hM : ∀ i t, localRecords (sites i).pack.layout ex (input i).prior (input i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (C : Fin b → ℕ)
    (step : ∀ (j : Fin b) (z : (F.system.layer (j.val+1)).Name) (T : ℕ),
      (∀ i, RecordsWithin (F.executed j.val (z.1 i)) (data j.val (z.1 i)) ex T) →
      RecordsWithin (F.executed (j.val+1) z) (data (j.val+1) z) ex (C j*T)) :
    let A := 1+∑ i, C i
    let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
    ∀ j ≤ b, ∀ z : (F.system.layer j).Name, F.system.fromInputs (fun a => a ∈ Set.range flat) j z →
      RecordsWithin (F.executed j z) (data j z) ex (A^j*init) := by
  intro A init j
  induction j with
  | zero =>
    intro _ z hz
    obtain ⟨i,rfl⟩ := hz
    rw [initial i,pow_zero,one_mul]
    exact (sites i).installedData_within (input i) ex M (hM i)
  | succ j ih =>
    intro hj z hz t
    let i : Fin b := ⟨j,by omega⟩
    have cap := step i z (A^j*init) (fun u => ih (by omega) (z.1 u) (hz u)) t
    have hci : C i ≤ A := (single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
    exact cap.trans ((Nat.mul_le_mul_right (A^j*init) hci).trans_eq (by ring))

omit [NeZero D] [Field K] in
/-- The same physical output, flattened to ordinary row-major free ports, satisfies the
per-tile bound after the final motion. This estimate works for every public or expanded
record field carried by the terminal tree. -/
theorem flat_output_record_bound {l d : ℕ} {L A Cout : ℝ} {H T : ℕ}
    (p : PlacedPack D (Port k P b) (width bits k b) K I l)
    (out : SiteOutput p d L A Cout H) (data : RecordData p.pack.layout) (ex : Bool)
    (hT : 0 < T) (cap : RecordsWithin p data ex T) :
    ∀ t, 1+localRecords (flattenPack b p.pack).layout ex data.prior data.payload
      (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ (1+H)*T := by
  intro t
  have hflat := SiteRoutes.flatten_records p.pack ex data.prior data.payload
    (fun v => reduceMove d (out.routes.origin v) = t)
  have hb := out.records_le ex data.prior data.payload T (fun u => (Nat.le_add_left _ _).trans (cap u)) t
  calc
    _ = 1+localRecords p.pack.layout ex data.prior data.payload
        (fun v => reduceMove d (out.routes.origin v) = t) := by
      convert! congrArg (1+·) hflat using 1
    _ ≤ (1+H)*T := (Nat.add_le_add (show 1 ≤ T from hT) hb).trans_eq (by ring)

/-- The fixed factor for the entire site-to-site tree, for either mode of counting. -/
noncomputable def epochRecordFactor (I : Type) [Fintype I] (L δ : ℝ) {b : ℕ} (C : Fin b → ℕ) (H : ℕ) :=
  (1+H)*(1+∑ i, C i)^b*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))

/-- A single factor bounds the actual intermediate records and the actual records of every
flattened terminal site pack. It is independent of the original record cap and of the
input leaf tuple. -/
theorem epoch_record_bounds {d : ℕ} {L δ A Cout : ℝ} {H : ℕ} {hδ : 0 < δ} (flat : Fin (k^b) → states 0)
    (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (input : ∀ i, RecordData (sites i).pack.layout)
    (data : ∀ j (z : (F.system.layer j).Name), RecordData (F.executed j z).pack.layout)
    (initial : ∀ i, data 0 (flat i) = (sites i).installedData (input i))
    (ex : Bool) (M : ℕ) (hM : ∀ i t, localRecords (sites i).pack.layout ex (input i).prior (input i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (C : Fin b → ℕ)
    (step : ∀ (j : Fin b) (z : (F.system.layer (j.val+1)).Name) (T : ℕ),
      (∀ i, RecordsWithin (F.executed j.val (z.1 i)) (data j.val (z.1 i)) ex T) →
      RecordsWithin (F.executed (j.val+1) z) (data (j.val+1) z) ex (C j*T))
    (out : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) d L A Cout H) :
    (∀ j ≤ b, ∀ z : (F.system.layer j).Name, F.system.fromInputs (fun a => a ∈ Set.range flat) j z →
      RecordsWithin (F.executed j z) (data j z) ex (epochRecordFactor I L δ C H*(1+M))) ∧
    ∀ i : F.Hist flat,
      let z := (F.system.histories b le_rfl (leavesEquiv k (states 0) b flat)).term i
      let r := data b z
      ∀ t, 1+localRecords (flattenPack b (F.terminal flat i).pack).layout ex r.prior r.payload
        (fun v => reduceMove d ((out i).routes.flatten.origin v) = t) ≤ epochRecordFactor I L δ C H*(1+M) := by
  let S := 1+∑ i, C i
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hall := record_tree F flat sites input data initial ex M hM C step
  have hS : 0 < S := Nat.add_pos_left (by decide) _
  constructor
  · intro j hj z hz t
    apply (hall j hj z hz t).trans
    calc
      S^j*init ≤ S^b*init := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hS hj)
      _ ≤ (1+H)*(S^b*init) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by unfold epochRecordFactor; dsimp only [S,init]; ring
  · intro i z r t
    have hz := F.system.fromInputs_histories (fun a => a ∈ Set.range flat) b le_rfl
      (leavesEquiv k (states 0) b flat) (allLeaves_of_flat _ b flat (fun j => ⟨j,rfl⟩)) i
    have hb := hall b le_rfl z hz
    have hT : 0 < S^b*init := Nat.mul_pos (pow_pos hS _) (by dsimp [init]; positivity)
    exact (flat_output_record_bound (F.terminal flat i) (out i) r ex hT hb t).trans_eq
      (by unfold epochRecordFactor; dsimp only [S,init]; ring)

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenTotalPayload.lean
section

/-! # Total scalar payload from the measured local record counts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped BigOperators Classical

variable {D : ℕ} {P T : Type*} [Fintype P] [Fintype T] {bits : P → ℕ}
    {N : Network D P bits}

/-- Each box's scalar payload is charged by the expanded records in its
actual host tile. The sum over the physical sites is at most the number of
tiles times the measured per-tile record ceiling. -/
theorem payload_sum_le_tiles (prior payload : N.Site → ℕ) (address : N.Site → T) (cap : ℕ)
    (measured : ∀ t, localRecords N true prior payload (fun v => address v = t) ≤ cap) :
    ∑ v, payload v ≤ Fintype.card T * cap := by
  classical
  have tile (t : T) : (∑ v : {v : N.Site // address v = t}, payload v.val) ≤ cap := by
    have boxes : testedWidth payload (fun v => address v = t) ≤
        testedWidth (fun v => boxCost true (prior v) (payload v)) (fun v => address v = t) := by
      unfold testedWidth
      apply Finset.sum_le_sum
      intro v _
      split
      · simp [boxCost, recordCost]
        omega
      · simp
    have loc := measured t
    unfold localRecords at loc
    have ht : testedWidth payload (fun v => address v = t) ≤ cap := by omega
    unfold testedWidth at ht
    rw [←Finset.sum_filter] at ht
    have eq := Finset.sum_subtype (F := inferInstance) (p := fun v : N.Site => address v = t)
      (Finset.univ.filter (fun v => address v = t)) (fun v => by simp) payload
    exact eq ▸ ht
  rw [←Fintype.sum_fiberwise address payload]
  calc
    _ ≤ ∑ _ : T, cap := Finset.sum_le_sum fun t _ => tile t
    _ = _ := by simp

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochTerminalLoads.lean
section

/-!
# Terminal incidence for every candidate motion

Both ends of a charged cable read the same retained mass. This estimate
applies to the candidate selected by minimizing nonlocal integer width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open Cover Cover.Frame Shortening Finset
open scoped Classical

/-- Every cleared motion on the finite product satisfies the endpoint load bound,
including when the retained weights are chosen by testing the moved addresses. -/
theorem all_motion_loads (I : Type) [Fintype I] (ρ : ℝ) (a : ℕ) :
    ∃ N : ℕ, ∀ d (g : I → SL) (hg : ∀ i, Clears (g i) a)
      {W : Type} [Fintype W] (center : W → I → Surface (d+2+2*a))
      (ends : W × Bool → I → Surface (d+2+2*a)) (width keep : W → ℝ),
      (∀ j, 0 ≤ width j) → (∀ j, 0 ≤ keep j ∧ keep j ≤ width j) →
      (∀ b k, dist (center b.1 k) (ends b k) ≤ ρ) →
      let before (j : W) (i : I) := addressAt (d+2+2*a) (by omega) (center j i)
      let after (b : W × Bool) (i : I) := surfaceAddress (d+1) (surfaceMotion (hg i) (d+2) (ends b i))
      tileConcentration (tileMass after (fun b => keep b.1)) ≤
        2*N * tileConcentration (tileMass before width) := by
  classical
  let ι := (Fintype.equivFin I).symm
  obtain ⟨N,hN⟩ := rounding_load_bounds ρ a (Fintype.card I)
  refine ⟨N,?_⟩
  intro d g hg W _ center ends width keep hw hk hd before after
  let inp := ι.symm.arrowCongr (Equiv.refl (Deck (d+2+2*a)))
  let out := ι.symm.arrowCongr (Equiv.refl (Deck (d+2)))
  have H := (hN d (fun k => g (ι k)) (fun k => hg (ι k)) width (fun z : W × Bool => keep z.1)
    hw (fun z => hk z.1) (fun j k => center j (ι k)) (fun j k => ends j (ι k))
    (fun b k => hd b (ι k))).2
  change tileConcentration (tileMass (fun j => out (after j)) (fun b => keep b.1)) ≤
    N*Fintype.card Bool * tileConcentration (tileMass (fun j => inp (before j)) width) at H
  rw [Framed.relabel_tile_concentration out after,Framed.relabel_tile_concentration inp before] at H
  simpa only [Fintype.card_bool,Nat.cast_ofNat,mul_comm (N:ℝ) 2] using H

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochTerminalMinimum.lean
section

/-!
# Integer width minimization for the terminal motion

A finite table is calibrated from the allowed lengths. Minimizing the sum
of widths of charged cables whose moved addresses differ attains the width
estimate. The other estimates apply to every candidate in this table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open Cover Cover.Frame Shortening Crossing Finset
open scoped Classical

variable {I : Type} [Fintype I] {D : ℕ} {P R : Type*} {bits : P → ℕ}

/-- Nonlocal integer width, calculated from the two tile names of each old cable. -/
noncomputable def terminalScore (p : Pack D P bits R) {d : ℕ}
    (moved : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool) : ℕ :=
  ∑ e, if ch e ∧ productAddress d (moved (p.layout.src e)) ≠
    productAddress d (moved (p.layout.dst e)) then p.layout.width e else 0

/-- The integer objective sums the same moved widths as the geometric averaging estimate. -/
theorem score_as_sum (p : Pack D P bits R) {d : ℕ}
    (moved : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool) :
    (terminalScore p moved ch : ℝ) = ∑ e : Wires p ch, (p.layout.width e.val : ℝ)*
      coordinateRoundingFailure d (fun i => moved (p.layout.src e.val) i)
        (fun i => moved (p.layout.dst e.val) i) := by
  let f (e : p.layout.Edge) : ℝ := if ch e ∧ productAddress d (moved (p.layout.src e)) ≠
    productAddress d (moved (p.layout.dst e)) then p.layout.width e else 0
  have hsum : (terminalScore p moved ch : ℝ) = ∑ e, f e := by
    simp only [terminalScore,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,f]
  rw [hsum,← Fintype.sum_subtype_add_sum_subtype (fun e => ch e = true) f]
  have hn : (∑ e : {e // ¬ch e = true}, f e.val) = 0 := sum_eq_zero (fun e _ => by simp [f,e.property])
  rw [hn,add_zero]
  apply sum_congr rfl
  intro e _
  rw [failure_address]
  by_cases h : productAddress d (moved (p.layout.src e.val)) = productAddress d (moved (p.layout.dst e.val))
  · simp [f,e.property,h]
  · simp [f,e.property,h]

/-- The fixed length-dependent table supports any global minimizer of the rounded
integer width. Tile labels and charge bits refer to the same minimizing candidate. -/
theorem final_site_minimum :
    ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), ∃ L > (0:ℝ),
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {T : Type} [Fintype T] (r : T → ℝ), (∀ j, 0 ≤ r j) → (∀ j, 4*r j ≤ 1) → (∀ j, r j ≤ h) →
    ∃ (a m N H : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a), Nonempty (I → Fin m) ∧
    ∀ d {D : ℕ} {P R : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits R)
      (pos : p.layout.Site → SurfaceHost I (d+2+2*a)) (ch : p.layout.Edge → Bool)
      (tag : Wires p ch → T),
      (∀ e : Wires p ch, dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) = r (tag e)) →
      let moved (τ : I → Fin m) (v : p.layout.Site) :=
        productMotion (d+2) (Equiv.refl _) (fun k => hu (τ k)) (pos v)
      ∀ σ, (∀ τ, terminalScore p (moved σ) ch ≤ terminalScore p (moved τ) ch) →
      ∃ s : SiteRoutes p I (d+1) L,
      (∀ v, reduceMove (d+1) (s.origin v) = productAddress (d+1) (moved σ v)) ∧
      (∀ e, s.active e ↔ ch e ∧ productAddress (d+1) (moved σ (p.layout.src e)) ≠
        productAddress (d+1) (moved σ (p.layout.dst e))) ∧
      s.nonlocalWidth ≤ Fintype.card I*C*chargedLength p.layout pos ch ∧
      s.incidenceConcentration ≤ 2*N*tileConcentration (midpointMass (by omega) pos ch) ∧
      ∀ (ex : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
        (∀ t, localRecords p.layout ex prior payload (fun v => (fun k =>
          addressAt (d+2+2*a) (by omega) (pos v k)) = t) ≤ M) →
        ∀ t, localRecords p.layout ex prior payload (fun v => reduceMove (d+1) (s.origin v) = t) ≤ H*M := by
  obtain ⟨C,hC,hchoose⟩ := finite_site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro I _ h
  obtain ⟨L,hL,hgen,hroutes⟩ := rounded_site_routes (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro T _ r hr h4 hlen
  obtain ⟨a,m,u,hu,hn⟩ := hchoose r hr h4
  obtain ⟨_,select⟩ := hn (I := I) (max h 0)
  obtain ⟨N,hinc⟩ := all_motion_loads I (max h 0) a
  obtain ⟨H,hload⟩ := final_round_record_bounds a I
  have hn : Nonempty (I → Fin m) := by
    obtain ⟨σ,_⟩ := select 0 (W := Empty) Empty.elim (fun _ => 0) (fun _ => le_rfl)
      Empty.elim (fun b => b.1.elim) (fun j => nomatch j) (fun b => nomatch b.1)
    exact ⟨σ⟩
  refine ⟨a,m,N,H,u,hu,hn,?_⟩
  intro d D P R _ bits p pos ch tag he moved σ hmin
  let w (e : Wires p ch) := (p.layout.width e.val : ℝ)
  let center (e : Wires p ch) := surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
  let ends (b : Wires p ch × Bool) := pos (endAt p.layout b.1.val b.2)
  have hab (e : Wires p ch) (k : I) : dist (ends (e,false) k) (ends (e,true) k) ≤ r (tag e) :=
    (PiLp.dist_apply_le _ _ k).trans_eq (he e)
  have hnear (b : Wires p ch × Bool) (k : I) : dist (center b.1 k) (ends b k) ≤ max h 0 := by
    apply (PiLp.dist_apply_le (center b.1) (ends b) k).trans
    obtain ⟨e,t⟩ := b
    have hh := hlen (tag e)
    have hm := surfaceMidpoint_dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
    rw [he e] at hm
    cases t
    · change dist _ (pos (p.layout.src e.val)) ≤ _
      rw [hm.1]; linarith [hr (tag e),le_max_left h 0]
    · change dist _ (pos (p.layout.dst e.val)) ≤ _
      rw [hm.2]; linarith [hr (tag e),le_max_left h 0]
  obtain ⟨τ,hw,_⟩ := select d tag w (fun _ => Nat.cast_nonneg _) (fun e k => center e k)
    (fun b k => ends b k) hab hnear
  have hshort (e : p.layout.Edge) (hc : ch e) : dist (moved σ (p.layout.src e)) (moved σ (p.layout.dst e)) ≤ h :=
    (productMotion_dist_le _ _ _ _ _).trans ((he ⟨e,hc⟩).le.trans (hlen (tag ⟨e,hc⟩)))
  obtain ⟨s,hs,hc,_⟩ := hroutes p (moved σ) ch hshort
  obtain ⟨hb,hx⟩ := final_wire_identities (moved σ) ch s hs hc
  let keep (e : Wires p ch) := w e * coordinateRoundingFailure (d+1)
    (fun k => moved σ (p.layout.src e.val) k) (fun k => moved σ (p.layout.dst e.val) k)
  have hkeep (e : Wires p ch) : 0 ≤ keep e ∧ keep e ≤ w e := by
    dsimp only [keep]; rw [failure_address]
    split <;> simp [w]
  have hi := hinc d (fun k => u (σ k)) (fun k => hu (σ k)) (fun e k => center e k)
    (fun b k => ends b k) w keep (fun _ => Nat.cast_nonneg _) hkeep hnear
  refine ⟨s,hs,hc,?_,?_,?_⟩
  · rw [hb,← score_as_sum p (moved σ) ch,← length_as_sum pos ch]
    have hle : (terminalScore p (moved σ) ch : ℝ) ≤ terminalScore p (moved τ) ch := by exact_mod_cast hmin τ
    apply hle.trans
    rw [score_as_sum]
    simpa only [← he,w,ends,endAt,Bool.false_eq_true,↓reduceIte,moved,productMotion,Equiv.refl_apply] using hw
  · unfold SiteRoutes.incidenceConcentration
    rw [hx]
    simp only [surfaceAddress_roundedSite]
    exact hi
  · intro ex prior payload M hM t
    simp only [hs]
    have hz := hload d (fun k => u (σ k)) (fun k => hu (σ k)) p.layout pos prior payload ex M hM t
    simp only [surfaceAddress_roundedSite] at hz
    exact hz

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochTerminalChoice.lean
section

/-!
# Public motion and route choices on the terminal catalog

The finite motion list is fixed before the cover level and before any pack
arrives. Every minimizer of the computable integer score yields a physical
site output. For a cable whose addresses differ, the move is the first
aligned move in the fixed allowed list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Shortening Crossing Finset
open scoped Classical

variable {D d : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {L : ℝ} {p : Pack D P bits R}

/-- Candidate move indices that carry the source tile to the destination. -/
noncomputable def alignedIndices (L : ℝ) (d : ℕ) (x y : I → Deck (d+1)) :=
  univ.filter fun j : Fin (Fintype.card (allowedMoves I L)) =>
    y = x * reduceMove d ((Fintype.equivFin (allowedMoves I L)).symm j).val

/-- Canonical physical move names. Congruence levels with colliding candidates
resolve the tie by the fixed list order. -/
def FirstAligned (s : SiteRoutes p I d L) : Prop :=
  ∀ e he, ∀ j ∈ alignedIndices L d (reduceMove d (s.origin (p.layout.src e)))
    (reduceMove d (s.origin (p.layout.dst e))),
    Fintype.equivFin (allowedMoves I L) (s.step e he) ≤ j

/-- Reselect every active move by its public ordinal. Integral origins, active
flags and both tile histograms retain their original values. -/
noncomputable def firstRoutes (s : SiteRoutes p I d L) : SiteRoutes p I d L := by
  let candidates e := alignedIndices L d (reduceMove d (s.origin (p.layout.src e)))
    (reduceMove d (s.origin (p.layout.dst e)))
  have nonempty e (he : s.active e) : (candidates e).Nonempty := by
    refine ⟨Fintype.equivFin _ (s.step e he),?_⟩
    simpa only [candidates,alignedIndices,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]
      using s.aligned e he
  exact { origin := s.origin, active := s.active
          step := fun e he => (Fintype.equivFin _).symm ((candidates e).min' (nonempty e he))
          aligned := fun e he => (mem_filter.mp ((candidates e).min'_mem (nonempty e he))).2 }

/-- The chosen physical route has the least aligned public ordinal at each active cable. -/
theorem firstRoutes_first (s : SiteRoutes p I d L) : s.firstRoutes.FirstAligned := by
  intro e he j hj
  change Fintype.equivFin _ ((Fintype.equivFin _).symm _) ≤ j
  rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ hj

end Cover.SiteRoutes

namespace Epoch.Round

open Shortening Shortening.Catalog Cover Cover.Frame Crossing Finset
open scoped Classical

/-- Uniform physical realization by the minimizing motion and least aligned
move on every reached terminal pack. The coefficient and initial move budget
are chosen before the length catalog. -/
theorem terminal_catalog_minimum : ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), 4*h ≤ 1 →
    ∃ L > (0:ℝ), (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∀ (V : Set (SegmentType I)), V.Finite →
    ∃ (a m H : ℕ) (Cout : ℝ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
      0 ≤ Cout ∧ Nonempty (I → Fin m) ∧
      ∀ {d l D : ℕ} (η : l+1 = d+2+2*a) {P : Type} [Fintype P] {R : Type*} {bits : P → ℕ}
        (p : PlacedPack D P bits R I l), p.canonical → FitsCatalog p V h →
        let moved (σ : I → Fin m) (v : p.pack.layout.Site) :=
          productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (levelCast η (p.site v))
        ∀ σ, (∀ τ, terminalScore p.pack (moved σ) p.active ≤ terminalScore p.pack (moved τ) p.active) →
        ∃ o : SiteOutput p (d+1) L (Fintype.card I*C) Cout H,
          (∀ v, reduceMove (d+1) (o.routes.origin v) = productAddress (d+1) (moved σ v)) ∧
          (∀ e, o.routes.active e ↔ p.active e ∧ productAddress (d+1) (moved σ (p.pack.layout.src e)) ≠
            productAddress (d+1) (moved σ (p.pack.layout.dst e))) ∧ o.routes.FirstAligned := by
  obtain ⟨C,hC,round⟩ := final_site_minimum
  refine ⟨C,hC,?_⟩
  intro I _ h h4
  obtain ⟨L,hL,hgen,prep⟩ := round I h
  refine ⟨L,hL,hgen,?_⟩
  intro V hV
  let S := {v : SegmentType I | v ∈ V ∧ dist v.ends.1 v.ends.2 ≤ h}
  let _ := (hV.subset (show S ⊆ V from fun _ hv => hv.1)).fintype
  let r (s : S) := dist s.val.ends.1 s.val.ends.2
  obtain ⟨a,m,N,H,u,hu,hm,run⟩ := prep r (fun _ => dist_nonneg) (fun s => by linarith [s.property.2])
    (fun s => s.property.2)
  refine ⟨a,m,H,2*N,u,hu,by positivity,hm,?_⟩
  intro d l D η P _ R bits p hcanon hfit moved σ hmin
  have htag (e : Wires p.pack p.active) : ∃ j : S,
      dist (levelCast η (p.site (p.pack.layout.src e.val))) (levelCast η (p.site (p.pack.layout.dst e.val))) = r j := by
    obtain ⟨hcap,v,hv,_,_,_,he⟩ := hfit e
    exact ⟨⟨v,hv,he.le.trans hcap⟩,(levelCast_dist η _ _).trans he.symm⟩
  choose tag ht using htag
  obtain ⟨s,hs,hch,hw,hx,hr⟩ := run d p.pack (levelCast η ∘ p.site) p.active tag ht σ hmin
  obtain ⟨hW,hX⟩ := p.final_coordinates η hcanon
  rw [hW] at hw
  rw [hX] at hx
  refine ⟨⟨s.firstRoutes,hw,hx,?_⟩,hs,hch,s.firstRoutes_first⟩
  intro ex prior payload M hold t
  apply hr ex prior payload M _ t
  have htrans {n : ℕ} (eqn : l+1 = n) : ∀ s,
      localRecords p.pack.layout ex prior payload (fun v =>
        (fun k => addressAt n (by omega) (levelCast eqn (p.site v) k)) = s) ≤ M := by
    subst n; exact hold
  exact htrans η

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenMeasuredRound.lean
section

/-!
# The measured physical combining round

For every sufficiently long finite motion table we fix a depth floor and
two constants before choosing the fan-in or the networks. We choose a
single motion of each actual child, realize the canonical crossing, and
supply the exact geometric and count measurements for both rows of (6.3).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter Set
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} [NeZero D] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {K : Type*}

/-- A physical certificate for any particular labeled sample satisfying (6.2).
This form accepts the labels and the motion choices of the public reconstruction. -/
theorem eventually_measured_samples {ν : ℝ} (hh : 0 ≤ h) (hη : η ≤ ν/4) :
    ∀ᶠ n in atTop, ∃ l : ℕ, ∃ u : ℝ, 0 ≤ u ∧ ∀ d ≥ l, ∀ {k m : ℕ} (hk : 0 < k)
      {P : Type} {bits : P → ℕ} (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∀ (L : Labels B input active sites)
        (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
        (v : ℝ),
        Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
          SeedIntervals.count (parallelPacks input).layout (jointBin input (B.tag input active L.kind L.lift) ω) a / k -
          binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n) a) ≤
          v * PlacedStep.childMaximum child hk / Real.sqrt k →
        ∃ (g : Placement (m := m) (parallelPacks input)
          (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart)
          (Cube D) (SurfaceHost (Cube D) (d+1))),
        g.old = movedOld input ω sites ∧
        g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
        g.project = (fun a => tileProject a.1) ∧
        Nonempty (PlacedStep.Measurements (B.placedStep child L ω g) hk h ν u v) := by
  obtain ⟨δ,hδ,hmin⟩ := B.exists_minLength
  obtain ⟨l₀,hsample⟩ := eventually_length (I := Cube D) (2*h) (by linarith)
  filter_upwards [B.eventually_fitted (K := K) hh hη] with n fitted
  obtain ⟨l₁,fit⟩ := fitted
  refine ⟨max l₀ l₁,δ⁻¹,(inv_pos.mpr hδ).le,?_⟩
  intro d hd k m hk P bits child input active sites L ω v dev
  obtain ⟨g,hold,hchart,hproject,hfits,half⟩ :=
    fit d (by omega) (m := m) input active sites L ω
  let step := B.placedStep child L ω g
  obtain ⟨oldMid,addr,midpoint,center⟩ := B.physical_midpoints input active sites L ω g hold hchart hproject
  have hlen (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) (d+1) n) :
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (L.kind w) := by
    rw [← L.src w,← L.dst w]
    exact hsample (d+1) (by omega) n _ _ _
      (mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num))
  have norm := B.tag_mean_norm input active L.kind L.lift hδ hmin sites ω hlen
  let mean := binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n)
  have hi : g.input (parallelPacks input) step.bin step.perm =
      chargedLength (parallelPacks input).layout (movedOld input ω sites) (fun c => (step.bin c).isSome) :=
    congrArg (fun z => chargedLength (parallelPacks input).layout z (fun c => (step.bin c).isSome)) hold
  refine ⟨g,hold,hchart,hproject,⟨{
    mean := mean
    oldMid := oldMid
    addr := addr
    keeps := B.keeps_length child L ω g hchart
    fits := hfits
    midpoint := midpoint
    center := center
    half := half
    norm := ?_
    deviation := dev
  }⟩⟩
  exact norm.trans_eq (congrArg (fun z : ℝ => δ⁻¹*(z/k)) hi.symm)

/-- The fixed cutoffs and quantitative factors for a whole physical K-way step.
Each output is the concrete placement in the public prepared charts, and its
certified measurements refer to that very placement. -/
theorem eventually_measured {ν : ℝ} (hh : 0 ≤ h) (hη : η ≤ ν/4) :
    ∀ᶠ n in atTop, ∃ l : ℕ, ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ ∀ d ≥ l, ∀ {k m : ℕ} (hk : 0 < k)
      {P : Type} {bits : P → ℕ} (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      (∀ i w, Catalog.relative (d+2*n) ((child i).site w) ∈ S) →
      (∀ i c, (child i).charged c = true →
        dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c)) ≤ 2*h) →
      (∀ i c, (child i).active c = true →
        dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∃ (L : Labels B input active sites)
        (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
        (g : Placement (m := m) (parallelPacks input)
          (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart)
          (Cube D) (SurfaceHost (Cube D) (d+1))),
        g.old = movedOld input ω sites ∧
        g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
        g.project = (fun a => tileProject a.1) ∧
        Nonempty (PlacedStep.Measurements (B.placedStep child L ω g) hk h ν u v) := by
  filter_upwards [B.eventually_measured_samples (K := K) hh hη] with n sample
  obtain ⟨l₁,u,hu,cert⟩ := sample
  obtain ⟨N,choose⟩ := B.choose_child_samples n
  refine ⟨max 1 l₁,u,N,hu,Nat.cast_nonneg _,?_⟩
  intro d hd k m hk P bits child hc hshort hmid input active sites
  cases d with
  | zero => omega
  | succ d =>
    have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    obtain ⟨L⟩ := B.exists_childLabels child hc hshort
    let X := PlacedStep.childMaximum child hk
    have hX (i : Fin k) : (child i).concentration ≤ X := Finset.le_sup' (s := (Finset.univ : Finset (Fin k)))
      (fun i => (child i).concentration) (Finset.mem_univ i)
    obtain ⟨ω,dev⟩ := choose d child L hmid X (((child ⟨0,hk⟩).nonneg.2).trans (hX ⟨0,hk⟩)) hX
    exact ⟨L,ω,cert (d+1) (by omega) hk child L ω N dev⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenActualTemplate.lean
section

/-!
# Preparing the physical stage before choosing the epoch fan-in

The common radius is fixed before any round. Each current finite catalog
then determines a finite frame table, relative bins, a depth floor and the
next site catalog. The same stage operates on arbitrary admissible children,
and every histogram branch returns a new admissible placed pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive CombiningStep
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

omit [Field K] in
private theorem PlacedStep.Measurements.withFits {P I U : Type} [Fintype I] [Fintype U]
    {bits : P → ℕ} {k d d' : ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {s : PlacedStep m U d' child} {hk : 0 < k} {h h' ν ν' u v : ℝ}
    (M : PlacedStep.Measurements s hk h ν u v) (hh : h ≤ h') (hn : ν ≤ ν') :
    Nonempty (PlacedStep.Measurements s hk h' ν' u v) :=
  ⟨{M with fits := s.placed.fits_mono _ _ _ _ hh hn M.fits}⟩

/-- One actual stage at the prepared scale. The physical preservation of the
relative site list and radius holds for every possible joint histogram. -/
theorem PreparedBins.stageTemplate {S : Finset (HyperbolicHost (Cube D))} {h H ν θ η : ℝ}
    (B : PreparedBins D S h η) (hh : 0 ≤ h) (hH : h ≤ H) (hθ : θ ≤ ν)
    (hsafe : θ ≤ 4) (hη : η ≤ θ/4) : Nonempty (StageTemplate e (Cube D) h H ν S) := by
  obtain ⟨n,l,u,v,hu,hv,run⟩ := (B.eventually_measured (K := K) hh hη).exists
  refine ⟨{
    Bin := B.Bin
    nextSites := B.successorSites n e
    word := n
    floor := l
    meanFactor := u
    motionFactor := v
    nonneg := ⟨hu,hv⟩
    run := ?_
  }⟩
  intro d hd k hk P bits child prep
  obtain ⟨L,ω,g,hold,hchart,hproject,⟨measure⟩⟩ := run d hd (m := m) hk child
    (fun i => (prep i).sites) (fun i => (prep i).short) (fun i => (prep i).midpoint)
  let step := B.placedStep child L ω g
  refine ⟨step,measure.withFits hH hθ,?_⟩
  intro q
  obtain ⟨s,c⟩ := B.result_catalog child L ω g e (fun i => (prep i).sites) hold hchart hproject hsafe measure.fits q
  exact Catalog.PlacedAt.result e step q _ _ s c

/-- Fix one positive radius cap, at most one eighth, simultaneously for every
catalog that might arise in any later round. This leaves the radius needed for
final site rounding, while the quantitative saving still uses its original scale. -/
theorem exists_stageTemplates {H ν : ℝ} (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ S : Finset (HyperbolicHost (Cube D)),
      Nonempty (StageTemplate e (Cube D) h H ν S) := by
  let θ := min ν 1
  have hθ : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  have hη : 0 < η := div_pos hθ (by norm_num)
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) hη
  let h := min (min H h₀) (1/8)
  have pos : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have hs : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,pos,min_le_right ..,?_⟩
  intro S
  obtain ⟨B⟩ := charts h ⟨pos,hs.trans (min_le_right ..)⟩ S
  exact B.stageTemplate e pos.le (hs.trans (min_le_left ..)) (min_le_left ..)
    ((min_le_right ν (1:ℝ)).trans (by norm_num)) le_rfl

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPreparedDeckTransport.lean
section

/-!
# Exact deck transport for prepared geometric bin counts

A whole-pack motion sends its old tile to the tile obtained by left
multiplication by its deck translation. Reading a bank at the new tile
therefore uses the inverse translation on the old address. The same
identity identifies the rational circuit mean with the actual geometric
sample law, including the speed permutation and all the Hecke words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Hecke Crossing Epoch PackMotions Packing SeedIntervals PackedDeckMean PackedDeckEnergy
open scoped Classical BorderVNP.Epoch.Cube

variable {D d n copies q m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)

/-- Count covariance under the left posttranslation in the actual sample tag. -/
theorem translated_count (i : Fin copies) (c : MotionCandidate (lattice 1) elliptic (Cube D) n)
    (t g : Cube D → Deck d) (b : B.Bin) :
    count (input i).layout (B.tag input active kind lift i (c.1,c.2,t)) (g,b) =
    count (input i).layout (B.tag input active kind lift i (c.1,c.2,1)) (t⁻¹*g,b) := by
  simp only [count_eq_sum]
  apply Finset.sum_congr rfl
  intro edge _
  by_cases ha : active i edge = true
  · simp [tag,sampledBin,ha,sampleAddress,shiftedAddress,Prod.ext_iff,eq_inv_mul_iff_mul_eq]
  · simp [tag,sampledBin,ha]

variable (enum : Fin q ≃ Cube D) (index : Fin m ≃ MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- The finite array's actual candidate counts, before the deck pullback. -/
noncomputable def deckCounts (i : Fin copies) (j : Fin m) (b : B.Bin) (g : Fin q → Deck d) : ℕ :=
  count (input i).layout (B.tag input active kind lift i ((index j).1,(index j).2,1)) (g ∘ enum.symm,b)

/-- Turn the array's pullback into the corresponding forward physical posttranslation. -/
def deckSample (s : Fin m × (Fin q → Deck d)) : PackSample (lattice 1) elliptic (Cube D) d n :=
  ((index s.1).1,(index s.1).2,(s.2 ∘ enum.symm)⁻¹)

/-- Counts from the selected samples add up exactly to the updated circuit bank. -/
theorem joint_deck_count (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck d)
    (g : Fin q → Deck d) (b : B.Bin) :
    count (parallelPacks input).layout (jointBin input (B.tag input active kind lift)
      (fun i => deckSample enum index (choice i,deck i))) (g ∘ enum.symm,b) =
      ∑ i, B.deckCounts input active kind lift enum index i (choice i) b (deck i*g) := by
  rw [joint_count]
  apply Finset.sum_congr rfl
  intro i _
  have eq := B.translated_count input active kind lift i (index (choice i))
    ((deck i ∘ enum.symm)⁻¹) (g ∘ enum.symm) b
  rw [inv_inv] at eq
  exact eq

private theorem mean_reindex {J T G H : Type*} [Fintype J] [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃ H) (prob : J → ℚ) (C : J → T → H → ℕ) (b : T) (x : H) :
    mean prob C b x = mean prob (fun j t g => C j t (e g)) b 1 := by
  rw [mean_eq,mean_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [e.sum_comp (fun z => (C j b z : ℚ)),Fintype.card_congr e]

private theorem indexed_mean {I T : Type} [Fintype I] [inst : DecidableEq I]
    (label : Fin m ≃ MotionCandidate (lattice 1) elliptic I n)
    (C : Fin m → T → (I → Deck d) → ℕ) (b : T) (x : I → Deck d) :
    (∑ s : PackSample (lattice 1) elliptic I d n, packWeight (lattice 1) elliptic s *
      (C (label.symm (s.1,s.2.1)) b (s.2.2⁻¹*x) : ℚ)) =
      mean (fun j => motionProbability (lattice 1) elliptic (label j)) C b x := by
  have he : inst = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  subst inst
  exact indexed_pack_mean_eq (lattice 1) elliptic label C b x

/-- The actual geometric bin mean, after reindexing the coordinate and candidate
sets, is the average of the circuit's real motion means. -/
theorem deck_binMean (g : Fin q → Deck d) (b : B.Bin) :
    binMean input (B.tag (d := d) (n := n) input active kind lift) (sampleProb d n) (g ∘ enum.symm,b) =
      (∑ i, motionMean (motionWeight (fun _ => fun j => motionProbability (lattice 1) elliptic (index j)))
        (moved (B.deckCounts input active kind lift enum index)) i (g,b)) / copies := by
  let C (i : Fin copies) (j : Fin m) (b : B.Bin) (x : Cube D → Deck d) :=
    count (input i).layout (B.tag input active kind lift i ((index j).1,(index j).2,1)) (x,b)
  let prob (j : Fin m) := motionProbability (lattice 1) elliptic (index j)
  let key := enum.arrowCongr (Equiv.refl (Deck d))
  unfold binMean
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have total : (∑ s : PackSample (lattice 1) elliptic (Cube D) d n,
      packWeight (lattice 1) elliptic s *
        (count (input i).layout (B.tag input active kind lift i s) (g ∘ enum.symm,b) : ℚ)) =
      mean prob (C i) b (g ∘ enum.symm) := by
    refine Eq.trans ?_ (indexed_mean index (C i) b (g ∘ enum.symm))
    apply Finset.sum_congr rfl
    rintro ⟨π,v,t⟩ _
    congr 2
    have hj := index.apply_symm_apply (π,v)
    simpa only [C,hj] using B.translated_count input active kind lift i (π,v) t (g ∘ enum.symm) b
  have changeKey := mean_reindex key prob (C i) b (g ∘ enum.symm)
  rw [changeKey] at total
  have realTotal := congrArg ((↑) : ℚ → ℝ) total
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast] at realTotal
  exact realTotal.trans (mean_cast (fun _ => prob) (B.deckCounts input active kind lift enum index) i (g,b))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicSegment.lean
section

/-!
# Reading an oriented segment from its two public endpoint records

A single congruence level distinguishes all integral endpoint displacements in
the finite catalog. The two normalized site tags and the quotient of the low
tile addresses therefore identify a jointly lifted, distance-realizing segment.
This permits the geometric labels to be recovered after cables have been split
and sewn, when the stored records give only ordered site identifiers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog PreparedBins PackMotions
open scoped Classical

variable {I : Type*} [Fintype I]

/-- Integral name of the tile containing a lifted point. -/
noncomputable def origin (x : HyperbolicHost I) : I → gamma 1 := (toTile x)⁻¹

/-- The integral tile displacement of the destination relative to the source. -/
noncomputable def displacement (s : SegmentType I) : I → gamma 1 :=
  (origin s.ends.1)⁻¹ * origin s.ends.2

omit [Fintype I] in
private theorem translate_comp (a b : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint a (translatePoint b x) = translatePoint (a*b) x := by
  ext1 i
  change gammaSL 1 (a i) • (gammaSL 1 (b i) • x i) = gammaSL 1 (a i * b i) • x i
  rw [map_mul,mul_smul]

omit [Fintype I] in
private theorem origin_normalize (x : HyperbolicHost I) : translatePoint (origin x) (normalize x) = x := by
  ext1 i
  change gammaSL 1 ((toTile x i)⁻¹) • (gammaSL 1 (toTile x i) • x i) = x i
  rw [map_inv,inv_smul_smul]

/-- A fixed low residue determines every integral displacement in any given finite
table, including simultaneous displacement in all product factors. -/
theorem exists_separating_level {T : Type*} [Finite T] (v : T → I → gamma 1) :
    ∃ k, ∀ t u, (∀ i, (v t i : Deck k) = (v u i : Deck k)) → v t = v u := by
  let matrix (z : (T × T) × I) : Mat := split ((v z.1.1 z.2)⁻¹ * v z.1.2 z.2).val.val
  obtain ⟨k,hk⟩ := eventually_identity_on_compact (Set.finite_range matrix).isCompact
  refine ⟨k,fun t u h => funext fun i => ?_⟩
  let w := (v t i)⁻¹ * v u i
  have hw : (w : Deck k) = 1 := by
    change (↑((v t i)⁻¹ * v u i) : Deck k) = 1
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,h i,inv_mul_cancel]
  have hmem : w ∈ (gamma k).subgroupOf (gamma 1) := (QuotientGroup.eq_one_iff w).mp hw
  have he := hk k le_rfl ⟨w.val,hmem⟩ (Set.mem_range_self (f := matrix) ((t,u),i))
  exact inv_mul_eq_one.mp (Subtype.ext he : w = 1)

/-- The fixed low-level table key of an oriented catalog segment. -/
noncomputable def key (k : ℕ) (s : SegmentType I) :
    HyperbolicHost I × HyperbolicHost I × (I → Deck k) :=
  (normalize s.ends.1,normalize s.ends.2,fun i => (displacement s i : Deck k))

/-- Key computed on the public records of a source and a destination site. -/
noncomputable def endpointKey {k d : ℕ} (hk : k ≤ d+1) (x y : SurfaceHost I (d+1)) :
    HyperbolicHost I × HyperbolicHost I × (I → Deck k) :=
  (relative d x,relative d y,fun i => deckReduction hk ((productAddress d x i)⁻¹ * productAddress d y i))

omit [Fintype I] in
private theorem reduced_origin (d : ℕ) (x : HyperbolicHost I) :
    productAddress d (productProjection (d+1) x) = reduceMove d (origin x) := rfl

/-- A real shortest segment has the key read from its endpoints, for every low window. -/
theorem key_of_realizes {k d : ℕ} (hk : k ≤ d+1) {x y : SurfaceHost I (d+1)}
    {s : SegmentType I} (h : Realizes x y s.ends) : key k s = endpointKey hk x y := by
  rcases h with ⟨a,rfl,rfl,_⟩
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  funext i
  change (displacement s i : Deck k) = deckReduction hk (_⁻¹ * _)
  rw [productAddress_translate,productAddress_translate,reduced_origin,reduced_origin]
  simp only [Pi.mul_apply]
  rw [show ((reduceMove d a i * reduceMove d (origin s.ends.1) i)⁻¹ *
    (reduceMove d a i * reduceMove d (origin s.ends.2) i)) =
    (reduceMove d (origin s.ends.1) i)⁻¹ * reduceMove d (origin s.ends.2) i by group]
  change (↑((origin s.ends.1 i)⁻¹ * origin s.ends.2 i) : Deck k) =
    deckReduction hk ((↑(origin s.ends.1 i) : Deck (d+1))⁻¹ * ↑(origin s.ends.2 i))
  rw [map_mul,map_inv,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
  rfl

/-- Segments with the same full normalized endpoint data differ only by one
integral translation. Their orientation and length agree. -/
private theorem congruent_ends {s t : SegmentType I}
    (hl : normalize s.ends.1 = normalize t.ends.1) (hr : normalize s.ends.2 = normalize t.ends.2)
    (hm : displacement s = displacement t) :
    let b := origin t.ends.1 * (origin s.ends.1)⁻¹
    translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2 := by
  let b := origin t.ends.1 * (origin s.ends.1)⁻¹
  change translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2
  have ends {x y : HyperbolicHost I} (hn : normalize x = normalize y)
      (ha : b * origin x = origin y) : translatePoint b x = y := by
    calc
      _ = translatePoint b (translatePoint (origin x) (normalize x)) := by rw [origin_normalize]
      _ = translatePoint (origin y) (normalize y) := by rw [translate_comp,ha,hn]
      _ = y := origin_normalize y
  refine ⟨ends hl (by simp [b,mul_assoc]),ends hr ?_⟩
  change origin t.ends.1 * (origin s.ends.1)⁻¹ * origin s.ends.2 = origin t.ends.2
  rw [mul_assoc,show (origin s.ends.1)⁻¹ * origin s.ends.2 = displacement t from hm]
  simp [displacement]

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Finite table entry at a normalized endpoint and low-displacement key. -/
noncomputable def lookup (k : ℕ) (u : HyperbolicHost (Cube D) × HyperbolicHost (Cube D) ×
    (Cube D → Deck k)) : Option B.types :=
  if hm : ∃ s : B.types, key k s.val = u then some hm.choose else none

private theorem lookup_correct_of_separates (k : ℕ)
    (hk : ∀ t u : B.types, (∀ i, (displacement t.val i : Deck k) = (displacement u.val i : Deck k)) →
      displacement t.val = displacement u.val) {d : ℕ} (hkd : k ≤ d+1) (x y : SurfaceHost (Cube D) (d+1))
    (hx : relative d x ∈ S) (hy : relative d y ∈ S) (hne : x ≠ y) (hlen : dist x y ≤ 2*h) :
    ∃ t : B.types, lookup B k (endpointKey hkd x y) = some t ∧ Realizes x y t.val.ends := by
  obtain ⟨v,hv,hr⟩ := B.represents d x y hx hy hne hlen
  let t : B.types := ⟨v,hv⟩
  have kt : key k t.val = endpointKey hkd x y := key_of_realizes hkd hr
  have found : ∃ s : B.types, key k s.val = endpointKey hkd x y := ⟨t,kt⟩
  let s := found.choose
  have eq : key k s.val = key k t.val := found.choose_spec.trans kt.symm
  have hm := hk s t fun i => congrFun (congrArg (fun z => z.2.2) eq) i
  obtain ⟨hl,hd⟩ := congruent_ends (congrArg Prod.fst eq) (congrArg (fun z => z.2.1) eq) hm
  let b := origin t.val.ends.1 * (origin s.val.ends.1)⁻¹
  obtain ⟨a,ha,he,hlen⟩ := hr
  refine ⟨s,by simp [lookup,found,s],a*b,?_,?_,?_⟩
  · rw [← translate_comp,hl]; exact ha
  · rw [← translate_comp,hd]; exact he
  · exact ((translatePoint_isometry b).dist_eq _ _).symm.trans (by rw [hl,hd]; exact hlen)

/-- The same distinguishing window recognizes coincident endpoints and recovers
joint lifts of all positive-length short cables. Identity is included as an extra
candidate in the finite separation argument, even for an empty segment catalog. -/
theorem exists_total_lookup_level :
    ∃ k, ∀ {d : ℕ} (hk : k ≤ d+1),
      (∀ x : SurfaceHost (Cube D) (d+1), lookup B k (endpointKey hk x x) = none) ∧
      ∀ x y : SurfaceHost (Cube D) (d+1), relative d x ∈ S → relative d y ∈ S →
        x ≠ y → dist x y ≤ 2*h → ∃ t : B.types,
        lookup B k (endpointKey hk x y) = some t ∧ Realizes x y t.val.ends := by
  let move : Option B.types → Cube D → gamma 1 := fun t => t.elim 1 fun u => displacement u.val
  obtain ⟨k,sep⟩ := exists_separating_level move
  refine ⟨k,fun {d} hk => ⟨?_,lookup_correct_of_separates B k (fun t u => sep (some t) (some u)) hk⟩⟩
  intro x
  have empty : ¬ ∃ s : B.types, key k s.val = endpointKey hk x x := by
    rintro ⟨s,he⟩
    have hn : normalize s.val.ends.1 = normalize s.val.ends.2 :=
      (congrArg Prod.fst he).trans (congrArg (fun z => z.2.1) he).symm
    have hd : displacement s.val = 1 := sep (some s) none fun i => by
      simpa [move,key,endpointKey] using congrFun (congrArg (fun z => z.2.2) he) i
    have hi : origin s.val.ends.1 = origin s.val.ends.2 := inv_mul_eq_one.mp hd
    have hab : s.val.ends.1 = s.val.ends.2 := by
      calc
        _ = translatePoint (origin s.val.ends.1) (normalize s.val.ends.1) := (origin_normalize _).symm
        _ = translatePoint (origin s.val.ends.2) (normalize s.val.ends.2) := by rw [hi,hn]
        _ = _ := origin_normalize _
    have hz := s.val.dist_ends
    rw [hab,dist_self] at hz
    linarith [s.val.positive]
  simp [lookup,empty]

/-- Reading just two endpoint records recovers an actual joint lift of every
active cable at every depth above the single finite distinguishing window. -/
theorem exists_lookup_level :
    ∃ k, ∀ {d : ℕ} (hk : k ≤ d+1) (x y : SurfaceHost (Cube D) (d+1)),
      relative d x ∈ S → relative d y ∈ S → x ≠ y → dist x y ≤ 2*h →
      ∃ t : B.types, lookup B k (endpointKey hk x y) = some t ∧ Realizes x y t.val.ends := by
  obtain ⟨k,hk⟩ := exists_total_lookup_level B
  exact ⟨k,fun h => (hk h).2⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistogramNetwork.lean
section

/-! # Two Batcher sorts and a shared segmented scan for weighted bucket queries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- An input row has an address, a query tag, and one weight word. -/
abbrev Raw (b k w : ℕ) := Fin (2^b) × (Fin k ⊕ (Unit ⊕ Fin w))

/-- Expanded physical bit record, including the hardwired original ordinal. -/
abbrev Expanded (b k w : ℕ) := Pins b (((w+b)+1)+k)

variable {b k w : ℕ}

/-- Numerical value at the address pins of the raw input. -/
def keyValue (x : Raw b k w → Bool) (i : Fin (2^b)) : ℕ := value fun j => x (i,.inl j)

/-- Query bit distinguishes zero-weight requests from source rows. -/
def isQuery (x : Raw b k w → Bool) (i : Fin (2^b)) : Bool := x (i,.inr (.inl ()))

/-- Numerical payload of a source or query row. -/
def weightValue (x : Raw b k w → Bool) (i : Fin (2^b)) : ℕ := value fun j => x (i,.inr (.inr j))

/-- The fully expanded word for a physical row. -/
noncomputable def rawWord (x : Raw b k w → Bool) (i : Fin (2^b)) : Fin (((w+b)+1)+k) → Bool :=
  record (fun j => x (i,.inl j)) (isQuery x i) ((numberWords b).symm i)
    (fun j => x (i,.inr (.inr j)))

private noncomputable def prepare (i : Fin (2^b)) : Fin (((w+b)+1)+k) → Expr (Raw b k w) :=
  record (fun j => .input (i,.inl j)) (.input (i,.inr (.inl ()))) (fun j => .const ((numberWords b).symm i j))
    (fun j => .input (i,.inr (.inr j)))

/-- Address sort input, with a hardwired ordinal accompanying each row. -/
noncomputable def expanded (b k w : ℕ) : Frame (Raw b k w) (Expanded b k w) :=
  (Frame.initial id).step fun ij => prepare ij.1 ij.2

theorem expanded_eval (x : Raw b k w → Bool) (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) :
    (expanded b k w).eval x (i,j) = rawWord x i j := by
  have hid : (Frame.initial (id : Raw b k w → Raw b k w)).eval x = x :=
    funext fun i => Frame.initial_eval id x i
  simp only [expanded, Frame.step_eval, hid]
  exact congrFun (record_map (StatementCircuit.Expr.eval x) ..) j

private theorem prepare_size (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) : (prepare i j).size = 1 := by
  let he := record_map StatementCircuit.Expr.size
    (fun l : Fin k => (StatementCircuit.Expr.input (i,.inl l) : Expr (Raw b k w)))
    (StatementCircuit.Expr.input (i,.inr (.inl ())))
    (fun l : Fin b => StatementCircuit.Expr.const ((numberWords b).symm i l))
    (fun l : Fin w => StatementCircuit.Expr.input (i,.inr (.inr l)))
  exact congrFun (he.trans (record_const 1)) j

/-- Width of the expanded input is charged once per row. -/
theorem expanded_size (b k w : ℕ) : (expanded b k w).size ≤ 2^b*((w+b)+1+k) := by
  have h := Frame.step_size_le (Frame.initial (id : Raw b k w → Raw b k w))
    (fun ij : Expanded b k w => prepare ij.1 ij.2) 1 (fun ij => (prepare_size ij.1 ij.2).le)
  simpa [expanded, Pins] using h

/-- Totalized physical row address for the scan. All accessed rows are in range. -/
def lane (b i : ℕ) : Fin (2^b) := ⟨i % 2^b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

@[simp] theorem lane_val (i : Fin (2^b)) : lane b i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- Address pins fed into the segmented scan after sorting. -/
def addressWires (b k w : ℕ) (i : ℕ) (j : Fin k) : Expanded b k w := (lane b i, addressPin b w j)

/-- Weight pins fed into the segmented scan after sorting. -/
def weightWires (b k w : ℕ) (i : ℕ) (j : Fin w) : Expanded b k w := (lane b i, weightPin k b j)

/-- One shared scan on all sorted weights. -/
noncomputable def totals (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  PackedScan.scan (addressWires b k w) (weightWires b k w) (2^b)

/-- Combine ordinal and computed total by rewiring alone. -/
noncomputable def returnBlock (b k w : ℕ) : Frame (Expanded b k w) (Pins b (w+b)) :=
  (totals b k w).withInput.select fun ij =>
    prepend (fun j => Sum.inl (ij.1, ordinalPin k w j)) (fun j => Sum.inr (ij.1,j)) ij.2

theorem returnBlock_eval (s : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (returnBlock b k w).eval s (i,j) =
      prepend (fun d => s (i,ordinalPin k w d)) (fun d => (totals b k w).eval s (i,d)) j := by
  simp only [returnBlock, Frame.select_eval]
  rw [show (totals b k w).withInput.eval s (prepend (fun d => Sum.inl (i,ordinalPin k w d))
    (fun d => Sum.inr (i,d)) j) = _ from congrFun (prepend_map ((totals b k w).withInput.eval s) ..) j]
  simp [Function.comp_def]

/-- The inputs for the second sort are the ordinals of the first sort and the computed totals. -/
noncomputable def returnRows (b k w : ℕ) : Frame (Raw b k w) (Pins b (w+b)) :=
  (returnBlock b k w).subst (phases b le_rfl (expanded b k w))

/-- The output row at the original physical ordinal holds its total at the first sort. -/
noncomputable def frame (b k w : ℕ) : Frame (Raw b k w) (Pins b w) :=
  (phases b le_rfl (returnRows b k w)).select fun ij => (ij.1,lowPin b ij.2)

/-- Gate count for both shared sorts, all additions, and both ordinal wiring layers. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.scan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (returnRows b k w)
  change (totals b k w).size ≤ _ at h₃
  simp only [returnRows, Frame.subst_size, returnBlock, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, Frame.select_size, returnRows, returnBlock]
  nlinarith only [h₁,h₂,h₃,h₄]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistogram.lean
section

/-! # Deterministic simultaneous weighted bucket queries

The first sort orders by address and source/query tag. The running total is
then copied beside its unique original ordinal, and the second sort returns
it to that ordinal. This is valid for repeated requests and empty buckets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

private theorem restore {σ : Type*} [Fintype σ] (f : Frame σ (Pins b (w+b))) (x : σ → Bool)
    (π : Equiv.Perm (Fin (2^b))) (v : Fin (2^b) → Fin w → Bool)
    (hw : ∀ i j, f.eval x (i,j) = prepend ((numberWords b).symm (π i)) (v i) j)
    (i : Fin (2^b)) (d : Fin w) :
    (phases b le_rfl f).eval x (i,lowPin b d) = v (π.symm i) d := by
  obtain ⟨τ, ht⟩ := phases_order f x
  have get (l j) : (phases b le_rfl f).eval x (l,j) =
      prepend ((numberWords b).symm (π (τ l))) (v (τ l)) j := (ht l j).trans (hw _ _)
  have hmono : Monotone fun l => π (τ l) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^w) (phases_monotone f x hlm)
    simp only [get, ordinal_of_return, value_encode] at h
    exact h
  have hid := (hmono.strictMono_of_injective (π.injective.comp τ.injective)).eq_id
  have hτ : τ i = π.symm i := π.eq_symm_apply.mpr (congrFun hid i)
  simpa only [prepend_low, hτ] using get i (lowPin b d)

/-- Under a per-bin capacity bound, each query in the original row order receives the
sum of all source weights at its address. Addresses and values may depend on input bits. -/
theorem frame_value (x : Raw b k w → Bool)
    (zero : ∀ u, isQuery x u = true → weightValue x u = 0)
    (fits : ∀ a, bucket (keyValue x) (weightValue x) a < 2^w)
    (i : Fin (2^b)) (query : isQuery x i = true) :
    value (fun j => (frame b k w).eval x (i,j)) =
      bucket (keyValue x) (weightValue x) (keyValue x i) := by
  let first := phases b le_rfl (expanded b k w)
  let s := first.eval x
  obtain ⟨π, hπ⟩ := phases_order (expanded b k w) x
  have wire (l j) : s (l,j) = rawWord x (π l) j := (hπ l j).trans (expanded_eval x _ _)
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  let flag := isQuery x ∘ π
  have key (l : Fin (2^b)) : ks l.val = keyValue x (π l) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, rawWord, keyValue]
  have weight (l : Fin (2^b)) : ws l.val = weightValue x (π l) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, rawWord, weightValue]
  have order : Monotone (fun l : Fin (2^b) => 2*ks l.val + (flag l).toNat) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^(w+b)) (phases_monotone (expanded b k w) x hlm)
    change value (fun j => s (l,j)) / 2^(w+b) ≤ value (fun j => s (m,j)) / 2^(w+b) at h
    simpa only [wire, rawWord, record, bits_key, key, keyValue, flag, Function.comp_apply] using h
  have bins (a : ℕ) : bucket (fun l : Fin (2^b) => ks l.val) (fun l => ws l.val) a =
      bucket (keyValue x) (weightValue x) a := by
    simpa only [Function.comp_def, key, weight] using bucket_perm (keyValue x) (weightValue x) π a
  have hf (j : ℕ) (hj : j < 2^b) : PackedScan.segmentTotal ks ws j < 2^w := by
    let l : Fin (2^b) := ⟨j,hj⟩
    have h := segment_le_bucket ks ws (key_mono _ flag order) l
    rw [bins] at h
    exact lt_of_le_of_lt h (fits _)
  let v := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have ret (l j) : (returnRows b k w).eval x (l,j) =
      prepend ((numberWords b).symm (π l)) (v l) j := by
    rw [returnRows, Frame.subst_eval, returnBlock_eval]
    change prepend (fun d => s (l,ordinalPin k w d)) (v l) j = _
    simp only [wire, rawWord, record_ordinal]
  have returned (j : Fin w) : (frame b k w).eval x (i,j) = v (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π v ret i j
  simp only [returned]
  change value (fun d => (PackedScan.scan _ _ _).eval s (π.symm i,d)) = _
  rw [PackedScan.scan_value _ _ _ s hf (π.symm i)]
  change PackedScan.segmentTotal ks ws (π.symm i).val = _
  have hq : flag (π.symm i) = true := by simpa [flag] using query
  have hz (l : Fin (2^b)) (hl : flag l = true) : ws l.val = 0 := (weight l).trans (zero _ hl)
  rw [segment_eq_bucket ks ws flag order hz _ hq, bins, key, π.apply_symm_apply]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end
