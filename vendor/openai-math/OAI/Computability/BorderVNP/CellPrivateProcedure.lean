-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalSpecializedFlatReplay
import OAI.Computability.BorderVNP.PackedSiteEpochs
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.PackedInitialLayout
import OAI.Computability.BorderVNP.CellGeneratorDepth
import OAI.Computability.BorderVNP.CellLiteralLoops
import OAI.Computability.BorderVNP.PackedScanSpec
import OAI.Computability.VPVNP.EvaluatorRadixDivision
import OAI.Computability.QuantumFactoring.RawListRange

-- OAI/Computability/BorderVNP/DiagonalSiteExecution.lean
section

/-! # Actual site-to-site epochs acting on conditioned parameter polynomials -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog
open scoped Classical BigOperators BorderVNP.Epoch.Cube

private def sameStorage {D : ℕ} {P : Type*} {bits : P → ℕ} {N M : Network D P bits}
    (eqn : N = M) : Storage N M := eqn ▸ Storage.id N

variable {D m rounds k : ℕ} [NeZero D] {E Team Param Gadget P : Type} [Field E]
    [Fintype Team] [Fintype Param] [Fintype P] {exp : ℕ} {bits : P → ℕ} {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

namespace SiteReplay

/-- The leaf tags travel from the actual input pack, through its precise
subdivision, onto the prepared state selected by this site execution. -/
noncomputable def installed (i : Fin (k^rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let stored := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact stored.tracked ((original.tracked t).subdivide (data.routes.routes h))

/-- The genuine equality factors add one assignment per carried wire word. -/
theorem installed_tensor {R : Type*} [CommSemiring R] (i : Fin (k^rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → R) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let stored := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (stored.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes h) values x).trans
      (original.tracked_tensor t values x))

/-- Direct storage in the site machine leaves all wire labels intact. -/
noncomputable def storage (machine : SiteMachine path C last high hk P bits) : ProgramStorage machine.F :=
  ProgramStorage.ofLayoutEq machine.F fun i c q =>
    congrArg (fun p => p.pack.layout) (machine.stored i c q).symm

variable (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The actual flat output and its unary readback at the profile chosen by
the geometric execution's own enumeration. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (k^rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.terminal machine.F (storage machine) pos run.flat
    (fun i => installed run i (t i)) (run.enum j)

/-- Every attained site epoch, including its equality subdivisions and
final rounding, acts on arbitrary conditioned source entries and preserves
their polynomial sum on the exact same physical networks as (6.1). -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = e.entry i)
    (x : Ports (fun p : Fin (k^rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run pos t j).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ => (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.terminal_sum machine.F (storage machine) pos values lookup run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.terminal machine.F (storage machine) pos run.flat leaf q).valued values).tensor x)).symm

end SiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewEpoch.lean
section

/-! # Actual site-to-site execution retains every external attachment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog CellEntries
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Identify two recorded presentations of the same physical layout. -/
def Retains.ofEq {N M : Network D P bits} (h : N = M) : Retains N M :=
  h ▸ Retains.id N

variable {m rounds k : ℕ} [NeZero D] {E : Type} [Field E] [Fintype P] {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

/-- At installation each original host remains as the old endpoint of
the actual geodesic subdivision used by this site execution. -/
noncomputable def installedHosts (i : Fin (k^rounds)) :
    Retains (input i).layout (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := Retains.ofEq (congrArg Pack.layout (run.originalPack i).symm)
  let stored := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes h)).trans stored)

/-- Every output of the actual site epoch retains the original input
attachment at the row-major leaf number of the site machine. -/
noncomputable def epochHosts (j : Fin run.expansion.terms) :
    Retains (parallelPacks input).layout (run.expansion.pack j).layout :=
  (Retains.parallel (installedHosts run)).trans
    (terminalHosts machine.F (SiteReplay.storage machine) run.flat (run.enum j))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSpecializedSiteEpoch.lean
section

/-! # Cross-field replay at the site epoch boundary

The reference execution supplies the geodesic equality subdivisions, the
chosen histories, and their final integral site routes. The specialized
crossing entries and independent leaf tags determine the tensors on those
very layouts. In particular the field of interpretation may be selected
after the geometric constants and program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Shortening Crossing

/-- Install arbitrary tables of another scalar type on a site pack. All integral
site labels, active cables, allowed moves and endpoint alignments are preserved. -/
def withTables {D d : ℕ} {I P R S : Type*} [Fintype I] {bits : P → ℕ}
    {p : Pack D P bits R} {L : ℝ} (r : SiteRoutes p I d L) (t : p.layout.Tables S) :
    SiteRoutes (⟨p.layout,t⟩ : Pack D P bits S) I d L where
  origin := r.origin
  active := r.active
  step := r.step
  aligned := r.aligned

end Cover.SiteRoutes

namespace Diagonal.CellEntries.CrossSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m rounds k : ℕ} [NeZero D] {K E Team Param Gadget P : Type} [Field K] [Field E]
    [Fintype Team] [Fintype Param] [Fintype P] {exp : ℕ} {bits : P → ℕ} {e : PaidIdentity K D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The complete specialized tagged summand on the exact chosen site histogram,
including the given input subdivision and row-major flattening of external bits. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (k^rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.specializedTerminal machine.F (SiteReplay.storage machine) y hy pos run.flat
    (fun i => SiteReplay.installed run i (t i)) (run.enum j)

/-- Each supplied tuple of external bits gives the same formal parameter polynomial
after summing all reference histograms, in the field of the chosen specialization. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun p : Fin (k^rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run y hy pos t j).valued values).tensor x := by
  let leaf := fun i => SiteReplay.installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ =>
    (SiteReplay.installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.specializedTerminal_sum machine.F (SiteReplay.storage machine) y hy pos values
    lookup run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.specializedTerminal machine.F (SiteReplay.storage machine)
    y hy pos run.flat leaf q).valued values).tensor x)).symm

variable (values : Gadget → E)

/-- The true original site routing on the interpreted independent leaf entries. -/
noncomputable def inputRoutes (i : Fin (k ^ rounds)) :
    SiteRoutes ((t i).valued values) (Cube D) high L :=
  (route i).withTables ((t i).valued values).table

/-- The same final flattening and site rounding on the specialized summand. -/
noncomputable def outputRoutes (j : Fin run.expansion.terms) :
    SiteRoutes ((term run y hy pos t j).valued values) (Cube D) low L :=
  (run.expansion.routes j).withTables ((term run y hy pos t j).valued values).table

/-- Both final geometric measurements apply on the exact same public histories.
The transported routes give the reference rounding's charged width and incidence
concentration, with its original individual upper bounds. -/
theorem output_measurements (j : Fin run.expansion.terms) :
    let r := outputRoutes run y hy pos t values j
    let shadow := machine.F.terminal run.flat (run.enum j)
    r.nonlocalWidth = (run.expansion.routes j).nonlocalWidth ∧
      r.incidenceConcentration = (run.expansion.routes j).incidenceConcentration ∧
      r.nonlocalWidth ≤ A * shadow.length ∧ r.incidenceConcentration ≤ Cout * shadow.concentration :=
  ⟨rfl,rfl,(run.out (run.enum j)).width_le,(run.out (run.enum j)).concentration_le⟩

/-- Equation (6.1) on the actual reference routing and the actual tagged output,
without changing the selected depth, threshold, histograms or constants. -/
theorem potential_bound (j : Fin run.expansion.terms) :
    (outputRoutes run y hy pos t values j).potential weight / (k : ℝ)^rounds ≤
      maximumLeaf hk id (fun i => (inputRoutes (route := route) t values i).potential weight) / 2 +
        error * Fintype.card (Cube D → Deck (high+1)) := run.expansion.bound j

/-- Every specified input record follows the original true histogram into the
specialized flat output. Both descriptor and expanded counting modes retain
the same uniform per-tile bound, for arbitrary input metadata. -/
theorem records_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i u, localRecords ((t i).valued values).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((inputRoutes (route := route) t values i).origin v) = u) ≤ M) :
    ∀ (j : Fin run.expansion.terms) u,
      1 + localRecords ((term run y hy pos t j).valued values).layout ex
        (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
        (fun v => reduceMove low ((outputRoutes run y hy pos t values j).origin v) = u) ≤
        epochRecordFactor (Cube D) L h (fun i => C i*k) cap * (1+M) :=
  run.expansionRecords_bound hdepth fields ex M hm

end Diagonal.CellEntries.CrossSiteReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewFactoryRetention.lean
section

/-! # Iterating the site map of an actual packing factory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs

variable {D : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (F : Factory D K) {start T : ℕ} (deep : F.floor+1+F.drop*T ≤ start)

/-- Each actual local epoch retains the child boxes at the vertices of its
own chosen profile. Both a direct and an input-sorted crossing can supply
this address map. -/
abbrev FactoryStepHosts := ∀ (n : ℕ) (_ : n < T) (c : Fin F.fan → F.State bits start n)
    (q : (F.epoch deep n c).Index), Retains (parallelPacks fun i => (c i).pack).layout
      ((F.epoch deep n c).term q).pack.layout

variable (step : FactoryStepHosts (bits := bits) F deep) (bottom : F.State bits start 0)

/-- Compose the true per-epoch site maps on the nested history, prefixing
each branch by its own child number. -/
noncomputable def factoryNestedHosts :
    (n : ℕ) → (hn : n ≤ T) → (q : (F.histories deep bottom n).Index) →
    Retains (parallelLeaves (fun _ : Unit => bottom.pack) n (leavesEquiv F.fan Unit n fun _ => ())).layout
      ((F.histories deep bottom n).term q).pack.layout
  | 0, _, _ => Retains.id _
  | n+1, hn, q => by
    let H := F.histories deep bottom n
    let c := fun i : Fin F.fan => H.term (q.1 i)
    exact (Retains.parallel fun i => factoryNestedHosts n (Nat.le_of_succ_le hn) (q.1 i)).trans
      (step n (Nat.lt_of_succ_le hn) c q.2)

/-- Original vertex addresses for the true flattened outputs of the whole
factory, with the leaf number in the outer row-major order. -/
noncomputable def factoryOuterHosts (q : (F.histories deep bottom T).Index) :
    Retains (parallelPacks (fun _ : Fin (F.fan^T) => bottom.pack)).layout
      (flattenPack T ((F.histories deep bottom T).term q).pack).layout :=
  (flatOriginal (fun _ : Unit => bottom.pack) T (fun _ => ())).trans
    (factoryNestedHosts F deep step bottom T le_rfl q).flat

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSiteRecords.lean
section

/-! # Retained records of each selected outer profile history

The metadata on every original site survives input subdivision. Each actual
inner replacement and final site rounding transports those records and
introduces its own new public descriptors and private payload. The same
physical output and metadata work for both counting modes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical
attribute [local instance] portFintype

variable {D : ℕ} {K : Type*} [Field K]

/-- A bound on one plus the exact local record count at every site of a
physically routed pack. -/
def SiteCap {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (r : SiteRoutes p I d L) (fields : RecordData p.layout)
    (ex : Bool) (B : ℕ) := ∀ tile, 1 + localRecords p.layout ex fields.prior fields.payload
      (fun v => reduceMove d (r.origin v) = tile) ≤ B

omit [Field K] in
private theorem cap_reindex {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {a d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (r : SiteRoutes p I a L) (eq : a = d) (fields : RecordData p.layout)
    (ex : Bool) (B : ℕ) :
    SiteCap (reindexRoutes eq r) fields ex B ↔ SiteCap r fields ex B := by cases eq; rfl

namespace Factory

variable (F : Factory D K) {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}

/-- The actual additional metadata on the physical outputs of this particular
tuple, carrying both local bounds for exactly those chosen fields. -/
structure RecordStep {t : ℕ} (child : Fin F.fan → F.State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout)
    (outputs : ProfileSum (F.State bits start (t+1))) (C : ℕ) where
  /-- Retained fields on every physical output box. -/
  fields : ∀ j, RecordData (outputs.term j).pack.layout
  /-- The single physical record multiplier applies at all tiles in both modes. -/
  bound : ∀ (ex : Bool) (B : ℕ), (∀ i, SiteCap (child i).route (data i) ex B) →
    ∀ j, SiteCap (outputs.term j).route (fields j) ex (C*B)

variable (deep : F.floor + 1 + F.drop*T ≤ start) {C : ℕ}
variable (extend : ∀ t (child : Fin F.fan → F.State bits start t) (data : ∀ i, RecordData (child i).pack.layout),
  F.RecordStep child data (F.epoch deep t child) C)
variable (bottom : F.State bits start 0) (base : RecordData bottom.pack.layout)

/-- Traverse the selected child tuple and use its own parent's physical
record transfer. The resulting fields refer to precisely that final pack. -/
noncomputable def historyRecords : (t : ℕ) → (j : (F.histories deep bottom t).Index) →
    RecordData ((F.histories deep bottom t).term j).pack.layout
  | 0, _ => base
  | t+1, j => (extend t (fun i => (F.histories deep bottom t).term (j.1 i))
      (fun i => historyRecords t (j.1 i))).fields j.2

/-- A true selected history transports the initial tile cap through all
physical epochs with the same fixed per-epoch factor. -/
theorem historyRecords_bound (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.route base ex B)
    (t : ℕ) (j : (F.histories deep bottom t).Index) :
    SiteCap ((F.histories deep bottom t).term j).route (F.historyRecords deep extend bottom base t j) ex (C^t*B) := by
  induction t with
  | zero => simpa [historyRecords,histories,packHistory] using hbase
  | succ t ih =>
    let child := fun i => (F.histories deep bottom t).term (j.1 i)
    let data := fun i => F.historyRecords deep extend bottom base t (j.1 i)
    have h := (extend t child data).bound ex (C^t*B) (fun i => ih (j.1 i)) j.2
    rw [pow_succ',Nat.mul_assoc]
    unfold historyRecords
    exact h

end Factory

namespace ExecutedRecords

variable [NeZero D] {m : ℕ} {e : PaidIdentity K D m} (S : SiteSchedule e)
variable (machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Machine d P bits)
variable (run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
  (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
  (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget), S.Execution (machine d hd P bits) input route)
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : S.floor + 1 + S.drop*T ≤ start)

set_option maxHeartbeats 1200000 in
/-- Instantiate every outer-node metadata transfer with the subdivision,
retained sewing fields, final rounding and port flattening of its genuine
site execution. -/
noncomputable def recordStep (t : ℕ) (child : Fin (S.fanIn^S.rounds) → (Factory.ofSchedule S machine run).State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout) :
    (Factory.ofSchedule S machine run).RecordStep child data
      ((Factory.ofSchedule S machine run).epoch deep t child) S.recordFactor := by
  let F := Factory.ofSchedule S machine run
  change F.RecordStep child data (F.epoch deep t child) S.recordFactor
  by_cases ht : t < T
  · let low := F.depth start (t+1) - 1
    let hd := (F.levels deep ht).1
    let input := fun i => (child i).pack
    let route := fun i => reindexRoutes (F.levels deep ht).2.2.symm (child i).route
    let actual := run low hd _ _ input route
    let H := actual.expansion
    let Z : ProfileSum (F.State bits start (t+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep t child = Z from dite_eq_left ht]
    refine ⟨actual.expansionRecords data,?_⟩
    intro ex B hc j
    have hc' (i) := (cap_reindex (child i).route (F.levels deep ht).2.2.symm (data i) ex B).mpr (hc i)
    have hfan : 0 < F.fan := pow_pos S.positiveFanIn _
    have hpos := hc' ⟨0,hfan⟩ 1
    have hB : 1+(B-1) = B := by omega
    let tested (f : Fintype (Port F.fan P (t+1))) := @SiteCap D K _ _ f _ _ _ _
      (Z.term j).pack (Z.term j).route (actual.expansionRecords data j) ex (S.recordFactor*B)
    apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := F.fan) (b := t+1))
      (instFintypeProd (Fin F.fan) (Port F.fan P t)))).mpr
    apply (cap_reindex (H.routes j) (F.levels deep ht).2.1 _ ex _).mpr
    intro tile
    have bound := S.recordCertificate actual data ex (B-1) (fun i x => by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact hc' i x) j tile
    rwa [hB] at bound
  · let Z : ProfileSum (F.State bits start (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep t child = Z from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

end ExecutedRecords
end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSiteDecay.lean
section

/-!
# Physical cable width at the last epoch

The potential of a site-routed pack counts its actual nonlocal bits together
with its weighted endpoint concentration. Applying the recurrence to each
dependent selected history gives the uniform exterior budget at the depth
chosen from the team size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.Factory

open Shortening Shortening.Adaptive Cover Epoch Filter TeamScales Finset
open scoped Classical
attribute [local instance] Epoch.Round.portFintype

variable {D : ℕ} {K : Type*} [Field K] (F : Factory D K)
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : F.floor + 1 + F.drop*T ≤ start)

include deep in
private theorem volume_le {t : ℕ} (ht : t ≤ T) :
    CoverScale.sites (Cube D) (F.depth start t) ≤ CoverScale.sites (Cube D) start := by
  have hmul := Nat.mul_le_mul_left F.drop ht
  have hs : 1 ≤ F.depth start t := by
    unfold depth
    omega
  let d := F.depth start t
  have hadd : d + F.drop*t = start := by dsimp [d,depth]; omega
  conv_rhs => rw [← hadd,CoverScale.sites_add _ hs]
  apply Nat.le_mul_of_pos_left
  exact pow_pos (zero_lt_one.trans (CoverScale.one_lt_factor _)) _

set_option maxHeartbeats 1200000 in
/-- Dividing by the number of original copies allows the same scalar
recurrence to dominate every physical branch, including the incidence
contribution to its potential. The copy count at the bottom is independent
of the representation of the bottom external slots. -/
theorem normalized_bound {b : ℕ} (hb : 0 < b) (bottom : F.State bits start 0)
    (I : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hbase : bottom.route.potential F.weight / b ≤ I 0)
    (hvol : F.E * CoverScale.sites (Cube D) start ≤ A)
    (hstep : ∀ t < T, I t / 2 + A ≤ I (t+1)) (t : ℕ)
    (q : (F.histories deep bottom t).Index) :
    ((F.histories deep bottom t).term q).route.potential F.weight / ((b : ℝ) * F.fan^t) ≤ I t := by
  let count (t : ℕ) : ℝ := b * (F.fan : ℝ)^t
  have hk : 0 < F.k := by have := F.k_two; omega
  have hfan : 0 < F.fan := pow_pos hk _
  have hc t : 1 ≤ count t :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hb)
      (one_le_pow₀ (by exact_mod_cast hfan))
  apply (div_le_iff₀ (zero_lt_one.trans_le (hc t))).mpr
  refine history_induction bottom (F.epoch deep) (fun n p => p.route.potential F.weight ≤ I n * count n) ?_ ?_ t q
  · simpa [count] using (div_le_iff₀ (show 0 < (b : ℝ) by exact_mod_cast hb)).mp hbase
  intro n child hchild
  by_cases ht : n < T
  · let H := F.output deep ht child
    let Z : ProfileSum (F.State bits start (n+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep n child = Z from dite_eq_left ht]
    intro j
    change (reindexRoutes _ (H.routes j)).potential F.weight ≤ _
    rw [reindexRoutes_potential]
    have he := H.bound j
    have hmax : maximumLeaf hk id
        (fun i => (reindexRoutes (F.levels deep ht).2.2.symm (child i).route).potential F.weight) ≤ I n * count n := by
      apply sup'_le
      intro i _
      exact (reindexRoutes_potential _ _ _).le.trans (hchild i)
    have hv (tiles : Fintype (Cube D → Deck (F.depth start (n+1)-1+1+F.drop+1))) :
        F.E * (@Fintype.card _ tiles : ℝ) ≤ A := by
      rw [card_eq_sites (Cube D) _ tiles]
      rw [(F.levels deep ht).2.2]
      apply le_trans _ hvol
      apply mul_le_mul_of_nonneg_left _ F.E_pos.le
      exact_mod_cast F.volume_le deep ht.le
    have hden : (F.k : ℝ)^F.stages = (F.fan : ℝ) := (Nat.cast_pow F.k F.stages).symm
    have hcst := le_mul_of_one_le_right hA (hc n)
    have hn := mul_le_mul_of_nonneg_right (hstep n ht) (zero_lt_one.trans_le (hc n)).le
    have hy : (H.routes j).potential F.weight / (F.fan : ℝ) ≤ I (n+1)*count n := by
      rw [← hden]
      apply he.trans
      apply (add_le_add (div_le_div_of_nonneg_right hmax (by norm_num : (0:ℝ) ≤ 2)) (hv _)).trans
      apply (add_le_add_right hcst _).trans
      convert hn using 1; ring
    calc
      _ ≤ (I (n+1)*count n) * (F.fan : ℝ) :=
        (div_le_iff₀ (by exact_mod_cast hfan)).mp hy
      _ = _ := by dsimp [count]; rw [pow_succ]; ring
  · let Z : ProfileSum (F.State bits start (n+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep n child = Z from dite_eq_right ht]
    exact fun q => Empty.elim q

private noncomputable def envelope (x A : ℝ) : ℕ → ℝ
  | 0 => x
  | t+1 => envelope x A t / 2 + A

/-- Little-o of the rounded exterior budget, simultaneously for all physical
histories and all positive batch sizes up to the prescribed stretched
exponential. The initial cost is measured on the very bottom bundle fed to
the first epoch. -/
theorem eventually_nonlocal_width {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/2) (u : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (C ε : ℝ), 0 ≤ C → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {b start : ℕ} (_hb : 0 < b)
      (deep : F.floor + 1 + F.drop * epochs τ n ≤ start)
      (_hv : (CoverScale.sites (Cube D) start : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ))
      (bottom : F.State bits start 0),
      bottom.route.potential F.weight / b ≤ C * volume τ r n * (logWidth r n : ℝ)^u →
      ∀ q : (F.histories deep bottom (epochs τ n)).Index,
        ((F.histories deep bottom (epochs τ n)).term q).route.nonlocalWidth /
          ((b : ℝ) * F.fan ^ epochs τ n) ≤ ε * exterior (τ/5) r n := by
  obtain ⟨ω,hω,h⟩ := eventually_charged_width hτ hτ' u
  refine ⟨ω,hω,?_⟩
  intro C ε hC hε
  filter_upwards [h C F.E ε hC F.E_pos.le hε] with n hn
  intro r hr hr' P _ bits b start hb deep hv bottom hbot q
  let a := F.E * r * (n : ℝ)^(9/10 : ℝ)
  let f := envelope (bottom.route.potential F.weight / b) a
  have hv' : F.E * CoverScale.sites (Cube D) start ≤ a := by
    simpa only [a,mul_assoc] using mul_le_mul_of_nonneg_left hv F.E_pos.le
  have hh := F.normalized_bound deep hb bottom f (show 0 ≤ a by dsimp [a]; exact mul_nonneg (mul_nonneg F.E_pos.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (le_refl _) hv' (fun _ _ => le_refl _) _ q
  have hcost := hn r hr hr' f hbot (fun _ _ => le_refl _)
  apply le_trans _ (hh.trans hcost)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_add_of_nonneg_right (mul_nonneg F.weight_pos.le
    ((F.histories deep bottom (epochs τ n)).term q).route.nonneg_width_concentration.2)

end Packing.PhysicalEpochs.Factory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSiteGrid.lean
section

/-! # Integral site routes and potential of the initial public neighbor grid

Only the grid channels crossing between distinct physical sites are charged.
The repeated-width grid is regular, so its endpoint concentration is bounded
by twice its total possible cable width. The construction uses the integral
routing generators present in the epoch schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Shortening Cover Epoch Finset
open scoped Classical

variable {D q d : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

/-- The vertex and channel numbering of a public directed Cayley grid. This
description applies also after grouping its exterior slots into intervals. -/
structure GridShape (N : Network D P bits) (q d : ℕ) where
  /-- All physical vertices, indexed by the product deck. -/
  vertex : N.Site ≃ (Fin q → Deck (d+1))
  /-- One physical cable for every site and every direction. -/
  channel : N.Edge ≃ ((Fin q → Deck (d+1)) × DeckGrid.Direction q)
  /-- The site component of the channel is its source. -/
  source : ∀ e, vertex (N.src e) = (channel e).1
  /-- The target is the source translated by the public direction letter. -/
  target : ∀ e, vertex (N.dst e) = (channel e).1 * DeckGrid.step q (d+1) (channel e).2

namespace GridShape

/-- Reindexing the deck coordinates from the finite numbered grid to the cube. -/
def coordinate (ord : Cube D ≃ Fin q) : (Fin q → Deck (d+1)) ≃ (Cube D → Deck (d+1)) :=
  ord.symm.arrowCongr (Equiv.refl _)

private noncomputable def representative (d : ℕ) (g : Deck (d+1)) : gamma 1 :=
  (QuotientGroup.mk'_surjective ((gamma (d+1)).subgroupOf (gamma 1)) g).choose

private theorem representative_eq (g : Deck (d+1)) : (representative d g : Deck (d+1)) = g :=
  (QuotientGroup.mk'_surjective ((gamma (d+1)).subgroupOf (gamma 1)) g).choose_spec

private def letter (ord : Cube D ≃ Fin q) (j : DeckGrid.Direction q) : Cube D → gamma 1 :=
  fun i => if ord i = j.1 then ⟨j.2.val,routingGenerators_mem _ j.2.property⟩ else 1

private theorem reduce_letter (ord : Cube D ≃ Fin q) (j : DeckGrid.Direction q) :
    reduceMove d (letter ord j) = coordinate ord (DeckGrid.step q (d+1) j) := by
  funext i
  by_cases hi : ord i = j.1 <;> simp [coordinate,reduceMove,letter,DeckGrid.step,productStep,hi]

variable {N : Network D P bits} (S : GridShape N q d) (ord : Cube D ≃ Fin q)
variable [Field K] (F : Factory D K) (table : N.Tables K)

/-- Integral lifts of every public grid vertex. Their reductions are the
numbered grid sites in the cube coordinate convention. -/
noncomputable def origin (v : N.Site) : Cube D → gamma 1 :=
  fun i => representative d (S.vertex v (ord i))

/-- Reducing a vertex lift recovers its exact public physical site. -/
theorem origin_reduction (v : N.Site) :
    reduceMove d (S.origin ord v) = coordinate ord (S.vertex v) :=
  funext fun i => representative_eq (S.vertex v (ord i))

/-- The actual bottom site pack for the public grid. Every nonlocal directed
cable is registered, including the padded ones with zero endpoint factors. -/
noncomputable def routesWith {L : ℝ} (allow : ∀ a : Cube D → gamma 1, a ≠ 1 →
    (∀ i, a i = 1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves (Cube D) L) :
    SiteRoutes (Pack.mk N table) (Cube D) d L where
  origin := S.origin ord
  active e := decide (S.vertex (N.src e) ≠ S.vertex (N.dst e))
  step e he := by
    let j := (S.channel e).2
    refine ⟨letter ord j,allow _ ?_ ?_⟩
    · intro eq
      have red := reduce_letter (d := d) ord j
      rw [eq] at red
      have hj : DeckGrid.step q (d+1) j = 1 := by
        apply (coordinate ord).injective
        exact red.symm
      have h := of_decide_eq_true he
      apply h
      rw [S.source,S.target,show DeckGrid.step q (d+1) (S.channel e).2 = 1 from hj,mul_one]
    · intro i
      by_cases hi : ord i = j.1
      · exact Or.inr (by simp [letter,hi])
      · exact Or.inl (by simp [letter,hi])
  aligned e _ := by
    change reduceMove d (S.origin ord (N.dst e)) =
      reduceMove d (S.origin ord (N.src e)) * reduceMove d (letter ord (S.channel e).2)
    rw [S.origin_reduction,S.origin_reduction,S.source,S.target,reduce_letter]
    rfl

/-- Initial physical routes at the generator budget of this outer factory. -/
noncomputable def routes : SiteRoutes (Pack.mk N table) (Cube D) d F.L :=
  S.routesWith ord table F.generators

/-- In the actual routed grid a cable is charged precisely when it connects
distinct sites. -/
theorem active_iff (e : N.Edge) : (S.routes ord F table).active e ↔ N.src e ≠ N.dst e := by
  change decide (S.vertex (N.src e) ≠ S.vertex (N.dst e)) = true ↔ _
  simp

private theorem sum_active_le {V : Type*} [Fintype V] (act : V → Bool) (f : V → ℝ)
    (hf : ∀ e, 0 ≤ f e) : (∑ e : {e : V // act e}, f e) ≤ ∑ e : V, f e := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => act e = true) f]
  exact le_add_of_nonneg_right (sum_nonneg fun e _ => hf e)

omit [Field K] in
/-- With uniform width bound W, all sites have at most two ends of width W
per direction, counting both source and destination separately. -/
theorem incidence_le_of_reduction {L : ℝ} (s : SiteRoutes (Pack.mk N table) (Cube D) d L)
    (horigin : ∀ v, reduceMove d (s.origin v) = coordinate ord (S.vertex v)) {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) (tile : Cube D → Deck (d+1)) :
    s.incidence tile ≤ 2 * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  let G := Fin q → Deck (d+1)
  let J := DeckGrid.Direction q
  let g := (coordinate ord).symm tile
  have end_le (endp : N.Edge → N.Site) (shift : J → Equiv.Perm G)
      (he : ∀ e, S.vertex (endp e) = shift (S.channel e).2 (S.channel e).1) :
      (∑ e : s.Active, if reduceMove d (s.origin (endp e.val)) = tile then (N.width e : ℝ) else 0) ≤
        Fintype.card J * (W : ℝ) := by
    let f (e : N.Edge) := if reduceMove d (s.origin (endp e)) = tile then (N.width e : ℝ) else 0
    have loc (e : N.Edge) : reduceMove d (s.origin (endp e)) = tile ↔
        shift (S.channel e).2 (S.channel e).1 = g := by
      rw [show reduceMove d (s.origin (endp e)) = coordinate ord (S.vertex (endp e)) from
        horigin _,he,← (coordinate ord).eq_symm_apply]
    calc
      _ ≤ ∑ e : N.Edge, f e := sum_active_le s.active f (fun e => by dsimp [f]; split <;> positivity)
      _ ≤ ∑ e : N.Edge, if shift (S.channel e).2 (S.channel e).1 = g then (W : ℝ) else 0 := by
        apply sum_le_sum
        intro e _
        dsimp only [f]
        by_cases h : shift (S.channel e).2 (S.channel e).1 = g
        · rw [ite_eq_left ((loc e).mpr h),ite_eq_left h]
          exact_mod_cast hwidth e
        · rw [ite_eq_right (fun eq => h ((loc e).mp eq)),ite_eq_right h]
      _ = ∑ e : G × J, if shift e.2 e.1 = g then (W : ℝ) else 0 :=
        S.channel.sum_comp (fun e => if shift e.2 e.1 = g then (W : ℝ) else 0)
      _ = _ := by
        rw [Fintype.sum_prod_type_right]
        have leg (j : J) : (∑ z : G, if shift j z = g then (W : ℝ) else 0) = W := by
          calc
            _ = ∑ z : G, if z = g then (W : ℝ) else 0 :=
              Equiv.sum_comp (shift j) (fun z => if z = g then (W : ℝ) else 0)
            _ = _ := by
              rw [sum_eq_single g]
              · exact ite_eq_left rfl
              · intro z _ hz; exact ite_eq_right hz
              · intro hg; exact False.elim (hg (mem_univ _))
        simp [leg]
  have hl := end_le N.src (fun _ => Equiv.refl G) S.source
  have hr := end_le N.dst (fun j => Equiv.mulRight (DeckGrid.step q (d+1) j)) S.target
  apply (add_le_add hl hr).trans_eq
  dsimp [J]
  ring

/-- Incidence of the grid using the schedule's chosen integral lifts. -/
theorem incidence_le {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) (tile : Cube D → Deck (d+1)) :
    (S.routes ord F table).incidence tile ≤ 2 * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  exact S.incidence_le_of_reduction ord table _ (S.origin_reduction ord) hwidth tile

omit [Field K] in
set_option maxHeartbeats 1000000 in
/-- Nonlocal cable bits and weighted site concentration of the physical grid.
The bound includes all padded and repeated channels, independently of the
private equality/box factors installed at the vertices. -/
theorem potential_le_of_reduction {L weight : ℝ} (s : SiteRoutes (Pack.mk N table) (Cube D) d L)
    (horigin : ∀ v, reduceMove d (s.origin v) = coordinate ord (S.vertex v)) (hwgt : 0 ≤ weight)
    {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) :
    s.potential weight ≤
      (1+2*weight) * CoverScale.sites (Cube D) d * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  let V := CoverScale.sites (Cube D) d
  let J := Fintype.card (DeckGrid.Direction q)
  let A := 2 * (J : ℝ) * W
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbits : s.nonlocalWidth ≤ (V : ℝ)*J*W := by
    have hcard : Fintype.card N.Edge = V * J := by
      rw [Fintype.card_congr S.channel,Fintype.card_prod,Fintype.card_congr (coordinate (d := d) ord)]
      exact congrArg (· * J) (card_eq_sites (Cube D) d _)
    calc
      _ ≤ ∑ _ : N.Edge, (W : ℝ) := by
        apply sum_le_sum
        intro e _
        split
        · exact_mod_cast hwidth e
        · positivity
      _ = _ := by simp [hcard,mul_assoc]
  have hinc : s.incidenceConcentration ≤ V * A := by
    have bound (tiles : Fintype (Cube D → Deck (d+1))) :
        @tileConcentration _ tiles s.incidence ≤ (V : ℝ)*A := by
      let _ := tiles
      have he : @binEnergy _ tiles s.incidence ≤ (V : ℝ)*A^2 := by
        calc
          _ ≤ ∑ _ : Cube D → Deck (d+1), A^2 := by
            apply sum_le_sum
            intro tile _
            have h0 : 0 ≤ s.incidence tile := by
              unfold SiteRoutes.incidence
              apply add_nonneg <;> apply sum_nonneg <;> intro e _ <;> split <;> positivity
            exact pow_le_pow_left₀ h0 (S.incidence_le_of_reduction ord table s horigin hwidth tile) 2
          _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,card_eq_sites (Cube D) d tiles]; rfl
      unfold tileConcentration
      rw [card_eq_sites (Cube D) d tiles]
      calc
        _ ≤ Real.sqrt V * Real.sqrt (V * A^2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hA,← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact bound _
  have hw := mul_le_mul_of_nonneg_left hinc hwgt
  change s.nonlocalWidth + weight * s.incidenceConcentration ≤ _
  dsimp only [A] at hw
  change _ ≤ (1+2*weight) * V * J * W
  linarith only [hbits,hw]


/-- Potential of the public grid in the outer epoch factory. -/
theorem potential_le {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) :
    (S.routes ord F table).potential F.weight ≤
      (1+2*F.weight) * CoverScale.sites (Cube D) d * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  exact S.potential_le_of_reduction ord table _ (S.origin_reduction ord) F.weight_pos.le hwidth

end GridShape
end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellBranchDispatch.lean
section

/-! # Fixed private dispatcher for a dynamically encoded equality branch

The branch record stores one binary address expression followed by a framed
true child and a raw false child. The machine runs its expression evaluator
once, discards the unchosen child, then invokes the same child interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage CellSparse

/-- A natural-number equality test represented by a single nonnegative expression. -/
def difference (a b : NatExpr) : NatExpr := .add (.sub a b) (.sub b a)

/-- The canonical binary result is the empty word exactly on equality. -/
theorem difference_bits_empty (a b : NatExpr) (env : List ℕ) :
    ((difference a b).eval env).bits = [] ↔ a.eval env = b.eval env := by
  constructor
  · intro h
    have hzero := wordValue_bits ((difference a b).eval env)
    rw [h] at hzero
    change 0 = a.eval env - b.eval env + (b.eval env - a.eval env) at hzero
    omega
  · intro h
    change (a.eval env - b.eval env + (b.eval env - a.eval env)).bits = []
    rw [h, Nat.sub_self]
    rfl

/-- The equality expression adds two layers to the larger syntax depth. -/
theorem depth_difference (a b : NatExpr) :
    Address.depth (difference a b) = max (Address.depth a) (Address.depth b) + 2 := by
  simp [difference, Address.depth, max_comm]

/-- Its binary digit cost is bounded by those of the two evaluated operands. -/
theorem difference_bits_length (a b : NatExpr) (env : List ℕ) :
    ((difference a b).eval env).bits.length ≤ (a.eval env).bits.length + (b.eval env).bits.length := by
  by_cases h : a.eval env ≤ b.eval env
  · have hv : (difference a b).eval env ≤ b.eval env := by simp only [difference, NatExpr.eval]; omega
    exact (nat_bits_mono hv).trans (Nat.le_add_left ..)
  · have hv : (difference a b).eval env ≤ a.eval env := by simp only [difference, NatExpr.eval]; omega
    exact (nat_bits_mono hv).trans (Nat.le_add_right ..)

/-- Word framing of the condition, the true child, and the remaining false child. -/
def branchPayload (cond yes no : List Bool) := codeWord cond ++ (codeWord yes ++ no)

namespace Branch

private abbrev Ports := IO ⊕ Unit
private abbrev row : Ports := .inl .row
private abbrev temp : Ports := .inr ()

/-- Call a child with the temporary stack as its row and the caller's environment and output. -/
private def tempPorts : IO → Ports
  | .row => temp
  | .env => .inl .env
  | .out => .inl .out

private theorem tempPorts_injective : Function.Injective tempPorts := by
  intro a b h
  cases a <;> cases b <;> simp_all [tempPorts, temp]

/-- The visible registers plus the single private word. -/
private def work (stream env out tmp : List Bool) : Stacks Ports := Sum.elim (io stream env out) fun _ => tmp

private theorem setRow (s e o t x : List Bool) :
    Function.update (work s e o t) row x = work x e o t := by
  funext i
  rcases i with i | ⟨⟩
  · cases i <;> simp [work, row, io]
  · simp [work, row]

private theorem setTemp (s e o t x : List Bool) :
    Function.update (work s e o t) temp x = work s e o x := by
  funext i
  rcases i with i | ⟨⟩ <;> simp [work, temp]

private theorem mount_temp (f : Fragment IO) {n : ℕ} {i e o r e' o' : List Bool}
    (hf : f.Runs n (io i e o) (io r e' o')) (s : List Bool) :
    (f.mount tempPorts).Runs n (work s e o i) (work s e' o' r) := by
  apply f.runs_mount tempPorts_injective hf
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · rintro (k | ⟨⟩) hk
    · cases k with
      | row => rfl
      | env => exact (hk .env rfl).elim
      | out => exact (hk .out rfl).elim
    · exact (hk .row rfl).elim

private theorem mount_row (f : Fragment IO) {n : ℕ} {i e o r e' o' : List Bool}
    (hf : f.Runs n (io i e o) (io r e' o')) (tmp : List Bool) :
    (f.mount (Sum.inl : IO → Ports)).Runs n (work i e o tmp) (work r e' o' tmp) := by
  apply f.runs_mount Sum.inl_injective hf
  · exact fun _ => rfl
  · exact fun _ => rfl
  · rintro (k | ⟨⟩) hk
    · exact (hk k rfl).elim
    · rfl

private theorem split_work (w rest e o : List Bool) :
    ∃ t ≤ 2*(7*w.length+10), (Fragment.split row temp).Runs t
      (work (codeWord w ++ rest) e o []) (work rest e o w) := by
  obtain ⟨t, ht, hr⟩ := Fragment.split_run (src := row) (dst := temp) (by decide)
    (work (codeWord w ++ rest) e o []) w rest rfl rfl
  exact ⟨t, ht, by simpa only [setRow, setTemp] using hr⟩

/-- Run the true child on the extracted temporary word, clearing the false child first. -/
private def onEqual (child : Fragment IO) : Fragment Ports :=
  (Fragment.split row temp).seq ((Fragment.clearStack row).seq (child.mount tempPorts))

/-- Skip the framed true child, then run the false child directly on the remaining public row. -/
private def onDifferent (child : Fragment IO) : Fragment Ports :=
  (Fragment.clearStack temp).seq ((Fragment.split row temp).seq
    ((Fragment.clearStack temp).seq (child.mount Sum.inl)))

/-- A fixed routine running one encoded equality branch with the supplied finite
expression evaluator and recursive child routine. -/
def dispatch (evaluator child : Fragment IO) : Fragment IO :=
  ((Fragment.split row temp).seq ((evaluator.mount tempPorts).seq
    (Fragment.ifEmpty temp (onEqual child) (onDifferent child)))).hide

/-- The additional operations scan the two child words, the condition and its binary value
only a bounded number of times. Exactly one child runtime is charged. -/
def overhead (cond yes no value : List Bool) : ℕ :=
  20*(cond.length + yes.length + no.length + value.length + 3)

private theorem equal_run (child : Fragment IO) {n : ℕ} (yes no env out out' : List Bool)
    (h : child.Runs n (io yes env out) (io [] env out')) :
    ∃ t ≤ n + 2*(7*yes.length+10) + 4*no.length+2,
      (onEqual child).Runs t (work (codeWord yes ++ no) env out []) (work [] env out' []) := by
  obtain ⟨a, ha, split⟩ := split_work yes no env out
  obtain ⟨b, hb, clear⟩ := Fragment.clearStack_run row (work no env out yes)
  rw [setRow] at clear
  change b ≤ 4*no.length+2 at hb
  exact ⟨a+(b+n), by omega, Fragment.runs_seq _ _ split
    (Fragment.runs_seq _ _ clear (mount_temp child h []))⟩

private theorem different_run (child : Fragment IO) {n : ℕ} (yes no val env out out' : List Bool)
    (h : child.Runs n (io no env out) (io [] env out')) :
    ∃ t ≤ n + 4*val.length + 2*(7*yes.length+10) + 4*yes.length+4,
      (onDifferent child).Runs t (work (codeWord yes ++ no) env out val) (work [] env out' []) := by
  obtain ⟨a, ha, clear₁⟩ := Fragment.clearStack_run temp (work (codeWord yes ++ no) env out val)
  rw [setTemp] at clear₁
  change a ≤ 4*val.length+2 at ha
  obtain ⟨b, hb, split⟩ := split_work yes no env out
  obtain ⟨c, hc, clear₂⟩ := Fragment.clearStack_run temp (work no env out yes)
  rw [setTemp] at clear₂
  change c ≤ 4*yes.length+2 at hc
  exact ⟨a+(b+(c+n)), by omega, Fragment.runs_seq _ _ clear₁ (Fragment.runs_seq _ _ split
    (Fragment.runs_seq _ _ clear₂ (mount_row child h [])))⟩

/-- The dispatcher evaluates the condition once and runs precisely the selected
child. Its private word is empty at both ends of the call. -/
theorem dispatch_run (evaluator child : Fragment IO) (cond yes no value env out out' : List Bool)
    {te tc : ℕ} (he : evaluator.Runs te (io cond env out) (io value env out))
    (hc : child.Runs tc (io (if value = [] then yes else no) env out) (io [] env out')) :
    ∃ t ≤ te+tc+overhead cond yes no value, (dispatch evaluator child).Runs t
      (io (branchPayload cond yes no) env out) (io [] env out') := by
  obtain ⟨a, ha, split⟩ := split_work cond (codeWord yes ++ no) env out
  have ev := mount_temp evaluator he (codeWord yes ++ no)
  let w := work (codeWord yes ++ no) env out value
  let f := Fragment.ifEmpty temp (onEqual child) (onDifferent child)
  have finish : ∃ t ≤ tc+2*(7*yes.length+10)+4*no.length+4*value.length+4*yes.length+6,
      f.Runs t w (work [] env out' []) := by
    by_cases hv : value = []
    · subst value
      obtain ⟨t, ht, hr⟩ := equal_run child yes no env out out' (by simpa using hc)
      exact ⟨t+1, by simp; omega, Fragment.ifEmpty_empty (k := temp) (by rfl) hr⟩
    · obtain ⟨t, ht, hr⟩ := different_run child yes no value env out out' (by simpa [hv] using hc)
      exact ⟨t+2, by omega, Fragment.ifEmpty_nonempty (k := temp) hv hr⟩
  obtain ⟨b, hb, ret⟩ := finish
  refine ⟨a+(te+b), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ split (Fragment.runs_seq _ _ ev ret))⟩
  unfold overhead
  omega

/-- The actual compact address encoding gives the branch semantics of
`CellSparse.Stmt.ifEq` on every lexical loop environment. -/
theorem dispatch_equalities (evaluator child : Fragment IO) (d : ℕ) (a b : NatExpr) (env : List ℕ)
    (yes no out out' : List Bool) {te tc : ℕ}
    (he : evaluator.Runs te (io (Coding.code (Address.pack d (difference a b))) (Coding.code env) out)
      (io ((difference a b).eval env).bits (Coding.code env) out))
    (hc : child.Runs tc (io (if a.eval env = b.eval env then yes else no) (Coding.code env) out)
      (io [] (Coding.code env) out')) :
    ∃ t ≤ te+tc+overhead (Coding.code (Address.pack d (difference a b))) yes no
      ((difference a b).eval env).bits, (dispatch evaluator child).Runs t
      (io (branchPayload (Coding.code (Address.pack d (difference a b))) yes no) (Coding.code env) out)
      (io [] (Coding.code env) out') := by
  apply dispatch_run _ _ _ _ _ _ _ _ _ he
  simpa only [difference_bits_empty] using hc

/-- Evaluate a bounded-depth comparison with the installed arithmetic procedure.
The sole recursive premise is the run of the selected child on its original environment. -/
theorem eval_dispatch (d : ℕ) (child : Fragment IO) (a b : NatExpr) (env : List ℕ)
    (yes no out out' : List Bool) {tc : ℕ} (hd : max (Address.depth a) (Address.depth b)+2 ≤ d)
    (hc : child.Runs tc (io (if a.eval env = b.eval env then yes else no) (Coding.code env) out)
      (io [] (Coding.code env) out')) :
    ∃ t ≤ (evalClock d).eval ((Coding.code (Address.pack d (difference a b),env)).length+1) + tc +
      overhead (Coding.code (Address.pack d (difference a b))) yes no ((difference a b).eval env).bits,
      (dispatch (eval d) child).Runs t
        (io (branchPayload (Coding.code (Address.pack d (difference a b))) yes no) (Coding.code env) out)
        (io [] (Coding.code env) out') := by
  obtain ⟨e, he, run⟩ := eval_run d (difference a b) env out (depth_difference a b ▸ hd)
  obtain ⟨t, ht, ret⟩ := dispatch_equalities (eval d) child d a b env yes no out out' run hc
  exact ⟨t, ht.trans (Nat.add_le_add_right (Nat.add_le_add_right he tc) _), ret⟩

end Branch
end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellAddressLength.lean
section

/-! # Length of padded binary address descriptors

Address literals occupy binary fields and de Bruijn indices occupy unary fields. The bound
therefore measures the numerical magnitude of a lexical index separately from the binary
length of an arbitrary literal. Padding depends only on the fixed arithmetic depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The largest lexical index stored as a unary field of an address expression. -/
def NatExpr.lexical : NatExpr → ℕ
  | .lit _ => 0
  | .index i => i
  | .add a b | .mul a b | .sub a b => max a.lexical b.lexical

/-- The largest lexical index referenced anywhere in a compact command tree. -/
def Stmt.lexical : Stmt → ℕ
  | .nil | .fixed _ => 0
  | .read a => a.lexical
  | .bit a b => max a.lexical b.lexical
  | .seq s t => max s.lexical t.lexical
  | .loop a s => max a.lexical s.lexical
  | .ifEq a b s t => max (max a.lexical b.lexical) (max s.lexical t.lexical)

/-- Sequencing arbitrarily many commands with bounded lexical indices preserves the bound. -/
theorem sequence_lexical_le (xs : List Stmt) {k : ℕ} (h : ∀ s ∈ xs, s.lexical ≤ k) :
    (sequence xs).lexical ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons s xs ih => exact max_le (h _ List.mem_cons_self) (ih (fun t ht => h _ (.tail _ ht)))

end CellSparse

namespace CellMacro.Address

open CellSparse RationalHitting.StackLanguage
open private fields children from OAI.Computability.BorderVNP.CellGeneratorDepth

private theorem header_length (e : NatExpr) :
    (Coding.code (fields e)).length ≤ 10 + 2*e.field.size + e.lexical := by
  have hb (b : Bool) : (Coding.code b).length = 1 := rfl
  cases e <;> simp [fields, NatExpr.field, NatExpr.lexical, hb, ← Nat.size_eq_bits_len] <;> omega

private theorem bounds_children (e : NatExpr) :
    ((children e).1.field ≤ e.field ∧ (children e).1.lexical ≤ e.lexical) ∧
    ((children e).2.field ≤ e.field ∧ (children e).2.lexical ≤ e.lexical) := by
  cases e <;> simp [children, NatExpr.field, NatExpr.lexical]

private theorem pack_length_rec (d : ℕ) (e : NatExpr) (M J : ℕ) (he : e.field ≤ M) (hj : e.lexical ≤ J) :
    (Coding.code (pack d e)).length ≤ 64^(d+1)*(1+M.size+J) := by
  have hu := (header_length e).trans (show 10+2*e.field.size+e.lexical ≤ 10+2*M.size+J by
    have := Nat.size_le_size he; omega)
  induction d generalizing e with
  | zero => change (Coding.code (fields e)).length ≤ 64*(1+M.size+J); omega
  | succ d ih =>
    obtain ⟨⟨fl,jl⟩,fr,jr⟩ := bounds_children e
    have hl := ih (children e).1 (fl.trans he) (jl.trans hj) ((header_length _).trans (by
      have := Nat.size_le_size (fl.trans he); omega))
    have hr := ih (children e).2 (fr.trans he) (jr.trans hj) ((header_length _).trans (by
      have := Nat.size_le_size (fr.trans he); omega))
    change (Coding.code (fields e, pack d (children e).1, pack d (children e).2)).length ≤ _
    simp only [prod_code_length] at hu
    simp only [prod_code_length, pow_succ (64 : ℕ) (d+1)]
    have hp : 1 ≤ 64^(d+1) := Nat.one_le_pow _ _ (by decide)
    have hbase := Nat.mul_le_mul_right (1+M.size+J) hp
    rw [Nat.one_mul] at hbase
    rw [Nat.mul_right_comm (64^(d+1)) 64 (1+M.size+J)]
    omega

/-- Fixed-depth encoding size is linear in the binary literal width and numerical
lexical index. Both children, including the zero padding at leaves, are accounted for. -/
theorem pack_length (d : ℕ) (e : NatExpr) :
    (Coding.code (pack d e)).length ≤ 64^(d+1)*(1+e.field.size+e.lexical) :=
  pack_length_rec d e _ _ le_rfl le_rfl

end CellMacro.Address

namespace CellMacro.Generator

open CellSparse

/-- Testing equality does not increase the largest referenced lexical index. -/
@[simp] theorem difference_lexical (a b : NatExpr) :
    (difference a b).lexical = max a.lexical b.lexical := by simp [difference, NatExpr.lexical, max_comm]

/-- Testing equality preserves the largest numerical field. -/
@[simp] theorem difference_field (a b : NatExpr) :
    (difference a b).field = max a.field b.field := by simp [difference, NatExpr.field, max_comm]

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactMachine.lean
section

/-!
# Executing the sparse cell generator and its emitted signed instructions

The compact input starts on one named stack. A finite deterministic preparation routine
decodes it and generates bytecode privately. The generated bits are reversed onto the
stream port before the fixed interpreter starts. No expanded bytecode is fetched in the
outer RAM burst.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.RAMTape

/-- Move the generator's reverse-order output onto the emptied row stack. -/
def reverseStream : Fragment IO :=
  Fragment.plain (VPVNP.EvaluatorRadixDivision.reverseOnto IO.out IO.row)

/-- Reversing the completed private stream consumes two stack steps per bit and one exit. -/
theorem reverseStream_run (bits : List Bool) :
    reverseStream.Runs (2*bits.length + 1) (io [] [] bits.reverse) (io bits [] []) := by
  apply Fragment.runs_plain
  simpa [io] using VPVNP.EvaluatorRadixDivision.reverseOnto_runs (src := IO.out) (dst := IO.row)
    (by decide) (io [] [] bits.reverse) (io bits [] []) rfl (by simp [io]) (by
      intro k ho hr
      cases k <;> simp_all [io])

/-- All three deterministic stages share the same row, environment and output stacks. -/
def prepare (decode generate : Fragment IO) : Fragment IO := decode.seq (generate.seq reverseStream)

/-- The exact preparation cost adds decoder and generator steps to the private reverse sweep. -/
theorem prefix_run (decode generate : Fragment IO) {wire payload bits : List Bool} {a b : ℕ}
    (parse : decode.Runs a (io [] wire []) (io payload [] []))
    (expand : generate.Runs b (io payload [] []) (io [] [] bits.reverse)) :
    (prepare decode generate).Runs (a + (b + (2*bits.length+1))) (io [] wire []) (io bits [] []) :=
  Fragment.runs_seq _ _ parse (Fragment.runs_seq _ _ expand (reverseStream_run bits))

/-- Ports of the evaluator after the private generator has returned. -/
def bytePort (prep : Fragment IO) : CellMacro.Port → IO ⊕ prep.Scratch
  | .stream => .inl .row
  | .values => .inl .env
  | .scratch => .inl .out

private theorem bytePort_injective (prep : Fragment IO) : Function.Injective (bytePort prep) := by
  intro x y h; cases x <;> cases y <;> simp_all [bytePort]

/-- Finite controls of the deterministic preparation and the signed evaluator. -/
abbrev Label (prep : Fragment IO) := prep.body.State ⊕ CellMacro.State

/-- Initial Boolean flags and fetch instruction of the signed cell interpreter. -/
def byteStart : CellMacro.State := (⟨true,false⟩,.fetch)

/-- Returning from preparation enters bytecode fetch in the same instruction step. -/
def program (prep : Fragment IO) : StackCode (IO ⊕ prep.Scratch) (Label prep)
  | .inl q => (prep.body.body.code q).rename id (fun r => r.elim (.inr byteStart) Sum.inl)
  | .inr q => (CellMacro.code q).rename (bytePort prep) Sum.inr

/-- Sign at terminal instructions of the actual combined finite table. -/
def negative (prep : Fragment IO) : Label prep → Bool :=
  Sum.elim (fun _ => false) CellMacro.negative

private theorem installed (prep : Fragment IO) (bits : List Bool) :
    installStacks (bytePort prep) (prep.bank (io bits [] [])) (CellMacro.bank bits [] []) =
      prep.bank (io bits [] []) := by
  apply installStacks_eq (bytePort_injective prep)
  intro k; cases k <;> rfl

/-- One complete finite signed table, with a deterministic front end and genuine fresh
choices in its bytecode. Its signed sum on a compact description is the cell value. -/
theorem stack_value (prep : Fragment IO) (wire : List Bool) (ops : List CellMacro.Op)
    {cost clock : ℕ} (compiled : prep.Runs cost (io [] wire []) (io (CellMacro.stream ops) [] []))
    (time : cost + CellMacro.budget ops ≤ clock) :
    StopsWithin (program prep) clock (.inl prep.body.body.entry) (prep.bank (io [] wire [])) ∧
      TeamStack.paths (program prep) (negative prep) clock (.inl prep.body.body.entry)
        (prep.bank (io [] wire [])) = CellMacro.value ops ⟨true,false⟩ [] := by
  let available := clock-cost
  have clockEq : clock = available + cost := by dsimp [available]; omega
  have room : CellMacro.budget ops ≤ available := by dsimp [available]; omega
  have prepRun := TeamLink.routine_id compiled (program prep) Sum.inl (.inr byteStart) (fun _ => rfl)
  have vm := CellMacro.execute ops ⟨true,false⟩ [] available room
  have stop := (stopsWithin_lift (target := program prep) (bytePort prep) (bytePort_injective prep)
    Sum.inr (prep.bank (io (CellMacro.stream ops) [] [])) (fun _ => rfl)
    available byteStart (CellMacro.bank (CellMacro.stream ops) [] [])).2 vm.1
  have count := TeamGuard.paths_lift (target := program prep) (neg := CellMacro.negative)
    (neg' := negative prep) (bytePort prep) (bytePort_injective prep) Sum.inr
    (prep.bank (io (CellMacro.stream ops) [] [])) (fun _ => rfl) (fun _ => rfl) available
    byteStart (CellMacro.bank (CellMacro.stream ops) [] [])
  rw [installed] at stop count
  rw [clockEq, prepRun.stopsWithin_iff, TeamGuard.runs_paths prepRun]
  exact ⟨stop, count.trans vm.2⟩

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactPacketSeed.lean
section

/-! # Private initialization of the external values from a typed sparse packet

The actual external bits are kept in a private stack during translation of the
metadata. A fixed linear sweep prepares deterministic literal instructions for
the interpreter without transmitting those instructions on the burst.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator VPVNP.RAMTape

/-- One additional private stack holds the typed packet and then the reversed boundary bits. -/
abbrev Port := IO ⊕ Unit

/-- State of the four exposed stacks during private packet preparation. -/
def bank (r e o spare : List Bool) : Stacks Port := Sum.elim (io r e o) (fun _ => spare)

/-- The bit stack decoded by the input loader. -/
abbrev row : Port := .inl .row
/-- Lexical environment or temporarily the translated command list. -/
abbrev env : Port := .inl .env
/-- The reversed stream under construction. -/
abbrev out : Port := .inl .out
/-- Temporary stack privately reused after translation. -/
abbrev scratch : Port := .inr ()

private theorem updateSpare (r e o z v : List Bool) : Function.update (bank r e o z) scratch v =
    bank r e o v := by funext k; cases k <;> simp [scratch,bank]
private theorem updateOut (r e o z v : List Bool) : Function.update (bank r e o z) out v =
    bank r e v z := by
  funext k; cases k with
  | inr u => simp [out,bank]
  | inl j => cases j <;> simp [out,bank,io]

private def emitBit (b : Bool) := (Routine.push out false).followedBy (Routine.push out b)

/-- Emit the reverse binary stream for the remaining literal instructions, paying one pop
and two pushes per input bit. -/
def emitLiterals : FiniteRoutine Port := .ofRoutine
  (Routine.popLoop scratch (fun _ => true) (emitBit false) (emitBit true))

private theorem emitBit_run (b : Bool) (r e o z : List Bool) :
    (emitBit b).Runs 2 (bank r e o z) (bank r e (b::false::o) z) := by
  have h := Routine.runs_push out false (bank r e o z)
  rw [updateOut] at h
  have h' := Routine.runs_push out b (bank r e (false::o) z)
  rw [updateOut] at h'
  exact h.followedBy h'

private theorem emit_run (r e : List Bool) (z o : List Bool) :
    emitLiterals.Runs (3*z.length+1) (bank r e o z)
      (bank r e ((stream (z.map Op.literal)).reverse ++ o) []) := by
  induction z generalizing o with
  | nil => exact Routine.Runs.popLoop_empty scratch (fun _ => true) (emitBit false) (emitBit true) rfl
  | cons b z ih =>
    have h : (stream ((b::z).map Op.literal)).reverse ++ o =
        (stream (z.map Op.literal)).reverse ++ b::false::o := by
      simp [stream,Op.bits,List.append_assoc]
    rw [h,show 3*(b::z).length+1 = 1+2+(3*z.length+1) by simp; omega]
    apply Routine.Runs.popLoop_continue scratch (fun _ => true) (emitBit false) (emitBit true) (b := b) (hstack := rfl) (hrep := rfl) _ (ih _)
    rw [updateSpare]
    cases b <;> exact emitBit_run _ _ _ _ _

/-- Both source-order recovery and literal emission are local to the private machine. -/
def seed : Fragment Port := Fragment.plain
  ((VPVNP.EvaluatorRadixDivision.reverseOnto row scratch).followedBy emitLiterals)

/-- Seeding costs five private stack steps per real external bit plus two terminating pops. -/
theorem seed_run (ext description acc : List Bool) :
    seed.Runs (5*ext.length+2) (bank ext description acc [])
      (bank [] description ((stream (ext.reverse.map Op.literal)).reverse ++ acc) []) := by
  have rev := VPVNP.EvaluatorRadixDivision.reverseOnto_runs (src := row) (dst := scratch)
    (by decide) (bank ext description acc []) (bank [] description acc ext.reverse) rfl (by simp [bank,row,scratch,io])
    (by intro k a b; cases k with
        | inl j => cases j <;> simp_all [bank,row,io]
        | inr u => cases u; exact (b rfl).elim)
  have fill := emit_run [] description ext.reverse acc
  rw [List.length_reverse] at fill
  change (VPVNP.EvaluatorRadixDivision.reverseOnto row scratch).Runs (2*ext.length+1) _ _ at rev
  rw [show 5*ext.length+2 = (2*ext.length+1)+(3*ext.length+1) by omega]
  exact Fragment.runs_plain (rev.followedBy fill)

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPrivateProcedure.lean
section

/-! # Calling a finite Boolean-stack procedure inside a private cell

The source branch and loop both consume their tested symbol. They lower directly
to the native returning pop instructions, preserving their exact operational
step counts. An isolated call moves the encoded input and output through a private
register bank and clears every scratch stack at return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.PrivateProcedure

open VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram

variable {K : Type} [DecidableEq K]

/-- Compile a deterministic Boolean-stack program to a finite native instruction table. -/
def lower : Program K → FiniteRoutine K
  | .skip => .ret
  | .push k b => .ofRoutine (.push k b)
  | .seq p q => (lower p).followedBy (lower q)
  | .cases k p q r => .ofRoutine (Routine.popCase k (lower p).body (lower q).body (lower r).body)
  | .loop k p q => .ofRoutine (Routine.popLoop k (fun _ => true) (lower p).body (lower q).body)

/-- All source derivations lower to native returning stack traces with exactly the original clock. -/
theorem lower_runs {p : Program K} {s u : Store K} {t : ℕ} (h : Runs p s u t) :
    (lower p).Runs t s u := by
  induction h with
  | skip s => exact Routine.runs_ret s
  | push s k b => exact Routine.runs_push k b s
  | seq _ _ ih₁ ih₂ => rw [Nat.add_comm]; exact FiniteRoutine.Runs.followedBy ih₁ ih₂
  | cases_nil hs _ ih => exact Routine.runs_popCase_empty _ _ _ _ hs ih
  | cases_false hs _ ih => exact Routine.runs_popCase_false _ _ _ _ hs ih
  | cases_true hs _ ih => exact Routine.runs_popCase_true _ _ _ _ hs ih
  | @loop_nil k p q s hs => exact Routine.Runs.popLoop_empty k (fun _ => true) (lower p).body (lower q).body hs
  | @loop_false k p q s t u xs a b hs _ _ ih₁ ih₂ =>
    rw [show b+a+1=1+a+b by omega]
    exact Routine.Runs.popLoop_false_continue k (fun _ => true) (lower p).body (lower q).body hs rfl ih₁ ih₂
  | @loop_true k p q s t u xs a b hs _ _ ih₁ ih₂ =>
    rw [show b+a+1=1+a+b by omega]
    exact Routine.Runs.popLoop_true_continue k (fun _ => true) (lower p).body (lower q).body hs rfl ih₁ ih₂

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool} {f : A → B}

/-- Run the procedure using its own finite registers and replace one public argument word with its result. -/
def call (p : Procedure ea eb f) (port : K) : Fragment K :=
  let enter := Fragment.moveWord (.inl port) (.inr p.input)
  let body := (Fragment.plain (lower p.program)).mount (Sum.inr (α := K))
  let leave := Fragment.moveWord (.inr p.output) (.inl port)
  (enter.seq (body.seq leave)).hide

/-- The private invocation executes the source trace and spends at most eight
steps per input and output symbol plus twelve boundary steps for the two moves. -/
theorem call_runs (p : Procedure ea eb f) (port : K) {x y : List Bool} {c : ℕ}
    (h : Runs p.program (singletonStore p.input x) (singletonStore p.output y) c)
    (s : Stacks K) (hs : s port = x) :
    ∃ t ≤ c+8*x.length+8*y.length+12, (call p port).Runs t s (Function.update s port y) := by
  let cleared := Function.update s port []
  let s₀ : Stacks (K ⊕ p.K) := Sum.elim s (fun _ => [])
  let s₁ : Stacks (K ⊕ p.K) := Sum.elim cleared (singletonStore p.input x)
  let s₂ : Stacks (K ⊕ p.K) := Sum.elim cleared (singletonStore p.output y)
  let s₃ : Stacks (K ⊕ p.K) := Sum.elim (Function.update s port y) (fun _ => [])
  obtain ⟨t₁,ht₁,h₁⟩ := Fragment.moveWord_run (src := Sum.inl port) (dst := Sum.inr p.input) (by simp) s₀ rfl
  have e₁ : Function.update (Function.update s₀ (.inl port) []) (.inr p.input) (s₀ (.inl port)) = s₁ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (s port) = _
    rw [Fragment.update_left,Fragment.update_right,hs]
    rfl
  rw [e₁] at h₁
  let body := Fragment.plain (lower p.program)
  have h₂ : (body.mount Sum.inr).Runs c s₁ s₂ := by
    apply Fragment.runs_mount _ Sum.inr_injective (Fragment.runs_plain (lower_runs h))
    · intro i; rfl
    · intro i; rfl
    · rintro (i|i) hi
      · rfl
      · exact (hi i rfl).elim
  obtain ⟨t₃,ht₃,h₃⟩ := Fragment.moveWord_run (src := Sum.inr p.output) (dst := Sum.inl port) (by simp) s₂
    (Function.update_self ..)
  have hy : s₂ (.inr p.output) = y := by
    change singletonStore p.output y p.output = y
    rw [singletonStore,Function.update_self]
  have e₃ : Function.update (Function.update s₂ (.inr p.output) []) (.inl port) (s₂ (.inr p.output)) = s₃ := by
    rw [hy]
    dsimp only [s₂,s₃,cleared,singletonStore]
    rw [Fragment.update_right, Function.update_idem, Function.update_eq_self, Fragment.update_left, Function.update_idem]
  rw [e₃] at h₃
  refine ⟨t₁+(c+t₃), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ h₁ (Fragment.runs_seq _ _ h₂ h₃))⟩
  change t₁ ≤ 2*(4*(s port).length+3) at ht₁
  rw [hs] at ht₁
  rw [hy] at ht₃
  omega

/-- An isolated compiled call has a polynomial clock evaluated at the original input length. -/
noncomputable def clock (p : Procedure ea eb f) : Polynomial ℕ := 16*Polynomial.X + 9*p.bound + 12

/-- The source procedure guarantee implies a total native run and a polynomial
bound, with all caller stacks except the argument preserved verbatim. -/
theorem call_run (p : Procedure ea eb f) (port : K) (a : A) (s : Stacks K) (hs : s port = ea a) :
    ∃ t ≤ (clock p).eval (ea a).length, (call p port).Runs t s (Function.update s port (eb (f a))) := by
  obtain ⟨c,hc,hr⟩ := p.runs a
  obtain ⟨t,ht,he⟩ := call_runs p port hr s hs
  refine ⟨t,?_,he⟩
  have := p.output_length_le a
  simp only [clock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  omega

end CellMacro.Generator.PrivateProcedure

end BorderVNP
end Computability
end OAI

end
