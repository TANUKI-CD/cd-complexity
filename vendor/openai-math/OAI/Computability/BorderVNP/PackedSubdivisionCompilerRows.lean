-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
import OAI.Computability.BorderVNP.PackedFrozenOldPorts
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
import OAI.Computability.BorderVNP.PackedCompilerRows

-- OAI/Computability/BorderVNP/PackedInheritedWorkHorizon.lean
section

/-! # Uniform site rectangles and expanded-record word budgets for the width compiler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing PublicCapacity EnrichedOuter InheritedBank TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T w : ℕ}

/-- The site identifiers needed by the inherited-width compiler. They depend solely on
the public schedule and its allocated rectangles. -/
structure WidthRanges (S : SiteSchedule e) (start T w : ℕ) : Prop where
  initial : ∀ t, t<T → (before S start t 0).sites ≤ 2^w
  successor : ∀ t, t<T → ∀ i : Fin S.rounds, (before S start t (i.val+1)).sites ≤ 2^w

/-- The actual selected range certificate supplies the site word fits. -/
theorem WidthRanges.of_ranges {r n : ℕ} {den cut : Fin S.rounds → ℕ}
    (ranges : ∀ t, t<T → ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i)) :
    WidthRanges S start T (60*logWidth r n) :=
  ⟨fun t ht => (boundary_fits S (ranges t ht)).1,
   fun t ht i => (ranges t ht i).words.2.2.2.2.2.2.1⟩

/-- The selected site directory has one slot for each template birth at each actual seed.
The seed cardinality here is the cardinality of the source node's literal index type. -/
theorem width_rectangle (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T) (i : Fin S.rounds) :
    (before S start t (i.val+1)).sites = siteCapacity e (S.fanIn*(before S start t i.val).sites)
      (Fintype.card (PublicDenseReceipt.Seed (S.source.pattern i).bins
        (S.source.asPath.depth S.last (S.high (offset S start t)) (i.val+1)))) := by
  change _ = siteCapacity e _ (S.source.stageSeeds S.last (S.high (offset S start t)) i)
  rw [stageSeeds_offset S deep ht i,before_next]
  rfl

/-- Expanded budget at a partial internal depth, including the initial true subdivision. -/
noncomputable def widthBudget (B j : ℕ) : ℕ :=
  (1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^j*
    (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B)

/-- One positive true budget per internal depth. -/
theorem widthBudget_pos {B : ℕ} (hB : 0<B) (j : ℕ) : 0 < widthBudget S B j := by
  unfold widthBudget
  positivity

/-- The fixed budget grows by at least the measured multiplier of this one active stage. -/
theorem widthBudget_step (B : ℕ) (i : Fin S.rounds) :
    loadMultiplier e*(S.source.pattern i).record*S.fanIn*widthBudget S B i.val ≤ widthBudget S B (i.val+1) := by
  let f := fun a : Fin S.rounds => loadMultiplier e*(S.source.pattern a).record*S.fanIn
  have one : f i ≤ 1+∑ a, f a :=
    (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  apply (Nat.mul_le_mul_right (widthBudget S B i.val) one).trans_eq
  unfold widthBudget
  rw [pow_succ']
  dsimp only [f]
  ac_rfl

/-- All partial internal depths fit the same horizon-wide bound. -/
theorem widthBudget_horizon (B : ℕ) {t j : ℕ} (ht : t<T) (hj : j ≤ S.rounds) :
    widthBudget S (S.publicProgramFactor^t*B) j ≤ S.publicProgramFactor^T*B := by
  have step := S.partialProgramFactor_le j hj (S.publicProgramFactor^t*B)
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor
    positivity
  apply step.trans
  rw [←Nat.mul_assoc,←pow_succ']
  exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right pos ht)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCompiledInputBoxRoster.lean
section

/-! # Box rosters at the named inputs of a compiled outer epoch

The first inner histogram sees the extended child roster in the exact site
directory returned by the physical subdivision frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Shortening.PublicCapacity CellSparse
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem subdivision_at_names {D d j V E np : ℕ} {P K : Type} [Field K]
    {bits : P → ℕ} (fin outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (hl : j = d)
    (hp : init.pack = p) (hr : HEq init.routes r) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    (dir : Directory z V E) (hv : V = (s.subdivide ⌈L/δ⌉₊).sites) (he : E = (s.subdivide ⌈L/δ⌉₊).edges)
    (hd : HEq dir (RouteRows.initialDirectory p r row dummy hδ))
    (old : @Site.Programs D P fin bits p.layout) (port : P ↪ Fin np)
    (known : Fin s.sites → List (List Factor))
    (hprev : BoxRoster.Realizes row.site (fun v => (old v).program.boxes) known) :
    let orig := congrArg Pack.layout hp.symm
    let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
    let raw := RowTrace.sameRows orig row
    let new := raw.siteRoutes init.routes δ
    let prior := @samePrivatePrograms D P fin bits _ _ orig old
    let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
      (init.routes.routes δ) raw.edge new.edge port (changePrivateInstance _ prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
    BoxRoster.Realizes dir.sites (fun v => (actual v).program.boxes)
      (BoxRoster.subdivided ⌈L/δ⌉₊ known ∘ finCongr hv) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p; subst V; subst E
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  obtain rfl := eq_of_heq hd
  exact @BoxRoster.subdividePrivatePrograms_roster D np P outFin bits p.layout s row (r.routes δ)
    ⌈L/δ⌉₊ (Rows.route_interior_le r δ) port (changePrivateInstance p.layout old) known hprev

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

/-- At the actual named input the child's padded roster is extended with empty
relay slots and reindexed by the input frame's recorded site capacity. -/
theorem installedBoxRoster (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (i : Fin (fan S))
    (known : Fin (shape t).sites → List (List Factor))
    (hprev : BoxRoster.Realizes (c i).val.rows.site (fun v => (old i v).program.boxes) known) :
    BoxRoster.Realizes (((A.epoch.run c).flat i).val.names.sites)
      (fun v => (A.epoch.installedPrivatePrograms rows c old i v).program.boxes)
      (BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth) := by
  let run := (A.returned c).run
  let dir := (run.flat i).val.names
  let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows
    (c i).val.dummy S.radius_pos
  have names : HEq dir raw := by
    dsimp only [dir,run]
    rw [(A.returned c).leaves]
    exact (A.input c).names i
  exact subdivision_at_names (portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) (run.flat i).val.placed
    (run.initialSites i) (c i).val.pack (routes deep ht c i) (S.start_level (offset S start t))
    (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy dir (A.input c).siteWidth
    (A.input c).edgeWidth names (old i) (rows.ports 0) known hprev

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedOuterBirthCases.lean
section

/-! # Complete birth-box classification at every host of the actual outer machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 2500

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

omit [Fintype P] in
private theorem sameHost_surj {N M : Network D P bits} (eq : N = M) : Function.Surjective (Retains.ofEq eq).site := by
  subst M
  exact fun x => ⟨x,rfl⟩

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout) (number : e.Entry → ℕ)

/-- Each newly inserted subdivision vertex has no box. Every other vertex is the retained
endpoint of one of the actual child's original hosts. -/
theorem installedPrivateBirthCases (i : Fin (fan S)) (v : (E.view 0 ((E.run c).flat i)).pack.layout.Site) :
    (∃ u, (enrichedInstalledHosts (E.run c).flat (E.run c).initialSites (E.run c).originalPack i).site u = v) ∨
      FreshBirth e number (E.installedPrivatePrograms rows c old i v).birth := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let installed := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)
  obtain ⟨u,rfl⟩ := sameHost_surj saved v
  rcases u with u | relay
  · obtain ⟨w,rfl⟩ := sameHost_surj orig u
    exact .inl ⟨w,rfl⟩
  · apply Or.inr
    exact (congrArg (FreshBirth e number) (samePrivatePrograms_birth saved installed (.inr relay))).mpr
      ⟨Subdivision.relay_local a.pack.layout (a.routes.routes S.radius) new.edge (rows.ports 0) relay,.inl rfl⟩

/-- A complete selected inner epoch retains actual input hosts or starts a new
empty or paid template, including those arising from its initial subdivision. -/
theorem privateBirthCases (q : E.F.Hist (E.run c).flat) (v : ((E.term c q).val.pack).layout.Site) :
    (∃ u, (enrichedEpochHosts (E.run c) E.saveNames q).site u = v) ∨
      FreshBirth e number (E.privatePrograms rows c old number q v).birth := by
  rcases E.F.flatPrivateBirthCases E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q v with
    ⟨⟨i,w⟩,rfl⟩ | h
  · rcases E.installedPrivateBirthCases rows c old number i w with ⟨u,rfl⟩ | h
    · exact .inl ⟨⟨i,u⟩,rfl⟩
    · exact .inr ((congrArg (FreshBirth e number) (E.F.flatPrivatePrograms_birth E.saveNames rows number
        (E.run c).flat (E.installedPrivatePrograms rows c old) q i w)).mpr h)
  · exact .inr h

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

/-- Classify the true outer profile index before recurring down its child addresses. -/
theorem stepPrivateBirthCases {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (q : (M.epoch n c).Index)
    (v : ((M.epoch n c).term q).val.pack.layout.Site) :
    (∃ u, (enrichedStepHosts M hn c q).site u = v) ∨
      FreshBirth e number (M.stepPrivatePrograms rows number hn c old q v).birth := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z=y) (f : family y) (g : hosts y)
      (h : ∀ j v, (∃ u, (g j).site u = v) ∨ FreshBirth e number (f j v).birth) :
      ∀ j : z.Index, ∀ v, (∃ u, ((Eq.mpr (congrArg hosts he) g) j).site u = v) ∨
        FreshBirth e number ((Eq.mpr (congrArg family he) f) j v).birth := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    ((M n hn).privateBirthCases (rows n hn) c old number) q v

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Every host of an attained outer history has an original bottom address or a
genuine empty or paid-identity birth box. -/
theorem historyPrivateBirthCases (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index)
    (v : ((packHistory bottom M.epoch n).term q).val.pack.layout.Site) :
    (∃ u, (enrichedNestedHosts M bottom n hn q).site u = v) ∨
      FreshBirth e number (M.historyPrivatePrograms rows number bottom base n hn q v).birth := by
  induction n with
  | zero => exact .inl ⟨v,rfl⟩
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    rcases M.stepPrivateBirthCases rows number hl c old q.2 v with ⟨⟨j,w⟩,rfl⟩ | h
    · rcases ih hl.le (q.1 j) w with ⟨u,rfl⟩ | h
      · exact .inl ⟨⟨j,u⟩,rfl⟩
      · exact .inr ((congrArg (FreshBirth e number) (M.stepPrivatePrograms_birth rows number hl c old q.2 j w)).mpr h)
    · exact .inr h

/-- At any actual flattened host, either a unique row-major bottom source is retained
there, or its complete birth box list is empty or the singleton fixed paid template. -/
theorem terminalPrivateBirthInfo (q : (packHistory bottom M.epoch T).Index)
    (v : (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site) :
    (∃ u, (enrichedOuterHosts M bottom q).site u = v) ∨
      FreshBirth e number (M.terminalPrivatePrograms rows number bottom base q v).birth := by
  rcases M.historyPrivateBirthCases rows number bottom base T le_rfl q v with ⟨u,rfl⟩ | h
  · let orig := originalNames (k := fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
    exact .inl ⟨orig u,congrArg (enrichedNestedHosts M bottom T le_rfl q).site (orig.symm_apply_apply u)⟩
  · exact .inr h

/-- Every terminal birth either retains a bottom site or has precisely the
factor list of a newly introduced relay or paid site. -/
theorem terminalPrivateBirthCases (q : (packHistory bottom M.epoch T).Index)
    (v : (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site) :
    (∃ u, (enrichedOuterHosts M bottom q).site u = v) ∨
      FreshBoxes e number (M.terminalPrivatePrograms rows number bottom base q v).birth :=
  (M.terminalPrivateBirthInfo rows number bottom base q v).imp_right And.right

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedOuterBoxRoster.lean
section

/-! # A fixed public box directory throughout the enriched outer history

The whole epoch's physical serializer realizes the same reserved body list at
each attained profile, including unoccupied row numbers. Recursing over the
actual histogram tuple then realizes the same list on each complete history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1400000
universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (known : ∀ n, Fin (shape n).sites → List (List CellSparse.Factor))

/-- Carry the branch-independent physical site roster through the true outer profile
index and its returned directory, preserving both occupied rows and holes. -/
theorem stepPrivatePrograms_roster {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (step : ∀ q, BoxRoster.Realizes (((M n hn).term c q).val.rows.site)
      (fun v => ((M n hn).privatePrograms (rows n hn) c old number q v).program.boxes) (known (n+1)))
    (q : (M.epoch n c).Index) :
    BoxRoster.Realizes ((M.epoch n c).term q).val.rows.site
      (fun v => (M.stepPrivatePrograms rows number hn c old q v).program.boxes) (known (n+1)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z=y) (f : family y)
      (h : ∀ j : y.Index, BoxRoster.Realizes (y.term j).val.rows.site (fun v => (f j v).program.boxes) (known (n+1))) :
      ∀ j : z.Index, BoxRoster.Realizes (z.term j).val.rows.site
        (fun v => ((Eq.mpr (congrArg family he) f) j v).program.boxes) (known (n+1)) := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number) step q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- A roster chosen independently of the outer histogram is realized at every actual
stored row, following the incoming child tuple of that very profile. -/
theorem historyPrivatePrograms_roster
    (initial : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) (known 0))
    (step : ∀ (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
      (old : ∀ j, Site.Programs (c j).val.pack.layout),
      (∀ j, BoxRoster.Realizes (c j).val.rows.site (fun v => (old j v).program.boxes) (known n)) →
      ∀ q, BoxRoster.Realizes (((M n hn).term c q).val.rows.site)
        (fun v => ((M n hn).privatePrograms (rows n hn) c old number q v).program.boxes) (known (n+1)))
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    BoxRoster.Realizes ((packHistory bottom M.epoch n).term q).val.rows.site
      (fun v => (M.historyPrivatePrograms rows number bottom base n hn q v).program.boxes) (known n) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let c := fun j : Fin (fan S) => (packHistory bottom M.epoch n).term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    exact M.stepPrivatePrograms_roster rows number known hl c old (step n hl c old (fun j => ih hl.le (q.1 j))) q.2

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionGateOwners.lean
section

/-! # Stable physical source names at every original and inserted subdivision site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool} (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site (old.subdivide route extra fit).edge portID x)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
local notation3 "ins" => inputs oldF newF work extent present

/-- Fixed rectangle name of an actual interior hop equality. -/
def nameRelay (j : (e : N.Edge) × Fin (route.interior e)) : Row s.edges np extra :=
  .inr (old.edge j.1,j.2.castLE (fit j.1))

/-- The true rows installed at a given site after one physical subdivision. -/
def Candidate : (G).Site → Row s.edges np extra → Prop
  | .inl v,t => ∃ r : Placement.Row N v, 0 < Placement.width N v r ∧ .inl (nameOld old portID v r) = t
  | .inr j,t => t = nameRelay (np:=np) old route fit j

/-- Physical owner test applied to the same public enable and destination-pointer pins as the emitter. -/
noncomputable def selectedAt (siteKey : ℕ) (r : Row s.edges np extra) : Bool :=
  (ins).eval x (r,.inl ()) && decide (value (fun j => (ins).eval x (r,.inr (.inl j))) = siteKey)

include oldData live in
/-- Every enabled source names an actual command at an actual site of the chosen
subdivision, and every such command is enabled. -/
theorem active_iff (t : Row s.edges np extra) :
    (ins).eval x (t,.inl ()) = true ↔ ∃ v, Candidate old route fit portID v t := by
  rcases t with a | ⟨i,j⟩
  · rw [old_enabled_iff old portID oldF newF work extent present oldData]
    constructor
    · rintro ⟨v,r,hw,h⟩
      exact ⟨.inl v,r,hw,congrArg Sum.inl h⟩
    · rintro ⟨v | j,h⟩
      · obtain ⟨r,hw,he⟩ := h
        exact ⟨v,r,hw,Sum.inl.inj he⟩
      · cases h
  · rw [relay_enabled_iff old oldF newF work extent present route fit live]
    constructor
    · rintro ⟨e,rfl,hi⟩
      exact ⟨.inr ⟨e,⟨j.val,hi⟩⟩,rfl⟩
    · rintro ⟨v | u,h⟩
      · obtain ⟨_,_,he⟩ := h
        cases he
      · obtain ⟨e,ui⟩ := u
        change Sum.inr (i,j) = Sum.inr (old.edge e,ui.castLE (fit e)) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
        exact ⟨e,rfl,ui.isLt⟩

omit [Fintype P] in
include newData live shape in
/-- Every eligible command carries its unique actual successor site's sparse code. -/
theorem candidate_owner (v : (G).Site) (t : Row s.edges np extra) (h : Candidate old route fit portID v t) :
    value (fun j => (ins).eval x (t,.inr (.inl j))) = (newF.sites ((rows).site v)).val := by
  simp only [inputs,Frame.subst_eval,source_owner]
  cases v with
  | inl a =>
    obtain ⟨r,_,rfl⟩ := h
    exact old_owner old route fit portID oldF newF work extent present newData live shape a r
  | inr j =>
    change t = nameRelay (np:=np) old route fit j at h
    rw [h]
    exact relay_owner old route fit portID oldF newF work extent present newData j

include oldData newData live shape in
/-- The enable bit and actual owner word select exactly the named commands at a site. -/
theorem selectedAt_iff (v : (G).Site) (t : Row s.edges np extra) :
    selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site v)).val t = true ↔
      Candidate old route fit portID v t := by
  simp only [selectedAt,Bool.and_eq_true,decide_eq_true_eq]
  have gate := active_iff old route fit portID oldF newF work extent present oldData live t
  have own := candidate_owner old route fit portID oldF newF work extent present newData live shape
  constructor
  · rintro ⟨alive,key⟩
    obtain ⟨v',hc⟩ := gate.mp alive
    obtain rfl := (rows).site.injective (newF.sites.injective (Fin.ext ((own v' t hc).symm.trans key)))
    exact hc
  · intro hc
    exact ⟨gate.mpr ⟨v,hc⟩,own v t hc⟩

include oldData newData live shape in
/-- Stable filtering for each retained original site gives exactly its positive-width
endpoint and port copy rows, in its own canonical original table order. -/
theorem selectedAt_oldRows (v : N.Site) :
    selected (selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site (.inl v))).val) =
      (oldRows old portID v).map (fun r => .inl (nameOld old portID v r)) :=
  selected_old old portID v _ (selectedAt_iff old route fit portID oldF newF work extent present
    oldData newData live shape (.inl v))

include oldData newData live shape in
/-- A relay receives exactly its own one physical command, even when the original
edge has zero width. -/
theorem selectedAt_relayRows (j : (e : N.Edge) × Fin (route.interior e)) :
    selected (selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site (.inr j))).val) =
      [nameRelay old route fit j] :=
  selected_relay _ _ (selectedAt_iff old route fit portID oldF newF work extent present
    oldData newData live shape (.inr j))

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionGateFrozen.lean
section

/-! # Actual nine-field stable sections of the fixed subdivision row emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
open private limits from OAI.Computability.BorderVNP.PackedSewnFragmentScanImage

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool}
local notation3 "st" => (table oldF newF work extent).eval x
local notation3 "F" => tableFields oldF newF present
variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

/-- The fixed emitted Boolean program is chosen before any network instance,
routing data, or private state. -/
noncomputable def frozen : Frame σ (Row s.edges np extra × Layer.Output d' w) :=
  Classical.choose (emit_subdivision oldF newF work extent present)

/-- Gate charge of the frozen subdivision packet source. -/
theorem frozen_size : (frozen oldF newF work extent present).size ≤
    (inputs oldF newF work extent present).size+1+Fintype.card (Row s.edges np extra)*(4500*(w+1)^2) :=
  (Classical.choose_spec (emit_subdivision oldF newF work extent present)).1

local notation3 "out" => frozen oldF newF work extent present

/-- The actual stored candidate flag is the same gate used to eliminate duplicate loops and holes. -/
theorem frozen_enable (t : Row s.edges np extra) : (out).eval x (t,.inl ()) =
    (inputs oldF newF work extent present).eval x (t,.inl ()) :=
  (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.1 x t

/-- The complete owner word returned by the emitted program is the true successor-site pointer. -/
theorem frozen_owner (t : Row s.edges np extra) (j : Fin d') : (out).eval x (t,.inr (.inl j)) =
    (inputs oldF newF work extent present).eval x (t,.inr (.inl j)) :=
  (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.2.1 x t j

/-- The nine physical scalar fields and their relocation roles, in native packet order. -/
noncomputable def markedFields (f : Frame σ (Row s.edges np extra × Layer.Output d' w)) (x : σ → Bool)
    (r : Row s.edges np extra) :=
  List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (r,.inr (.inr (i,j))))))

/-- Read the actual per-site section of complete commands from a frozen subdivision frame. -/
noncomputable def atSite (f : Frame σ (Row s.edges np extra × Layer.Output d' w)) (x : σ → Bool) (key : ℕ) :=
  (selected (fun r => f.eval x (r,.inl ()) && decide (value (fun j => f.eval x (r,.inr (.inl j))) = key))).map
    (markedFields f x)

include oldData newData oldFit newFit live shape hw he in
/-- Stable extraction for a retained site yields its actual endpoint-copy block, with
the original program's work prefix and the successor's site-local addresses. -/
theorem frozen_old (v : N.Site) (size : (prior v).incoming = incoming N v)
    (room : (prior v).size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    atSite (out) x (newF.sites ((rows).site (.inl v))).val =
      (cuts N route v old.edge (rows).edge portID).map (fun z => marked (z.record (prior v))) := by
  simp only [atSite,frozen_enable,frozen_owner]
  change (selected (selectedAt oldF newF work extent present (x:=x) _)).map _ = _
  rw [selectedAt_oldRows old route fit portID oldF newF work extent present oldData newData live shape]
  simp only [oldRows,cuts,List.map_map]
  apply List.map_congr_left
  intro r _
  have fit' := old_room old route fit portID oldF newF work extent present prior oldData newData oldFit newFit
    live shape hw he v r size room
  have h := (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.2.2 x
    (.inl (nameOld old portID v r)) one fit'.1 fit'.2
  have eqn := old_command old route fit portID oldF newF work extent present prior oldData newData oldFit newFit
    live shape hw he v r
  exact h.trans (congrArg marked eqn)

include oldData newData newFit live shape in
/-- A genuine inserted relay yields its single intrinsic predecessor/successor equality,
including its two concrete wire addresses, for the stored scalar rectangle. -/
theorem frozen_relay (j : (e : N.Edge) × Fin (route.interior e)) (one : 1 < 2^w) :
    atSite (out) x (newF.sites ((rows).site (.inr j))).val =
      [marked (relayRecord N route (rows).edge portID j)] := by
  simp only [atSite,frozen_enable,frozen_owner]
  change (selected (selectedAt oldF newF work extent present (x:=x) _)).map _ = _
  rw [selectedAt_relayRows old route fit portID oldF newF work extent present oldData newData live shape]
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  have fit' := relay_room old route fit portID oldF newF work extent present oldData newData newFit j
  have h := (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.2.2 x
    (nameRelay old route fit j) one fit'.1 fit'.2
  exact h.trans (congrArg marked (relay_command old route fit portID oldF newF work extent present
    oldData newData newFit j))

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSubdivisionTape.lean
section

/-! # Exact immutable record block for physical cable subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
open private limits from OAI.Computability.BorderVNP.PackedSewnFragmentScanImage

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool}
local notation3 "st" => (table oldF newF work extent).eval x
local notation3 "F" => tableFields oldF newF present
variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

open FrozenTape

/-- Public scalar and row order of the complete subdivision rectangle. -/
def tapeSchema (m np extra w : ℕ) :
    Schema (Row m np extra) (Row m np extra × Fin 9 × Fin w) :=
  NineWords.schema ((List.finRange ((m*2+np)+m*extra)).map ordinal.symm) w

/-- The actual fixed circuit wired into a frozen tape for this stage. -/
noncomputable def tapeFrame :
    Frame σ (FrozenTape.Pins (Row s.edges np extra) (Row s.edges np extra × Fin 9 × Fin w) d') :=
  NineWords.adapt (frozen oldF newF work extent present)

/-- Relocation adds no gates to the original fixed nine-field emitter. -/
theorem tapeFrame_size : (tapeFrame oldF newF work extent present).size =
    (frozen oldF newF work extent present).size := NineWords.adapt_size _

/-- Intrinsic commands contributed by this stage, excluding the stored earlier layers. -/
noncomputable def addedRecords : (G).Site → List CellSparse.Record
  | .inl v => (cuts N route v old.edge (rows).edge portID).map (Slice.record (prior v))
  | .inr j => [relayRecord N route (rows).edge portID j]

include oldData newData oldFit newFit live shape hw he in
/-- The emitted subdivision block owns no spurious rows, and each site's frozen
record list is exactly the list actually installed at that site by the subdivided
private programs, including empty original lists and the single record at each relay. -/
theorem tapeBlock (size : ∀ v, (prior v).incoming = incoming N v)
    (room : ∀ v, (prior v).size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    (tapeSchema s.edges np extra w).Block ((tapeFrame oldF newF work extent present).eval x)
      (fun v => (newF.sites ((rows).site v)).val)
      (fun v => (addedRecords old route fit portID prior v).map marked) := by
  let f := frozen oldF newF work extent present
  constructor
  · intro t _ alive
    simp only [tapeFrame,NineWords.adapt,Frame.select_eval,NineWords.pin,frozen_enable] at alive
    obtain ⟨v,cv⟩ := (active_iff old route fit portID oldF newF work extent present oldData live t).mp alive
    refine ⟨v,?_⟩
    simp only [FrozenTape.owner,tapeFrame,NineWords.adapt,Frame.select_eval,NineWords.pin,frozen_owner]
    exact candidate_owner old route fit portID oldF newF work extent present newData live shape v t cv
  · intro v
    rw [tapeSchema,tapeFrame,NineWords.atSite,List.filter_map]
    change atSite f x (newF.sites ((rows).site v)).val = _
    cases v with
    | inl a =>
      simp only [addedRecords,List.map_map,Function.comp_def]
      exact frozen_old old route fit portID oldF newF work extent present prior oldData newData oldFit newFit
        live shape hw he a (size a) (room a) one
    | inr j =>
      exact frozen_relay old route fit portID oldF newF work extent present oldData newData newFit live shape j one

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSubdivisionImage.lean
section

/-! # Full private row history through physical subdivision

Original sites retain all earlier immutable records and append the chosen endpoint
copies. An inserted relay receives its one equality row. The shared Boolean tape
translates only the earlier owner keys and concatenates both source rectangles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
open private limits from OAI.Computability.BorderVNP.PackedSewnFragmentScanImage

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool}
local notation3 "st" => (table oldF newF work extent).eval x
local notation3 "F" => tableFields oldF newF present
variable (prior : Site.Programs N)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).program.work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).program.size)

open FrozenTape
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (previous : Frame σ (FrozenTape.Pins R B d))

/-- Actual successor codebook on the reserved prefix of original site rows. -/
noncomputable def retainedCodes : Fin s.sites ↪ Fin (2^d') := (Fin.castAddEmb (extra*s.edges)).trans newF.sites

/-- Translate old frozen owner keys to the true retained addresses and append new sparse words. -/
noncomputable def completeTape :=
  appendFrame ((FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous)
    (tapeFrame oldF newF work extent present)

omit [Fintype P] in
/-- The previous complete image, transported to the successor codes, occupies exactly
the old sites. No inserted relay receives an inherited record from this transport. -/
theorem carrySection (prior : N.Site → Site)
    (before : S.Image (previous.eval x) ((old.site.trans oldF.sites).trans Fin.valEmbedding) prior) :
    S.Section (((FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous).eval x)
      (((rows).site.trans newF.sites).trans Fin.valEmbedding)
      (Sum.elim (fun v => (prior v).rows) (fun _ => [])) := by
  let f := FrozenTape.rekey (R:=R) (B:=B) oldF.sites (retainedCodes newF)
  have original : S.Block (previous.eval x) (fun v => (oldF.sites (old.site v)).val)
      (fun v => (prior v).rows.map marked) := before.toSection _
  have translated := original.rekey S oldF.sites (retainedCodes newF)
  have codeEq (v : N.Site) : (retainedCodes newF (old.site v)).val = (newF.sites ((rows).site (.inl v))).val := rfl
  have ev : (f.subst previous).eval x = f.eval (previous.eval x) := funext fun i => Frame.subst_eval _ _ _ _
  change S.Section ((f.subst previous).eval x) _ _
  rw [ev]
  constructor
  · intro r hr en
    obtain ⟨v,kv⟩ := translated.owners r hr en
    exact ⟨.inl v,kv.trans (codeEq v)⟩
  · rintro (v | j)
    · exact translated.atSite v
    · apply translated.fresh S
      intro v eqn
      have h := ((rows).site.injective (newF.sites.injective (Fin.ext ((codeEq v).symm.trans eqn))))
      cases h

include oldData newData oldFit newFit live shape hw he in
/-- One fixed tape circuit exports the entire chronological, canonically marked
private row list for every site of the true subdivided network. -/
theorem completeTape_image
    (before : S.Image (previous.eval x) ((old.site.trans oldF.sites).trans Fin.valEmbedding)
      (fun v => (prior v).program))
    (room : ∀ v, (prior v).program.size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    (S.append (tapeSchema s.edges np extra w)).Image
      ((completeTape oldF newF work extent present previous).eval x)
      (((rows).site.trans newF.sites).trans Fin.valEmbedding)
      (fun v => (subdividePrivatePrograms N route old.edge (rows).edge portID prior v).program) := by
  let previousRows := Sum.elim (fun v => (prior v).program.rows) (fun _ : (e : N.Edge) × Fin (route.interior e) => [])
  let id := (((rows).site.trans newF.sites).trans Fin.valEmbedding)
  let stages := fun v => (prior v).program
  let fresh := addedRecords old route fit portID stages
  let rekeyed := (FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous
  have oldSection : S.Section (rekeyed.eval x) id previousRows :=
    carrySection old route fit oldF newF S previous stages before
  have newSection : (tapeSchema s.edges np extra w).Section ((tapeFrame oldF newF work extent present).eval x) id fresh :=
    tapeBlock old route fit portID oldF newF work extent present stages oldData newData oldFit newFit live shape hw he
      (fun v => (prior v).size) room one
  have h := appendFrame_section S (tapeSchema s.edges np extra w) rekeyed (tapeFrame oldF newF work extent present)
    x id previousRows fresh oldSection newSection
  apply h.image _ _
  rintro (v | j)
  · exact (Site.retain_rows (stages v) _ _).symm
  · rfl

/-- The complete tape charges the previous block, the one sparse owner-key translation,
and the subdivision's own nine-field frame, without expanding private factor entries. -/
theorem completeTape_size :
    (completeTape oldF newF work extent present previous).size =
      previous.size + (FrozenTape.rekey (R:=R) (B:=B) oldF.sites (retainedCodes newF)).size +
        (frozen oldF newF work extent present).size := by
  simp [completeTape,appendFrame_size,Frame.subst_size,tapeFrame_size]

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalTieOrder.lean
section

/-! # Fixed public row order of the final incidence ties

Each original incidence contributes one tie, including empty words. A cable with both
ends at the same site contributes its canonical source-side row. Restricting the global
cable-and-port order to a site reproduces that site's intrinsic placement order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity Placement Subdivision
open private order_facts increasing from OAI.Computability.BorderVNP.PackedFrozenOldPorts
open scoped Classical

/-- Public index of a final tie: both endpoint slots of each cable precede all exterior ports. -/
def ordinal {m np : ℕ} : Gates.Old m np ≃ Fin (m*2+np) :=
  let side := (Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finProdFinEquiv
  (side.sumCongr (Equiv.refl (Fin np))).trans finSumFinEquiv

/-- Complete static rectangle for final cable-end and exterior ties. -/
def staticRows (m np : ℕ) : List (Gates.Old m np) := (List.finRange (m*2+np)).map ordinal.symm

variable {D np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- Filtering real enabled owners retains precisely their named incidences in their canonical
order. Zero-width cables and ports participate in the same ordering proof. -/
theorem selected_names (v : N.Site) (keep : Gates.Old s.edges np → Bool)
    (correct : ∀ t, keep t = true ↔ ∃ r : Placement.Row N v, Gates.nameOld old portID v r = t) :
    (staticRows s.edges np).filter keep = (ordered N old.edge portID v).map (Gates.nameOld old portID v) := by
  let xs := (List.finRange (s.edges*2+np)).filter fun i => keep (ordinal.symm i)
  let names := Gates.nameOld old portID v
  let f := ordinal ∘ names
  obtain ⟨dup,order,all⟩ := order_facts old portID v
  have inject : Function.Injective f := ordinal.injective.comp names.injective
  have mem (i) : i ∈ xs ↔ i ∈ (ordered N old.edge portID v).map f := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_map,all,true_and]
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨r,(congrArg ordinal hr).trans (ordinal.apply_symm_apply i)⟩
    · rintro ⟨r,hr⟩
      exact ⟨r,((ordinal.symm_apply_apply (names r)).symm.trans (congrArg ordinal.symm hr))⟩
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (dup.map inject)).mpr mem
  have source : (List.finRange (s.edges*2+np)).Pairwise (· ≤ ·) :=
    List.ofFn_id _ ▸ (monotone_id : Monotone (id : Fin (s.edges*2+np) → _)).sortedLE_ofFn.pairwise
  have target : ((ordered N old.edge portID v).map f).Pairwise (· ≤ ·) :=
    List.Pairwise.map f (fun a b h => (increasing (extra := 0) old portID v a b h).le) order
  have same : xs = (ordered N old.edge portID v).map f := perm.eq_of_pairwise' (source.filter _) target
  rw [staticRows,List.filter_map]
  change xs.map ordinal.symm = _
  rw [same,List.map_map]
  simp only [f,names,Function.comp_def,Equiv.symm_apply_apply]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalTieActive.lean
section

/-! # Active rows and real owners of the final incidence-binding table

Every present cable or port contributes a record even when its word width is zero.
Only the duplicated destination of a self-loop is suppressed. The physical owner
of each surviving record is its final site's pointer, before cell grouping.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity Subdivision CellAddressCircuit ParseBatchSort
open scoped Classical

variable {ns m np C d k w : ℕ} {σ : Type*} (F : CellAddressCircuit.Fields ns m np C d k w σ)
variable (occupied : Fin m → σ) (portUsed : Fin np → Bool)

/-- The final row enable test on the physical directory, independently of its width. -/
noncomputable def enabled (x : σ → Bool) : Subdivision.Gates.Old m np → Bool
  | .inl (e,side) => x (occupied e) && (side || decide
      (value (x ∘ F.ptr (Layer.edgeEnd e true)) ≠ value (x ∘ F.ptr (Layer.edgeEnd e false))))
  | .inr u => portUsed u

/-- The actual sparse site code that owns the final absolute binding record. -/
def owner (x : σ → Bool) (r : Subdivision.Gates.Old m np) : ℕ := value (x ∘ F.ptr (Subdivision.Gates.oldEnd r))

/-- Present, nonduplicated physical row with a particular final-site pointer. -/
noncomputable def atKey (x : σ → Bool) (key : ℕ) (r : Subdivision.Gates.Old m np) : Bool :=
  enabled F occupied portUsed x r && decide (owner F x r = key)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable (rows : Rows ⟨ns,m⟩ N) (portID : P ↪ Fin np)
variable {x : σ → Bool} (data : Views.EndpointData N F rows.site rows.edge portID x)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID)

include data in
/-- Every genuine physical row's owner bits are the actual final-site pointer. -/
theorem incidence_owner (v : N.Site) (r : Placement.Row N v) :
    owner F x (Subdivision.Gates.nameOld rows portID v r) = (F.sites (rows.site v)).val := by
  rcases r with e | p
  · change value (x ∘ F.ptr (Layer.edgeEnd (rows.edge e.val) (decide (N.src e.val=v)))) = _
    by_cases h : N.src e.val = v
    · rw [decide_eq_true h]
      exact (data.src e.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) h)
    · rw [decide_eq_false h]
      exact (data.dst e.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) (e.property.resolve_left h))
  · exact (data.attach p.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) p.property)

include data used ports in
/-- True presence is exactly membership in the stable names of all real site incidences. -/
theorem enabled_iff (t : Subdivision.Gates.Old m np) :
    enabled F occupied portUsed x t = true ↔ ∃ v, ∃ r : Placement.Row N v, Subdivision.Gates.nameOld rows portID v r = t := by
  rcases t with ⟨i,side⟩ | i
  · simp only [enabled,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,used]
    constructor
    · rintro ⟨⟨e,rfl⟩,hs⟩
      cases side
      · have diff := hs.resolve_left (by decide)
        have ne : N.src e ≠ N.dst e := fun eqn =>
          diff ((data.src e).trans ((congrArg (fun v => (F.sites (rows.site v)).val) eqn).trans (data.dst e).symm))
        refine ⟨N.dst e,.inl ⟨e,.inr rfl⟩,?_⟩
        change Sum.inl (rows.edge e,decide (N.src e=N.dst e)) = _
        rw [decide_eq_false ne]
      · refine ⟨N.src e,.inl ⟨e,.inl rfl⟩,?_⟩
        change Sum.inl (rows.edge e,decide (N.src e=N.src e)) = _
        simp
    · rintro ⟨v,e | p,h⟩
      · change Sum.inl (rows.edge e.val,decide (N.src e.val=v)) = Sum.inl (i,side) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
        refine ⟨⟨e.val,rfl⟩,?_⟩
        by_cases src : N.src e.val=v
        · exact .inl (decide_eq_true src)
        · refine .inr (fun eqn => src ?_)
          have same := (data.src e.val).symm.trans (eqn.trans (data.dst e.val))
          exact (rows.site.injective (F.sites.injective (Fin.ext same))).trans (e.property.resolve_left src)
      · cases h
  · change portUsed i = true ↔ _
    rw [ports]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨N.attach u,.inr ⟨u,rfl⟩,rfl⟩
    · rintro ⟨v,e | p,h⟩
      · cases h
      · exact ⟨p.val,Sum.inr.inj h⟩

include data used ports in
/-- The stable physical owner test selects exactly the names incident to that site. -/
theorem atKey_iff (v : N.Site) (t : Subdivision.Gates.Old m np) :
    atKey F occupied portUsed x (F.sites (rows.site v)).val t = true ↔
      ∃ a, Subdivision.Gates.nameOld rows portID v a = t := by
  rw [atKey,Bool.and_eq_true,decide_eq_true_eq,enabled_iff F occupied portUsed rows portID data used ports]
  constructor
  · rintro ⟨⟨u,r,rfl⟩,key⟩
    obtain rfl := rows.site.injective (F.sites.injective (Fin.ext ((incidence_owner F rows portID data u r).symm.trans key)))
    exact ⟨r,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨⟨v,r,rfl⟩,incidence_owner F rows portID data v r⟩

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalTiePhysical.lean
section

/-! # Final binding operands on a real sparse terminal network

The represented terminal directory supplies both absolute starts of each
equality. Its actual staging lengths and the region-end markers give the
range of every address, including the end of an empty word. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork Subdivision.Gates
open private old_ptr from OAI.Computability.BorderVNP.PackedFrozenOldPorts
open scoped Classical

variable {D np C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    {σ : Type*} [Fintype σ] (F : Fields s.sites s.edges np C d k w σ)
    (work : Fin s.sites → Fin w → σ) (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)
    {x : σ → Bool}

local notation3 "aux" => fun u => (state u).size

variable (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
    (v : N.Site) (r : Placement.Row N v)
local notation3 "here" => (⟨v,rfl⟩ : {t : N.Site // cell t = cell v})
local notation3 "name" => nameOld rows ports v r
local notation3 "a" => args F work occupied portUsed x (nameOld rows ports v r)

omit [Fintype P] [Fintype σ] in
include rep in
/-- The public slot names its true site, with source-first interpretation on loops. -/
theorem named_owner : value (x ∘ F.ptr (oldEnd name)) = (F.sites (rows.site v)).val :=
  old_ptr rows ports F (Views.EndpointData.of_rep N F rows.site rows.edge ports rep) v r

omit [Fintype σ] in
include rep hin in
private theorem incoming_fit (u : N.Site) : incoming N u < 2^w := by
  have h : (state u).size < 2^w := (rep.stage u).symm.trans_lt (value_lt _)
  change (state u).work + (state u).incoming < 2^w at h
  rw [← hin u]; omega

include rep fit in
private theorem physical_read :
    value (fun j => (CellAddressViews.frame F).eval x (.inl (oldEnd name),j)) =
      Placement.physicalStart N cell (cell v) rows.edge ports state here r := by
  cases r with
  | inl e =>
    obtain ⟨e,incident⟩ := e
    by_cases hs : N.src e = v
    · subst v
      change value (fun j => (CellAddressViews.frame F).eval x (.inl (Layer.edgeEnd (rows.edge e)
        (decide (N.src e = N.src e))),j)) = _
      rw [decide_eq_true (rfl : N.src e = N.src e)]
      exact CellAddressViews.source_value N cell aux rows.site rows.edge ports F rep fit e
    · have hd := incident.resolve_left hs
      subst v
      change value (fun j => (CellAddressViews.frame F).eval x (.inl (Layer.edgeEnd (rows.edge e)
        (decide (N.src e = N.dst e))),j)) = _
      rw [decide_eq_false hs]
      exact CellAddressViews.dest_value N cell aux rows.site rows.edge ports F rep fit e
  | inr p =>
    obtain ⟨p,rfl⟩ := p
    exact CellAddressViews.port_value N cell aux rows.site rows.edge ports F rep fit p

include rep fit hin hw in
/-- The six public scalar operands contain both genuine cell addresses and the entire width. -/
theorem operands :
    a .work = siteBase N cell (cell v) rows.site aux here ∧
    a .oldBase = (state v).work ∧
    a .clip = Placement.localStart N rows.edge ports v r ∧
    a .extent = 0 ∧
    a .newBase = Placement.physicalStart N cell (cell v) rows.edge ports state here r ∧
    a .width = Placement.width N v r := by
  have ptr := named_owner rows ports cell state F rep v r
  obtain ⟨workAt,virtual,zero,physical,width⟩ := other_reads F work occupied portUsed x name
  have data := Views.EndpointData.of_rep N F rows.site rows.edge ports rep
  have localFit := incoming_fit rows ports cell state F rep hin
  refine ⟨(stage_read F work occupied portUsed x name (rows.site v) ptr).trans
    (CellAddressViews.site_value N cell aux rows.site rows.edge ports F rep fit v),
    workAt.trans ((Layer.prefix_value F work x _ _ ptr).trans (hw v)),virtual.trans ?_,zero,
    physical.trans (physical_read rows ports cell state F rep fit v r),width.trans ?_⟩
  · cases r with
    | inl e => exact Views.incident_value N F rows.site rows.edge ports data localFit v e
    | inr p => exact Views.attached_value N F rows.site rows.edge ports data localFit v p
  · cases r with
    | inl e => exact rep.edge e.val
    | inr p => exact rep.port p.val

include rep fit hin hw in
/-- No address relocation remains when this serialized row is appended to its owning site. -/
theorem command_eq :
    Layer.command a = Placement.tie N cell (cell v) rows.site rows.edge ports state here r := by
  obtain ⟨base,workAt,localAt,zero,physical,width⟩ :=
    operands rows ports cell state F work occupied portUsed rep fit hin hw v r
  simp only [Layer.command,base,workAt,localAt,zero,physical,width,zero_add,← Nat.add_assoc,Placement.tie]

include rep fit hin hw in
/-- The end of each occupied word fits the corresponding field of the serialized command. -/
theorem address_room :
    a .work + (a .oldBase+a .clip) < 2^w ∧ a .extent+a .newBase < 2^w := by
  obtain ⟨base,workAt,localAt,zero,physical,_⟩ :=
    operands rows ports cell state F work occupied portUsed rep fit hin hw v r
  have staged := Placement.stagedStart_end_le N cell (cell v) rows.site rows.edge ports state here (hin v) r
  have real := Placement.physicalStart_end_le N cell (cell v) rows.edge ports state here r
  have endFit := fit (cell v)
  dsimp only at staged real
  rw [base,workAt,localAt,zero,physical,zero_add]; omega

/-- One uniform compiled frame before the actual terminal network, placement and work widths
are known. It emits the actual nine absolute words on every represented branch. -/
theorem emit (one : 1 < 2^w) :
    ∃ f : Frame σ (Row s.edges np × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))),
      f.size ≤ (inputs F work occupied portUsed).size + 1 + (2*s.edges+np)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (inputs F work occupied portUsed).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (inputs F work occupied portUsed).eval x (r,.inr (.inl j))) ∧
      ∀ (x : σ → Bool) {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
        (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site),
      Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x →
      (∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w) →
      (∀ v, (state v).incoming = incoming N v) →
      (∀ v, value (x ∘ work (rows.site v)) = (state v).work) →
      ∀ v (r : Placement.Row N v),
        List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (nameOld rows ports v r,.inr (.inr (i,j)))))) =
          marked (Placement.tie N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩ r) := by
  obtain ⟨f,cost,active,owner,fields⟩ := Layer.emit d w (inputs F work occupied portUsed)
  refine ⟨f,?_,active,owner,?_⟩
  · simpa only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,Nat.mul_comm s.edges 2] using cost
  · intro x D P inst bits N rows ports cell state rep fit hin hw v r
    have room := address_room rows ports cell state F work occupied portUsed rep fit hin hw v r
    have cmd := command_eq rows ports cell state F work occupied portUsed rep fit hin hw v r
    exact (fields x (nameOld rows ports v r) one room.1 room.2).trans (congrArg marked cmd)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalTieFrozen.lean
section

/-! # Complete final binding sections on the actual sparse site IDs

The final binding rectangle includes every true cable or port row, including width
zero. A batched key lookup translates the physical site's directory code to its
stable site ID. The fields already use the final owning cell's absolute addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical Shortening.PublicCapacity
open FrozenTape Subdivision VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : CellAddressCircuit.Fields s.sites s.edges np C d k w σ) (work : Fin s.sites → Fin w → σ)
variable (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool) (one : 1 < 2^w)

/-- The same stable rectangular row order used in the final native geometry template. -/
def tieSchema (m np w : ℕ) := NineWords.schema (staticRows m np) w

/-- The uniform numeric emitter of absolute binding records. -/
noncomputable def numeric :=
  Classical.choose (Layer.emit d w (inputs F work occupied portUsed))

local notation3 "f" => numeric F work occupied portUsed

/-- Wiring all numeric outputs into an immutable nine-field tape. -/
noncomputable def codeTape := NineWords.adapt (f)

/-- The ordinal site code fits the width already allocated for the injective public codebook. -/
def ordinalCode : Fin s.sites ↪ Fin (2^d) :=
  Fin.castLEEmb (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ F.sites.injective)

/-- Restore the actual sparse site ID in every active row, including IDs with leading zeros. -/
noncomputable def indexTape :=
  (FrozenTape.rekey F.sites (ordinalCode F)).subst (codeTape F work occupied portUsed)

private theorem numeric_flag (x : σ → Bool) (r : Row s.edges np) :
    (f).eval x (r,.inl ()) = true ↔ enabled F occupied portUsed x r = true := by
  rw [numeric,(Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.1 x r,input_flag]
  rcases r with ⟨i,side⟩ | p <;> simp [enabled]

private theorem numeric_owner (x : σ → Bool) (r : Row s.edges np) :
    value (fun j => (f).eval x (r,.inr (.inl j))) = FinalTies.owner F x r := by
  simp only [numeric,(Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.2.1]
  exact input_owner F work occupied portUsed x r

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {x : σ → Bool} (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun u => (state u).size)+suppliedSize N cell c < 2^w)
variable (size : ∀ v, (state v).incoming = incoming N v)
variable (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (live : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)
local notation3 "ties" => fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩

include one rep fit size hw used live in
/-- Physical key fields and nine numeric words realize all of the true final bindings,
in stable cable-then-port order. Every enabled row names an attained real site. -/
theorem codeTape_section :
    (tieSchema s.edges np w).Section ((codeTape F work occupied portUsed).eval x)
      ((rows.site.trans F.sites).trans Fin.valEmbedding) ties := by
  let key := fun v => (F.sites (rows.site v)).val
  have data := Views.EndpointData.of_rep N F rows.site rows.edge ports rep
  constructor
  · intro t _ alive
    simp only [codeTape,NineWords.adapt,Frame.select_eval,NineWords.pin] at alive
    obtain ⟨v,r,rfl⟩ := (enabled_iff F occupied portUsed rows ports data used live t).mp
      ((numeric_flag F work occupied portUsed x t).mp alive)
    refine ⟨v,?_⟩
    simp only [FrozenTape.owner,codeTape,NineWords.adapt,Frame.select_eval,NineWords.pin,numeric_owner]
    exact incidence_owner F rows ports data v r
  · intro v
    rw [tieSchema,codeTape,NineWords.atSite]
    let keep := fun r => (f).eval x (r,.inl ()) && decide
      (value (fun j => (f).eval x (r,.inr (.inl j))) = key v)
    have correct (r) : keep r = true ↔ ∃ a, Gates.nameOld rows ports v a = r := by
      simp only [keep,Bool.and_eq_true,decide_eq_true_eq,numeric_flag,numeric_owner]
      simpa only [atKey,Bool.and_eq_true,decide_eq_true_eq,key] using atKey_iff F occupied portUsed rows ports data used live v r
    change ((staticRows s.edges np).filter keep).map _ = _
    rw [selected_names rows ports v keep correct]
    simp only [Placement.ties,List.map_map]
    apply List.map_congr_left
    intro r _
    have room := address_room rows ports cell state F work occupied portUsed rep fit size hw v r
    have cmd := command_eq rows ports cell state F work occupied portUsed rep fit size hw v r
    exact ((Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.2.2
      x (Gates.nameOld rows ports v r) one room.1 room.2).trans (congrArg marked cmd)


include one rep fit size hw used live in
/-- The final template can read the complete owner and absolute-binding image directly
by the site's ordinary sparse ID, independently of its source codebook. -/
theorem indexTape_section :
    (tieSchema s.edges np w).Section ((indexTape F work occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding) ties := by
  let S := tieSchema s.edges np w
  let old := codeTape F work occupied portUsed
  have physical := codeTape_section F work occupied portUsed one N rows ports cell state rep fit size hw used live
  have prior : S.Block (old.eval x) (fun v => (F.sites (rows.site v)).val) (fun v => (ties v).map marked) := physical
  have transferred := prior.rekey S F.sites (ordinalCode F)
  let tr := FrozenTape.rekey (R:=Row s.edges np) (B:=Row s.edges np × Fin 9 × Fin w) F.sites (ordinalCode F)
  have ev : (tr.subst old).eval x = tr.eval (old.eval x) := funext fun i => Frame.subst_eval _ _ _ _
  change S.Section ((tr.subst old).eval x) _ _
  rw [ev]
  exact transferred

/-- The complete index tape charges only the physical tie encoder and one batched
lookup of the sparse original site IDs. -/
theorem indexTape_size :
    (indexTape F work occupied portUsed).size ≤
      (inputs F work occupied portUsed).size + 1 + (2*s.edges+np)*(4500*(w+1)^2) +
        FrozenTape.lookupCost s.sites (Fintype.card (Row s.edges np)) d d := by
  have emitCost := (Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).1
  have lookup := FrozenTape.rekey_size (R:=Row s.edges np) (B:=Row s.edges np × Fin 9 × Fin w) F.sites (ordinalCode F)
  simp only [indexTape,Frame.subst_size,codeTape,NineWords.adapt_size,numeric]
  exact Nat.add_le_add (by simpa only [Row,Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Nat.mul_comm s.edges 2] using emitCost) lookup

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalTieWork.lean
section

/-! # Reading final work prefixes from the returned geometry itself

The terminal geometry publishes each full staging extent. Subtracting its
site's true incoming width recovers the work prefix for final ties directly
on those output pins, including sites with an empty private or incoming part.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses Word Subdivision.Gates
open scoped Classical

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m np C d k w σ)

private noncomputable def workSource : Frame σ (Fin s × Bool × Fin w) :=
  (Views.frame F).withInput.select fun z =>
    if z.2.1 then .inr (.inr (.inr (2,z.1)),z.2.2) else .inl (F.auxWidth z.1 z.2.2)

/-- Recover all work widths from the full extents and virtual incidence markers on the same geometry. -/
theorem recover :
    ∃ f : Frame σ (Fin s × Fin w), f.size ≤ (Views.frame F).size+1+s*3*(100*(w+1)^2) ∧
      ∀ x i, value (fun j => f.eval x (i,j)) =
        value (x ∘ F.auxWidth i) - value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) := by
  let expr : WidthExpr Bool := .binary .sub (.field false) (.field true)
  obtain ⟨f,hs,he⟩ := WorkWords.exists_words (workSource F) id (fun _ => expr)
  refine ⟨f,?_,?_⟩
  · simpa [workSource,expr,WidthExpr.nodes] using hs
  · intro x i
    let a := fun t => value (fun j => (workSource F).eval x (i,t,j))
    have ha : a false = value (x ∘ F.auxWidth i) := by simp [a,workSource,Function.comp_def]
    have hb : a true = value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) := by simp [a,workSource]
    have fit : expr.Fits w a := ⟨value_lt _,value_lt _,(Nat.sub_le _ _).trans_lt (value_lt _)⟩
    have eval : expr.eval a = a false-a true := rfl
    exact (he x i fit).trans (eval.trans (congrArg₂ Nat.sub ha hb))

/-- Raw geometry pins retained beside the recovered site work words. -/
def retained : Fields s m np C d k w (σ ⊕ (Fin s × Fin w)) where
  sites := F.sites
  cells := F.cells
  owner u j := .inl (F.owner u j)
  ptr u j := .inl (F.ptr u j)
  edgeWidth u j := .inl (F.edgeWidth u j)
  auxWidth u j := .inl (F.auxWidth u j)
  portWidth u j := .inl (F.portWidth u j)

/-- The work-pin prefix leaves all geometry representations available in the same frame. -/
theorem retained_rep {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m)
    (ports : P ↪ Fin np) (f : Frame σ (Fin s × Fin w)) (x : σ → Bool)
    (rep : Represents N cell aux sites edges ports F x) :
    Represents N cell aux sites edges ports (retained F) (f.withInput.eval x) := by
  constructor
  all_goals first
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.owner
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.src
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.dst
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.attach
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.edge
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.stage
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.port
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.edgeHole
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.stageHole
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.portHole

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin np)
    {x : σ → Bool}

/-- On every represented final network the recovered prefix is the current program's exact work size. -/
theorem recover_value (rep : Represents N cell (fun u => (state u).size) sites edges ports F x)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (f : Frame σ (Fin s × Fin w)) (hf : ∀ i, value (fun j => f.eval x (i,j)) =
      value (x ∘ F.auxWidth i)-value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))) :
    WorkWords.Covers sites (fun u => (state u).work) f x := by
  have h := Views.EndpointData.of_rep N F sites edges ports rep
  have fit (v : N.Site) : incoming N v < 2^w := by
    rw [← hin v]
    exact (Nat.le_add_left (state v).incoming (state v).work).trans_lt
      ((rep.stage v).symm.trans_lt (value_lt _))
  constructor
  · intro v
    rw [hf,rep.stage,Views.input_size N F sites edges ports h fit,← hin v,Site.size,Nat.add_sub_cancel]
  · intro i hi
    rw [hf,rep.stageHole i hi,Nat.zero_sub]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionCompilerRows.lean
section

/-! # Compiler row bounds after physical cable subdivision

Retaining an old site adds only equality rows. Each newly born interior site
has one equality row and empty box storage. Hence subdividing the actual cables
preserves the two fixed template bounds independently of the hop count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse Shortening
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n)
    (portID : P ↪ Fin np) {K : Type*} [Field K] {k : ℕ} (e : PaidIdentity K D k)

/-- The original program keeps its one-copy tables and gains only bounded
equality rows when its physical incidence words move to the selected hops. -/
theorem originalProgram_compilerRows (v : N.Site) (s : Site) (h : s.CompilerRows e) :
    (originalProgram N routes v oldID newID portID s).CompilerRows e :=
  ⟨s.schema_retain h.1 _ _,s.rowBound_retain h.2.1 (by omega) _ _,h.2.2.retain _ _⟩

/-- A newly inserted relay has exactly one equality row, including on a
zero-width cable, and its one-copy table list is empty. -/
theorem relaySite_compilerRows (j : (a : N.Edge) × Fin (routes.interior a)) :
    (relaySite N routes newID portID j).CompilerRows e := by
  apply Site.CompilerRows.of_initial
  · intro r hr
    change r ∈ [relayRecord N routes newID portID j] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨trivial,trivial⟩
  · intro r hr
    change r ∈ [relayRecord N routes newID portID j] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact Nat.le_refl 9
  · intro fs hs
    exact False.elim (List.not_mem_nil hs)

/-- The actual subdivided program at every physical site satisfies the same
invariant as the program on the original cable network. -/
theorem subdividePrivatePrograms_compilerRows (prior : Site.Programs N)
    (h : ∀ v, (prior v).program.CompilerRows e) (z : (N.subdivide routes).Site) :
    (subdividePrivatePrograms N routes oldID newID portID prior z).program.CompilerRows e := by
  cases z with
  | inl v => exact originalProgram_compilerRows N routes oldID newID portID e v _ (h v)
  | inr j => exact relaySite_compilerRows N routes newID portID e j

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end
