-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.ShortenEpochSampleMean
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.ShortenPublicParallelNames
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
import OAI.Computability.BorderVNP.PackedGridRoutedUse
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection

-- OAI/Computability/BorderVNP/DiagonalScheduleWorkBudget.lean
section

/-! # Public, local and geometric work on one admissible range of processor sizes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit PackedHistoryCircuit.Normalized Packing TeamScales Filter
open VPVNP.VerifierNetwork Shortening.Adaptive
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- Combined Boolean-frame and public-profile pin budget at the actual rounded height. -/
def historyWorkAt (k b d Q : ℕ) (α τ growth A : ℝ) (n r : ℕ) : Prop :=
  let T := epochs τ n
  let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * TeamScales.width n α) * (logWidth r n : ℝ)^d
  ∀ (σ : Type) [Fintype σ] (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
    (step : Steps k (b*T) W G) (fs : Leaves k (Frame σ (W 0)) (b*T)) (L M U : ℕ),
    ((L+1 : ℕ) : ℝ) ≤ cap → (M : ℝ) ≤ cap → (U : ℝ) ≤ cap →
    everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) (b*T) fs →
    (∀ j (hj : j<b*T), (step j hj).size + (2*k+4) ≤ M) →
    (∀ j < b*T, Fintype.card (G j) ≤ U) →
    ((Q*(compile step (b*T) le_rfl fs).size + Fintype.card (Slot k G (b*T)) : ℕ) : ℝ) <
      r * (n : ℝ)^(92/100:ℝ)

/-- Per-cell caps after external sewing, with the pre-sewing record counts. -/
def sewnWorkAt (α τ C A : ℝ) (d n r : ℕ) : Prop :=
  ∀ pub expanded : ℕ,
    (pub : ℝ) ≤ A*C^(epochs τ n)*TeamScales.width n α →
    (expanded : ℝ) ≤ A*C^(epochs τ n)*TeamScales.width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d →
    5*TeamScales.width n α*pub ≤ TeamScales.width n (1/100) ∧ 7*expanded ≤ TeamScales.width n (1/5)

/-- The instruction count of the linked evaluator on the source number of teams. -/
def evaluatorWorkAt (a d copies : ℕ) (α τ A B : ℝ) (n r : ℕ) : Prop :=
  let R := teams α τ copies n
  ∀ N core publicSteps localSteps : ℕ,
    core ≤ 2048*(exterior (τ/5) r n+(R+1)^3+N+r+1) →
    (N:ℝ) ≤ A*RoutingISA.Evaluator.publicWork a α r n R →
    (publicSteps:ℝ) ≤ B*RoutingISA.Evaluator.publicWork a α r n R →
    (localSteps:ℝ) ≤ B*RoutingISA.Evaluator.localWork a d α (τ/5) r n R →
    core+publicSteps+localSteps ≤ ticks (τ/5) r n

/-- All three families of budgets hold for one admissible batch-size exponent,
which precedes the constants multiplying the measured costs. -/
structure WorkBudget {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (d Q : ℕ) (ω : ℝ) : Prop where
  history : ∀ A : ℝ, 0 ≤ A → AdmissibleRange ω
    (historyWorkAt S.fanIn S.rounds d Q s.α s.τ (epochGrowth S extra) A)
  sewn : ∀ A : ℝ, 0 ≤ A → AdmissibleRange ω (sewnWorkAt s.α s.τ (epochGrowth S extra) A d)
  evaluator : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    AdmissibleRange ω (evaluatorWorkAt a d (epochCopies S) s.α s.τ A B)

theorem WorkBudget.shrink {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra}
    {d Q : ℕ} {u v : ℝ} (budget : WorkBudget s d Q v) (le : u ≤ v) : WorkBudget s d Q u where
  history A ha := (budget.history A ha).shrink le
  sewn A ha := (budget.sewn A ha).shrink le
  evaluator A B ha hb := (budget.evaluator A B ha hb).shrink le

theorem exists_workBudget {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (ha : 1 ≤ a) (d Q : ℕ) : ∃ ω : ℝ, 0 < ω ∧ WorkBudget s d Q ω := by
  have α0 : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have αsmall := s.alpha_small
  have τsmall := s.tau_small
  have caps := epochGrowth_bounds S extra
  have hG : 1 ≤ (epochGrowth S extra : ℝ) := by exact_mod_cast caps.1
  have growth := s.rate (epochCopies_pos S) caps.2.1
  have hcopy : (s.τ : ℝ)*Real.logb 2 (epochCopies S) ≤ (s.α : ℝ) := by linarith
  obtain ⟨vh,hh,hist⟩ := eventually_compiled_history_92 S.rounds d Q αsmall τ0 τsmall
    S.positiveFanIn hcopy hG s.growth.le
  obtain ⟨vs,hs,sew⟩ := ExternalSew.eventually_sewn_resources αsmall τ0 τsmall
    (epochCopies_pos S) hcopy hG s.growth.le d
  obtain ⟨ve,he,exec⟩ := RoutingISA.Evaluator.eventually_eval_clock a d ha α0.le
    s.alpha_cube (by positivity : 0 < (s.τ : ℝ)/5) (by linarith : (s.τ : ℝ)/5 < 1/25)
  refine ⟨min vh (min vs ve), lt_min hh (lt_min hs he), ⟨?_,?_,?_⟩⟩
  · intro A hA
    exact (show AdmissibleRange vh _ from hist A hA).shrink (min_le_left ..)
  · intro A hA
    exact (show AdmissibleRange vs _ from sew A hA).shrink ((min_le_right ..).trans (min_le_left ..))
  · intro A B hA hB
    apply AdmissibleRange.shrink (v := ve) _ ((min_le_right ..).trans (min_le_right ..))
    filter_upwards [exec A B hA hB, eventually_many_teams α0 (s.τ:ℝ) (epochCopies_pos S) 1,
      eventually_ge_atTop 1] with n hn hR one
    intro r hr up N c pub loc hc hN hp hl
    exact hn r _ N c pub loc hr hR up (teams_le (epochCopies_pos S) one τ0.le hcopy) hc hN hp hl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankRoundSchema.lean
section

/-! # Local box references and selector widths throughout a physical round

Retaining a history adds only equalities. The origin and terminal use fixed
selector widths with the actual histogram alphabet. A new paid box references
its single local table at ordinal zero. These facts supply the preconditions of
the final merged directory and its private profile checker.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing Shortening Shortening.CombiningStep Shortening.StaticRows
  BankPacket BankJoint InheritedProfile
open scoped Classical
open private origin_blocks terminal_blocks from OAI.Computability.BorderVNP.ShortenPublicRelativeBatch

/-- Every stored reference names an existing site-local box, and every profile
has a selector width admitted by the private compiler. -/
def Site.Schema (s : Site) : Prop :=
  ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length ∧ r.ProfileWidthOK

private theorem refs_of_empty (boxes : List (List Factor)) (rs : List Record)
    (empty : Directory.resolvedRows boxes rs = []) (r : Record) (hr : r ∈ rs) :
    r.BoxRefFits boxes.length := by
  cases r with
  | box i b c st =>
    have hm : (⟨b,c,st,boxes.getD i []⟩ : BoxBlock) ∈ Directory.resolvedRows boxes rs :=
      List.mem_filterMap.mpr ⟨_,hr,rfl⟩
    rw [empty] at hm
    cases hm
  | _ => exact trivial

/-- The inherited cut list consists solely of equalities, so local references
and profile widths keep their certified bounds. -/
theorem Site.schema_retain (s : Site) (hs : s.Schema) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).Schema := by
  intro r hr
  rw [s.retain_rows,List.mem_append] at hr
  rcases hr with hr | hr
  · exact hs r hr
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨trivial,trivial⟩

/-- A public box prefix and an absolute bit base keep every stored row well
formed in the larger merged directory. -/
theorem Site.schema_placed (s : Site) (hs : s.Schema) (off base total : ℕ)
    (span : base+s.boxes.length ≤ total) (r : Record) (hr : r ∈ s.placedRows off base) :
    r.BoxRefFits total ∧ r.ProfileWidthOK := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hb,hw⟩ := hs t ht
  have h1 : (t.shift off).BoxRefFits s.boxes.length := by cases t <;> exact hb
  have h2 : (t.shift off).ProfileWidthOK := (t.profileWidthOK_shift off).mpr hw
  refine ⟨Record.rebaseBox_refFits _ h1 span,?_⟩
  cases t <;> exact h2

namespace PaidSite

/-- The born paid box points to its sole one-copy table. All its other rows are
physical wire ties, for every multiplicity, including zero. -/
theorem born_schema {n : ℕ} (w : Fin n → ℕ) (c input : ℕ) (starts : Fin n → ℕ) (f : Factor) :
    (born w c input starts f).Schema := by
  intro r hr
  change r ∈ (born w c input starts f).directory.records at hr
  rw [directory] at hr
  change r ∈ (Paid.rows w).map (RecordCode.read (PaidBinding.fields w c 0 0 (source w c starts))) at hr
  rw [Paid.read_rows,PaidBox.decode,List.map_append,List.mem_append] at hr
  rcases hr with hr | hr
  · rw [List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨trivial,trivial⟩
    · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hr
      subst r
      exact ⟨by change 0 < 1; decide,trivial⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨trivial,trivial⟩

end PaidSite

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- The actual successor programs of every old or new site have valid box
ordinals and profile widths whenever the inherited programs do. -/
theorem roundSites_schema (ho : ∀ v, (old v).Schema) (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).Schema := by
  change SiteShape e p S at v
  rcases v with oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (old oldV).schema_retain (ho _) _ _
  · let s := originSite e p bin perm positive first q a siteID edgeID portID
    let x := originWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID)
    have hr : s.rows = (origin m first).map (RecordCode.read x) := by
      simp [s,originSite,Site.rows,emitted,BankJoint.rows,x]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr] at h
    exact ⟨refs_of_empty [] _ (origin_blocks x first []) _ h,origin_read_widthOK m x first r h⟩
  · let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let x := terminalWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID) t
    let tail := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    have hr : s.rows = (terminal m).map (RecordCode.read x) ++ tail := by
      simp [s,terminalSite,Site.rows,emitted,BankJoint.rows,x,tail]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr,List.mem_append] at h
    rcases h with h | h
    · exact ⟨refs_of_empty [] _ (terminal_blocks x []) _ h,terminal_read_widthOK m x r h⟩
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      exact ⟨trivial,trivial⟩
  · exact PaidSite.born_schema _ _ _ _ _

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPrivateReplay.lean
section

/-! # Induction on the original private-program replay

The property at a node is checked on its true normalized semantic state and
its actual saved private tapes. The base hypotheses are imposed independently
on each original leaf. No second enumeration of profiles or states is used.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

variable (good : ∀ n (x : A n), Site.Programs (view n x).pack.layout → Prop)

/-- Restriction of the actual initial parallel bank to one group of its leaves,
including the physical incidence-width identification. -/
noncomputable def subInitial (n : ℕ) (a : Leaves k (A 0) (n+1))
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) (n+1) a).layout) (j : Fin k) :
    Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout :=
  let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
  fun v => (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))

/-- Base condition on the original leaves of the supplied parallel tape. -/
def LeavesWithin : (n : ℕ) → (a : Leaves k (A 0) n) →
    Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout → Prop
  | 0, a, initial => good 0 a (fun v => (initial v).castWidth (incoming_instances _ _))
  | n+1, a, initial => ∀ j, LeavesWithin n (a j) (subInitial (view := view) n a initial j)

set_option maxHeartbeats 1200000 in
/-- Induction through the literal existing replay. Each step uses the saved
programs of its selected children and its attained profile ordinal. -/
theorem replayPrivatePrograms_invariant
    (step : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout),
      (∀ j, good i.val (c j) (old j)) →
      good (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q old))
    (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (hleaf : LeavesWithin (view := view) good n a initial) (q : (F.system.histories n hn a).Index) :
    good n (RowTrace.state F.system n hn a q) (F.replayPrivatePrograms store rows number n hn a initial q) := by
  induction n with
  | zero => exact hleaf
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,hl⟩
    let c (j : Fin k) := RowTrace.state F.system n hl.le (a j) (q.1 j)
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n hl.le (a j)
      (subInitial (view := view) n a initial j) (q.1 j)
    apply step i c q.2 old
    intro j
    exact ih hl.le (a j) (subInitial (view := view) n a initial j) (hleaf j) (q.1 j)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankMergedLoad.lean
section

/-! # Final merged directory sizes from actual cumulative site loads

The final cell holds each site's persistent private tables and shifted records
once. Equalities bind current incident words to canonical cell cables and
external ports. These guards cost one fixed template per actual incident row.
The stored table and expanded traversal counts use the true merged ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening CellSparse CellAddresses InheritedBank Finset
open scoped Classical
open private equalityCosts from OAI.Computability.BorderVNP.PackedSewnFragmentPairGate

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (state : N.Site → Site)

/-- Cumulative static syntax and expanded work each fit their owning site's
appropriate singleton physical record count. -/
private theorem site_load_le (v : N.Site) :
    (state v).staticNodes ≤ localRecords N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
        (fun u => u = v) ∧
      (state v).expandedLoad ≤ localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
        (fun u => u = v) := by
  simp [localRecords,testedWidth,boxCost,recordCost]
  omega

private theorem ordered_sum_le (ex : Bool) (test : N.Site → Prop) (sites : List N.Site)
    (nodup : sites.Nodup) (owned : ∀ v ∈ sites, test v) (f : N.Site → ℕ) (C : ℕ)
    (each : ∀ v ∈ sites, f v ≤ C*localRecords N ex (fun v => (state v).staticNodes)
      (fun v => (state v).expandedLoad) (fun u => u = v)) :
    (sites.map f).sum ≤ C*localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) test := by
  let near := univ.filter test
  have eq : test = fun u => id u ∈ near := by funext u; apply propext; simp [near]
  rw [eq,localRecords_near N ex _ _ id near,mul_sum,← List.sum_toFinset _ nodup]
  apply (sum_le_sum (s := sites.toFinset) (fun v hv => each v (List.mem_toFinset.mp hv))).trans
  exact sum_le_sum_of_subset (fun v hv => by simpa [near] using owned v (List.mem_toFinset.mp hv))

/-- With the real site sizes as auxiliary widths, the complete guessed and
supplied cell bank fits in three times the physical expanded load. -/
theorem merged_bank_capacity {C : Type} (cell : N.Site → C) (c : C)
    (hin : ∀ v, (state v).incoming = incoming N v) :
    let aux := fun v => (state v).size
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c ≤
      3*localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun v => cell v = c) := by
  apply stagedCapacity_le N cell c _ _ _ 2
  intro v
  have he := (site_load_le N state v).2
  have hi := wireCapacity_le N id v (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
  change incoming N v ≤ _ at hi
  change (state v).work+(state v).incoming ≤ _
  rw [hin]
  have hw : (state v).work ≤ (state v).expandedLoad := Nat.le_add_right _ _
  have hs := Nat.add_le_add (hw.trans he) hi
  simpa only [two_mul,id_eq] using hs

variable (sites : List N.Site) (offset base : N.Site → ℕ) (bindRows : N.Site → List Record)

/-- Final assembled directory on the cell's actual stable site order. -/
def mergedSiteDirectory (reports : List (List ℕ)) : Directory :=
  Directory.mergeSites sites (fun v => (state v).boxes)
    (fun v => (state v).placedRows (offset v) (base v) ++ bindRows v) reports

/-- Exact resource inequalities for the installed cell directory. Each
final tie is charged to an actual distinct incident cable or external port;
zero-width rows still consume their public descriptor. -/
theorem merged_directory_load (reports : List (List ℕ)) (test : N.Site → Prop)
    (nodup : sites.Nodup) (owned : ∀ v ∈ sites, test v) (schema : ∀ v ∈ sites, (state v).Schema)
    (slot : ∀ v ∈ sites, ∀ i < (state v).boxes.length,
      (sites.flatMap fun u => (state u).boxes).getD (base v+i) [] = (state v).boxes.getD i [])
    (shape : ∀ v ∈ sites, ∀ r ∈ bindRows v, ∃ n w a b, r = .equal n w a b)
    (count : ∀ v ∈ sites, (bindRows v).length ≤ tieRows N (fun _ => True) v) :
    let dir := mergedSiteDirectory N state sites offset base bindRows reports
    let cost := fun ex => localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) test
    dir.recordMass ≤ 1026*cost false + 1 ∧ dir.boxMass ≤ cost false + 1 ∧
      Packet.storedMass dir ≤ cost false ∧ dir.visitCount ≤ cost true := by
  intro dir cost
  let pub := fun v => (state v).staticNodes
  let pay := fun v => (state v).expandedLoad
  let one (ex : Bool) (v : N.Site) := localRecords N ex pub pay (fun u => u = v)
  let tables := fun v => (state v).boxes
  let merged := sites.flatMap tables
  let rs := fun v => (state v).placedRows (offset v) (base v) ++ bindRows v
  let bs := fun v => Directory.resolvedRows merged (rs v)
  have single (v : N.Site) (hm : v ∈ sites) :
      Directory.recordNodes (rs v) ≤ 1026*one false v ∧ Directory.blockNodes (bs v) ≤ one false v ∧
      Directory.tableNodes (tables v) ≤ one false v ∧
      ((bs v).map fun b => b.copies*b.factors.length).sum ≤ one true v := by
    let s := state v
    have h := s.placed_metrics (offset v) (base v) merged (fun r hr => (schema v hm r hr).1) (slot v hm)
    dsimp only at h
    have noBox : Directory.resolvedRows merged (bindRows v) = [] := by
      apply Directory.resolvedRows_wires
      intro r hr id b c st
      obtain ⟨n,w,a,d,rfl⟩ := shape v hm r hr
      simp
    have bseq : bs v = Directory.resolvedRows merged (s.placedRows (offset v) (base v)) := by
      dsimp only [bs,rs]
      rw [Directory.resolvedRows_append,noBox,List.append_nil]
    have rowEq : Directory.recordNodes (rs v) = Directory.recordNodes s.rows + 1025*(bindRows v).length := by
      dsimp only [rs]
      rw [Directory.recordNodes_append,h.2.1,(equalityCosts _ (shape v hm)).2]
    have load : s.staticNodes ≤ one false v ∧ s.expandedLoad ≤ one true v := site_load_le N state v
    have hties : (bindRows v).length ≤ one false v := (count v hm).trans (tieRows_le N false pub pay _ v)
    have ht := Nat.mul_le_mul_left 1025 hties
    have subs : Directory.recordNodes s.rows ≤ s.staticNodes ∧ Directory.blockNodes s.directory.blocks ≤ s.staticNodes ∧
        Directory.tableNodes s.boxes ≤ s.staticNodes := by unfold Site.staticNodes; omega
    rw [bseq,rowEq,h.2.2.1,h.2.2.2]
    refine ⟨?_,subs.2.1.trans load.1,subs.2.2.trans load.1,(Nat.le_add_left _ _).trans load.2⟩
    have hr := subs.1.trans load.1
    omega
  have hpub (f : N.Site → ℕ) (h : ∀ v ∈ sites, f v ≤ one false v) : (sites.map f).sum ≤ cost false := by
    simpa using ordered_sum_le N state false test sites nodup owned f 1 (fun v hv => by simpa using h v hv)
  have hrows := ordered_sum_le N state false test sites nodup owned (fun v => Directory.recordNodes (rs v)) 1026
    (fun v hv => (single v hv).1)
  have hblocks := hpub _ (fun v hv => (single v hv).2.1)
  have htables := hpub _ (fun v hv => (single v hv).2.2.1)
  have hvis : (sites.map (fun v => ((bs v).map fun b => b.copies*b.factors.length).sum)).sum ≤ cost true := by
    simpa using ordered_sum_le N state true test sites nodup owned _ 1 (fun v hv => by
      simpa only [one_mul] using (single v hv).2.2.2)
  exact ⟨(Directory.mergeSites_recordMass sites tables rs reports).le.trans (Nat.add_le_add_right hrows _),
    (Directory.mergeSites_boxMass sites tables rs reports).le.trans (Nat.add_le_add_right hblocks _),
    (Directory.mergeSites_storedMass sites tables rs reports).le.trans htables,
    (Directory.mergeSites_visitCount sites tables rs reports).le.trans hvis⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkCapacity.lean
section

/-! # Source record caps for the computed permanent work and extent words

The individual extent contains the work and one physical incidence area.
The merged cell additionally contains its canonical private and exterior
wires. Both fit the actual selected tile cap by fixed constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round Cover PackedHistoryCircuit.Normalized CellAddresses InheritedBank

open private localRecords_mono from OAI.Computability.BorderVNP.ShortenEpochSampleMean
open scoped Classical

variable {D : ℕ} {P : Type} {T : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (state : N.Site → Site) (owner : N.Site → T) (bound : ℕ)

/-- The physical expanded-record budget pays for each work prefix and each
incidence bit at its owning tile. -/
theorem size_le_cap (hin : ∀ v, (state v).incoming = incoming N v)
    (cap : ∀ t, localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => owner v = t) ≤ bound) (v : N.Site) : (state v).size ≤ 2*bound := by
  let one := localRecords N true (fun u => (state u).staticNodes) (fun u => (state u).expandedLoad) (fun u => u=v)
  have h1 : (state v).work ≤ one := (Nat.le_add_right _ _).trans (site_load_le N state v).2
  have h2 : (state v).incoming ≤ one := (hin v).le.trans
    (wireCapacity_le N id v (fun u => (state u).staticNodes) (fun u => (state u).expandedLoad))
  have hb : one ≤ bound := (localRecords_mono N true _ _ (fun u hu => congrArg owner (show u = v from hu))).trans
    (cap (owner v))
  exact (Nat.add_le_add (h1.trans hb) (h2.trans hb)).trans_eq (two_mul bound).symm

/-- The real merged cell directory with exactly the computed widths fits the
word addressing budget whenever three times the owning record cap fits. -/
theorem cell_room {C : Type} (cell : N.Site → C) (hin : ∀ v, (state v).incoming = incoming N v)
    (cap : ∀ c, localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c) ≤ bound) {w : ℕ} (fit : 3*bound < 2^w) (c : C) :
    guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w :=
  (merged_bank_capacity N state cell c hin).trans_lt ((Nat.mul_le_mul_left 3 (cap c)).trans_lt fit)

variable {K : Type*} {I : Type} [Fintype I] {lev w : ℕ} (p : PlacedPack D P bits K I lev)

/-- A true cumulative cap on the selected placed pack supplies the exact
word-fit hypothesis of the work circuit. -/
theorem size_lt_of_within (site : p.pack.layout.Site → Site)
    (hin : ∀ v, (site v).incoming = incoming p.pack.layout v)
    (h : RecordsWithin p ⟨fun v => (site v).staticNodes,fun v => (site v).expandedLoad⟩ true bound)
    (room : 2*bound < 2^w) (v : p.pack.layout.Site) : (site v).size < 2^w := by
  apply (size_le_cap p.pack.layout site (fun v => productAddress lev (p.site v)) bound hin _ v).trans_lt room
  intro t
  exact (Nat.le_add_left _ 1).trans (h t)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankSortedCell.lean
section

/-! # The sorted physical cell directory with all final incidence ties

Empty public site slots contribute no records or boxes. The sorted owner
table fixes every site's merged private box prefix, while the canonical cell
slab pass fixes the absolute bit offsets. Their actual binding rows give the
static and expanded estimates for the installed directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse InheritedBank CellAddresses BankBoxOrdinal
open scoped Classical

variable {V : Type} {s : ℕ} (row : V ↪ Fin s) (owner : Fin s → ℕ)

/-- Live site rows in increasing public ID order within the chosen cell. -/
noncomputable def sites (c : ℕ) : List V :=
  ((List.finRange s).filter fun i => owner i = c).filterMap (Function.partialInv row)

/-- Padded physical slot view: a live row contains its site's fragment, and an
unused row contributes no entries. -/
noncomputable def slots {α : Type*} (data : V → List α) (i : Fin s) := (Function.partialInv row i).elim [] data

private theorem slot_live {α : Type*} (data : V → List α) (v : V) : slots row data (row v) = data v := by
  rw [slots,Function.partialInv_left row.injective]
  rfl

/-- Sorting the padded physical slots gives precisely the fragments of the
occupied sites selected at this cell. -/
theorem sorted_fragments {α : Type*} (data : V → List α) (c : ℕ) :
    table owner (slots row data) c = (sites row owner c).flatMap data := by
  rw [table_eq_filtered,sites]
  generalize (List.finRange s).filter (fun i => decide (owner i = c)) = is
  induction is with
  | nil => rfl
  | cons i is ih => cases he : Function.partialInv row i <;> simp [slots,he] at ih ⊢ <;> exact ih

/-- Filtering the public ID order visits each occupied site at most once. -/
theorem sites_nodup (c : ℕ) : (sites row owner c).Nodup := by
  apply List.Nodup.filterMap _ ((List.nodup_finRange _).filter _)
  intro i j v hi hj
  have h1 : row v = i := (row.injective.isPartialInv v i).mp hi
  have h2 : row v = j := (row.injective.isPartialInv v j).mp hj
  exact h1.symm.trans h2

/-- The public site owner of every live selected row is the chosen cell. -/
theorem site_owner {c : ℕ} {v : V} (h : v ∈ sites row owner c) : owner (row v) = c := by
  obtain ⟨i,hi,hv⟩ := List.mem_filterMap.mp h
  have hv' := (row.injective.isPartialInv v i).mp hv
  rw [hv']
  exact of_decide_eq_true (List.mem_filter.mp hi).2

/-- Stable public merged ordinal of the site's first private box. -/
noncomputable def firstBox (state : V → Site) (v : V) :=
  base owner (fun i => (slots row (fun u => (state u).boxes) i).length) (row v)

/-- The actual segmented public owner/count scan emits this occupied site's first
box ordinal for every input that carries the physical sorted-table columns. -/
theorem firstBox_frame {k w : ℕ} (state : V → Site) (x : Input s k w → Bool)
    (ho : ∀ i, ownerWord x i = owner i)
    (hc : ∀ i, countWord x i = (slots row (fun u => (state u).boxes) i).length)
    (room : ∀ c, (table owner (slots row fun u => (state u).boxes) c).length < 2^w) (v : V) :
    ParseBatchSort.value (fun j => (frame s k w).eval x (row v,j)) = firstBox row owner state v := by
  have fits (c : ℕ) : (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w := by
    simpa only [ho,hc,table_length] using room c
  rw [frame_value x fits,funext ho,funext hc]
  rfl

/-- The actual sorted directory resolves the stable prefix to the original
one-copy box, independent of the site's physical location or row count. -/
theorem box_get (state : V → Site) {c : ℕ} {v : V} (hv : v ∈ sites row owner c)
    (i : ℕ) (hi : i < (state v).boxes.length) :
    ((sites row owner c).flatMap fun u => (state u).boxes).getD (firstBox row owner state v+i) [] =
      (state v).boxes.getD i [] := by
  let bs := slots row (fun u => (state u).boxes)
  have live : bs (row v) = (state v).boxes := slot_live row _ v
  let j : Fin (bs (row v)).length := ⟨i,live ▸ hi⟩
  have h := table_get owner bs (row v) j
  rw [site_owner row owner hv,sorted_fragments] at h
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem _ _ hi]
  change ((sites row owner c).flatMap fun u => (state u).boxes)[firstBox row owner state v+i]?.getD [] = _
  have he : ((sites row owner c).flatMap fun u => (state u).boxes)[firstBox row owner state v+i]? =
      some ((bs (row v)).get j) := h
  rw [he]
  change (bs (row v))[i]'j.isLt = _
  simp only [live]

variable {D n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (state : N.Site → Site)

private noncomputable abbrev off (v : N.Site) :=
  siteBase N cell (cell v) siteID (fun u => (state u).size) ⟨v,rfl⟩

/-- Final owner-local binding rows for a live site, in the real cable and port ID order. -/
noncomputable def binding (v : N.Site) :=
  Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩

/-- Fully merged sparse directory built from the actual physical site's
stable prefixes, translated records and canonical incident-word bindings. -/
noncomputable def directory (c : ℕ) (reports : List (List ℕ)) : Directory :=
  mergedSiteDirectory N state (sites siteID owner c) (off N cell siteID state)
    (firstBox siteID owner state) (binding N cell siteID edgeID portID state) reports

/-- The exact private table of the final packet is the stable owner table
computed from the padded site rows. -/
theorem directory_boxes (c : ℕ) (reports : List (List ℕ)) :
    (directory owner N cell siteID edgeID portID state c reports).boxes =
      table owner (slots siteID fun u => (state u).boxes) c :=
  (sorted_fragments siteID owner _ c).symm

/-- The final packet's records have the actual padded public row order. -/
theorem directory_rows (c : ℕ) (reports : List (List ℕ)) :
    (directory owner N cell siteID edgeID portID state c reports).records =
      table owner (slots siteID fun v => (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++
        binding N cell siteID edgeID portID state v) c :=
  (sorted_fragments siteID owner _ c).symm

/-- Actual load of the final packet. The prefix lookup and the binding count
premises are discharged by the verified sorted and physical cable layouts. -/
theorem directory_load (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v) = cell v)
    (schema : ∀ v, (state v).Schema) :
    let dir := directory owner N cell siteID edgeID portID state c reports
    let load := fun ex => localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c)
    dir.recordMass ≤ 1026*load false+1 ∧ dir.boxMass ≤ load false+1 ∧
      Packet.storedMass dir ≤ load false ∧ dir.visitCount ≤ load true := by
  apply merged_directory_load N state (sites siteID owner c) _ _ _ reports (fun v => cell v = c)
    (sites_nodup siteID owner c) (fun v hv => (ho v).symm.trans (site_owner siteID owner hv)) (fun v _ => schema v)
    (fun v hv i hi => box_get siteID owner state hv i hi)
  · intro v _ r hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,_,_,_,rfl⟩
  · intro v _
    rw [binding,Placement.length_ties,tieRows]
    let inc : Incident N v ≃ {z : N.Edge // True ∧ (N.src z = v ∨ N.dst z = v)} :=
      Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
    apply Nat.add_le_add_right
    convert! (Fintype.card_congr inc).le using 1
    congr! 2

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedProgramBoxRoster.lean
section

/-! # Public physical slot of each stored private factor

The rectangle for every seed is complete on every accepted histogram. Its
paid sites store one immutable template table even for multiplicity zero.
The old part of the rectangle keeps its original descriptors and its holes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel CellSparse
open scoped Classical

/-- Every retained program has precisely its birth site's one-copy factor tables. -/
theorem Site.Retention.boxes_eq {a s : Site} (h : a.Retention s) : s.boxes = a.boxes := by
  induction h <;> first | rfl | assumption

/-- All stages of this lineage refer to the same immutable factor bodies. -/
theorem Site.Lineage.boxes_eq_birth {w : ℕ} (s : Site.Lineage w) : s.program.boxes = s.birth.boxes :=
  s.retention.boxes_eq

namespace BoxRoster

/-- A fixed padded table specifies the real box bodies and fills every
unoccupied physical site with an empty list. -/
structure Realizes {X α : Type*} {s : ℕ} (row : X ↪ Fin s) (bodies : X → List α)
    (known : Fin s → List α) : Prop where
  live : ∀ v, known (row v) = bodies v
  hole : ∀ i, i ∉ Set.range row → known i = []

/-- Exact equality with the slot lookup used by the final sorted cell. -/
theorem Realizes.slots_eq {X : Type} {α : Type*} {s : ℕ} {row : X ↪ Fin s} {bodies : X → List α}
    {known : Fin s → List α} (h : Realizes row bodies known) (i : Fin s) :
    FinalCell.slots row bodies i = known i := by
  by_cases present : ∃ v, row v = i
  · obtain ⟨v,rfl⟩ := present
    rw [FinalCell.slots,Function.partialInv_left row.injective]
    exact (h.live v).symm
  · have hx : Function.partialInv row i = none := by
      cases he : Function.partialInv row i with
      | none => rfl
      | some v => exact (present ⟨v,(row.injective.isPartialInv v i).mp he⟩).elim
    rw [FinalCell.slots,hx,h.hole i present]
    rfl

/-- Reindex the padded public array along its scheduled capacity equality. -/
theorem Realizes.reindex {X α : Type*} {s t : ℕ} {a : X ↪ Fin s} {body : X → List α}
    {known : Fin s → List α} (h : Realizes a body known) (b : X ↪ Fin t) (f : Fin t ≃ Fin s)
    (eqn : ∀ v, f (b v) = a v) : Realizes b body (known ∘ f) := by
  constructor
  · intro v
    rw [Function.comp_apply,eqn,h.live]
  · intro r hr
    apply h.hole
    rintro ⟨v,hv⟩
    exact hr ⟨v,f.injective ((eqn v).trans hv)⟩

/-- Child-major rectangle of the previous public descriptors. -/
def parallel {α : Type*} {k s : ℕ} (known : Fin k → Fin s → List α) (r : Fin (k*s)) :=
  let z : Fin k × Fin s := finProdFinEquiv.symm r
  known z.1 z.2

/-- Each old slot stays live or empty at its exact parallel site index. -/
theorem Realizes.parallel {α : Type*} {k s : ℕ} {X : Fin k → Type*} {row : ∀ j, X j ↪ Fin s}
    {body : ∀ j, X j → List α} {known : Fin k → Fin s → List α} (h : ∀ j, Realizes (row j) (body j) (known j)) :
    Realizes (parallelName row) (fun v => body v.1 v.2) (BoxRoster.parallel known) := by
  constructor
  · rintro ⟨j,v⟩
    change (fun z : Fin k × Fin s => known z.1 z.2) (finProdFinEquiv.symm (finProdFinEquiv (j,row j v))) = _
    rw [Equiv.symm_apply_apply]
    exact (h j).live v
  · intro i absent
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    change (fun z : Fin k × Fin s => known z.1 z.2) (finProdFinEquiv.symm (finProdFinEquiv (j,r))) = []
    rw [Equiv.symm_apply_apply]
    apply (h j).hole
    rintro ⟨v,rfl⟩
    exact absent ⟨⟨j,v⟩,rfl⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- The body fixed by each publicly named template. Its paid entry uses the
actual crossing identity's coefficient dictionary, for all profile counts. -/
noncomputable def template : TemplateSite e → List (List Factor)
  | .inl _ | .inr (.inl _) => []
  | .inr (.inr ⟨a,v⟩) => [[PaidBox.tableFactor e number a v]]

/-- Static descriptor rectangle after a complete seed population is installed. -/
noncomputable def sewn {s n : ℕ} (known : Fin s → List (List Factor)) (i : Fin (siteCapacity e s n)) :=
  match (finSumFinEquiv.symm i : Fin s ⊕ Fin (n*Fintype.card (TemplateSite e))) with
  | .inl r => known r
  | .inr t => template e number ((Fintype.equivFin _).symm (finProdFinEquiv.symm t).2)

/-- The native site roster after the fixed sequence of inner rectangles. At
each combining step the same predecessor array appears once per physical child. -/
noncomputable def steps {b k : ℕ} {V : ℕ → ℕ} (seeds : Fin b → ℕ)
    (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (seeds i))
    (base : Fin (V 0) → List (List Factor)) : (j : ℕ) → Fin (V j) → List (List Factor)
  | 0 => base
  | j+1 => if h : j<b then fun r =>
      let ix : Fin b := ⟨j,h⟩
      sewn (s := k*V j) (n := seeds ix) e number
        (parallel (k := k) (s := V j) (fun _ => steps seeds rect base j)) (Fin.cast (rect ix) r)
    else fun _ => []

variable [NeZero D] {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) (names : A → ℕ) {s n ne np : ℕ}
    (oldSite : p.layout.Site ↪ Fin s) (seed : A ≃ Fin n) {ns : ℕ}
    (used : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edge : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- One actual physical combining step realizes the predetermined rectangle,
including all holes. No multiplicity or cable assignment enters its box roster. -/
theorem sewn_realizes (known : Fin s → List (List Factor)) (ho : Realizes oldSite (fun v => (old v).boxes) known) :
    let site := siteRows e p oldSite seed.toEmbedding
    Realizes site (fun v => (roundSites e p bin perm positive first q names number used edge port old cuts v).boxes)
      (sewn (n := n) e number known) := by
  intro site
  constructor
  · rintro (v|⟨a,t⟩)
    · have key : site (.inl v) = finSumFinEquiv (.inl (oldSite v)) := rfl
      simpa only [key,sewn,Equiv.symm_apply_apply,roundSites,Site.retain] using ho.live v
    · have key : site (.inr ⟨a,t⟩) = finSumFinEquiv (.inr (finProdFinEquiv (seed a,Fintype.equivFin _ t))) := rfl
      simp only [key,sewn,Equiv.symm_apply_apply]
      rcases t with ⟨⟩ | u | ⟨i,v⟩ <;> rfl
  · intro i hi
    obtain ⟨r,rfl⟩ := finSumFinEquiv.surjective i
    rcases r with r | z
    · rw [sewn,Equiv.symm_apply_apply]
      apply ho.hole
      rintro ⟨v,rfl⟩
      exact hi ⟨.inl v,rfl⟩
    · obtain ⟨⟨a,t⟩,rfl⟩ := finProdFinEquiv.surjective z
      obtain ⟨a,rfl⟩ := seed.surjective a
      obtain ⟨t,rfl⟩ := (Fintype.equivFin (TemplateSite e)).surjective t
      exact (hi ⟨.inr ⟨a,t⟩,rfl⟩).elim

end BoxRoster
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPublicCell.lean
section

/-! # Public geometry load of the true final sorted site packet

Only public row words, guards, and the references to one-copy boxes are
charged in this pass. A private bottom truth table can be large while its
box contributes a single public reference. The final incidence bindings
add one fixed public equality for each live incident word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse InheritedBank Finset
open scoped Classical
open private equalityCosts from OAI.Computability.BorderVNP.PackedSewnFragmentPairGate

open private recordWordLength guardShift from OAI.Computability.BorderVNP.PackedSewnFragmentPairGate

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
  (owner : Fin s → ℕ) (state : N.Site → Site)

/-- The public row and box-reference load used by the stable geometry frame. -/
noncomputable def publicLoad (c : ℕ) :=
  localRecords N false (fun v => (state v).publicNodes) (fun _ => 0) (fun v => cell v = c)

private noncomputable abbrev singleton (v : N.Site) :=
  localRecords N false (fun u => (state u).publicNodes) (fun _ => 0) (fun u => u = v)

private theorem group (c : ℕ) (ho : ∀ v, owner (siteID v) = cell v) (f : N.Site → ℕ) (C : ℕ)
    (one : ∀ v, f v ≤ C*singleton N state v) :
    ((sites siteID owner c).map f).sum ≤ C*publicLoad N cell state c := by
  let near := univ.filter fun v => cell v = c
  have h : (fun v => cell v = c) = (fun u => id u ∈ near) := by funext v; apply propext; simp [near]
  rw [publicLoad,h,localRecords_near,mul_sum,← List.sum_toFinset _ (sites_nodup siteID owner c)]
  apply (sum_le_sum (fun v _ => one v)).trans
  exact sum_le_sum_of_subset (fun v hv => by simpa [near] using (ho v).symm.trans (site_owner siteID owner (List.mem_toFinset.mp hv)))

private theorem site_le (v : N.Site) : (state v).publicNodes ≤ singleton N state v := by
  simp [singleton,localRecords,testedWidth,boxCost,recordCost]
  omega

/-- The public row-order cost of the final bindings uses the sparse structural
tile count, even if a previously supplied private factor table is much larger. -/
theorem binding_count_public (v : N.Site) :
    (binding N cell siteID edgeID portID state v).length ≤ singleton N state v := by
  rw [binding,Placement.length_ties]
  apply le_trans ?_ (tieRows_le N false (fun u => (state u).publicNodes) (fun _ => 0) (fun _ => True) v)
  unfold tieRows
  apply Nat.add_le_add_right
  let eq : Incident N v ≃ {z : N.Edge // True ∧ (N.src z = v ∨ N.dst z = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  convert! (Fintype.card_congr eq).le using 1
  congr! 2

/-- The actual final public wiring word sequence, its guard syntax, and all
stored-box *references* have linear size in the public-only physical load. -/
theorem directory_public_load (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v) = cell v) :
    let dir := directory owner N cell siteID edgeID portID state c reports
    let M := publicLoad N cell state c
    (Packet.fieldList Packet.record dir.records).length ≤ 10*M+1 ∧
      dir.recordMass ≤ 1026*M+1 ∧ dir.boxes.length ≤ M := by
  intro dir M
  let is := sites siteID owner c
  let extra := binding N cell siteID edgeID portID state
  let rs (v : N.Site) := (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++ extra v
  have each (v : N.Site) :
      ((rs v).flatMap Packet.record).length ≤ 10*singleton N state v ∧
      Directory.recordNodes (rs v) ≤ 1026*singleton N state v ∧ (state v).boxes.length ≤ singleton N state v := by
    let s := state v
    let placed := s.placedRows (off N cell siteID state v) (firstBox siteID owner state v)
    have words : (placed.flatMap Packet.record).length = (s.rows.flatMap Packet.record).length := by
      simp [placed,Site.placedRows,List.length_flatMap,Function.comp_def,recordWordLength]
    have guards : Directory.recordNodes placed = Directory.recordNodes s.rows := by
      simp only [placed,Site.placedRows,Directory.recordNodes,List.length_map,List.map_map,Function.comp_def,
        Record.rebaseBox_guardMassBound,guardShift]
    have h := equalityCosts (extra v) (by
      intro r hr; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr; exact ⟨_,_,_,_,rfl⟩)
    have links : (extra v).length ≤ singleton N state v := binding_count_public N cell siteID edgeID portID state v
    have ht := site_le N state v
    change (Packet.fieldList Packet.record s.rows).length + Directory.recordNodes s.rows + s.boxes.length ≤ _ at ht
    simp only [Packet.fieldList,List.length_cons] at ht
    change ((placed++extra v).flatMap Packet.record).length ≤ _ ∧ Directory.recordNodes (placed++extra v) ≤ _ ∧ s.boxes.length ≤ _
    rw [List.flatMap_append,List.length_append,words,h.1,Directory.recordNodes_append,guards,h.2]
    omega
  have words := group N cell siteID owner state c ho _ 10 (fun v => (each v).1)
  have guards := group N cell siteID owner state c ho _ 1026 (fun v => (each v).2.1)
  have boxes : (is.map (fun v => (state v).boxes.length)).sum ≤ M := by
    simpa only [one_mul] using group N cell siteID owner state c ho _ 1 (fun v => by simpa only [one_mul] using (each v).2.2)
  have records : dir.records = is.flatMap rs := rfl
  refine ⟨?_,(Directory.mergeSites_recordMass is _ rs reports).le.trans (Nat.add_le_add_right guards _),?_⟩
  · simp only [Packet.fieldList,List.length_cons,records,List.flatMap_assoc,List.length_flatMap]
    exact Nat.succ_le_succ (by simpa only [List.length_flatMap] using words)
  · change (is.flatMap fun v => (state v).boxes).length ≤ M
    exact (List.length_flatMap ..).le.trans boxes

/-- A site's marked geometry word tape occupies exactly its stored public
record word count, prior to final relocation. -/
theorem markedWords_le_public (s : Site) : s.markedWords.length ≤ s.publicNodes := by
  have h (r : Record) : (marked r).length = (Packet.record r).length := by
    have eq := congrArg List.length (marked_move 0 0 r)
    rw [List.length_map,recordWordLength] at eq
    exact eq
  have lengths : s.markedWords.length = (s.rows.flatMap Packet.record).length := by
    simp [Site.markedWords,List.length_flatMap,h]
  rw [lengths]
  have size := s.packetRows_le_publicNodes
  simp only [Packet.fieldList,List.length_cons] at size
  omega

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankCellStatic.lean
section

/-! # Static private-cell compiler premises for the actual sorted packet

The reports use the real little-endian count fields at the end of the
assignment. The record-count estimate counts one row per live incident
binding, independently of the number of generated guard nodes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse CellAddresses InheritedBank DiagonalTallyCellReports
open scoped Classical



variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
  (owner : Fin s → ℕ) (state : N.Site → Site)

private noncomputable abbrev load (c : ℕ) (ex : Bool) :=
  localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun v => cell v = c)

/-- A public row contributes one entry before the guard is expanded. All final
physical incidence ties together contribute at most one more local record
count, even in a cell containing self-loops or empty cables. -/
theorem record_count_le (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v) = cell v) :
    (directory owner N cell siteID edgeID portID state c reports).records.length ≤ 2*load N cell state c false := by
  let is := sites siteID owner c
  let rows (v : N.Site) := (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++
    binding N cell siteID edgeID portID state v
  change (is.flatMap rows).length ≤ _
  rw [List.length_flatMap]
  apply ordered_sum_le N state false (fun v => cell v = c) is (sites_nodup _ _ _) (fun v hv =>
    (ho v).symm.trans (site_owner siteID owner hv)) (fun v => (rows v).length) 2
  intro v _
  let one := localRecords N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun u => u = v)
  have h1 : (state v).rows.length ≤ one := by
    apply le_trans ?_ (site_load_le N state v).1
    unfold Site.staticNodes Directory.recordNodes
    omega
  have h2 := tieRows_le N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun _ => True) v
  let equiv : Incident N v ≃ {z : N.Edge // True ∧ (N.src z = v ∨ N.dst z = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  have cardEq : Fintype.card (Incident N v) + Fintype.card (Attached N v) = tieRows N (fun _ => True) v := by
    unfold tieRows
    apply congrArg₂ (· + ·) _ rfl
    convert! Fintype.card_congr equiv using 1
    congr! 2
  have ht : (binding N cell siteID edgeID portID state v).length ≤ one := by
    rw [binding,Placement.length_ties,cardEq]
    exact h2
  simp only [rows,List.length_append,Site.placedRows,List.length_map,two_mul]
  exact Nat.add_le_add h1 ht

/-- Report serialization contains exactly one fixed-width word per gadget. -/
theorem countFields_digits (base gadgets w : ℕ) :
    ((countFields base gadgets w).map List.length).sum = gadgets*w := by
  simp [countFields,List.map_ofFn,Function.comp_def]

/-- The actual compiler directory has its public, one-copy table, traversal
and list-length bounds at the paper's private-cell scales. -/
theorem compiler_static (c base gadgets digits M E : ℕ) (ho : ∀ v, owner (siteID v) = cell v)
    (schema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hw : digits ≤ M+1) :
    let dir := directory owner N cell siteID edgeID portID state c (countFields base gadgets digits)
    dir.StaticBounds 1026 M ∧ Packet.storedMass dir ≤ 1026*(M+1)^2 ∧
      dir.records.length ≤ 4*(M+E+1)^3 ∧ dir.reportedCounts.length ≤ 4*(M+E+1)^3 ∧ dir.visitCount ≤ M := by
  intro dir
  obtain ⟨rec,box,store,visit⟩ := directory_load owner N cell siteID edgeID portID state c _ ho schema
  have len := record_count_le N cell siteID edgeID portID owner state c (countFields base gadgets digits) ho
  have square : M+1 ≤ (M+1)^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right (M+1) (Nat.succ_pos M)
  have hs : M ≤ 1026*(M+1)^2 := (Nat.le_succ M).trans (square.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hc : M+1 ≤ (M+E+1)^3 :=
    (show M+1 ≤ M+E+1 by omega).trans (Nat.le_self_pow (by decide) (M+E+1))
  have hreport : dir.reportedCounts.length = gadgets := countFields_length _ _ _
  have hdigits : dir.reportWidth = gadgets*digits := countFields_digits _ _ _
  refine ⟨⟨?_,?_,?_,?_⟩,store.trans (hpub.trans hs),?_,?_,visit.trans hexp⟩
  · have h := Nat.mul_le_mul_left 1026 hpub
    have t := Nat.mul_le_mul_left 1026 square
    change dir.recordMass ≤ 1026*load N cell state c false+1 at rec
    omega
  · exact box.trans ((Nat.add_le_add_right hpub _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  · rw [hdigits]
    exact (Nat.mul_le_mul hg hw).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by decide))
  · exact hreport.le.trans (hg.trans (Nat.le_mul_of_pos_left _ (by decide)))
  · exact len.trans ((Nat.mul_le_mul_left 2 hpub).trans (Nat.mul_le_mul (by decide) ((Nat.le_succ M).trans hc)))
  · exact hreport.le.trans (hg.trans (hc.trans (Nat.le_mul_of_pos_left _ (by decide))))

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedParallelValue.lean
section

/-! # Parallel composition of persistent private site programs

Every site in the disjoint union executes its child's original private
program, including the observations of newly born paid entries. Its table
is the actual parallel tensor table, on every external and internal input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening PublicParallel Parallel

variable {copies D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Fin copies → Network D P bits)
    (rows : ∀ i, (N i).Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (N i).Site)

private abbrev union := Network.parallel N

private theorem wireOrdinal_eq (z : Incident (N i) v) (k : Fin ((N i).width z.val)) :
    sourceOrder (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (.inl ⟨incident N i v z,k⟩) =
    Fin.cast (incoming_eq N i v).symm (sourceOrder (N i) (rows i) portID v (.inl ⟨z,k⟩)) := by
  apply Fin.ext
  exact (wireOrdinal (union N) _ _ _ (incident N i v z) k).trans
    ((congrArg (· + k.val) (wireStart_eq N rows portID i v z)).trans (wireOrdinal (N i) _ _ _ z k).symm)

private theorem portOrdinal_eq (p : Attached (N i) v) (k : Fin (bits p.val)) :
    sourceOrder (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (.inr ⟨attached N i v p,k⟩) =
    Fin.cast (incoming_eq N i v).symm (sourceOrder (N i) (rows i) portID v (.inr ⟨p,k⟩)) := by
  apply Fin.ext
  exact (portOrdinal (union N) _ _ _ (attached N i v p) k).trans
    ((congrArg (· + k.val) (portStart_eq N rows portID i v p)).trans (portOrdinal (N i) _ _ _ p k).symm)

/-- At a copy-site, the disjoint union's incoming vector reads exactly the original child's rows. -/
theorem parallel_inputWords
    (z : ∀ c : Incident (union N) ⟨i,v⟩, Fin ((union N).width c.val) → Bool)
    (x : ∀ u : Attached (union N) ⟨i,v⟩, Fin (bits u.val.2) → Bool) (k : Fin (incoming (N i) v)) :
    inputWords (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ z x (Fin.cast (incoming_eq N i v).symm k) =
      inputWords (N i) (rows i) portID v (fun c => z (incident N i v c)) (fun u => x (attached N i v u)) k := by
  obtain ⟨t,rfl⟩ := (sourceOrder (N i) (rows i) portID v).surjective k
  rcases t with ⟨c,k⟩ | ⟨u,k⟩
  · rw [←wireOrdinal_eq]
    exact (inputWords_wire (union N) _ _ _ z x (incident N i v c) k).trans (inputWords_wire (N i) (rows i) portID v (fun t => z (incident N i v t)) (fun t => x (attached N i v t)) c k).symm
  · rw [←portOrdinal_eq]
    exact (inputWords_port (union N) _ _ _ z x (attached N i v u) k).trans (inputWords_port (N i) (rows i) portID v (fun t => z (incident N i v t)) (fun t => x (attached N i v t)) u k).symm

/-- The child state models its actual table in the parent parallel pack, for arbitrary observation weights. -/
theorem Site.Models.parallelPacks {R : Type*} [AddCommMonoid R] (p : Fin copies → Pack D P bits R)
    (rows : ∀ i, (p i).layout.Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (p i).layout.Site)
    (s : Site) (hsize : s.incoming = Inherited.incoming (p i).layout v) (weight : List (Bool × Option ℕ) → R)
    (models : s.Models (p i).layout (rows i) portID v hsize weight (p i).table) :
    let L := Packing.parallelPacks p
    s.Models L.layout (parallelName rows) (portRows copies portID) ⟨i,v⟩
      (hsize.trans (incoming_eq (fun j => (p j).layout) i v).symm) weight L.table := by
  dsimp only
  intro z x
  have hbits (k : Fin s.incoming) := parallel_inputWords (fun j => (p j).layout) rows portID i v z x (Fin.cast hsize k)
  exact (congrArg (s.value weight) (funext hbits)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnFieldLanes.lean
section

/-! # The actual input lanes of a retained site after exterior sewing

A host keeps its old internal cables. A formerly supplied scalar bit is
read either at its grouped free slot or at the physical interval cable
for the corresponding exterior pair. An unoccupied old slot reads zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical
open private localSlot from OAI.Computability.BorderVNP.DiagonalExternalSewVolume
open private fill from OAI.Computability.BorderVNP.PackedGridRoutedUse

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Free] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner

/-- A previously visible bit has become a grouped free lane or one endpoint of
a true external cable, possibly a loop at the same retained host. -/
def bundleLane (v : N.Site) :
    (t : Free ⊕ (Bool × (Σ c, Fin (cw c)))) → (FineView.layout N lane).attach (B.ports t) = v → InputLane out v
  | .inl f,h => .inr ⟨⟨(freeLane f).1,(aligned f).trans h⟩,(freeLane f).2⟩
  | .inr (false,⟨c,j⟩),h => .inl ⟨⟨.inr c,Or.inl ((B.atEnd c false j).symm.trans h)⟩,j⟩
  | .inr (true,⟨c,j⟩),h => .inl ⟨⟨.inr c,Or.inr ((B.atEnd c true j).symm.trans h)⟩,j⟩

local notation "slot" => bundleLane N lane B gw freeLane owner aligned

/-- Pull back each original incidence bit through the actual fine view,
exterior cable pairing, and grouping of the free literal and pin slots. -/
noncomputable def sewnLane (v : N.Site) : InputLane N v → Option (InputLane out v)
  | .inl ⟨e,j⟩ => some (.inl ⟨⟨.inl e.val,e.property⟩,j⟩)
  | .inr ⟨a,j⟩ =>
    if h : ∃ p, lane p = ⟨a.val,j⟩ then
      let p := h.choose
      have hp : (FineView.layout N lane).attach p = v :=
        (congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) h.choose_spec).trans a.property
      some (slot v (B.ports.symm p) ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply p)).trans hp))
    else none

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)

/-- Old and new physical site ordinals use their own current edge and port
directories. A missing fine lane has no new source ordinal. -/
noncomputable def sewnRead (v : N.Site) (i : Fin (incoming N v)) : Option (Fin (incoming out v)) :=
  Option.map (sourceOrder out edge port v)
    (sewnLane N lane B gw freeLane owner aligned v ((sourceOrder N oldEdge oldPort v).symm i))

local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

omit [Fintype Free] in
/-- All original incident fields are read at their true new source ordinals
when the exterior pairing and the free port groups supply the table input. -/
theorem sewnRead_table {K : Type*} (T : N.Tables K) (v : N.Site)
    (z : ∀ e : Incident out v, Fin ((out).width e.val) → Bool) (x : ∀ p : Attached out v, Fin (gw p.val) → Bool) :
    let oldZ := fun e : Incident N v => z ⟨.inl e.val,e.property⟩
    let free := fun f : Attached B.layout v => fun _ : Fin 1 => x ⟨(freeLane f.val).1,(aligned f.val).trans f.property⟩ (freeLane f.val).2
    let fine := fun p : Attached (FineView.layout N lane) v => localSlot B v z free (B.ports.symm p.val)
      ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply _)).trans p.property)
    let oldX := fun a : Attached N v => fun j : Fin (width a.val) => fill lane ⟨a.val,j⟩ fun p hp =>
      fine ⟨p,(congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) hp).trans a.property⟩ 0
    (∀ k, (read₀ v k).elim false (inputWords out edge port v z x) = inputWords N oldEdge oldPort v oldZ oldX k) ∧
      (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T)) v z x = T v oldZ oldX) := by
  intro oldZ free fine oldX
  refine ⟨?_,rfl⟩
  intro k
  obtain ⟨l,rfl⟩ := (sourceOrder N oldEdge oldPort v).surjective k
  rcases l with ⟨e,j⟩ | ⟨a,j⟩
  · simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,Option.map_some,Option.elim_some]
    exact (inputWords_wire out edge port v z x _ _).trans (inputWords_wire N oldEdge oldPort v oldZ oldX e j).symm
  · rw [inputWords_port N oldEdge oldPort v oldZ oldX a j]
    simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,oldX,fill]
    split
    · rename_i h
      let p := h.choose
      let hp : (FineView.layout N lane).attach p = v :=
        (congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) h.choose_spec).trans a.property
      have pull (t : Free ⊕ (Bool × (Σ c, Fin (cw c)))) (ht : (FineView.layout N lane).attach (B.ports t) = v) :
          inputWords out edge port v z x (sourceOrder out edge port v (slot v t ht)) = localSlot B v z free t ht 0 := by
        rcases t with f | ⟨side,c,j'⟩
        · exact inputWords_port out edge port v z x _ _
        · cases side <;> exact inputWords_wire out edge port v z x _ _
      exact pull (B.ports.symm p) ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply _)).trans hp)
    · rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnTileOrdinal.lean
section

/-! # The actual grouped field lane at a team, tile, and copy offset

An occupied field slot is read exactly at the grouped lane recorded by
the grid. The same statement detects every missing lane of the padded
last tile. All team and port coordinates use their genuine enumerations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical

variable {R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)

local notation "g" => blockWidth (r*n) V
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "teams" => teamBlocks groups copies count

/-- The inverse grouped lane lookup uses the same team and team-local
ordinal as the native physical tile run. -/
theorem groupedLane_iff (hg : 0 < g) (a : Fin groups × Fin V) (i : Fin copies) (j : Fin g)
    (p : PublicPort R r (G.program.length+t) link) :
    groupLane p = ⟨a,finProdFinEquiv (i,j)⟩ ↔
      p.1 = (teams).symm (a.1,i) ∧ (teamOrdinal p).val = a.2.val*g+j.val := by
  let u := teams p.1
  let slot := wiredLane G V hV p.2
  have physical : groupLane p = ⟨(u.1,slot.1),finProdFinEquiv (u.2,slot.2)⟩ := rfl
  have c := wiredLane_coordinates G hV p.2
  change slot.1.val = (teamOrdinal p).val/g ∧ slot.2.val = (teamOrdinal p).val%g at c
  constructor
  · intro eqn
    rw [physical] at eqn
    have hgroup := congrArg Sigma.fst eqn
    have hbit := finProdFinEquiv.injective (congrArg (fun k : Σ _ : Fin groups × Fin V, Fin (copies*g) => k.2) eqn)
    have team : u = (a.1,i) := Prod.ext (congrArg (fun z : Fin groups × Fin V => z.1) hgroup)
      (congrArg (fun z : Fin copies × Fin g => z.1) hbit)
    have tile : slot.1 = a.2 := congrArg Prod.snd hgroup
    have lane : slot.2 = j := congrArg Prod.snd hbit
    refine ⟨(teams).eq_symm_apply.mpr team,?_⟩
    calc
      (teamOrdinal p).val = (teamOrdinal p).val/g*g+(teamOrdinal p).val%g := (Nat.div_add_mod' ..).symm
      _ = a.2.val*g+j.val := by rw [← c.1,← c.2,tile,lane]
  · rintro ⟨ht,ho⟩
    have team : u = (a.1,i) := (teams).eq_symm_apply.mp ht
    have tile : slot.1 = a.2 := Fin.ext (c.1.trans ((Nat.div_eq_iff hg).mpr (by rw [ho]; have := j.isLt; omega)))
    have lane : slot.2 = j := Fin.ext (c.2.trans (by rw [ho]; simp [Nat.mod_eq_of_lt j.isLt]))
    rw [physical,team,tile,lane]

/-- The actual finite lookup classifies exactly the unique linked/free
slot that occupies a named old grouped incidence lane. -/
theorem lookup_grouped_iff (hg : 0 < g) (a : Fin groups × Fin V) (i : Fin copies) (j : Fin g)
    (s : TileRuns.Slot R r (G.program.length+t) link g) :
    TileRuns.lookup ((teams).symm (a.1,i)) a.2.val j = some s ↔
      groupLane (TileRuns.port R r (G.program.length+t) link g s) = ⟨a,finProdFinEquiv (i,j)⟩ :=
  (TileRuns.lookup_some ..).trans (groupedLane_iff G hV count hg a i j _).symm

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnTileSources.lean
section

/-! # Affine terminal reads on a genuine finite candidate's tile runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site) (a : Attached N v) (i : Fin copies)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "u" => Equiv.symm tm (Prod.fst (Subtype.val a),i)
local notation "slots" => TileRuns.Slot R r literalWidth link g

/-- A copy-local port lane as seen at the old site's actual physical ordinal. -/
noncomputable def copyRead (k : Fin g) : Option (Fin (incoming out v)) :=
  read₀ (ord (.inr ⟨a,finProdFinEquiv (i,k)⟩))

local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i

private theorem live (k : Fin g) (s : slots) (hs : TileRuns.lookup u a.val.2.val k = some s) :
    ∃ ht : (FineView.layout N groupLane).attach (h.bundle.ports s) = v,
      readAt k = some (sourceOrder out edge port v
        (bundleLane N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room) v s ht)) := by
  have lane : groupLane (h.bundle.ports s) = ⟨a.val,finProdFinEquiv (i,k)⟩ :=
    (lookup_grouped_iff G hV count hg a.val i k s).mp hs
  let ht := (congrArg (fun j : Σ _ : Fin groups × Fin V, Fin (copies*g) => N.attach j.1) lane).trans a.property
  refine ⟨ht,?_⟩
  have ex : ∃ p, groupLane p = ⟨a.val,finProdFinEquiv (i,k)⟩ := ⟨h.bundle.ports s,lane⟩
  have unique : ex.choose = h.bundle.ports s := (groupLane).injective (ex.choose_spec.trans lane.symm)
  simp only [copyRead,sewnRead,Equiv.symm_apply_apply,sewnLane,dite_eq_left ex,unique,Equiv.symm_apply_apply,
    Option.map_some]

/-- Unoccupied old lanes are precisely zero clamps. -/
theorem copyRead_zero (k : Fin g) (hs : TileRuns.lookup (r:=r) (w:=literalWidth) (link:=link) u a.val.2.val k = none) :
    readAt k = none := by
  have no : ¬ ∃ p, groupLane p = ⟨a.val,finProdFinEquiv (i,k)⟩ := by
    rintro ⟨p,hp⟩
    let s := (TileRuns.port R r literalWidth link g).symm p
    have eqn : TileRuns.lookup u a.val.2.val k = some s :=
      (lookup_grouped_iff G hV count hg a.val i k s).mpr (by simpa [s] using hp)
    simp [hs] at eqn
  simp [copyRead,sewnRead,sewnLane,no]

/-- A live free slot reads its old tile offset inside the actual named
free-port word of the retained host. -/
theorem copyRead_free (k : Fin g) (f : FreePort R r literalWidth) (hs : TileRuns.lookup (link:=link) u a.val.2.val k = some (.inl f)) :
    ∃ p : Attached out v, p.val = (u,a.val.2) ∧
      (readAt k).map Fin.val = some (portStart out edge port v p+k.val) := by
  obtain ⟨ht,yes⟩ := live G hV count N h hg oldEdge oldPort edge port v a i k (.inl f) hs
  let p : Attached out v := ⟨(free f).1,(h.groupAligned hg room f).trans ht⟩
  have coord := TileRuns.lookup_free_lane hg room u a.val.2 k f hs
  have lane : (free f).2 = k := congrArg (fun z : Σ _ : FreeBlock R V, Fin g => z.2) coord
  refine ⟨p,congrArg Sigma.fst coord,?_⟩
  rw [yes,Option.map_some]
  apply congrArg some
  exact (portOrdinal out edge port v p (free f).2).trans (congrArg (portStart out edge port v p+·) (congrArg Fin.val lane))

/-- A linked bit reads the given lane of its real interval cable, at the
physical named source or target incidence (including a shared loop). -/
theorem copyRead_cable (k : Fin g) (side : Bool) (c : Cables R r literalWidth link g) (j : Fin (cableWidth c))
    (hs : TileRuns.lookup u a.val.2.val k = some (.inr (side,⟨c,j⟩))) :
    ∃ e : Incident out v, e.val = .inr c ∧
      (readAt k).map Fin.val = some (wireStart out edge port v e+j.val) := by
  obtain ⟨ht,yes⟩ := live G hV count N h hg oldEdge oldPort edge port v a i k (.inr (side,⟨c,j⟩)) hs
  cases side
  · let e : Incident out v := ⟨.inr c,Or.inl ((h.bundle.atEnd c false j).symm.trans ht)⟩
    refine ⟨e,rfl,?_⟩
    rw [yes,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v e j)
  · let e : Incident out v := ⟨.inr c,Or.inr ((h.bundle.atEnd c true j).symm.trans ht)⟩
    refine ⟨e,rfl,?_⟩
    rw [yes,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v e j)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionStartupRate.lean
section

/-! # Word bounds for the physically allocated startup regions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.StartupArena

open Filter TeamScales

/-- At the manuscript widths the entire startup uses less than one processor-length
per processor and leaves another full such region below the word modulus. This estimate
is uniform even at the minimum logarithmic word width, with no restriction on the
number of processors. The second, wide boot copy may use one local block per processor. -/
theorem eventually_fits {ξ α : ℝ} (hx : 0 < ξ) (hxa : ξ ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r teams header copied w : ℕ),
      0 < r → 2 < teams → header ≤ r*TeamScales.link ξ teams n → copied ≤ r*block ξ n →
      logWidth r n ≤ w →
      let arena : StartupArena := ⟨teams,r,TeamScales.literal α n,TeamScales.link ξ teams n,header,copied⟩
      arena.next < r*n ∧ arena.next+r*n < 2^w := by
  have large := eventually_rpow_gap (by linarith : 1-ξ/3 < 1) 20
  filter_upwards [large,eventually_ge_atTop 226] with n room hn
  intro r teams header copied w hr three hc cp wide arena
  have input := input_fields_le (by omega : 1 ≤ n) hx.le hxa teams
  let H := block ξ n
  have small : 20*H ≤ n := by
    have floor : (H : ℝ) ≤ (n : ℝ)^(1-ξ/3) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    rw [Real.rpow_one] at room
    exact_mod_cast (show 20*(H:ℝ) ≤ (n:ℝ) by linarith)
  have nativeInput : r*(2*TeamScales.literal α n+(teams-1)*TeamScales.link ξ teams n) ≤ r*(3*H) := Nat.mul_le_mul_left _ input
  have pins : 2*(r*TeamScales.literal α n) ≤ r*(3*H) := by
    rw [←Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    omega
  have maxLink : TeamScales.link ξ teams n ≤ 3*H := (Nat.le_mul_of_pos_left _ (by omega : 0<teams-1)).trans (by omega)
  have hdr := hc.trans (Nat.mul_le_mul_left r maxLink)
  have blockRoom : 10*H+112 < n := by omega
  have per : r*(10*H+112) < r*n := Nat.mul_lt_mul_of_pos_left blockRoom hr
  have constant : 112 ≤ r*112 := Nat.le_mul_of_pos_left _ hr
  have start : arena.next < r*n := by
    rw [StartupArena.next_eq]
    change r*(2*TeamScales.literal α n+(teams-1)*TeamScales.link ξ teams n)+112+copied+header+2*(r*TeamScales.literal α n) < r*n
    change copied ≤ r*H at cp
    calc
      _ ≤ r*(3*H)+r*112+r*H+r*(3*H)+r*(3*H) := by omega
      _ = r*(10*H+112) := by ring
      _ < r*n := per
  have log : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  have fit : 2*n*r ≤ 2^w := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (log ▸ wide))
  exact ⟨start, (Nat.add_lt_add_right start (r*n)).trans_le (by rw [show r*n+r*n = 2*n*r by ring]; exact fit)⟩

end TeamContraction.ProcessorSlots.StartupArena

end BorderVNP
end Computability
end OAI

end
