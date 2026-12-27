-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellSparseExteriorUnique
import OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedInheritedWorkSave
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
import OAI.Computability.BorderVNP.PackedGridRoutedUse
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.PackedBottomGridBank
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation

-- OAI/Computability/BorderVNP/PackedFrozenHookTape.lean
section

/-! # Frozen-tape schema of the immutable terminal hooks

The fixed rectangle carries the true enable, stable owner, and all nine scalar
fields of the native equality row. Its two bit addresses are tagged for later
cell-local relocation. Grouping by a terminal recovers its saved hook rows in
public old-cable order, with no records for old sites, origins, or paid boxes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile InheritedHook BankSite BankJoint BankPacket CellSparse
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical FrozenTape
open scoped Classical

variable {D old w d : ℕ}

/-- The two base addresses, at ordinals three and six, move with their owning site. -/
def tags : List Kind := [.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

/-- Frozen payload pin indexed by the reserved row, one of nine scalar fields, and its bit. -/
abbrev Data (old D w : ℕ) := Row old D × Fin 9 × Fin w

/-- The static hook rectangle as a persistent nine-scalar tape. -/
noncomputable def schema (old D w : ℕ) : FrozenTape.Schema (Row old D) (Data old D w) :=
  ⟨rows old D,fun _ => tags,fun _ => w,fun r i j => (r,i,j)⟩

variable {σ : Type*} [Fintype σ] (f : Frame σ (Row old D × Column d w))

/-- Reordering the already emitted pins into the owner's frozen-tape interface costs no gates. -/
noncomputable def asTape : Frame σ (FrozenTape.Pins (Row old D) (Data old D w) d) :=
  f.select fun
    | .inl (r,.inl u) => (r,.inl u)
    | .inl (r,.inr j) => (r,.inr (.inl j))
    | .inr (r,i,j) => (r,.inr (.inr (i,j)))

theorem asTape_size : (asTape f).size = f.size := rfl

/-- The freeze operation retains the actual native enable and every bit of its owner key. -/
theorem asTape_owner (x : σ → Bool) (r : Row old D) :
    (asTape f).eval x (.inl (r,.inl ())) = f.eval x (r,.inl ()) ∧
      owner ((asTape f).eval x) r = value (fun j => f.eval x (r,.inr (.inl j))) := by
  simp only [asTape,FrozenTape.owner,Frame.select_eval,and_self]

/-- The physical nine words of a live native equality decode into exactly the marked record. -/
theorem read_equal (x : σ → Bool) (r : Row old D) (n span : ℕ) (p q : Port)
    (hr : ∀ j : Fin 9,value (fun k => f.eval x (r,.inr (.inr (j,k)))) =
      (Packet.record (.equal n span p q))[j.val]?.getD 0) :
    (schema old D w).read ((asTape f).eval x) r = marked (.equal n span p q) := by
  have he : (schema old D w).read ((asTape f).eval x) r =
      List.ofFn (fun j : Fin 9 => (tags[j.val],value (fun k => f.eval x (r,.inr (.inr (j,k)))))) := by
    simp only [FrozenTape.Schema.read,schema,asTape,Frame.select_eval]
    rfl
  apply he.trans
  exact (congrArg (fun g : Fin 9 → ℕ => List.ofFn fun j : Fin 9 => (tags[j.val],g j)) (funext hr)).trans rfl

private theorem collect {T U : Type*} (l : List T) (p : T → Prop) [DecidablePred p] (g : T → U) :
    (l.filterMap fun r => if p r then some (g r) else none) = (l.filter fun r => decide (p r)).map g := by
  induction l with
  | nil => rfl
  | cons r l ih => by_cases h : p r <;> simp [h,ih]

variable [NeZero D] {m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n sites np C h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G e p bin perm positive first q).Site → Fin C) (aux : (G e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
local notation3 "prog" => native e seed F counts cut occupied
local notation3 "tape" => asTape prog
variable {x : σ → Bool} (rep : Represents (G e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
    (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (mask : ∀ k, x (occupied k) = true ↔ k ∈ Set.range (outputRows e p bin perm positive first q oldEdge seed))

include rep mask in
omit [Fintype P] in
/-- Every enabled frozen hook belongs to an attained terminal site and therefore
has a true stable owner for all later rekeying steps. -/
theorem attained (r : Row old D) (active : (tape).eval x (.inl (r,.inl ())) = true) :
    ∃ (a : S) (t : Fin D × Bool), owner ((tape).eval x) r = (terminalIndex e seed F (a,t)).val := by
  rw [(asTape_owner prog x r).1] at active
  rw [native_enabled,mask] at active
  obtain ⟨z,hz,hsel⟩ := (bandCandidate_mem_iff e p bin perm oldEdge seed (if r.2.2 then 0 else 1)
    r.1 (some (r.2.1,true))).mp active
  have hk : (if r.2.2 then (0 : Fin 3) else 1).val < 2 := by cases r.2.2 <;> decide
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (((selected_iff (m := m) p bin perm z
    (some (r.2.1,true))).mp (hsel.mpr hk)).1)
  let a := (perm r.2.1).symm s
  have hbin : bin z = some (perm r.2.1 a) := by rw [Equiv.apply_symm_apply]; exact hs
  let z' : {z : p.layout.Edge // bin z = some (perm r.2.1 a)} := ⟨z,hbin⟩
  let t := (r.2.1,if r.2.2 then positive z else !(positive z))
  have h := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a r.2.1 z' r.2.2).1
  have hrow : (oldEdge z'.val,r.2.1,r.2.2) = r := Prod.ext hz rfl
  rw [hrow] at h
  have ho := (exists_frame e seed F counts cut occupied).choose_spec.2 x r
  exact ⟨a,t,(asTape_owner prog x r).2.trans ((congrArg value (funext ho.2.1)).trans h)⟩

include rep mask in
omit [Fintype P] in
/-- A stable owner outside the actual terminal rectangle collects no hook records. -/
theorem outside (key : ℕ) (hk : ∀ a t,(terminalIndex e seed F (a,t)).val ≠ key) :
    (schema old D w).atSite ((tape).eval x) key = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro r _
  by_cases active : (tape).eval x (.inl (r,.inl ())) = true
  · obtain ⟨a,t,he⟩ := attained e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
      rep mask r active
    simp [active,he,hk]
  · simp [active]

include rep mask in
omit [Fintype P] in
/-- Each enabled owner word names a genuine site of the physical successor. -/
theorem owners (r : Row old D) (active : (tape).eval x (.inl (r,.inl ())) = true) :
    ∃ v : (G₀).Site, owner ((tape).eval x) r = (F.sites (sID v)).val := by
  obtain ⟨a,t,he⟩ := attained e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
    rep mask r active
  exact ⟨seedSite e p bin perm positive first q a (.inr (.inl t)),he⟩

include rep mask in
omit [Fintype P] in
/-- An old site, an inserted origin, or a paid site has an empty hook tape. -/
theorem at_other (v : (G₀).Site) (hv : ∀ a t,v ≠ seedSite e p bin perm positive first q a (.inr (.inl t))) :
    (schema old D w).atSite ((tape).eval x) (F.sites (sID v)).val = [] := by
  apply outside e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux rep mask
  intro a t h
  apply hv a t
  exact (sID).injective (F.sites.injective (Fin.ext h.symm))

include rep mask in
/-- Extracting an attained terminal by its true stable owner recovers its complete
marked hook block. The sparse-order premise holds on every saved dense layout by
`InheritedHook.eligible_sparse_order`. -/
theorem at_terminal (room : ∀ v,incoming G₀ v < 2^w) (names : S → ℕ) (a : S) (t : Fin D × Bool)
    (order : (eligible p bin perm a t.1).Pairwise (fun u v => oldEdge u.val < oldEdge v.val))
    (hone : 1 < 2^w) (hcount : value (fun k => counts.eval x (a,none,k)) = blocks p.layout bin perm m a)
    (hcut : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)}, ∀ col,
      value (fun k => cut.eval x ((oldEdge z.val,some (t.1,true)),col,k)) =
        CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (t.1,true))) col)
    (fit : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks p.layout bin perm m a +
        incoming G₀ ((G₀).dst (seedHook e p bin perm a t.1 z (decide (positive z.val = t.2)))) +
        count p.layout bin (perm t.1 a) < 2^w) :
    (schema old D w).atSite ((tape).eval x) (terminalIndex e seed F (a,t)).val =
      (InheritedProfile.hookRows e p bin perm positive first q a sID eID portID names t).map marked := by
  let Z := {z : p.layout.Edge // bin z = some (perm t.1 a)}
  let atSlot : Z ↪ Fin old := (Function.Embedding.subtype _).trans oldEdge
  let src (z : Z) := decide (positive z.val = t.2)
  let test (r : Row old D) := (tape).eval x (.inl (r,.inl ())) = true ∧
    owner ((tape).eval x) r = (terminalIndex e seed F (a,t)).val
  let read := (schema old D w).read ((tape).eval x)
  have hp (r : Row old D) : decide (test r) = true ↔ ∃ z ∈ eligible p bin perm a t.1, r = (atSlot z,t.1,src z) := by
    rw [decide_eq_true_eq]
    have hh := terminal_rows e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
      rep mask a t r
    unfold test
    rw [(asTape_owner prog x r).1,(asTape_owner prog x r).2]
    apply hh.trans
    exact ⟨fun ⟨z,hz⟩ => ⟨z,by simp [eligible],hz⟩,fun ⟨z,_,hz⟩ => ⟨z,hz⟩⟩
  have hf := filtered (eligible p bin perm a t.1) atSlot t.1 src (fun r => decide (test r)) hp order
  change ((rows old D).filterMap (fun r => if test r then some (read r) else none)) = _
  refine (collect (rows old D) test read).trans ((congrArg (List.map read) hf).trans ?_)
  unfold InheritedProfile.hookRows
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro z _
  have hr := (native_live e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux rep room
    names a t.1 z (src z) hcount (hcut z) hone (fit z)).2
  exact read_equal prog x (atSlot z,t.1,src z) _ _ _ _ hr

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTrackedSubdivisionRead.lean
section

/-! # Reading the retained power bit at its actual subdivision endpoint -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Packing.Inherited PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube
open private sameStorage from OAI.Computability.BorderVNP.CellPrivateProcedure
attribute [local instance] portFintype
set_option maxHeartbeats 1300000

variable {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N : Network D P bits}

/-- Read the first hop at the retained source, including loops, and the final hop
at the retained destination. Other edges do not enter the specified local table. -/
noncomputable def PowerInput.beforeSubdivision (route : Network.WireRoutes N) (v : N.Site)
    (x : PowerInput (N.subdivide route)) : PowerInput N :=
  ⟨fun e => if N.src e = v then x.edges ⟨e,0⟩ else x.edges ⟨e,Fin.last _⟩,x.ports⟩

/-- Subdivision reads the actual endpoint bit on either outcome of the chosen power slot. -/
theorem Tracked.subdivide_power_read (t : Tracked Team Param Gadget exp N) (route : Network.WireRoutes N)
    (w : PowerSlot Team Param exp) (x : PowerInput (N.subdivide route)) :
    (t.subdivide route).powerRead w x = t.powerRead w (x.beforeSubdivision route (t.words.site w)) := by
  let v := t.words.site w
  let edge := fun u : Incident N v => (x.beforeSubdivision route v).edges u.val
  let chosen := t.words.selected v edge (fun p => x.ports p.val) w
  have yes (b : Bool) : decide ((if b then (1 : ℕ) else 0) ≠ 0) = b := by cases b <;> rfl
  change decide ((if t.words.selected v _ (fun p => x.ports p.val) w then (1 : ℕ) else 0) ≠ 0) = chosen
  rw [yes]
  apply congrArg (fun a => t.words.selected v a (fun p => x.ports p.val) w)
  funext u
  by_cases h : N.src u.val = t.words.site w <;> simp [edge,PowerInput.beforeSubdivision,v,h] <;> rfl

namespace EnrichedSiteReplay

universe u

variable {m d : ℕ} [NeZero D] {K : Type} [Field K] [Fintype P] {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u} {view : S.GeometricView d P bits A}
  {F : S.EnrichedProgram d view} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Undo the equality transports surrounding the actual installed subdivision
and read at the corresponding original input site. -/
noncomputable def installedPowerInput (i : Fin (S.fanIn^S.rounds)) (v : (input i).layout.Site)
    (x : PowerInput (view 0 (run.flat i)).pack.layout) : PowerInput (input i).layout :=
  let data := run.initialSites i
  let orig := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  orig.powerInput ((out.powerInput x).beforeSubdivision (data.routes.routes S.radius) (orig.site v))

theorem installed_power_read (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (w : PowerSlot Team Param exp) (x : PowerInput (view 0 (run.flat i)).pack.layout) :
    (installed run i t).powerRead w x = t.powerRead w (installedPowerInput run i (t.words.site w) x) := by
  let data := run.initialSites i
  let orig := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  let r := data.routes.routes S.radius
  exact (out.powerRead ((orig.tracked t).subdivide r) w x).trans
    (((orig.tracked t).subdivide_power_read r w (out.powerInput x)).trans (orig.powerRead t w _))

end EnrichedSiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOuterPowerRead.lean
section

/-! # Pointwise original power bits on the complete enriched outer history

The pullback follows the actual retained site in every selected histogram and
subdivision. Starting with arbitrary final endpoint words, the result specifies
the original leaf, private assignment, parameter and exponent bit read there.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity Diagonal.ExternalSew
open private move from OAI.Computability.BorderVNP.DiagonalExternalTileLookup
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The nested team digits selecting the child cable words at an outer level. -/
noncomputable local instance outerReadPowerTeams {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

section Step
variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (M : EnrichedOuter.Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

/-- Pull the words supplied to a final epoch owner back to its chosen child site. -/
noncomputable def emitPowerInput (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) : PowerInput (c w.1.1).val.pack.layout := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let ts := fun i => EnrichedSiteReplay.installed run i (tags i)
  let old := DenseReplay.flatPowerInput M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat ts q w x
  exact EnrichedSiteReplay.installedPowerInput run w.1.1 ((tags w.1.1).words.site (w.1.2,w.2)) old

theorem emit_power_read (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) :
    (emit M y hy pos c tags q).powerRead w x =
      (tags w.1.1).powerRead (w.1.2,w.2) (emitPowerInput y hy pos M c tags q w x) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let ts := fun i => EnrichedSiteReplay.installed run i (tags i)
  exact (DenseReplay.flat_power_read M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat ts q w x).trans
    (EnrichedSiteReplay.installed_power_read run w.1.1 (tags w.1.1) (w.1.2,w.2) _)

end Step

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : EnrichedOuter.Machine.{0,u} deep good V width)

/-- The same owner-word pullback on the branch index of the actual outer program. -/
noncomputable def advancePowerInput (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tags : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) :
    (q : (M.epoch n c).Index) → PowerInput ((M.epoch n c).term q).val.pack.layout → PowerInput (c w.1.1).val.pack.layout :=
  move (V := fun a : Admissible good (n+1) => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout)
    (dite_eq_left hn : M.epoch n c = _).symm (fun j => emitPowerInput y hy pos (M n hn) c tags j w)

theorem advance_power_read (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tags : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) (q : (M.epoch n c).Index)
    (x : PowerInput ((M.epoch n c).term q).val.pack.layout) :
    (advance M y hy pos n c tags q).powerRead w x =
      (tags w.1.1).powerRead (w.1.2,w.2) (advancePowerInput y hy pos M n hn c tags w q x) := by
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let env := fun a : Admissible good (n+1) => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j))
      (g : ∀ j, env (z'.term j)) (hf : ∀ j x', (f j).powerRead w x' = (tags w.1.1).powerRead (w.1.2,w.2) (g j x')) :
      ∀ j x', (move (V := state) he.symm f j).powerRead w x' =
        (tags w.1.1).powerRead (w.1.2,w.2) (move (V := env) he.symm g j x') := by
    subst z'
    exact hf
  unfold advance
  rw [dite_eq_left hn]
  exact carry (dite_eq_left hn) (emit (M n hn) y hy pos c tags) (fun j => emitPowerInput y hy pos (M n hn) c tags j w)
    (fun j => emit_power_read y hy pos (M n hn) c tags j w) q x

variable {Hidden : Type} (bottom : Admissible good 0) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

private abbrev layout (n : ℕ) (c : Admissible good n) := c.val.pack.layout

/-- Reassemble the original input words for the chosen site through all the actual
outer histograms, taking exactly its child at every branch. -/
noncomputable def historyPowerInput : (n : ℕ) → n ≤ T → (z : Fin ((fan S)^n) → Hidden) →
    (q : (packHistory bottom M.epoch n).Index) → PowerSlot (Port (fan S) Team n) Param exp →
      PowerInput ((packHistory bottom M.epoch n).term q).val.pack.layout → PowerInput bottom.val.pack.layout
  | 0, _, _, _, _, x => x
  | n+1, hn, z, q, w, x =>
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let sub := fun j : Fin (fan S) => fun i => z (copyIndex (fan S) n (j,i))
    let tag := fun j => Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n (sub j) (q.1 j)
    historyPowerInput n h.le (sub w.1.1) (q.1 w.1.1) (w.1.2,w.2) (advancePowerInput y hy pos M n h c tag w q.2 x)

/-- The terminal tracked read is the true original bit at the designated leaf and
inside batch, on the explicitly reassembled physical words for that retained site. -/
theorem terminal_power_read (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp) (x : PowerInput ((packHistory bottom M.epoch T).term q).val.pack.layout) :
    let idx := portEquiv (fan S) Team T w.1
    (terminal M y hy pos bottom base q z).powerRead w x =
      (base (z idx.1)).powerRead (idx.2,w.2) (historyPowerInput y hy pos M bottom base T le_rfl z q w x) := by
  have nested (n : ℕ) (hn : n≤T) (q' : (packHistory bottom M.epoch n).Index) (z' : Fin ((fan S)^n) → Hidden)
      (w' : PowerSlot (Port (fan S) Team n) Param exp) (x' : PowerInput ((packHistory bottom M.epoch n).term q').val.pack.layout) :
      let idx := portEquiv (fan S) Team n w'.1
      (Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n z' q').powerRead w' x' =
        (base (z' idx.1)).powerRead (idx.2,w'.2) (historyPowerInput y hy pos M bottom base n hn z' q' w' x') := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let h := Nat.lt_of_succ_le hn
      let H := packHistory bottom M.epoch n
      let c := fun j : Fin (fan S) => H.term (q'.1 j)
      let sub := fun j : Fin (fan S) => fun i => z' (copyIndex (fan S) n (j,i))
      let tag := fun j => Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n (sub j) (q'.1 j)
      exact (advance_power_read y hy pos M n h c tag w' q'.2 x').trans
        (ih h.le (q'.1 w'.1.1) (sub w'.1.1) (w'.1.2,w'.2) _)
  exact nested T le_rfl q z w x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSubdivisionBirthInputs.lean
section

/-! # Physical birth words on the installed endpoint subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening Diagonal.CellEntries Diagonal.ExternalSew PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity DirectoryCircuit Site.Programs
open private sameStorage from OAI.Computability.BorderVNP.CellPrivateProcedure
open scoped Classical

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (progs : Site.Programs N)

/-- The zero-level and parent port enumerations sort the same incoming fields. -/
theorem birthInput_instance {D ne np : ℕ} {P : Type} {bits : P → ℕ} (f g : Fintype P)
    (N : Network D P bits) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (progs : @Site.Programs D P f bits N) (v : N.Site) (x : PowerInput N) :
    @birthInput D ne np P g bits N edges ports v (@changePrivateInstance D P bits N f g progs v) x =
      @birthInput D ne np P f bits N edges ports v (progs v) x := by
  obtain rfl : g = f := Subsingleton.elim _ _
  rfl

/-- A saved layout equality transports the numerical input together with its checker. -/
theorem birthInput_same {Q : Network D P bits} {sh : Shape} (h : N = Q)
    (rows : Rows sh N) (v : N.Site) (x : PowerInput Q) :
    birthInput Q (RowTrace.sameRows h rows).edge ports ((Retains.ofEq h).site v)
      (samePrivatePrograms h progs _) x =
      birthInput N rows.edge ports v (progs v) ((sameStorage h).powerInput x) := by
  subst Q
  rfl

/-- Changing the ambient port capacity preserves the word when its occupied numeric names agree. -/
theorem birthInput_portNumbered {np' : ℕ} (ports' : P ↪ Fin np') (cap : np' = np)
    (names : ∀ a, (ports' a).val = (ports a).val) (v : N.Site) (x : PowerInput N) :
    birthInput N edges ports' v (progs v) x = birthInput N edges ports v (progs v) x := by
  subst np'
  obtain rfl : ports' = ports := DFunLike.ext _ _ fun a => Fin.ext (names a)
  rfl

/-- The ordered subdivision cuts deliver the actual first or last hop selected at
the retained endpoint, also when a cable loops back to the same original site. -/
theorem birthInput_subdivide {nc : ℕ} (route : N.WireRoutes) (next : (N.subdivide route).Edge ↪ Fin nc)
    (v : N.Site) (x : PowerInput (N.subdivide route)) :
    birthInput (N.subdivide route) next ports (.inl v)
      (Subdivision.subdividePrivatePrograms N route edges next ports progs (.inl v)) x =
      birthInput N edges ports v (progs v) (x.beforeSubdivision route v) := by
  let wire := fun e : Incident (N.subdivide route) (.inl v) => x.edges e.val
  let port := fun p : Attached (N.subdivide route) (.inl v) => x.ports p.val
  have same : Subdivision.oldWires N route v wire = fun u : Incident N v => (x.beforeSubdivision route v).edges u.val := by
    funext e j
    by_cases h : N.src e.val = v <;> simp [Subdivision.oldWires,PowerInput.beforeSubdivision,h,wire]
  exact congrArg (fun a => extendWork ((progs v).retention.readInput (a ∘ Fin.cast (progs v).size)))
    ((Subdivision.read_inputs N route v edges next ports wire port).trans
      (congrArg (fun z => inputWords N edges ports v z (Subdivision.oldPorts N route v port)) same))

end Packing.Inherited.Site.Lineage

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Lineage PublicCapacity
open private sameHost from OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
open private sameStorage from OAI.Computability.BorderVNP.CellPrivateProcedure
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (fieldRows : E.FieldRows rows oldPort nextPort)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- The attained child directory preserves every native birth lane on the endpoint
words reconstructed through its actual subdivision and sparse save. -/
theorem installedPrivatePrograms_birthInput (i : Fin (fan S)) (v : (c i).val.pack.layout.Site)
    (x : PowerInput (E.view 0 ((E.run c).flat i)).pack.layout) :
    let run := E.run c
    let host := (enrichedInstalledHosts run.flat run.initialSites run.originalPack i).site v
    birthInput (E.view 0 (run.flat i)).pack.layout (fieldRows.layout.edges 0 (run.flat i)) (rows.ports 0) host
      (E.installedPrivatePrograms rows c old i host) x =
      birthInput (c i).val.pack.layout (c i).val.rows.edge oldPort v (old i v)
        (EnrichedSiteReplay.installedPowerInput run i v x) := by
  intro run host
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let port₀ : Port (fan S) P t ↪ Fin (rows.nPort 0) := rows.ports 0
  let prior := samePrivatePrograms orig (old i)
  let r := a.routes.routes S.radius
  let f₀ := portFintype (k := fan S) (P := P) (b := t)
  let f₁ := portFintype (k := S.fanIn) (P := Port (fan S) P t) (b := 0)
  let prior' := @changePrivateInstance D _ _ a.pack.layout f₀ f₁ prior
  let v' := (Retains.ofEq orig).site v
  let sub := @Subdivision.subdividePrivatePrograms D _ _ _ _ f₁ _ a.pack.layout r raw.edge new.edge port₀ prior'
  let before := (sameStorage saved).powerInput x
  let original := before.beforeSubdivision r v'
  have agree : (sameStorage orig).powerInput original = EnrichedSiteReplay.installedPowerInput run i v x :=
    congrArg (fun u => (sameStorage orig).powerInput (before.beforeSubdivision r u)) (sameHost orig v).symm
  rw [←agree]
  exact (birthInput_numbered _ (E.installedFieldRows c i).edge port₀ host (E.installedPrivatePrograms rows c old i host)
    _ (fieldRows.inputCap c) (fieldRows.inputRows c i) x).trans
    ((@birthInput_same D _ _ f₁ _ _ port₀ sub _ _ saved new (.inl v') x).trans
    ((@birthInput_subdivide D _ _ _ f₁ _ _ raw.edge port₀ prior' _ r new.edge v' before).trans
    ((birthInput_instance f₀ f₁ _ raw.edge port₀ prior v' original).trans
    ((birthInput_same _ port₀ (old i) orig (c i).val.rows v original).trans
    (birthInput_portNumbered _ (c i).val.rows.edge oldPort (old i) port₀ fieldRows.inputPortCap fieldRows.inputPorts v _)))))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBottomBundlePowerRead.lean
section

/-! # The individual power flag in a surviving bottom bundle

Each retained tile can have its own reconstructed endpoint words. The selected
copy reads its own cable slice and its numbered grouped exterior lane. A
passing product has all its constituent copies present.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing
open scoped Classical

variable {D exp copies : ℕ} {Team Param Gadget P A H : Type}
  [Fintype Team] [Fintype Param]
  {N : Network D P (fun _ => 1)} (width : A → ℕ) (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)

/-- The actual local copy slice, including the grouped port bit at its concrete address. -/
def PowerInput.groupedCopy (i : Fin copies) (x : PowerInput (N.groupedRepeat width owner copies)) : PowerInput N :=
  ⟨fun e => Profile.blocks (x.edges e) i,fun p _ => let a := Network.repeatLane width lane copies (i,p); x.ports a.1 a.2⟩

variable (aligned : ∀ p, owner (lane p).1 = N.attach p) (t : H → Tracked Team Param Gadget exp N)
  (z : Fin copies → H) (w : PowerSlot (Fin copies × Team) Param exp)
  (x : PowerInput (N.groupedRepeat width owner copies))

/-- The grouped product uses the chosen copy's power word exactly when every copy
in this retained site passes. -/
theorem Tracked.groupedCopies_power_read (live : ∀ i, N.read (t (z i)).tags (x.groupedCopy width lane owner i).edges
    (x.groupedCopy width lane owner i).ports ((t (z w.1.1)).words.site (w.1.2,w.2)) ≠ 0) :
    (Tracked.groupedCopies width lane owner aligned t z).powerRead w x =
    (t (z w.1.1)).powerRead (w.1.2,w.2) (x.groupedCopy width lane owner w.1.1) := by
  let v := (t (z w.1.1)).words.site (w.1.2,w.2)
  let parts := fun i : Fin copies => N.read (t (z i)).tags (x.groupedCopy width lane owner i).edges
    (x.groupedCopy width lane owner i).ports v
  have pass : (∏ i, parts i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => live i
  change (if (∏ i, parts i) = 0 then false else _) = _
  rw [ite_eq_right pass]
  rfl

/-- Read the original hidden table through the equality identifying its routed
fine network with the fixed public bottom directory. -/
theorem Tracked.castLayout_power_read {bits : P → ℕ} {L M : Network D P bits} (h : L = M)
    (s : Tracked Team Param Gadget exp L) (slot : PowerSlot Team Param exp) (a : PowerInput M) :
    (s.castLayout h).powerRead slot a = s.powerRead slot (Eq.mpr (congrArg PowerInput h) a) := by
  subst M
  rfl

/-- Arbitrary other copies read their tag at the chosen copy's site across
the same genuine layout equality. -/
theorem Tracked.castLayout_copy_tag {bits : P → ℕ} {L M : Network D P bits} (h : L = M)
    (s other : Tracked Team Param Gadget exp L) (slot : PowerSlot Team Param exp) (a : PowerInput M) :
    M.read (other.castLayout h).tags a.edges a.ports ((s.castLayout h).words.site slot) =
      L.read other.tags (Eq.mpr (congrArg PowerInput h) a).edges (Eq.mpr (congrArg PowerInput h) a).ports (s.words.site slot) := by
  subst M
  rfl

end Diagonal.CellEntries

namespace Packing.DeckGrid.WiredWitness

set_option maxHeartbeats 1600000

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g D q depth : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {copies : ℕ} (z : Fin copies → W.Hidden position)

private abbrev width (g : ℕ) := fun _ : Fin g => blockWidth (r*n) g
private noncomputable abbrev top :=
  (wiredGrid G q depth order position).groupedRepeat (width (r := r) (n := n) (Fintype.card (Fin q → Deck (depth+2)))) order copies

/-- Slice one retained public tile and transport its true wires/ports back
onto the routed fine network of this witness. -/
noncomputable def seedCopyInput (a : PowerInput (top (G := G) position (copies := copies) (order := order))) (i : Fin copies) :
    PowerInput (W.seedGrid position) :=
  Eq.mpr (congrArg PowerInput (W.seedGrid_eq position)) (a.groupedCopy _ (wiredLane G _ Fintype.card_pos) order i)

/-- At a passing original tile, its actual grouped copy's power slot is exactly
the fine verifier's selected bit on the reconstructed cable and exterior lanes. -/
theorem bundle_power_read (w : PowerSlot (Fin copies × Unit) (GrammarLabel (Fin n × Bool) (Fin g) n)
      (Nat.clog 2 (r*(2*d.val+1)+1))) (a : PowerInput (top (G := G) position (copies := copies) (order := order)))
    (live : ∀ i, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z i))
      (W.seedCopyInput position a i).edges (W.seedCopyInput position a i).ports
      ((W.seedWords (Gadget := Gadget) position (z w.1.1)).site (w.1.2,w.2)) ≠ 0) :
    (W.bundle (Gadget := Gadget) position copies z).powerRead w a =
      (W.seedGrid position).read (W.seedWords (Gadget := Gadget) position (z w.1.1)).selected
        (W.seedCopyInput position a w.1.1).edges (W.seedCopyInput position a w.1.1).ports
        ((W.seedWords (Gadget := Gadget) position (z w.1.1)).site (w.1.2,w.2)) (w.1.2,w.2) := by
  let base (i : Fin copies) := (⟨W.seedTags (Gadget := Gadget) position (z i),W.seedWords position (z i)⟩ :
    Tracked Unit _ Gadget _ (W.seedGrid position))
  let read (i : Fin copies) : PowerInput (wiredGrid G q depth order position) :=
    PowerInput.groupedCopy (N := wiredGrid G q depth order position) _ (wiredLane G (Fintype.card (Fin q → Deck (depth+2))) Fintype.card_pos) order i a
  let original := W.seedGrid_eq position
  have alive (i : Fin copies) : (wiredGrid G q depth order position).read (W.seed (Gadget := Gadget) position (z i)).tags
      (read i).edges (read i).ports ((W.seed (Gadget := Gadget) position (z w.1.1)).words.site (w.1.2,w.2)) ≠ 0 := by
    intro fail
    exact live i ((Tracked.castLayout_copy_tag original (base w.1.1) (base i) (w.1.2,w.2) (read i)).symm.trans fail)
  let l := wiredLane G (Fintype.card (Fin q → Deck (depth+2))) Fintype.card_pos
  have h := Tracked.groupedCopies_power_read (N := wiredGrid G q depth order position)
    (width (r := r) (n := n) (Fintype.card (Fin q → Deck (depth+2)))) l order (wired_aligned G q depth order position)
    (W.seed (Gadget := Gadget) position) z w a alive
  exact h.trans (Tracked.castLayout_power_read original (base w.1.1) (w.1.2,w.2) (read w.1.1))


end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBottomReportHost.lean
section

/-! # The actual retained bottom host of a numbered unary occurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing

/-- A genuine equality of physical layouts transports each power-slot host
by the equality induced on site types. -/
theorem castLayout_power_site {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N M : Network D P bits} (h : N = M)
    (t : Tracked Team Param Gadget exp N) (w : PowerSlot Team Param exp) :
    (t.castLayout h).words.site w = Eq.mp (congrArg Network.Site h) (t.words.site w) := by
  subst M
  rfl

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open GridPlacement Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar
open scoped Classical
set_option maxHeartbeats 1200000

variable {R r pins link n D q depth t inner g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The grouped and repeated seed puts the chosen slot at its genuine original
routed fine cell, independently of the hidden wires, leaf and bundle copy. -/
theorem bundle_power_site {copies : ℕ} (z : Fin copies → W.Hidden position) (i : Fin copies)
    (u : WeightSites n g r d) :
    (W.bundle (Gadget := Gadget) position copies z).words.site ((i,()),u) = cell position W.route (W.routedPowerSite position u) := by
  let original := W.seedGrid_eq position
  let t : Tracked Unit _ Gadget _ (W.seedGrid position) := ⟨W.seedTags position (z i),W.seedWords position (z i)⟩
  exact (Tracked.castLayout_power_site original t ((),u)).trans rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomReportBundle.lean
section

/-! # The scanner's actual immutable payload and weighted-copy choices

The report-side source list is extracted before private wiring and padding
are added. The opaque payload still contains the complete staged and padded
one-copy box. The scanner's bit at each row-major occurrence is the actual
original selected wire in its physical copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports

/-- The true typed report bundle for a one-copy payload and its original marked
sources. Its use function reads only the selected fine lane of each actual copy. -/
def physicalBundle (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool) : ReportBundle where
  header := h
  factors := body
  positions := positions h.orig original
  uses i :=
    let rc := finProdFinEquiv.symm i
    bank (h.boxBase+rc.2.val*h.stride+(selectedWires original)[rc.1.val]'(by
      have bound := rc.1.isLt
      simpa only [selectedWires_length,positions_length] using bound))

/-- Resolving the physical copy index returns the selected original wire and the
two immutable source labels written in the decoded private metadata. -/
theorem physicalBundle_use (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (r : Fin (positions h.orig original).length) (i : Fin h.copies) :
    (physicalBundle h body original bank).uses (finProdFinEquiv (r,i)) =
      bank (h.boxBase+i.val*h.stride+(selectedWires original)[r.val]'(by
        simpa only [positions_length,selectedWires_length] using r.isLt)) := by
  let get (p : Fin (positions h.orig original).length × Fin h.copies) :=
    bank (h.boxBase+p.2.val*h.stride+(selectedWires original)[p.1.val]'(by
      simpa only [selectedWires_length,positions_length] using p.1.isLt))
  exact congrArg get (finProdFinEquiv.symm_apply_apply (r,i))

/-- Every listed position/copy pair denotes precisely its own native operand row. -/
theorem physicalBundle_source (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (r : Fin (positions h.orig original).length) (i : Fin h.copies) :
    (physicalBundle h body original bank).source (finProdFinEquiv (r,i)) = (positions h.orig original)[r.val] := by
  have hp : 0 < h.copies := i.pos
  have hv : (finProdFinEquiv (r,i)).val / h.copies = r.val := by
    change (i.val+h.copies*r.val)/h.copies = r.val
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt i.isLt,Nat.zero_add]
  let j : Fin (positions h.orig original).length := ⟨(finProdFinEquiv (r,i)).val/h.copies,hv ▸ r.isLt⟩
  change (positions h.orig original)[j.val] = (positions h.orig original)[r.val]
  exact congrArg (fun a : Fin (positions h.orig original).length => (positions h.orig original)[a.val])
    (show j = r from Fin.ext hv)

/-- With a passing one-copy table and the actual supplemental records, the outer
guessed bit at the compact cursor is precisely the corresponding original wire
choice used by the native report operand. -/
theorem physicalBundle_use_forced (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (boxes : List (List Factor)) (cursor : ℕ) (r : Fin (positions h.orig original).length) (i : Fin h.copies)
    (hs : h.stride = bottomStride h.orig h.cap) (hc : count original ≤ h.cap)
    (reportPass : ∀ row ∈ reportRows h.boxBase h.orig h.cap h.copies cursor original, row.Valid boxes bank)
    (boxPass : ∀ f ∈ stage h.orig original, (f.observe bank (h.boxBase+i.val*h.stride) i.val).isSome = true) :
    (physicalBundle h body original bank).uses (finProdFinEquiv (r,i)) =
      bank (cursor+r.val*h.copies+i.val) := by
  have bound : r.val < count original := by simpa only [positions_length] using r.isLt
  have selected := ((stage_pass bank _ i.val h.orig original).mp boxPass).2 ⟨r.val,bound⟩
  have bound' := (reportRows_valid bank boxes h.boxBase h.orig h.cap h.copies cursor original hc).mp reportPass
    i.val i.isLt r.val (lt_of_lt_of_le bound hc)
  rw [physicalBundle_use]
  exact selected.symm.trans (by simpa only [hs,stageValue,ite_eq_left bound] using bound')

end Packing.BottomReports

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited DiagonalTallyCellReports
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne)
variable (ports : P ↪ Fin np) (channels : Q ↪ Fin qe) (groups : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)

local notation "G" => grouped (H := H) (src := src) (dst := dst) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v sites edges ports rules

/-- The actual report bundle handed to the cell scanner. Its opaque body includes
private fine ties, both padding checks and all staged original factors; the sidecar
lists only the original weighted sources. -/
noncomputable def reportBundle (slot base copies capFine capReport : ℕ) (bank : ℕ → Bool) : ReportBundle :=
  let orig := capFine+incoming G v
  let hdr : BundleHeader := ⟨slot,copies,base,bottomStride orig capReport,capReport,orig⟩
  physicalBundle hdr (stored N cell position pack width owner lane aligned sites edges ports channels groups v
    rules capFine capReport) fs bank

/-- The physical private box is read with its full original one-copy body and the
weighted-only metadata is decoded at its fixed public displacement. -/
theorem delivered_bundle {description w : ℕ} (mem : VPVNP.BurstRAM.Memory w)
    (Hbit bodyCap slot base copies capFine capReport : ℕ) (bank : ℕ → Bool) :
    let b := reportBundle N cell position pack width owner lane aligned sites edges ports channels groups v rules
      slot base copies capFine capReport bank
    (Packet.Source.boxBody b.factors).length ≤ bodyCap →
    Hbit+bodyCap+(TallySidecar.bits Hbit b.positions).length ≤ description →
    (∀ j : Fin description, (mem (slot+j.val)).val =
      (Packet.Source.siteWithTally Hbit bodyCap b.factors (TallySidecar.bits Hbit b.positions) j).toNat) →
    DiagonalTallyBits.WordsAt mem (slot+Hbit+bodyCap) (TallySidecar.words Hbit b.positions) := by
  intro b hbody hfit arrived
  exact TallySidecar.delivered_words mem slot Hbit bodyCap b.factors b.positions hbody hfit arrived

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomSupplementGeometry.lean
section

/-! # Supplemental use-record endpoints in the actual retained cell slabs

A bottom bundle is retained at an injective final host. Its initial copy-major
work prefix fits inside that host's present work. Thus its report endpoints
stay in the canonical private-wire bank, and the combined expanded use widths
of an owned cell are charged once to distinct retained site slabs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing Inherited CellAddresses
open scoped Classical

variable {D : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
variable (M : Network D P bits) (cell : M.Site → ℕ) (program : M.Site → Site)
variable {s : ℕ} (siteID : M.Site ↪ Fin s) (host : J ↪ M.Site)
variable (bundle : J → Bundle)

/-- A site's final physical slab contains the old box at its original offset zero. -/
def RetainedOperands : Prop :=
  ∀ j, (bundle j).header.boxBase =
      siteBase M cell (cell (host j)) siteID (fun v => (program v).size) ⟨host j,rfl⟩ ∧
    ∃ birth : Site, (bundle j).header.copies*(bundle j).header.stride = birth.work ∧
      Nonempty (birth.Retention (program (host j)))

variable (operands : RetainedOperands M cell program siteID host bundle)

include operands

omit [Fintype P] [Fintype J] in
/-- Each complete bottom box ends inside its final cell's genuine private-wire part,
after transport through an arbitrary sequence of actual retention layers. -/
theorem retained_box_end (j : J) :
    (bundle j).header.boxBase+(bundle j).header.copies*(bundle j).header.stride ≤
      guessedSize M cell (cell (host j)) + siteSize M cell (cell (host j)) (fun v => (program v).size) := by
  obtain ⟨base,birth,work,⟨retention⟩⟩ := operands j
  have old := retention.work_le
  have small : birth.work ≤ (program (host j)).size :=
    old.trans (Nat.le_add_right _ _)
  rw [base,work]
  exact (Nat.add_le_add_left small _).trans (siteBase_fits M cell _ siteID _ ⟨host j,rfl⟩)

omit [Fintype P] [Fintype J] in
/-- Every scalar address emitted for a staged report or the zero suffix fits the
private-wire bound, including the endpoint of an empty suffix. -/
theorem retained_report_scalar (j : J) (rank : ℕ) (hr : rank ≤ (bundle j).header.cap)
    (stride : (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap)
    (copies : 0 < (bundle j).header.copies) :
    (bundle j).header.boxBase+(bundle j).header.orig+rank ≤
      guessedSize M cell (cell (host j)) + siteSize M cell (cell (host j)) (fun v => (program v).size) := by
  have one := Nat.mul_le_mul_right (bundle j).header.stride copies
  rw [Nat.one_mul] at one
  have h : (bundle j).header.orig+rank ≤ (bundle j).header.stride := by
    rw [stride]
    exact Nat.add_le_add_left hr _
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (h.trans one) _).trans (retained_box_end M cell program siteID host bundle operands j)

/-- The exact owner sublist in its native stable order, indexed by its original name. -/
abbrev Owned (c : ℕ) := {j : J // cell (host j) = c}

/-- Inject an owned original into the real final cell's own site directory. -/
def ownerSite (c : ℕ) : Owned M cell host c ↪ {v : M.Site // cell v = c} where
  toFun j := ⟨host j.val,j.property⟩
  inj' _ _ h := Subtype.ext (host.injective (congrArg Subtype.val h))

omit operands in
private theorem embedding_sum {I U : Type} [Fintype I] [Fintype U] (e : I ↪ U) (f : U → ℕ) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← Finset.sum_map Finset.univ e f]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

omit [Fintype P] in
/-- Summing copy-major reservations over all owned origins charges each true retained
site once, and only once, to this cell's actual site-storage budget. -/
theorem owned_work_le (c : ℕ) :
    (∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.stride) ≤
      siteSize M cell c (fun v => (program v).size) := by
  let f := fun v : {v : M.Site // cell v = c} => (program v.val).size
  have one (j : Owned M cell host c) :
      (bundle j.val).header.copies*(bundle j.val).header.stride ≤ f (ownerSite M cell host c j) := by
    obtain ⟨birth,hb,⟨retention⟩⟩ := (operands j.val).2
    rw [hb]
    exact retention.work_le.trans (Nat.le_add_right _ _)
  refine (Finset.sum_le_sum (fun j _ => one j)).trans ?_
  have bound := embedding_sum (ownerSite M cell host c) f
  refine bound.trans_eq ?_
  unfold siteSize
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

omit [Fintype P] in
/-- Both the actual chosen use-bit stream and every zero suffix fit inside the
expanded initial reservations of the owned true sites. -/
theorem owned_report_le (c : ℕ)
    (cap : ∀ j, count (bundle j).factors ≤ (bundle j).header.cap)
    (stride : ∀ j, (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap) :
    (∑ j : Owned M cell host c, (bundle j.val).useBits) ≤
      ∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.cap ∧
    (∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.cap) ≤
      siteSize M cell c (fun v => (program v).size) := by
  constructor
  · apply Finset.sum_le_sum
    intro j _
    rw [Bundle.useBits,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (cap j.val)
  · refine (Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left (bundle j.val).header.copies
      ((Nat.le_add_left _ _).trans_eq (stride j.val).symm))).trans
      (owned_work_le M cell program siteID host bundle operands c)

omit [Fintype P] operands in
/-- The number of row-count headers is at most the number of retained fine sites
of the cell even when all their immutable private sidecars are empty. -/
theorem owned_card_le (c : ℕ) :
    Fintype.card (Owned M cell host c) ≤ Fintype.card {v : M.Site // cell v = c} :=
  Fintype.card_le_of_injective (ownerSite M cell host c) (ownerSite M cell host c).injective

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomSupplementRows.lean
section

/-! # Charging the actual supplemental list to distinct retained birth boxes

Every marked source in the final cell's stable list was an immutable one-copy
factor in an original birth site. Its equality costs one sparse row, regardless
of multiplicity. A second contribution of one row per original description
pins its unused suffix. Both fit in the actual public record load of the cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing Shortening CellSparse Inherited
open scoped Classical

private theorem factor_pos (f : Factor) : 0 < (Packet.factor f).length := by
  cases f <;> simp [Packet.factor]

private theorem payload_length (fs : List Factor) : fs.length ≤ (fs.flatMap Packet.factor).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have hh := factor_pos f
    omega

/-- Retention changes neither the ordering nor the bytes of any immutable private
one-copy table. -/
theorem retention_boxes {a s : Site} (p : a.Retention s) : s.boxes = a.boxes := by
  induction p with
  | refl => rfl
  | layer prev cuts read cover ih => exact ih
  | forced prev read ih => exact ih

/-- One body containing the staged factors pays for all of its weighted source
rows and its private suffix record. -/
theorem source_count_le_static {s : Site} (body original : List Factor)
    (one : s.boxes = [body]) (stored : original.length ≤ body.length) :
    count original+1 ≤ s.staticNodes := by
  have hc := BottomGridBank.count_le_length original
  have hp := payload_length body
  have hh : body.length+1 ≤ (Packet.fieldList (Packet.fieldList Packet.factor) s.boxes).length := by
    rw [one]
    simp [Packet.fieldList] at *
    omega
  unfold Site.staticNodes
  omega

variable {D : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (program : N.Site → Site)
variable (host : J ↪ N.Site) (bundle : J → Bundle) (c : ℕ)

omit [Fintype J] in
/-- The actual supplemental row count of any stable owner sublist is bounded by the
installed local history budget. Every participating fine host occurs once. -/
theorem supplemental_rows_le (origins : List J) (nd : origins.Nodup) (owned : ∀ j ∈ origins, cell (host j) = c)
    (source : ∀ j ∈ origins, ∃ (birth : Site) (body : List Factor), Nonempty (birth.Retention (program (host j))) ∧
      birth.boxes = [body] ∧ (bundle j).factors.length ≤ body.length) :
    ((origins.map bundle).map (fun b => count b.factors)).sum + (origins.map bundle).length ≤
      localRecords N false (fun v => (program v).staticNodes) (fun v => (program v).expandedLoad)
        (fun v => cell v = c) := by
  let f := fun j => count (bundle j).factors+1
  have countRows : ((origins.map bundle).map (fun b => count b.factors)).sum + (origins.map bundle).length =
      (origins.map f).sum := by
    have eq (xs : List J) : ((xs.map bundle).map (fun b => count b.factors)).sum + (xs.map bundle).length =
        (xs.map f).sum := by
      induction xs with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons] at *
        dsimp only [f] at *
        omega
    exact eq origins
  rw [countRows,← List.sum_toFinset f nd]
  let weight := fun v => if cell v = c then boxCost false (program v).staticNodes (program v).expandedLoad else 0
  have each (j) (hj : j ∈ origins.toFinset) : f j ≤ weight (host j) := by
    have hm := List.mem_toFinset.mp hj
    obtain ⟨birth,body,⟨r⟩,hb,hs⟩ := source j hm
    have h := source_count_le_static body (bundle j).factors ((retention_boxes r).trans hb) hs
    simp only [weight,owned j hm,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero]
    exact h.trans (Nat.le_add_right _ _)
  have sub := Finset.sum_le_sum each
  rw [← Finset.sum_map origins.toFinset host weight] at sub
  have full := sub.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  apply full.trans
  unfold localRecords
  have first : (∑ v, weight v) = testedWidth (fun v => boxCost false (program v).staticNodes (program v).expandedLoad)
      (fun v => cell v = c) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : cell v = c <;> simp [weight,h]
  rw [first]
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

omit [Fintype P] in
/-- The sparse use bits of the actual sorted cell list, with no density
requirement on that sublist, fit inside its local expanded site storage. -/
theorem supplemental_uses_le {s : ℕ} (siteID : N.Site ↪ Fin s)
    (operands : RetainedOperands N cell program siteID host bundle)
    (cap : ∀ j, count (bundle j).factors ≤ (bundle j).header.cap)
    (stride : ∀ j, (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap)
    (origins : List J) (nd : origins.Nodup) (owned : ∀ j ∈ origins, cell (host j) = c) :
    ((origins.map bundle).map Bundle.useBits).sum ≤ CellAddresses.siteSize N cell c (fun v => (program v).size) := by
  let f := fun j => (bundle j).useBits
  have h := owned_report_le N cell program siteID host bundle operands c cap stride
  simp only [List.map_map]
  change (origins.map f).sum ≤ _
  rw [← List.sum_toFinset f nd]
  let p := fun j => cell (host j) = c
  have member : ∀ j ∈ origins.toFinset, p j := fun j h => owned j (List.mem_toFinset.mp h)
  rw [← Finset.sum_subtype_of_mem f member]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (h.1.trans h.2)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomNativeNames.lean
section

/-! # Resolving bottom source names against the actual ordered use stream

A compact use row has source-major, copy-minor order. The resolver reads the
typed physical bundle, returning false for an absent tag. At every live row
it returns the original selected wire in the indicated copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports
open scoped Classical

/-- The recursive name condition is the row-major address equation for each
actual sidecar ordinal. -/
theorem namedAt_iff (bank : ℕ → Bool) (use : Port → Bool) (copies copy cursor : ℕ) (ps : List (Port × ℕ)) :
    NamedAt bank use copies copy cursor ps ↔ ∀ i : Fin ps.length,
      bank (cursor+i.val*copies+copy) = use (ps.get i).1 := by
  induction ps generalizing cursor with
  | nil => simp [NamedAt]
  | cons p ps ih =>
    rcases p with ⟨tag,rel⟩
    rw [NamedAt,ih]
    constructor
    · rintro ⟨head,tail⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using head
      · simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,Nat.succ_mul,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail j
    · intro h
      exact ⟨by simpa using h 0,fun i => by
        simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,Nat.succ_mul,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h i.succ⟩

/-- Read a live tag's original rank in the immutable order; absent tags use
the Boolean zero. -/
noncomputable def resolve (tags : List Port) (read : Fin tags.length → Bool) (p : Port) : Bool :=
  if h : p ∈ tags then read ⟨tags.idxOf p,List.idxOf_lt_length_iff.mpr h⟩ else false

/-- In a directory with distinct source names the lookup recovers the exact
rank, including for a false selected wire. -/
theorem resolve_get (tags : List Port) (read : Fin tags.length → Bool) (unique : tags.Nodup)
    (i : Fin tags.length) : resolve tags read (tags.get i) = read i := by
  rw [resolve,dite_eq_left (List.get_mem tags i)]
  exact congrArg read (Fin.ext (unique.idxOf_getElem i.val i.isLt))

/-- A lookup of a named source uses the real typed bundle's selected-wire bit. -/
noncomputable def bundleUse (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (i : Fin h.copies) : Port → Bool :=
  let tags := (sidecar h.orig original).map Prod.fst
  resolve tags (fun r => (physicalBundle h body original bank).uses
    (finProdFinEquiv (⟨r.val,by simpa [tags,physicalBundle] using r.isLt⟩,i)))

/-- Reading the resolved tag at row r is exactly the physical selected-wire
choice at that row and copy. -/
theorem bundleUse_row (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (i : Fin h.copies) (unique : ((sidecar h.orig original).map Prod.fst).Nodup)
    (r : Fin (sidecar h.orig original).length) :
    bundleUse h body original bank i ((sidecar h.orig original).get r).1 =
      (physicalBundle h body original bank).uses (finProdFinEquiv (⟨r.val,by simpa [physicalBundle] using r.isLt⟩,i)) := by
  let tags := (sidecar h.orig original).map Prod.fst
  let u : Fin tags.length := ⟨r.val,by simpa [tags,physicalBundle] using r.isLt⟩
  have he : tags.get u = ((sidecar h.orig original).get r).1 := by simp [tags,u,List.get_eq_getElem]
  unfold bundleUse
  rw [← he,resolve_get _ _ unique u]

/-- Passing the actual physical box and supplemental links binds all its names
to the bits read by the native scanner. -/
theorem namedAt_physicalBundle (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (boxes : List (List Factor)) (cursor : ℕ) (i : Fin h.copies)
    (unique : ((sidecar h.orig original).map Prod.fst).Nodup)
    (hs : h.stride = bottomStride h.orig h.cap) (hc : count original ≤ h.cap)
    (reportPass : ∀ row ∈ reportRows h.boxBase h.orig h.cap h.copies cursor original, row.Valid boxes bank)
    (boxPass : ∀ f ∈ stage h.orig original, (f.observe bank (h.boxBase+i.val*h.stride) i.val).isSome = true) :
    NamedAt bank (bundleUse h body original bank i) h.copies i.val cursor (sidecar h.orig original) := by
  rw [namedAt_iff]
  intro r
  rw [bundleUse_row h body original bank i unique r]
  exact (physicalBundle_use_forced h body original bank boxes cursor ⟨r.val,by simpa using r.isLt⟩ i hs hc reportPass boxPass).symm

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomTapeNames.lean
section

/-! # Native cursor binding inside the cell's actual compact report tape

The gadget count words come first. Earlier retained bundles occupy precisely
their actual marked-copy counts. The next row is read at its source-major,
copy-minor position even when an earlier bundle has no marked entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports

private theorem uses_length (bs : List ReportBundle) :
    (bs.flatMap (fun b => List.ofFn b.uses)).length = (bs.map ReportBundle.useCount).sum := by
  simp only [List.length_flatMap,List.length_ofFn]
  rfl

private theorem counts_length {l : ReportLayout} (c : ReportCell l) :
    ((List.ofFn fun g => List.ofFn (c.counts g)).flatten).length = l.gadgets*l.countWidth := by
  simp [List.length_flatten,List.map_ofFn,List.ofFn_const,Function.comp_def]

private theorem at_append {α : Type} (xs ys : List α) (i : ℕ) :
    (xs++ys)[xs.length+i]? = ys[i]? := by
  rw [List.getElem?_append_right (by omega : xs.length ≤ xs.length+i)]
  simp

/-- Direct indexed read of one typed operand bit from the exact cell tape. -/
theorem bundle_tape_get {l : ReportLayout} (c : ReportCell l) (before after : List ReportBundle)
    (b : ReportBundle) (order : c.bundles = before++b::after) (i : Fin b.useCount) :
    c.bits[l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum+i.val]? = some (b.uses i) := by
  rw [ReportCell.bits,order,List.flatMap_append,List.flatMap_cons,← counts_length c,← uses_length before,
    Nat.add_assoc,at_append,at_append,List.getElem?_append_left (by simpa only [List.length_ofFn,ReportBundle.useCount] using i.isLt),
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn,ReportBundle.useCount] using i.isLt),List.getElem_ofFn]
  rfl

/-- Reading a compact suffix placed in the private cell bank binds every
source name at the actual cursor obtained from all preceding bundles. -/
theorem namedAt_report_tape {l : ReportLayout} (c : ReportCell l) (before after : List ReportBundle)
    (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (order : c.bundles = before++(physicalBundle h body original bank)::after)
    (unique : ((sidecar h.orig original).map Prod.fst).Nodup) (i : Fin h.copies)
    (tailAt : ∀ k < c.bits.length, bank (c.privateWires+c.supplied+k) = (c.bits[k]?).getD false) :
    NamedAt bank (bundleUse h body original bank i) h.copies i.val
      (c.privateWires+c.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum)
      (sidecar h.orig original) := by
  rw [namedAt_iff]
  intro r
  let rank : Fin (positions h.orig original).length := ⟨r.val,by simpa using r.isLt⟩
  let k := finProdFinEquiv (rank,i)
  have hk : k.val = r.val*h.copies+i.val := by change i.val+h.copies*r.val = _; ac_rfl
  have read := bundle_tape_get c before after _ order k
  rw [hk] at read
  have bound := List.getElem?_eq_some_iff.mp read
  have hb := tailAt _ bound.choose
  rw [read] at hb
  rw [bundleUse_row h body original bank i unique r]
  calc
    _ = (physicalBundle h body original bank).uses k := by
      simpa only [Nat.add_assoc,Option.getD_some] using hb
    _ = _ := congrArg (physicalBundle h body original bank).uses (Fin.ext rfl)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridSelectedNames.lean
section

/-! # Selected wires and named choices on the physical grid

Each unary descriptor contributes its source name and its actual fine-wire
address at the same ordinal. Reading the stored fine assignment at this
address recovers the source's value in the chosen hidden grid assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse

private def selectedEntries (fs : List Factor) : List (ℕ × Port) :=
  fs.filterMap fun f => match f with | .unary k tag => some (k,tag) | _ => none

private theorem selectedEntries_wires (fs : List Factor) : (selectedEntries fs).map Prod.fst = selectedWires fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [selectedEntries,selectedWires] at * <;> assumption

private theorem selectedEntries_tags (next : ℕ) (fs : List Factor) :
    (selectedEntries fs).map Prod.snd = (sidecar next fs).map Prod.fst := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [selectedEntries,sidecar] at * <;> apply ih

/-- The selected wire at a native ordinal belongs to the very same original
unary factor as the source tag at that ordinal. -/
theorem selected_entry (next : ℕ) (fs : List Factor) (r : Fin (sidecar next fs).length) :
    Factor.unary ((selectedWires fs)[r.val]'(by simpa using r.isLt)) ((sidecar next fs).get r).1 ∈ fs := by
  have ht := selectedEntries_tags next fs
  have hw := selectedEntries_wires fs
  have len := congrArg List.length ht
  simp only [List.length_map] at len
  let i : Fin (selectedEntries fs).length := ⟨r.val,by rw [len]; exact r.isLt⟩
  have hval (k : ℕ) {T : Type} (a b : List T) (he : a = b) (h : k < a.length) :
      a[k] = b[k]'(he ▸ h) := by subst b; rfl
  have hk := hval r.val _ _ hw (by simpa only [List.length_map] using i.isLt)
  have hn := hval r.val _ _ ht (by simpa only [List.length_map] using i.isLt)
  simp only [List.getElem_map] at hk hn
  obtain ⟨f,hf,hfe⟩ := List.mem_filterMap.mp (List.get_mem (selectedEntries fs) i)
  cases f with
  | truth | sign | gadget => cases hfe
  | unary w tag =>
    have he : (w,tag) = (selectedEntries fs).get i := Option.some.inj hfe
    have hew := (congrArg Prod.fst he).trans hk
    have het := (congrArg Prod.snd he).trans hn
    simpa only [← hew,List.get_eq_getElem,← het] using hf

end Packing.BottomReports

namespace Packing.GridBoxes

open Crossing CellSparse BottomReports Diagonal.CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable (rules : ∀ v, Rule N v)
variable {C Q : Type} [Fintype C] [DecidableEq C] (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (hidden : ∀ c, N.InsideAssignment cell c) {src dst : Q → C} {H : ℕ}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable {s m n : ℕ} (siteID : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)

private theorem read_selected (c : C) (u : {v : N.Site // cell v = c}) (l : CellBox.Lane N u.val) (tag : Port)
    (isUnary : rules u.val = .unary l tag) (a x) (bank : ℕ → Bool) (off copy : ℕ)
    (aligned : ∀ k, bank (off+k.val) = physicalBits cell position hidden pack edges ports c a x k) :
    bank (off+(lane N cell c edges ports u l).val) =
      cellRead cell position hidden pack (sourceBit rules) c u a x := by
  let probe (w : N.Site) : Rule N w :=
    if h : u.val = w then h ▸ (Rule.truth (N := N) (v := u.val) (fun read => read l)) else .truth (fun _ => false)
  have hu : probe u.val = .truth (fun read => read l) := by simp [probe]
  calc
    _ = accepts N cell c edges ports u bank off copy (probe u.val) := by rw [hu]; rfl
    _ = cellRead cell position hidden pack (guard probe (fun p => bank (p.atBit copy 0))) c u a x :=
      accepts_cellRead cell position hidden pack edges ports probe c u a x bank off copy aligned
    _ = _ := by
      unfold cellRead fineFactor guard sourceBit
      rw [hu,isUnary]
      rfl

variable (c : C)
local notation "original" => factors N cell c siteID edges ports (fun v => rules (Subtype.val v))
variable (unique : ∀ u v p, ruleTag (rules u) = some p → ruleTag (rules v) = some p → u = v)
include unique

/-- At each stored row, a typed bundle's exact use bit is the named source bit
of the chosen hidden and supplied grid assignment. -/
theorem physicalBundle_trueReport (h : BundleHeader) (body : List Factor) (bank : ℕ → Bool)
    (i : Fin h.copies) (r : Fin (sidecar h.orig original).length) (a x)
    (aligned : ∀ k, bank (h.boxBase+i.val*h.stride+k.val) = physicalBits cell position hidden pack edges ports c a x k) :
    (physicalBundle h body original bank).uses
      (finProdFinEquiv (⟨r.val,by simpa [physicalBundle] using r.isLt⟩,i)) =
      trueReports rules cell position hidden pack c a x ((sidecar h.orig original).get r).1 := by
  let tag := ((sidecar h.orig original).get r).1
  let w := (selectedWires original)[r.val]'(by simpa using r.isLt)
  obtain ⟨u,_,hu⟩ := List.mem_map.mp (selected_entry h.orig original r)
  change ruleFactor N cell c edges ports u (Fintype.equivFin _) (rules u.val) = .unary w tag at hu
  cases hr : rules u.val with
  | truth f => simp only [hr,ruleFactor,reduceCtorEq] at hu
  | unary l t =>
    simp only [hr,ruleFactor,Factor.unary.injEq] at hu
    have htag : ruleTag (rules u.val) = some tag := by rw [hr]; exact congrArg some hu.2
    let pos : Fin (positions h.orig original).length := ⟨r.val,by simpa using r.isLt⟩
    apply (physicalBundle_use h body original bank pos i).trans
    rw [trueReports_at rules cell position hidden pack unique c u a x tag htag]
    change bank (h.boxBase+i.val*h.stride+w) = _
    rw [← hu.1]
    exact read_selected rules cell position hidden pack edges ports c u l t hr a x bank _ i.val aligned

/-- The native name resolver and the grid report function agree on all tags.
An absent name gives false in both representations. -/
theorem bundleUse_trueReports (h : BundleHeader) (body : List Factor) (bank : ℕ → Bool) (i : Fin h.copies)
    (distinct : ((sidecar h.orig original).map Prod.fst).Nodup) (a x)
    (aligned : ∀ k, bank (h.boxBase+i.val*h.stride+k.val) = physicalBits cell position hidden pack edges ports c a x k) :
    bundleUse h body original bank i = trueReports rules cell position hidden pack c a x := by
  funext tag
  by_cases hm : tag ∈ (sidecar h.orig original).map Prod.fst
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp hp
    exact (bundleUse_row h body original bank i distinct r).trans
      (physicalBundle_trueReport rules cell position hidden pack siteID edges ports c unique h body bank i r a x aligned)
  · have absent : ¬ ∃ u : {v : N.Site // cell v = c},ruleTag (rules u.val) = some tag := by
      rintro ⟨u,hu⟩
      apply hm
      rw [sidecar_tags]
      exact List.mem_filterMap.mpr ⟨ruleFactor N cell c edges ports u (Fintype.equivFin _) (rules u.val),
        List.mem_map.mpr ⟨u,mem_siteList ..,rfl⟩,(factorTag_rule ..).trans hu⟩
    rw [bundleUse,resolve,dite_eq_right hm,trueReports,dite_eq_right absent]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end
