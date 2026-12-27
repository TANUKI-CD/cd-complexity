-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBottomGridRowSize
import OAI.Computability.BorderVNP.FiniteCellEvaluation
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.PackedSelectedRecordRanges
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.PackedGridPadding
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.PackedFrozenOldPorts
import OAI.Computability.BorderVNP.PackedHistoryRectangleRange

-- OAI/Computability/BorderVNP/PackedInheritedProfileValue.lean
section

/-! # Summing the intrinsic work at newly born profile sites

The physical wire assignment is independent of the work guess. Exactly its
canonical padded work vector can contribute, with one empty observation list
when the field factor is one. Thus each native site realizes its original
physical origin or terminal table on all incident cable and exterior inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite CellSparse
open private bits_left bits_right from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
open scoped Classical

private theorem value_unique {R : Type*} [AddCommMonoid R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) (target : Fin s.work → Bool) (good : Prop) [Decidable good]
    (h : ∀ g, s.observe (bits g input) = if g = target ∧ good then some [] else none) :
    s.value weight input = if good then weight [] else 0 := by
  unfold Site.value
  simp_rw [h]
  rw [Finset.sum_eq_single target]
  · by_cases hg : good <;> simp [hg]
  · intro x _ hx
    simp [hx]
  · simp

private noncomputable def exterior {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (v : N.Site)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) : Ports bits :=
  fun u => if h : N.attach u = v then x ⟨u,h⟩ else fun _ => false

private theorem read_inputs {D ne np : ℕ} {P : Type} {R : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site) (aux : N.Site → ℕ)
    (noloop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val) (g : Fin (aux v) → Bool)
    (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (table : N.Tables R) :
    let bank := Inherited.bits g (inputWords N edgeID portID v z x)
    N.read table ((cellView N aux bank).wires edgeID portID v) (exterior N v x) v = table v z x := by
  intro bank
  apply congrArg₂ (table v)
  · funext c k
    exact (view_cable N v aux edgeID portID noloop bank c k).trans
      ((bits_right g _ _).trans (inputWords_wire N edgeID portID v z x c k))
  · funext u
    exact dite_eq_left u.property

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (a : S)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "orig₀" => originSite e p bin perm positive first q a siteID edgeID portID
local notation3 "pack₀" => output e p bin perm positive first q

variable {R : Type*} [AddCommMonoid R] (weight : List (Bool × Option ℕ) → R) (ext : Ports bits)

/-- The sum over all origin work vectors contributes one empty observation exactly
when the sewn factor is one. -/
theorem origin_value (input : Fin ((orig₀).incoming) → Bool) :
    let v := v₀ (.inl ())
    let y := (cellView G₀ work₀ (Inherited.bits (fun _ : Fin ((orig₀).work) => false) input)).wires edgeID portID v
    (orig₀).value weight input = if (G₀).read (pack₀).table y ext v = 1 then weight [] else 0 := by
  intro v y
  apply value_unique (target := originWork e p bin perm positive first q a siteID edgeID portID y)
  intro g
  let b := Inherited.bits g input
  have hw : (cellView G₀ work₀ b).wires edgeID portID v = y :=
    view_wires_eq G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inl ()))
      b _ (fun i => (bits_right g input i).trans (bits_right (fun _ => false) input i).symm)
  have h := origin_observe e p bin perm positive first q a siteID edgeID portID ext b
  dsimp only at h
  rw [hw,show (fun k : Fin ((orig₀).work) => b k.val) = g from funext (bits_left g input)] at h
  exact h

/-- With unit weight on the empty observation, the native origin realizes the true
field-valued site table for every assignment to its incident wires and ports. -/
theorem origin_models (weight : List (Bool × Option ℕ) → K) (hone : weight [] = 1) :
    (orig₀).Models G₀ edgeID portID (v₀ (.inl ())) rfl weight (pack₀).table := by
  intro z x
  let v := v₀ (.inl ())
  let input := inputWords G₀ edgeID portID v z x
  let b := Inherited.bits (fun _ : Fin ((orig₀).work) => false) input
  let y := (cellView G₀ work₀ b).wires edgeID portID v
  let ext := exterior G₀ v x
  have ht := read_inputs G₀ edgeID portID v work₀ (profile_noLoop e p bin perm positive first q a (.inl ()))
    (fun _ => false) z x (pack₀).table
  change (orig₀).value weight input = _
  rw [← ht]
  change (orig₀).value weight input = (G₀).read (pack₀).table y ext v
  have h := origin_value e p bin perm positive first q a siteID edgeID portID weight ext input
  apply h.trans
  change (if (G₀).read (pack₀).table y ext (.inr ⟨a,.inl ()⟩) = 1 then weight [] else 0) = (G₀).read (pack₀).table y ext (.inr ⟨a,.inl ()⟩)
  rw [hone,origin_factor e p bin perm positive first q a y ext]
  split_ifs <;> simp_all

variable (binName : S → ℕ)
local notation3 "term₀" => terminalSite e p bin perm positive first q a siteID edgeID portID binName

/-- The terminal sums exactly one private work assignment for a valid selector,
feeder and gathered word, including empty hooks and zero term multiplicities. -/
theorem terminal_value (t : Fin D × Bool) (input : Fin ((term₀ t).incoming) → Bool) :
    let v := v₀ (.inr (.inl t))
    let y := (cellView G₀ work₀ (Inherited.bits (fun _ : Fin ((term₀ t).work) => false) input)).wires edgeID portID v
    (term₀ t).value weight input = if (G₀).read (pack₀).table y ext v = 1 then weight [] else 0 := by
  intro v y
  apply value_unique (target := terminalWork e p bin perm positive first q a siteID edgeID portID binName t y)
  intro g
  let b := Inherited.bits g input
  have hw : (cellView G₀ work₀ b).wires edgeID portID v = y :=
    view_wires_eq G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inr t))
      b _ (fun i => (bits_right g input i).trans (bits_right (fun _ => false) input i).symm)
  have h := terminal_observe e p bin perm positive first q a siteID edgeID portID ext b binName t
  dsimp only at h
  rw [hw,show (fun k : Fin ((term₀ t).work) => b k.val) = g from funext (bits_left g input)] at h
  exact h

/-- The native terminal with all actual clipped hook rows realizes its sewn table
in the original field, preserving every physical external and cable assignment. -/
theorem terminal_models (t : Fin D × Bool) (weight : List (Bool × Option ℕ) → K) (hone : weight [] = 1) :
    (term₀ t).Models G₀ edgeID portID (v₀ (.inr (.inl t))) rfl weight (pack₀).table := by
  intro z x
  let v := v₀ (.inr (.inl t))
  let input := inputWords G₀ edgeID portID v z x
  let b := Inherited.bits (fun _ : Fin ((term₀ t).work) => false) input
  let y := (cellView G₀ work₀ b).wires edgeID portID v
  let ext := exterior G₀ v x
  have ht := read_inputs G₀ edgeID portID v work₀ (profile_noLoop e p bin perm positive first q a (.inr t))
    (fun _ => false) z x (pack₀).table
  change (term₀ t).value weight input = _
  rw [← ht]
  change (term₀ t).value weight input = (G₀).read (pack₀).table y ext v
  have h := terminal_value e p bin perm positive first q a siteID edgeID portID weight ext binName t input
  apply h.trans
  change (if (G₀).read (pack₀).table y ext (.inr ⟨a,.inr (.inl t)⟩) = 1 then weight [] else 0) = (G₀).read (pack₀).table y ext (.inr ⟨a,.inr (.inl t)⟩)
  rw [hone,terminal_factor e p bin perm positive first q a y ext t]
  split_ifs <;> simp_all

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankRoundModels.lean
section

/-! # Exact local contraction for every installed site of a combining round

The public interval order determines the list of inherited equality checks.
Permuting that list preserves all observations and thus every weight, while
the profile and paid birth programs directly realize the new physical factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile CellSparse
open scoped Classical

/-- Retaining the same cut rows in a different enumeration preserves every signed observation. -/
theorem Site.retain_observe_perm (s : Site) (n : ℕ) {a b : List Slice}
    (h : a.Perm b) (bank : ℕ → Bool) : (s.retain n a).observe bank = (s.retain n b).observe bank := by
  simp only [Site.observe_retain]
  congr 1
  exact propext (forall_congr' fun _ => imp_congr_left h.mem_iff)

/-- The contraction therefore survives reordering the newly emitted intrinsic interval list. -/
theorem Site.retain_value_perm {R : Type*} [AddCommMonoid R] (s : Site) (n : ℕ) {a b : List Slice}
    (h : a.Perm b) (weight : List (Bool × Option ℕ) → R) (input : Fin n → Bool) :
    (s.retain n a).value weight input = (s.retain n b).value weight input := by
  change (∑ g : Fin (s.work+s.incoming) → Bool, ((s.retain n a).observe (bits g input)).elim 0 weight) =
    ∑ g : Fin (s.work+s.incoming) → Bool, ((s.retain n b).observe (bits g input)).elim 0 weight
  exact Finset.sum_congr rfl fun g _ => congrArg (fun o => Option.elim o 0 weight) (s.retain_observe_perm n h (bits g input))

variable {D m ne ns np oe : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] [Fintype S] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (binName : S → ℕ) (position : e.Entry → ℕ) (oldID : p.layout.Edge ↪ Fin oe)
    (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)
    (hin : ∀ v, (old v).incoming = incoming p.layout v) (loc : ∀ v, (old v).Local)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e p bin perm binName positive first q v oldID edgeID portID))

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "installed₀" => roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts
local notation3 "size₀" => roundSites_incoming e p bin perm positive first q binName position siteID edgeID portID old cuts

include hin loc sorted in
/-- All installed sparse state is local to its finite work and input extents. -/
theorem roundSites_local (v : (G₀).Site) : (installed₀ v).Local := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (old v).local_retain (loc v) (cuts v) _
      ((Layer.covers_perm (sorted v) (layer_covers e p bin perm binName positive first q v oldID edgeID portID)).castOld (hin v))
  · exact origin_local e p bin perm positive first q a siteID edgeID portID
  · exact terminal_local e p bin perm positive first q a siteID edgeID portID binName t
  · exact PaidSite.physical_local e p bin perm positive first q a i v edgeID portID position

variable (values : ℕ → K) (paid : ∀ i, values (position i) = e.entry i)
    (models : ∀ v, (old v).Models p.layout oldID portID v (hin v) (fieldWeight values) p.table)

include loc sorted paid models in
/-- Every retained and newly created site's actual program realizes exactly its
field-valued local factor after the full sum over its private auxiliary bits. -/
theorem roundSites_models (v : (G₀).Site) :
    (installed₀ v).Models G₀ edgeID portID v (size₀ v) (fieldWeight values) (output e p bin perm positive first q).table := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · intro z x
    exact ((old v).retain_value_perm (incoming G₀ (.inl v)) (sorted v) (fieldWeight values) _).trans
      (retained_models e p bin perm binName positive first q v oldID edgeID portID (old v) (hin v) (loc v)
        (fieldWeight values) (models v) z x)
  · exact origin_models e p bin perm positive first q a siteID edgeID portID (fieldWeight values) (by simp [fieldWeight])
  · exact terminal_models e p bin perm positive first q a siteID edgeID portID binName t (fieldWeight values) (by simp [fieldWeight])
  · exact PaidSite.models_birth e p bin perm positive first q a i v edgeID portID position values paid

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankDenseRoundModels.lean
section

/-! # Exact installed sparse sites on a normalized public crossing step

The selected stage sorts the parallel rectangular cable rows. A stage receipt
certifies their common capacity and occupied ordinals, so each child's program
retains the same incidence order on the normalized input. The physically ordered
layer, new birth programs and subsequent stable save all realize their actual
field tables on every assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening

/-- Reading an identically numbered public directory at an equal rectangle capacity preserves all local values. -/
theorem Site.Models.numbered {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {R : Type*} [AddCommMonoid R] (p : Pack D P bits R)
    (old : p.layout.Edge ↪ Fin m) (new : p.layout.Edge ↪ Fin n) (portID : P ↪ Fin np)
    (v : p.layout.Site) (s : Site) (hs : s.incoming = Inherited.incoming p.layout v)
    (weight : List (Bool × Option ℕ) → R) (hcap : n = m) (hnum : ∀ z, (new z).val = (old z).val)
    (model : s.Models p.layout old portID v hs weight p.table) : s.Models p.layout new portID v hs weight p.table := by
  subst n
  obtain rfl : new = old := DFunLike.ext _ _ fun z => Fin.ext (hnum z)
  exact model

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Shortening Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical

variable {D m k d d' E np : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] [Fintype P] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E) (portID : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (programs : ∀ i, (child i).pack.layout.Site → Site)
    (incomingChild : ∀ i v, (programs i v).incoming = incoming (child i).pack.layout v)
    (values : ℕ → K)
    (models : ∀ i v, (programs i v).Models (child i).pack.layout (rows i) portID v
      (incomingChild i v) (fieldWeight values) (child i).pack.table)

local notation3 "nextPorts" => Parallel.portRows k portID
local notation3 "oldRows" => CutCircuit.denseRows (raw child).layout s.slot

include hcap hslot models in
/-- Parallel embedding and stable dense save preserve the child model at every physically numbered input site. -/
theorem input_models (i : Fin k) (v : (child i).pack.layout.Site) :
    (programs i v).Models s.input.layout oldRows nextPorts ⟨i,v⟩
      ((incomingChild i v).trans (s.input_incoming i v).symm) (fieldWeight values) s.input.table := by
  let t := programs i v
  have hp := Site.Models.parallelPacks (fun j => (child j).pack) rows portID i v t
    (incomingChild i v) (fieldWeight values) (models i v)
  have hin := (incomingChild i v).trans (Parallel.incoming_eq (fun j => (child j).pack.layout) i v).symm
  have hp' := Site.Models.numbered (raw child) (parallelName rows) s.slot nextPorts ⟨i,v⟩ t hin
    (fieldWeight values) hcap hslot hp
  exact Site.Models.densePack (raw child) s.slot nextPorts ⟨i,v⟩ t hin (fieldWeight values) hp'

variable (e : PaidIdentity K D m) (q : s.Index e) (binName : ((I → Deck (d'+1)) × B) → ℕ)
    (position : e.Entry → ℕ) (paid : ∀ i, values (position i) = e.entry i)
    {ns ne : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns) (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (localChild : ∀ i v, (programs i v).Local)

local notation3 "actualCuts" => fun v => Layer.orderedCuts s.input oldRows nextPorts v e s.label s.perm binName s.orient (0,false) q edgeID
local notation3 "install" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts
  (fun v => programs v.1 v.2) actualCuts

include incomingChild localChild in
/-- Finite locality of all actually installed sites in the stable public descriptor order. -/
theorem installed_local (v : (s.result e q).pack.layout.Site) : (install v).Local :=
  roundSites_local e s.input s.label s.perm s.orient (0,false) q binName position oldRows siteID edgeID nextPorts
    _ actualCuts (fun u => (incomingChild u.1 u.2).trans (s.input_incoming u.1 u.2).symm) (fun u => localChild u.1 u.2)
    (fun u => Layer.ordered_perm s.input oldRows nextPorts u e s.label s.perm binName s.orient (0,false) q edgeID) v

include hcap hslot models localChild paid in
/-- Exact physical field table at every site of the selected branch, after the
children were embedded in their actual parallel slots and sorted before crossing. -/
theorem installed_models (v : (s.result e q).pack.layout.Site) :
    let hs := roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts _ actualCuts v
    (install v).Models (s.result e q).pack.layout edgeID nextPorts v hs (fieldWeight values) (s.result e q).pack.table :=
  roundSites_models e s.input s.label s.perm s.orient (0,false) q binName position oldRows siteID edgeID nextPorts
    _ actualCuts (fun u => (incomingChild u.1 u.2).trans (s.input_incoming u.1 u.2).symm) (fun u => localChild u.1 u.2)
    (fun u => Layer.ordered_perm s.input oldRows nextPorts u e s.label s.perm binName s.orient (0,false) q edgeID)
    values paid (fun u => s.input_models rows portID hcap hslot programs incomingChild values models u.1 u.2) v

include hcap hslot models localChild paid in
/-- Saving the attained output at its stable sparse rows preserves the complete
installed programs and their physical local values for the following stage. -/
theorem installed_saved_models (v : (s.result e q).pack.layout.Site) :
    let p := (s.result e q).pack
    let saved := DirectoryCircuit.densePack p edgeID
    let hs := (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts _ actualCuts v).trans
      (dense_incoming p.layout edgeID v).symm
    (install v).Models saved.layout (CutCircuit.denseRows p.layout edgeID) nextPorts v hs (fieldWeight values) saved.table :=
  Site.Models.densePack (s.result e q).pack edgeID nextPorts v (install v) _ (fieldWeight values)
    (s.installed_models rows portID hcap hslot programs incomingChild values models e q binName position paid siteID edgeID localChild v)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryPrivateModels.lean
section

/-! # Field models on the actual site-program lineage

The local values and the observation fibers live on the very same program.
A normalized stage installs its ordered interval rows and true birth programs.
The public rectangular row numbers preserve every child input on the next
dense save.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening

/-- All physical site factors equal the contraction of their current private
programs, interpreted with the actual signed field entries. -/
def Site.Programs.FieldModels {D ne np : ℕ} {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    (p : Pack D P bits K) (rows : p.layout.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → K) : Prop :=
  ∀ v, (programs v).program.Local ∧
    (programs v).program.Models p.layout rows ports v (programs v).size (fieldWeight values) p.table

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Shortening Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical

variable {D m k d d' E np ns ne : ℕ} [NeZero D] {K P I B : Type} [Field K]
    [Fintype P] [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin E) (portID : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (siteID : (s.result e q).pack.layout.Site ↪ Fin ns) (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (seed : ((I → Deck (d'+1)) × B) → ℕ) (number : e.Entry → ℕ)
    (values : ℕ → K) (paid : ∀ i, values (number i) = e.entry i)
    (children : ∀ i, Site.Programs.FieldModels (child i).pack (rows i) portID (old i) values)

local notation3 "nextPorts" => Parallel.portRows k portID
local notation3 "oldRows" => CutCircuit.denseRows (raw child).layout s.slot
local notation3 "actualCuts" => fun v => Layer.orderedCuts s.input oldRows nextPorts v e s.label s.perm seed s.orient (0,false) q edgeID
local notation3 "private₀" => s.privatePrograms e q old siteID edgeID nextPorts seed number
local notation3 "prog₀" => fun i v => (old i v).program

/-- The site belonging to the lineage object is the actual executable installed program. -/
theorem privatePrograms_installed (v : (s.result e q).pack.layout.Site) :
    (private₀ v).program =
      roundSites e s.input s.label s.perm s.orient (0,false) q seed number siteID edgeID nextPorts
        (fun v => (old v.1 v.2).program) actualCuts v := by
  cases v <;> rfl

include hcap hslot paid children in
/-- Every site of this branch has its exact field model on the program whose entire
birth-to-current observation fiber is retained by the history. -/
theorem privatePrograms_models :
    Site.Programs.FieldModels (s.result e q).pack edgeID nextPorts private₀ values := by
  intro v
  have hl := s.installed_local portID prog₀ (fun i v => (old i v).size) e q seed number siteID edgeID
    (fun i v => (children i v).1) v
  have hm := s.installed_models rows portID hcap hslot prog₀ (fun i v => (old i v).size) values
    (fun i v => (children i v).2) e q seed number paid siteID edgeID (fun i v => (children i v).1) v
  cases v <;> exact ⟨hl,hm⟩

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryPrivateSave.lean
section

/-! # Exact fields on the public saved lineage arrays

Each site's old guesses and signed observations persist in the actual saved
program. The local field model follows the very same row and port injections
as the normalized epoch, including the equality transport at its stored state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Shortening Packing Inherited

variable {D ne nf np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {K : Type*} [Field K]
    (p : Pack D P bits K) (edge : p.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (s : Site.Programs p.layout) (values : ℕ → K)

/-- The lineage program and field model survive stable saving of the actual occupied rows. -/
theorem FieldModels.densePack (model : FieldModels p edge port s values) :
    let saved := DirectoryCircuit.densePack p edge
    FieldModels saved (CutCircuit.denseRows p.layout edge) port
      (fun v => (s v).castWidth (dense_incoming p.layout edge v).symm) values := by
  intro saved v
  exact ⟨(model v).1,Site.Models.densePack p edge port v (s v).program (s v).size _ (model v).2⟩

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized

open Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical
attribute [local instance] portFintype

section CurrentStage

variable {D m k d d' E np ns ne nf : ℕ} [NeZero D] {K P I B : Type} [Field K]
    [Fintype P] [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin E) (port : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (site : (s.result e q).pack.layout.Site ↪ Fin ns) (edge : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (seed : ((I → Deck (d'+1)) × B) → ℕ) (number : e.Entry → ℕ)
    (values : ℕ → K) (paid : ∀ i, values (number i) = e.entry i)
    (models : ∀ i, Site.Programs.FieldModels (child i).pack (rows i) port (old i) values)

include hcap hslot paid models in
/-- The stage field model is valid for any exterior rectangle having exactly
the row ordinals assigned by parallel copy-and-port embedding. -/
theorem Stage.privatePrograms_ports (dest : Fin k × P ↪ Fin nf)
    (hc : nf = k*np) (hd : ∀ u, (dest u).val = (Parallel.portRows k port u).val) :
    Site.Programs.FieldModels (s.result e q).pack edge dest (s.privatePrograms e q old site edge dest seed number) values := by
  subst nf
  obtain rfl : dest = Parallel.portRows k port := DFunLike.ext _ _ fun u => Fin.ext (hd u)
  exact s.privatePrograms_models e q old rows port hcap hslot site edge seed number values paid models

end CurrentStage

/-- Stable saving carries every local model through the exact physical pack
equality, including a change of finite enumeration at the nested port level. -/
theorem carryPrivatePrograms_models {D d ne nf np : ℕ} {K Q I : Type} [Field K] [Fintype I]
    {fin fin' : Fintype Q} {bits : Q → ℕ} (p saved : PlacedPack D Q bits K I d)
    (edge : p.pack.layout.Edge ↪ Fin ne) (port : Q ↪ Fin np) (stored : saved = p.dense edge)
    (old : @Site.Programs D Q fin bits p.pack.layout) (values : ℕ → K)
    (model : @Site.Programs.FieldModels D ne np K _ Q fin bits p.pack edge port old values)
    (dest : saved.pack.layout.Edge ↪ Fin nf) (cap : nf = ne) (names : HEq dest (CutCircuit.denseRows p.pack.layout edge)) :
    @Site.Programs.FieldModels D nf np K _ Q fin' bits saved.pack dest port
      (carryPrivatePrograms p saved edge stored (fin' := fin') old) values := by
  subst saved
  subst nf
  obtain rfl : fin' = fin := Subsingleton.elim _ _
  obtain rfl := eq_of_heq names
  exact Site.Programs.FieldModels.densePack p.pack edge port old values model

namespace Program

variable {D m k E nf : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
    {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := Bin) e view) (store : F.SaveNames) (directory : F.SiteRows)
    (number : e.Entry → ℕ) (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (rows : ∀ j, (view i.val (c j)).pack.layout.Edge ↪ Fin E)
    (hcap : (F.stage i c).rowCount = k*E) (hslot : ∀ z, ((F.stage i c).slot z).val = (parallelName rows z).val)
    (dest : (view (i.val+1) (F.advance i c q)).pack.layout.Edge ↪ Fin nf)
    (savedCap : nf = store.capacity i c q)
    (savedRows : HEq dest (CutCircuit.denseRows ((F.stage i c).result e q).pack.layout (store.number i c q)))
    (portCap : directory.nPort (i.val+1) = k*directory.nPort i.val)
    (portRows : ∀ u, (directory.ports (i.val+1) u).val = (Parallel.portRows k (directory.ports i.val) u).val)
    (values : ℕ → K) (paid : ∀ a, values (number a) = e.entry a)
    (models : ∀ j, Site.Programs.FieldModels (view i.val (c j)).pack (rows j) (directory.ports i.val) (old j) values)

include hcap hslot savedCap savedRows portCap portRows paid models in
/-- Exact local models for the very programs returned by the actual receipt's dense
save, at the public row names consumed by the next stage. -/
theorem savePrivatePrograms_models :
    Site.Programs.FieldModels (view (i.val+1) (F.advance i c q)).pack dest (directory.ports (i.val+1))
      (F.savePrivatePrograms store directory number i c q old) values := by
  let st := F.stage i c
  let edge := store.number i c q
  let newPort := directory.ports (i.val+1)
  let fresh := st.privatePrograms e q old (directory.sites i c q) edge newPort (directory.seeds i) number
  have hm := st.privatePrograms_ports e q old rows (directory.ports i.val) hcap hslot (directory.sites i c q)
    edge (directory.seeds i) number values paid models newPort portCap portRows
  exact carryPrivatePrograms_models (st.result e q) (view (i.val+1) (F.advance i c q)) edge newPort
    (store.stored i c q) fresh values hm dest savedCap savedRows

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedOuterSiteFieldRows.lean
section

/-! # Physical cable and port directories for field models across an epoch

The old input programs pass through the actual initial subdivisions. The
inner row certificate uses these same occupied leaf cables and the returned
outer rectangle uses its terminal cables and flattened free ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    {oldCap newCap : ℕ} (oldPort : Port (fan S) P t ↪ Fin oldCap)
    (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)

namespace Epoch

/-- The true occupied rows of an installed input subdivision, transported along
the original pack and realization equalities of this same physical run. -/
noncomputable def installedFieldRows (c : Fin (fan S) → Admissible good t) (i : Fin (fan S)) :
    Rows ((shape t).subdivide ⌈S.budget/S.radius⌉₊) (E.view 0 ((E.run c).flat i)).pack.layout := by
  let run := E.run c
  let a := run.initialSites i
  let orig := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  exact RowTrace.sameRows (congrArg (fun p => p.pack.layout) a.realizes.symm) (orig.siteRoutes a.routes S.radius)

/-- Input, inner and return row witnesses for the exact selected outer epoch. -/
structure FieldRows where
  /-- Actual per-stage sparse names in the native normalized program. -/
  layout : E.F.SiteModelRows E.saveNames rows
  /-- The incoming named leaf's cable rectangle has exactly the subdivision capacity. -/
  inputCap : (Fin (fan S) → Admissible good t) → layout.capacity 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).edges
  /-- Its occupied cable rows are the computed subdivision of the actual outer child. -/
  inputRows : ∀ c i z, (layout.edges 0 ((E.run c).flat i) z).val = ((E.installedFieldRows c i).edge z).val
  /-- The returned rectangle has the full terminal cable capacity. -/
  outputCap : (shape (t+1)).edges = layout.capacity S.rounds
  /-- Every true returned cable keeps the row actually stored at the attained terminal state. -/
  outputRows : ∀ c q z, ((E.rows c q).edge z).val = (layout.edges S.rounds ((E.run c).root q) z).val
  /-- The initial input ports are the external ports of the original child. -/
  inputPortCap : rows.nPort 0 = oldCap
  inputPorts : ∀ z, (rows.ports 0 z).val = (oldPort z).val
  /-- The returned port capacity is the terminal port capacity after flattening. -/
  outputPortCap : newCap = rows.nPort S.rounds
  outputPorts : ∀ z, (nextPort z).val = (Flat.portRows S.rounds (rows.ports S.rounds) z).val

end Epoch
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryPrivateReplayModels.lean
section

/-! # Local field models of the original adaptive private histories

At each selected ordinal the complete private tapes are read in the physical
cable and port order certified by the saved public state. A leafwise field
model therefore persists through every actual program update, stable sort,
and the final flattening of the exterior ports.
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
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
  (layout : F.SiteModelRows store rows) (number : e.Entry → ℕ) (values : ℕ → K)

/-- The physical factor models at a named state, including each program's locality. -/
def SiteModelRows.models (n : ℕ) (x : A n) (programs : Site.Programs (view n x).pack.layout) : Prop :=
  Site.Programs.FieldModels (view n x).pack (layout.edges n x) (rows.ports n) programs values

/-- Original normalized replay at any attained histogram, assuming only genuine
field identities at its leaves, the actual paid constants, and the public row receipt. -/
theorem replayPrivatePrograms_models (paid : ∀ i, values (number i) = e.entry i)
    (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (start : LeavesWithin (view := view) (layout.models F store rows values) n a initial)
    (q : (F.system.histories n hn a).Index) :
    layout.models F store rows values n (RowTrace.state F.system n hn a q)
      (F.replayPrivatePrograms store rows number n hn a initial q) := by
  apply F.replayPrivatePrograms_invariant store rows number _ _ n hn a initial start q
  intro i c hist old h
  exact F.savePrivatePrograms_models store rows number i c hist old
    (fun j => layout.edges i.val (c j)) (layout.inputCap i c) (layout.inputRows i c)
    (layout.edges _ (F.advance i c hist)) (layout.savedCap i c hist) (layout.savedRows i c hist)
    (layout.portCap i) (layout.portRows i) values paid h

/-- The saved programs realize every local field factor on the selected original
histogram, from the physical models of its independently supplied flat leaf tapes. -/
theorem joined_replay_models (paid : ∀ i, values (number i) = e.entry i)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout)
    (leaf : ∀ z, layout.models F store rows values 0 (flat z) (initial z))
    (q : (F.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    layout.models F store rows values n (RowTrace.state F.system n hn (leavesEquiv k _ n flat) q)
      (F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat)
        (nestedPrivatePrograms (fun x => (view 0 x).pack) n flat initial) q) :=
  F.replayPrivatePrograms_models store rows layout number values paid n hn _ _
    (nestedLeaves_within view _ n flat initial leaf) q

/-- At the terminal of the actual inner execution, every private site
realizes its physical table on the true flattened copy ports. -/
theorem flatPrivatePrograms_models (paid : ∀ i, values (number i) = e.entry i)
    (flat : Fin (k^b) → A 0) (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout)
    (leaf : ∀ z, layout.models F store rows values 0 (flat z) (initial z)) (q : F.Hist flat) :
    let x := RowTrace.state F.system b le_rfl (leavesEquiv k _ b flat) q
    let p := (F.terminal flat q).pack
    Site.Programs.FieldModels (flattenPack b p) (layout.edges b x) (Flat.portRows b (rows.ports b))
      (F.flatPrivatePrograms store rows number flat initial q) values := by
  intro x p
  let src := nestedPrivatePrograms (fun z => (view 0 z).pack) b flat initial
  let prog := F.replayPrivatePrograms store rows number b le_rfl (leavesEquiv k _ b flat) src q
  have hm : Site.Programs.FieldModels p (layout.edges b x) (rows.ports b) prog values :=
    F.joined_replay_models store rows layout number values paid b le_rfl flat initial leaf q
  intro v
  refine ⟨(hm v).1,?_⟩
  exact Site.Models.flattenPack b p (layout.edges b x) (rows.ports b) v (prog v).program
    (prog v).size (fieldWeight values) (hm v).2

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedOuterCompiledFieldRows.lean
section

/-! # The compiled outer epoch supplies its complete physical row receipt

The subdivision frame's leaf names and the terminal frame's flattened return
names agree with the actual intrinsic private-program replay. Both are read
from the same completed compilation that generated the geometric pack and
histogram frames.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Diagonal.ExternalSew Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Packing.Inherited
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem cable_heq {D n m s t a b : ℕ} {K P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) a} {p' : PlacedPack D P bits K (Cube D) b}
    (dir : Directory p s n) (dir' : Directory p' t m)
    (hl : a=b) (hs : s=t) (hm : n=m) (hp : HEq p p') (hd : HEq dir dir') : HEq dir.cables dir'.cables := by
  subst b; subst t; subst m
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hd
  rfl

private theorem same_val {X : Type*} {n m : ℕ} (f : X ↪ Fin n) (g : X ↪ Fin m) (hn : n=m) (he : HEq f g)
    (z : X) : (f z).val = (g z).val := by
  subst m
  obtain rfl := eq_of_heq he
  rfl

private theorem installed_cable_heq {D d j : ℕ} {P K : Type} [CommSemiring K] {bits : P → ℕ} {L h : ℝ}
    (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (lev : j=d)
    (hp : init.pack=p) (hr : HEq init.routes r) {s : Shape} (row : Rows s p.layout)
    (dummy : Fin s.edges → p.layout.Site) :
    let orig := RowTrace.sameRows (congrArg Pack.layout hp.symm) row
    let leaf := RowTrace.sameRows (congrArg (fun p => p.pack.layout) init.realizes.symm) (orig.siteRoutes init.routes h)
    HEq leaf.edge (RouteRows.initialDirectory p r row dummy hh).cables := by
  subst d; subst p
  obtain rfl := eq_of_heq hr
  rcases init with ⟨pack,route,realizes⟩
  subst z
  rfl

private theorem returned_edge {D n m : ℕ} {K P : Type} {bits : P → ℕ}
    {p : Pack D P bits K} (outer : Shape) (shape : outer = ⟨n,m⟩) (rows : Rows ⟨n,m⟩ p.layout) (z : p.layout.Edge) :
    ((returnedRows (p := p) shape rows).edge z).val = (rows.edge z).val := by
  subst outer
  rfl

variable {D m start T t w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (port : Port (fan S) P t ↪ Fin np)
    (seeds : ∀ i : Fin S.rounds, ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)

local notation3 "dir₀" => A.program.privateSiteRows port seeds
local notation3 "layout₀" => A.program.modelRows port seeds
local notation3 "next₀" => Flat.portRows S.rounds (Parallel.nestedPorts S.fanIn port S.rounds)

/-- The literal geometric compilation discharges every epoch field-row premise.
The next exterior directory uses the actual flattened child-and-port names. -/
noncomputable def Compilation.fieldRows : A.epoch.FieldRows dir₀ port next₀ where
  layout := layout₀
  inputCap c := (A.input c).edgeWidth
  inputRows c i z := by
    let run := (A.returned c).run
    let inp := A.input c
    let placed := (run.flat i).val.placed
    let rootDir := (run.flat i).val.names
    let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows (c i).val.dummy S.radius_pos
    have hnames : HEq rootDir raw := by
      dsimp only [rootDir,run]
      rw [(A.returned c).leaves]
      exact inp.names i
    have hl := S.start_level (offset S start t)
    have hphys := RouteRows.actual_initial S.radius_pos placed (run.initialSites i) (c i).val.pack
      (routes deep ht c i) hl (run.originalPack i) (run.originalRoutes i)
    have h₁ := cable_heq rootDir raw hl inp.siteWidth inp.edgeWidth hphys hnames
    have h₂ := installed_cable_heq S.radius_pos placed (run.initialSites i) (c i).val.pack
      (routes deep ht c i) hl (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy
    exact same_val rootDir.cables (A.epoch.installedFieldRows c i).edge inp.edgeWidth (h₁.trans h₂.symm) z
  outputCap := congrArg Shape.edges endShape
  outputRows c q z := by
    change (((A.returned c).rows q).edge z).val = _
    rw [(A.returned c).rows_eq q]
    exact returned_edge (p := flattenPack S.rounds (A.epoch.F.terminal (A.epoch.run c).flat q).pack)
      (shape (t+1)) endShape (Terminal.boundaryRows ((A.returned c).run.root q).val.names).flatten z
  inputPortCap := rfl
  inputPorts _ := rfl
  outputPortCap := rfl
  outputPorts _ := rfl

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSelectedPrivateFieldRows.lean
section

/-! # Coherent private field rows on the selected machine at every outer level

The repeated flattening of the public inner copy-and-port rectangle defines
the outer port numbering. Each active selected compilation supplies the
actual subdivision, stage and terminal sparse cable rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing Inherited PublicCapacity EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Public outer port capacity, growing by precisely the inner copy fan at each level. -/
def portCapacity (base : ℕ) : ℕ → ℕ
  | 0 => base
  | t+1 => Parallel.nestedCapacity S.fanIn (portCapacity base t) S.rounds

/-- Public outer ports obtained by flattening the genuine nested-copy names. -/
def privatePorts {P : Type} {np : ℕ} (leaf : P ↪ Fin np) :
    (t : ℕ) → Port (fan S) P t ↪ Fin (portCapacity S np t)
  | 0 => leaf
  | t+1 => Flat.portRows S.rounds (Parallel.nestedPorts S.fanIn (privatePorts leaf t) S.rounds)

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w) (leaf : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)

/-- The actual site/cable/port metadata used by the complete selected machine's private tapes. -/
noncomputable def Compiled.privateSiteRows (t : ℕ) (ht : t<T) : (C.machine t ht).F.SiteRows :=
  (C.atLevel t ht).program.privateSiteRows (privatePorts S leaf t) (seeds t)

/-- No cable or port naming hypothesis is required of the selected physical machine. -/
noncomputable def Compiled.privateFieldRows (t : ℕ) (ht : t<T) :
    (C.machine t ht).FieldRows (C.privateSiteRows leaf seeds t ht) (privatePorts S leaf t) (privatePorts S leaf (t+1)) :=
  (C.atLevel t ht).fieldRows (privatePorts S leaf t) (seeds t)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNamedPortHeaders.lean
section

/-! # Grouped exterior-port headers in the named replay

The private program uses the nested public port injection at each combining
stage. Its numerical header is the work-width compiler's static port path.
The formulas below connect the exact same public names to the original
port row and the successive site-rectangle offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.Adaptive Diagonal.ExternalSew.RowTrace
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {P : Type} {np : ℕ} (p : Ports np) (leaf : P ↪ Fin np) (k : ℕ) (V : ℕ → ℕ)

/-- The stage's grouped headers indexed by the very same copy-and-port
rectangle used to replay the persistent site programs. -/
def Ports.nested {np : ℕ} (p : Ports np) (k : ℕ) (V : ℕ → ℕ) : (j : ℕ) → Ports (Parallel.nestedCapacity k np j)
  | 0 => p
  | j+1 => (p.nested k V j).parallel k (V j)

/-- The work compiler and the private tape emitter enumerate identical slots. -/
theorem Ports.nested_table (j : ℕ) :
    (PortTable.mk np leaf p).path k V j =
      ⟨Parallel.nestedCapacity k np j,Parallel.nestedPorts k leaf j,p.nested k V j⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [PortTable.path,ih]; rfl

/-- One actual attachment pointer, expressed solely in terms of its original
group and the rectangle displacements along its copy address. -/
theorem Ports.nested_host (j : ℕ) (z : Port k P j) :
    (p.nested k V j).host (Parallel.nestedPorts k leaf j z) =
      flatOffset (fun i a => a.val*V i) j (portEquiv k P j z).1 + p.host (leaf (portEquiv k P j z).2) := by
  induction j with
  | zero => exact (Nat.zero_add _).symm
  | succ j ih =>
    rcases z with ⟨a,z⟩
    have pair := finProdFinEquiv.symm_apply_apply (a,Parallel.nestedPorts k leaf j z)
    rw [portEquiv_succ,flatOffset_succ]
    change (finProdFinEquiv.symm (finProdFinEquiv (a,Parallel.nestedPorts k leaf j z))).1.val * V j +
      (p.nested k V j).host (finProdFinEquiv.symm (finProdFinEquiv (a,Parallel.nestedPorts k leaf j z))).2 = _
    rw [pair,ih,Nat.add_assoc]

/-- The occupied port widths, hole widths and width-word fits all propagate
through a path of the actual nested private-program rows. -/
theorem Ports.nested_widths {bits : P → ℕ} {w : ℕ}
    (small : (PortTable.mk np leaf p).Widths bits w) (j : ℕ) :
    (PortTable.mk _ (Parallel.nestedPorts k leaf j) (p.nested k V j)).Widths (Shortening.Adaptive.width bits k j) w := by
  rw [← p.nested_table leaf k V]
  exact small.path k V j

/-- There is one header per grouped argument slot in each leaf. -/
theorem nested_count (k np j : ℕ) : Parallel.nestedCapacity k np j = k^j*np := by
  induction j with
  | zero => simp [Parallel.nestedCapacity]
  | succ j ih => rw [Parallel.nestedCapacity,ih,pow_succ]; ac_rfl

open Crossing Epoch Epoch.Round Cover Packing
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
variable (S : SiteSchedule e) (start : ℕ)

/-- Grouped port header on the public boundary of each outer epoch. The
terminal flattening relabels ports, retaining their compiled numerical slots. -/
noncomputable def Ports.outer {np : ℕ} (p : Ports np) (S : SiteSchedule e) (start : ℕ) : (t : ℕ) → Ports (SelectedSchedule.portCapacity S np t)
  | 0 => p
  | t+1 => (p.outer S start t).nested S.fanIn (fun j => (SelectedSchedule.before S start t j).sites) S.rounds

/-- Physical row of an original argument at the outer boundary. -/
theorem Ports.outer_host (t : ℕ) (z : Port (fan S) P t) :
    (p.outer S start t).host (SelectedSchedule.privatePorts S leaf t z) =
      flatOffset (compiledOffset S start) t (portEquiv (fan S) P t z).1 +
        p.host (leaf (portEquiv (fan S) P t z).2) := by
  induction t with
  | zero => exact (Nat.zero_add _).symm
  | succ t ih =>
    rcases z with ⟨i,z⟩
    let pr := SelectedSchedule.privatePorts S leaf t
    let a := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm (i,z)
    have ha := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).apply_symm_apply (i,z)
    have h := (p.outer S start t).nested_host pr S.fanIn
      (fun j => (SelectedSchedule.before S start t j).sites) S.rounds a
    rw [show portEquiv S.fanIn (Port (fan S) P t) S.rounds a = (i,z) from ha] at h
    rw [portEquiv_succ,flatOffset_succ]
    exact h.trans ((congrArg (compiledOffset S start t i + ·) (ih z)).trans (Nat.add_assoc ..).symm)

/-- Complete width receipt at every outer boundary. -/
theorem Ports.outer_widths {bits : P → ℕ} {w : ℕ}
    (small : (PortTable.mk np leaf p).Widths bits w) (t : ℕ) :
    (PortTable.mk _ (SelectedSchedule.privatePorts S leaf t) (p.outer S start t)).Widths (Shortening.Adaptive.width bits (fan S) t) w := by
  induction t with
  | zero => exact small
  | succ t ih =>
    exact ((p.outer S start t).nested_widths (SelectedSchedule.privatePorts S leaf t) S.fanIn
      (fun j => (SelectedSchedule.before S start t j).sites) ih S.rounds).flatten

/-- Count grouped headers in an entire outer tree and an additional partial inner tree. -/
theorem path_count (t j : ℕ) :
    Parallel.nestedCapacity S.fanIn (SelectedSchedule.portCapacity S np t) j = S.fanIn^j * ((fan S)^t*np) := by
  have total (u : ℕ) : SelectedSchedule.portCapacity S np u = (fan S)^u*np := by
    induction u with
    | zero => simp [SelectedSchedule.portCapacity]
    | succ u ih => rw [SelectedSchedule.portCapacity,nested_count,ih,pow_succ]; dsimp only [fan]; ac_rfl
  rw [nested_count,total]

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteCandidatePortNames.lean
section

/-! # Original private incidence rows in the finite candidate's flattened terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Shortening.Adaptive Packing Inherited EnrichedOuter

private theorem nestedPort_val {P : Type} {np : ℕ} (leaf : P ↪ Fin np) (k j : ℕ) (p : Port k P j) :
    let z := portEquiv k P j p
    (Parallel.nestedPorts k leaf j p).val = z.1.val*np+(leaf z.2).val := by
  induction j with
  | zero =>
    change (leaf p).val = 0 * np + (leaf p).val
    simp
  | succ j ih =>
    obtain ⟨a,p⟩ := p
    change (Parallel.nestedPorts k leaf j p).val + Parallel.nestedCapacity k np j * a.val = _
    rw [ih,WorkWords.nested_count,portEquiv_succ,copyIndex_val]
    ring

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

private theorem privatePort_val {P : Type} {np : ℕ} (leaf : P ↪ Fin np) (t : ℕ) (p : Port (fan S) P t) :
    let z := portEquiv (fan S) P t p
    (privatePorts S leaf t p).val = z.1.val*np+(leaf z.2).val := by
  induction t with
  | zero =>
    change (leaf p).val = 0 * np + (leaf p).val
    simp
  | succ t ih =>
    obtain ⟨i,p⟩ := p
    let a := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm (i,p)
    have h := nestedPort_val (privatePorts S leaf t) S.fanIn S.rounds a
    rw [show portEquiv S.fanIn (Port (fan S) P t) S.rounds a = (i,p) from Equiv.apply_symm_apply _ _] at h
    have cap : portCapacity S np t = (fan S)^t*np := by
      simpa only [Parallel.nestedCapacity,pow_zero,one_mul] using WorkWords.path_count (np := np) S t 0
    refine h.trans ?_
    rw [ih,cap,portEquiv_succ,copyIndex_val]
    ring

/-- The physical port directory used by the inherited private evaluator
of the selected program on its true flattened terminal. -/
def fieldIncomingPorts (tiles t : ℕ) :=
  Flat.portRows t (privatePorts S (Function.Embedding.refl (Fin tiles)) t)

/-- The numerical input ordinals of the inherited evaluator agree with
the row-major port IDs used by the native geometry exporter. -/
theorem fieldIncomingPorts_val (tiles t : ℕ) (z : Fin ((fan S)^t) × Fin tiles) :
    (fieldIncomingPorts S tiles t z).val = (finProdFinEquiv z).val := by
  have h := privatePort_val S (Function.Embedding.refl (Fin tiles)) t ((portEquiv (fan S) (Fin tiles) t).symm z)
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (by change z.1.val * tiles + z.2.val = z.2.val + tiles * z.1.val; ac_rfl)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkOuterPorts.lean
section

/-! # Preserving a grouped exterior-port directory through the minimizing return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (q : A.epoch.F.Hist (A.epoch.run c).flat)
    (p : WorkWords.Ports np) (ports : Port S.fanIn (Port (fan S) P t) S.rounds ↪ Fin np)

local notation3 (prettyPrint := false) "R" => A.returned c
local notation3 (prettyPrint := false) "root" => (R).run.root q

/-- The grouped width and attachment directory of the final named inner state is the
directory of the flattened outer state, with the ports enumerated by their original leaves. -/
theorem widthReturn_ports
    (read : p.Reads (root).val.placed.pack.layout (root).val.names.sites ports) :
    p.Reads (A.epoch.term c q).val.pack.layout (A.epoch.term c q).val.rows.site (Flat.portRows S.rounds ports) := by
  have flat := p.flatten (root).val.placed.pack (root).val.names.sites ports read
  refine ⟨fun z => ?_,flat.size,flat.hole⟩
  exact (flat.attach z).trans ((R).rows_attach q z).symm

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnWirePrivatePorts.lean
section

/-! # Identifying the flattened private port rows in the retained-wire intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype U] [Fintype Cable]
    {bits : A → ℕ} (L : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout L lane) Free Cable cw)
    (gw : U → ℕ) (owner : U → L.Site)
    {ae ap aq be bp : ℕ} (oldEdge : L.Edge ↪ Fin ae) (before : A ↪ Fin ap) (other : A ↪ Fin aq)
    (edge : (L.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)

/-- Relabelling the port capacity by equality and preserving each actual row number
preserves the full old-to-new cable interval. -/
theorem wireInterval_ports (capacity : ap=aq) (same : ∀ z, (before z).val=(other z).val)
    (v : L.Site) (z : Incident L v) :
    wireInterval L lane B gw owner oldEdge before edge port v z =
      wireInterval L lane B gw owner oldEdge other edge port v z := by
  subst aq
  obtain rfl : before=other := DFunLike.ext _ _ fun z => Fin.ext (same z)
  rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkJoint.lean
section

/-! # Work-width side output of a shared geometric node

The old width words, selected histogram, and saved endpoint pointers are
literal aliases in the joint selected-node frame. The geometric pass runs
once, and its guard and directory remain available for the following node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows Shortening.PublicSegments
open PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]

/-- Previous geometry, both previous site widths and the current guessed profile. -/
abbrev WidthInput (Old A : Type) (k V count w : ℕ) :=
  (Fin k × (Old ⊕ (Fin V × Bool × Fin w))) ⊕ (A × Fin count × Fin w)

/-- Geometric result of the normalized saved node in its padded rectangles. -/
abbrev SavedPins (B : Type) (V E w : ℕ) := Fin E ⊕ Raw B V E w w

local notation3 "outV" => siteCapacity e (k*V) n
local notation3 "Pre" => WidthInput Old A k V e.count w
local notation3 "Geo" => SavedPins B outV E w

variable (seed : A ↪ Fin n) (host width : Fin np → ℕ) (fit : siteCapacity e (k*V) n ≤ 2^w)

/-- Read the extents from the child inputs, the actual guess from the current
node, and the endpoint fields from its newly emitted geometric directory. -/
def jointFields : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B
    (WidthInput Old A k V e.count w ⊕ (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit)) where
  child z := .inl (.inl (z.1,.inr (z.2.1,true,z.2.2)))
  guess z := .inl (.inr z)
  saved z := .inr (.inl (.inr (.inr z)))
  host := host
  width := width
  siteFit := fit

variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))

private noncomputable abbrev shape : Frame Pre (Geo ⊕ Unit) := geom.subst (Frame.initial (Sum.map (fun z => (z.1,Sum.inl z.2)) id))

/-- The selected geometric circuit and its true width emitter, with one
common evaluation of the predecessor and newly saved endpoint pins. -/
noncomputable def jointNode : Frame (WidthInput Old A k V e.count w)
    ((SavedPins B (siteCapacity e (k*V) n) E w ⊕ (Fin (siteCapacity e (k*V) n) × Bool × Fin w)) ⊕ Unit) :=
  Retained.joint (Frame.initial id) (shape e geom) (node e seed (jointFields e host width fit))

theorem jointNode_size : (jointNode e seed host width fit geom).size =
    geom.size + (node e seed (jointFields (Old := Old) (B := B) (E := E) e host width fit)).size := by
  simp [jointNode,Retained.joint_size,shape]

/-- The stored widths are precisely the gate result on the assigned old rows,
current histogram, and selected saved geometry of this same node. -/
theorem jointNode_words (x : Pre → Bool) (i : Fin (siteCapacity e (k*V) n)) (b : Bool) (j : Fin w) :
    (jointNode e seed host width fit geom).eval x (.inl (.inr (i,b,j))) =
      (node e seed (jointFields e host width fit)).eval
        (Sum.elim x ((shape e geom).eval x)) (i,b,j) := by
  have h := Retained.joint_words (Frame.initial id) (shape e geom) (node e seed (jointFields e host width fit)) x (i,b,j)
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simpa only [jointNode,hx] using h

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNamedResultFields.lean
section

/-! # The unsorted physical endpoint table in the shared selected-node frame

The actual geometric node emits the sparse source and destination words.
The exterior words are the static grouped header, and each inactive
width is zero. These fields supply the native saved bank emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open CellAddressCircuit Shortening.PublicEndpoints PackedHistoryCircuit.TerminalCells

/-- Static fields in the common source frame, using the geometric output
selectors, literal bit selectors, and fixed successor rectangle sizes. -/
def Ports.sharedResultFields {np v e v' e' w : ℕ} {B σ τ : Type*}
    (header : Ports np) (fit : v ≤ 2^w) (pin : Inputs B v e w w → σ)
    (sv : v = v') (se : e = e') (select : σ ⊕ Bool → τ) :
    Fields v' e' np 1 w 0 w τ :=
  ((endpointFields fit pin header.host header.width).castRect sv se).mapPins select

/-- Each successor site key is its actual row ordinal in the frozen
rectangle, also after pin selection and capacity transport. -/
theorem Ports.sharedResultSite {np v e v' e' w : ℕ} {B σ τ : Type*}
    (header : Ports np) (fit : v ≤ 2^w) (pin : Inputs B v e w w → σ)
    (sv : v = v') (se : e = e') (select : σ ⊕ Bool → τ) (i : Fin v') :
    ((header.sharedResultFields fit pin sv se select).sites i).val = i.val :=
  (endpointFields fit pin header.host header.width).castRect_site sv se i

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicRelative Shortening.PublicParallel
open Shortening.StaticRows Shortening.CombiningStep Shortening.PublicEndpoints Packing Inherited CellAddressCircuit
open DirectoryCircuit Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {D m b k np last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
variable (header : WorkWords.Ports np) (port : Port k P i.val ↪ Fin np)
    (oldReads : ∀ j, header.Reads (c j).val.placed.pack.layout (c j).val.names.sites port)
    (small : (WorkWords.PortTable.mk _ port header).Widths (Shortening.Adaptive.width bits k i.val) w)
local notation3 (prettyPrint := false) "next" => header.parallel k (V i.val)
local notation3 (prettyPrint := false) "portRows" => Parallel.portRows k port
local notation3 (prettyPrint := false) "child" => fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim child (NamedReceipt.word st (r.fits i c) q)) ∘ Sum.inl

include oldReads small in
/-- The literal output of the selected geometry node supplies all seven
endpoint columns on its original combining result. -/
theorem rawResultPortEndpoints (fit : V (i.val+1) ≤ 2^w) :
    let pin := fun z : Inputs (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
      (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
      (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : path.StatePins last high V E w (i.val+1))
    Views.EndpointData ((st).result e q).pack.layout
      (TerminalCells.endpointFields fit pin (next).host (next).width) (dir).sites (dir).cables portRows
      ((constants _).eval geom) := by
  intro pin
  let result := (st).result e q
  let saved := result.dense (dir).cables
  let n := (dir).dense
  have hw := small.parallel k (V i.val)
  have portRead : (next).Reads saved.pack.layout n.sites portRows := by
    refine ⟨?_,hw.live,hw.holes⟩
    rintro ⟨j,z⟩
    have pair := finProdFinEquiv.symm_apply_apply (j,port z)
    have prior := NamedRun.retained_sites path last high V E w cap keep hk r i c q ⟨j,(c j).val.placed.pack.layout.attach z⟩
    change (finProdFinEquiv.symm (finProdFinEquiv (j,port z))).1.val * V i.val +
      header.host (finProdFinEquiv.symm (finProdFinEquiv (j,port z))).2 =
      ((dir).sites (.inl ⟨j,(c j).val.placed.pack.layout.attach z⟩)).val
    rw [pair,(oldReads j).attach,prior]
    change j.val * V i.val + _ = _ + V i.val * j.val
    ac_rfl
  let fields := TerminalCells.endpointFields fit pin (next).host (next).width
  have endpoints := TerminalCells.named_endpoints fit pin (next).host (next).width saved.pack.layout n.sites n.cables
    (dir).dummy portRows geom (r.geometry_endpoints i c q) portRead.attach portRead.size hw.fit portRead.hole
  exact Views.EndpointData.of_named_save result saved dir n fields portRows rfl HEq.rfl endpoints

local notation3 (prettyPrint := false) "seedN" => Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)))
local notation3 (prettyPrint := false) "site" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding

include oldReads small in
/-- The selected successor fields in the combined source represent every
original output endpoint at its actual static arithmetic name. -/
theorem sharedResultEndpoints (fit : V (i.val+1) ≤ 2^w)
    (sv : V (i.val+1) = siteCapacity e (k*V i.val) seedN)
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN) {τ : Type}
    (select : (path.StatePins last high V E w (i.val+1) ⊕ Bool) → τ) (y : τ → Bool) (wires : y ∘ select = (constants _).eval geom) :
    let pin := fun z : Inputs (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
      (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
      (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : path.StatePins last high V E w (i.val+1))
    Views.EndpointData ((st).result e q).pack.layout ((next).sharedResultFields (w := w) (v := V (i.val+1)) (e := E (i.val+1)) fit pin sv se select)
      site (r.resultCableRows i c q) portRows y := by
  intro pin
  have nativeEnds := r.rawResultPortEndpoints i c q header port oldReads small fit
  let F := TerminalCells.endpointFields fit pin (next).host (next).width
  have sized := r.resultFieldRows i c q F portRows sv se nativeEnds
  exact Views.EndpointData.mapPins (F.castRect sv se) portRows select y wires sized

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkBoundary.lean
section

/-! # Work words at the subdivision and parallel boundaries

Subdivision retains the whole previous extent at an original site and needs
zero work at each inserted relay. Parallelization concatenates the child
rectangles by their permanent product numbering without adding arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private zero zero_size false_word from OAI.Computability.BorderVNP.ShortenPublicParallelNames
open scoped Classical

variable {σ : Type*} [Fintype σ] {s : Shape} {w : ℕ}

/-- Reuse the old width rectangle and route one shared zero to every reserved
intermediate site. Unused old rows retain their previous zero words. -/
noncomputable def subdivision (extra : ℕ) (prev : Frame σ (Fin s.sites × Fin w)) :
    Frame σ (Fin (s.subdivide extra).sites × Fin w) :=
  (parallelFrame prev zero).select fun z =>
    match finSumFinEquiv.symm z.1 with
    | .inl i => .inl (i,z.2)
    | .inr _ => .inr ()

theorem subdivision_size (extra : ℕ) (prev : Frame σ (Fin s.sites × Fin w)) :
    (subdivision extra prev).size ≤ prev.size+1 := by
  simpa [subdivision] using Nat.add_le_add_left (zero_size (σ := σ)) prev.size

/-- Both old and inserted physical programs have exactly the work in this
public table, including subdivisions with inactive or zero-width cables. -/
theorem subdivision_covers {D np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (r : N.WireRoutes) (rows : Rows s N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (ports : P ↪ Fin np) (prior : Site.Programs N)
    (prev : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (hw : Covers rows.site (fun v => (prior v).program.size) prev x) :
    let next := rows.subdivide r extra fits
    let program := Subdivision.subdividePrivatePrograms N r rows.edge next.edge ports prior
    Covers next.site (fun v => (program v).program.work) (subdivision extra prev) x := by
  intro next program
  have old (i : Fin s.sites) (j : Fin w) :
      (subdivision extra prev).eval x (finSumFinEquiv (.inl i),j) = prev.eval x (i,j) := by
    simp only [subdivision,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inl]
  have fresh (i : Fin (extra*s.edges)) (j : Fin w) :
      (subdivision extra prev).eval x (finSumFinEquiv (.inr i),j) = false := by
    simp only [subdivision,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,zero,
      Frame.step_eval,StatementCircuit.Expr.eval]
  constructor
  · rintro (v | j)
    · change value (fun j => (subdivision extra prev).eval x (finSumFinEquiv (.inl (rows.site v)),j)) =
        (prior v).program.size
      simpa only [old] using hw.live v
    · let i : Fin (extra*s.edges) := Fin.cast (Nat.mul_comm _ _) (flat (rows.edge j.1) (Fin.castLE (fits j.1) j.2))
      change value (fun k => (subdivision extra prev).eval x (finSumFinEquiv (.inr i),k)) = 0
      simpa only [fresh] using false_word (w := w)
  · intro i hi
    obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
    cases z with
    | inl j =>
      have hj : j ∉ Set.range rows.site := by rintro ⟨v,rfl⟩; exact hi ⟨.inl v,rfl⟩
      simpa only [old] using hw.hole j hj
    | inr j => simpa only [fresh] using false_word (w := w)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end
