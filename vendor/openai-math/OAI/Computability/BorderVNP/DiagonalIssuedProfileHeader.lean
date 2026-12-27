-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalTallyControlWordRoom
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
import OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.GeometryGateCeiling
import OAI.Computability.BorderVNP.CubeGroupChargeBounds

-- OAI/Computability/BorderVNP/PackedFinalCellRetainedRows.lean
section

/-! # The complete cell guard on the retained sites in their native row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical
open private combine append_groups from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

private theorem combine_some {α : Type*} (a b : Option (List α)) (out : List α) :
    combine a b = some out ↔ ∃ x y, a=some x ∧ b=some y ∧ x++y=out := by
  cases a <;> cases b <;> simp [combine]

/-- Every successful merged guard splits into the actual checked observations
of each site, in the order of the padded, stably sorted physical rows. -/
theorem Directory.flatMap_guarded_iff {V : Type*} (sites : List V) (distinct : sites.Nodup)
    (boxes : List (List Factor)) (rows : V → List Record) (bank : ℕ → Bool) (out : List (Bool × Option ℕ)) :
    (⟨boxes,sites.flatMap rows,[]⟩ : Directory).guardedObservations bank = some out ↔
      ∃ chunks : V → List (Bool × Option ℕ), (∀ v∈sites,
        (⟨boxes,rows v,[]⟩ : Directory).guardedObservations bank=some (chunks v)) ∧ sites.flatMap chunks=out := by
  induction sites generalizing out with
  | nil =>
    simp [Directory.guardedObservations,Directory.observations,Directory.occurrences]
  | cons v vs ih =>
    have fresh := List.nodup_cons.mp distinct
    rw [List.flatMap_cons,append_groups,combine_some]
    constructor
    · rintro ⟨x,y,head,tail,rfl⟩
      obtain ⟨chunks,each,rfl⟩ := (ih fresh.2 y).mp tail
      let all := Function.update chunks v x
      have outside (u : V) (hu : u∈vs) : all u=chunks u := Function.update_of_ne (show u≠v from fun eq => fresh.1 (eq ▸ hu)) ..
      refine ⟨all,?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with eq | belongs
        · subst u; simpa only [all,Function.update_self] using head
        · rw [outside u belongs]; exact each u belongs
      · rw [List.flatMap_cons,show all v=x from Function.update_self ..]
        exact congrArg (x++·) (List.flatMap_congr outside)
    · rintro ⟨all,each,rfl⟩
      exact ⟨all v,vs.flatMap all,each _ List.mem_cons_self,
        (ih fresh.2 _).mpr ⟨all,fun u hu => each u (.tail _ hu),rfl⟩,rfl⟩

end CellSparse

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse BankBoxOrdinal
open scoped Classical
open private firstBox_span from OAI.Computability.BorderVNP.DiagonalTallyControlWordRoom
open private off from OAI.Computability.BorderVNP.TransmissionStartupRate

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
variable (portID : P ↪ Fin np) (state : Site.Programs N) (owner : Fin ns → ℕ)
private abbrev program := fun v : N.Site => (state v).program
private abbrev sizes := fun v : N.Site => (state v).program.size

/-- From the actual checked compact directory recover each live site's intrinsic
work and observation list. Conversely these birth witnesses with exactly their
forced work and incoming lanes reconstruct the whole checked list, including
sites with zero observations. -/
theorem guarded_birth_iff (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=cell v)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (sizes N state)) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (out : List (Bool × Option ℕ)) :
    let live := sites siteID owner c
    let mem := lookup (bank N cell c (sizes N state) g a x)
    (directory owner N cell siteID edgeID portID (program N state) c reports).guardedObservations mem = some out ↔
      ∃ chunks : N.Site → List (Bool × Option ℕ), live.flatMap chunks=out ∧
        ∀ v (hv : v∈live), let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
          let L := state v
          let inputs := Placement.canonical N cell c edgeID portID vv g x ∘ Fin.cast L.size
          ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some (chunks v) ∧
            siteWords N cell c siteID (sizes N state) a vv = Fin.append (L.retention.complete inputs orig) inputs := by
  intro live mem
  let progs := program N state
  let merged := live.flatMap fun u => (progs u).boxes
  let first := firstBox siteID owner progs
  let rs := fun v => (progs v).placedRows (off N cell siteID progs v) (first v) ++ binding N cell siteID edgeID portID progs v
  change (⟨merged,live.flatMap rs,[]⟩ : Directory).guardedObservations mem=some out ↔ _
  rw [Directory.flatMap_guarded_iff live (sites_nodup siteID owner c)]
  have one (v : N.Site) (hv : v∈live) (chunk : List (Bool × Option ℕ)) :
      let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
      let L := state v
      let inputs := Placement.canonical N cell c edgeID portID vv g x ∘ Fin.cast L.size
      (⟨merged,rs v,[]⟩ : Directory).guardedObservations mem = some chunk ↔
        ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some chunk ∧
          siteWords N cell c siteID (sizes N state) a vv = Fin.append (L.retention.complete inputs orig) inputs := by
    have same := (ho v).symm.trans (site_owner siteID owner hv)
    subst c
    exact Placement.checked_site_birth_iff N cell (cell v) siteID edgeID portID state g a x merged first ⟨v,rfl⟩
      (birthLocal v) (schema v) (firstBox_span N (cell v) siteID owner progs hv) (box_get siteID owner progs hv) (relative v) chunk
  constructor
  · rintro ⟨chunks,each,flat⟩
    exact ⟨chunks,flat,fun v hv => (one v hv _).mp (each v hv)⟩
  · rintro ⟨chunks,flat,each⟩
    exact ⟨chunks,fun v hv => (one v hv _).mpr (each v hv),flat⟩

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalCellTaggedGuard.lean
section

/-! # Recovering the tagged observation fiber from the checked cell bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

variable {inc : ℕ} (L : Site.Lineage inc)

/-- The original private work occupies the initial portion of the physically
staged site word, before the inherited and final incidence intervals. -/
def originalWord (slab : Fin L.program.size → Bool) (j : Fin L.birth.work) : Bool :=
  slab ((j.castLE L.retention.work_le).castAdd L.program.incoming)

/-- A correctly retained site yields its actual birth work at this prefix. -/
theorem originalWord_complete (inputs : Fin L.program.incoming → Bool) (orig : Fin L.birth.work → Bool) :
    L.originalWord (Fin.append (L.retention.complete inputs orig) inputs) = orig := by
  funext j
  change Fin.append (L.retention.complete inputs orig) inputs ((j.castLE L.retention.work_le).castAdd _) = orig j
  rw [Fin.append_left]
  exact L.retention.complete_prefix inputs orig j

end Packing.Inherited.Site.Lineage

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse BankBoxOrdinal Diagonal.CellEntries
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
variable (portID : P ↪ Fin np) (state : Site.Programs N) (owner : Fin ns → ℕ)
variable (c : ℕ) (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)

private abbrev progs := fun v : N.Site => (state v).program
private abbrev widths := fun v : N.Site => (state v).program.size

/-- True final incidence vector of a site in this cell, in the local program's
input order. -/
noncomputable abbrev currentInput (v : {v : N.Site // cell v=c}) :=
  Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size

/-- Given the original private bits selected at this term, the real final guard
accepts exactly the canonical retained and incident lanes of all nonzero tagged
sites. The checked output is their genuine observation list in the native stable
order, including successful occurrences whose field value specializes to zero. -/
theorem guarded_tagged_iff {Param Gadget : Type*} (number : Gadget ↪ ℕ)
    (tag : N.Site → Entry Param Gadget) (compatible : (v : N.Site) → (Fin (state v).birth.work → Bool) → Prop)
    (read : (v : {v : N.Site // cell v=c}) → (state v.val).birth.TagRead
      ((state v.val).retention.readInput (currentInput N cell edgeID portID state c g x v))
      (compatible v.val) (tag v.val) number)
    (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=cell v)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (a : Fin (siteSize N cell c (widths N state)) → Bool)
    (selected : ∀ v : {v : N.Site // cell v=c}, compatible v.val ((state v.val).originalWord
      (siteWords N cell c siteID (widths N state) a v))) (out : List (Bool × Option ℕ)) :
    let live := sites siteID owner c
    let mem := lookup (bank N cell c (widths N state) g a x)
    let obs := fun v : N.Site => if hv : cell v=c then (read ⟨v,hv⟩).observations else []
    (directory owner N cell siteID edgeID portID (progs N state) c reports).guardedObservations mem = some out ↔
      live.flatMap obs = out ∧ ∀ v (hv : v∈live),
        let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
        let input := currentInput N cell edgeID portID state c g x vv
        tag v ≠ 0 ∧ siteWords N cell c siteID (widths N state) a vv =
          Fin.append ((state v).retention.complete input (read vv).work) input := by
  intro live mem obs
  apply (guarded_birth_iff N cell siteID edgeID portID state owner c reports ho birthLocal schema relative g a x out).trans
  let word := siteWords N cell c siteID (widths N state) a
  let input := currentInput N cell edgeID portID state c g x
  have see (v : {v : N.Site // cell v=c}) (orig : Fin (state v.val).birth.work → Bool) (chunk : List (Bool × Option ℕ))
      (birth : (state v.val).birth.observe (bits orig ((state v.val).retention.readInput (input v)))=some chunk)
      (placed : word v = Fin.append ((state v.val).retention.complete (input v) orig) (input v)) :
      tag v.val≠0 ∧ orig=(read v).work ∧ chunk=(read v).observations := by
    have raw := selected v
    have recovered := (congrArg (state v.val).originalWord placed).trans ((state v.val).originalWord_complete (input v) orig)
    exact ((read v).read orig chunk (recovered ▸ raw)).mp birth
  constructor
  · rintro ⟨chunks,flat,checked⟩
    have each (v : N.Site) (hv : v∈live) :
        let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
        (tag v ≠ 0 ∧ word vv = Fin.append ((state v).retention.complete (input vv) (read vv).work) (input vv)) ∧
          chunks v = obs v := by
      let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
      obtain ⟨orig,birth,placed⟩ := checked v hv
      obtain ⟨passed,eq,seen⟩ := see vv orig (chunks v) birth placed
      refine ⟨⟨passed,eq ▸ placed⟩,?_⟩
      simpa only [obs,dite_eq_left (show cell v=c from vv.property)] using seen
    exact ⟨(List.flatMap_congr fun v hv => (each v hv).2.symm).trans flat,fun v hv => (each v hv).1⟩
  · rintro ⟨flat,all⟩
    refine ⟨obs,flat,?_⟩
    intro v hv
    let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
    have hit := all v hv
    refine ⟨(read vv).work,?_,hit.2⟩
    exact ((read vv).read _ _ (read vv).chosen).mpr ⟨hit.1,rfl,dite_eq_left (show cell v=c from vv.property)⟩

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExtractedBirthPredicate.lean
section

/-! # The predicate recovered from arbitrary raw physical private bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open scoped Classical

variable {J : Type*} (slabs : J → Slab) (mult : J → ℕ)

/-- In each original tile, the guessed fine-wire digits of all copies
are precisely the digits assigned by the independent source witness. -/
def birthPredicate (z : BottomChoices slabs mult) (j : J) (w : ℕ → Bool) : Prop :=
  ∀ (i : Fin (mult j)) (k : Fin (slabs j).guessed), w (i.val*(slabs j).stride+k.val) = z j i k

variable {D ns : ℕ} {P Cell : Type} [Fintype P] [DecidableEq Cell] {widths : P → ℕ}
    (N : Network D P widths) (cell : N.Site → Cell) (siteID : N.Site ↪ Fin ns)
    (state : Site.Programs N) (host : J ↪ N.Site)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type*}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (q : Routed (b:=b) (s:=s) owners)

local notation3 "size" => placedSize N state
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)

/-- Actual original-site tape read from the beginning of its own current
staging slab, before validating any of its retained rows. -/
noncomputable def rawBirth (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (v : N.Site) : Fin (state v).birth.work → Bool :=
  let bank := privateStaging N cell size (cell v) (raw (cell v))
  (state v).originalWord (siteWords N cell (cell v) siteID size bank ⟨v,rfl⟩)

omit [DecidableEq Cell] in
/-- Even on malformed, unvalidated work vectors, extracting the bottom
choices fixes exactly the native offset-zero original digits of every
retained site. Fresh sites have the vacuous carried predicate. -/
theorem extracted_compatible (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool) (v : N.Site) :
    let z := extractBottom N cell siteID size owners slabs mult whereAt q raw
    carryPred host (birthPredicate slabs mult z) v (extendWork (rawBirth N cell siteID state raw v)) := by
  intro z j hv
  subst v
  intro i k
  let site := host j
  let loc := retainedLocation N state host slabs mult birthWidth j
  let L := state site
  have fits : k.val < (slabs j).stride := by
    have sfit := (slabs j).fineFits
    have h := k.isLt
    simp only [Slab.stride,Slab.orig,bottomStride]
    omega
  let offset : Fin (slabs j).stride := ⟨k.val,fits⟩
  let ordinal := finProdFinEquiv (i,offset)
  have index : ordinal.val = i.val*(slabs j).stride+k.val := by
    dsimp [ordinal,finProdFinEquiv,offset]
    ac_rfl
  have lim : i.val*(slabs j).stride+k.val < (state site).birth.work :=
    index ▸ ((birthWidth j).symm ▸ ordinal.isLt)
  change (if h : i.val*(slabs j).stride+k.val < (state site).birth.work then
    rawBirth N cell siteID state raw site ⟨_,h⟩ else false) = (BottomLocation.read N cell siteID size loc raw i) offset
  rw [dite_eq_left lim]
  let actual := siteWords N cell (cell site) siteID size (privateStaging N cell size (cell site) (raw (cell site)))
    ⟨site,rfl⟩
  change actual _ = actual _
  apply congrArg actual
  apply Fin.ext
  change i.val*(slabs j).stride+k.val = 0+ordinal.val
  rw [Nat.zero_add]
  exact index.symm

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTaggedPrivateCells.lean
section

/-! # The unique physical site staging for prescribed bottom and cube choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D ns ne np : ℕ} {P Cell J Param Gadget : Type} [Fintype P] [DecidableEq Cell]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Cell)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (supply : Routed (b:=b) (s:=s) owners → ∀ c, Fin (suppliedSize N cell c) → Bool)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))

local notation3 "size" => placedSize N state
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)

section Fixed

variable (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners) (c : Cell)
    (g : Fin (guessedSize N cell c) → Bool) (v : {v : N.Site // cell v=c})

/-- The physically addressed cable word in the true compact call's core. -/
noncomputable abbrev localWire := fun (e : Incident N v.val) (i : Fin (N.width e.val)) =>
  (wire N cell c edgeID portID v e i).elim g (supply q c)

/-- The physically addressed free input to this original local factor. -/
noncomputable abbrev localPort := fun (p : Attached N v.val) (i : Fin (bits' p.val)) =>
  supply q c (port N cell c edgeID portID v p i)

/-- The prescribed birth work and ordered scalar observations at this
actual incoming cable word and this independent original assignment. -/
noncomputable def tagReadAt :
    let L := state v.val
    let input := Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast L.size
    Site.TagRead L.birth (L.retention.readInput input)
      (fun a => carryPred host (birthPredicate slabs mult z) v.val (extendWork a))
      (tags z v.val (localWire N cell edgeID portID owners supply q c g v)
        (localPort N cell edgeID portID owners supply q c v)) number :=
  (model z v.val (localWire N cell edgeID portID owners supply q c g v)
    (localPort N cell edgeID portID owners supply q c v)).some

end Fixed

/-- All true site lanes, including the independent birth work, forced
retained suffixes and the complete physically addressed incidence vector. -/
noncomputable def taggedExpected (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners) :
    Expected N cell (placedSize N state) := fun c g v =>
  let L := state v.val
  let x := Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast L.size
  let h := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g v
  Fin.append (L.retention.complete x h.work) x

local notation3 "expected" => taggedExpected N cell edgeID portID state host slabs mult owners supply number tags model

omit [DecidableEq Cell] in
/-- Reading arbitrary staged words that agree with the complete local
tag models recovers the specified original private choices bit for bit.
Only the actual original digits are used in this inverse. -/
theorem taggedExpected_recovers (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners)
    (raw : Staged N cell siteID size (expected z q)) :
    extractBottom N cell siteID size owners slabs mult whereAt q raw.val = z := by
  funext j i k
  let v := host j
  let c := cell v
  let g := privateWires N cell size c (raw.val c)
  let u : {v : N.Site // cell v=c} := ⟨v,rfl⟩
  let read := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g u
  let input := Placement.canonical N cell c edgeID portID u g (supply q c) ∘ Fin.cast (state v).size
  have placed := congrFun (raw.property c) u
  have recovered : rawBirth N cell siteID state raw.val v = read.work :=
    (congrArg (state v).originalWord placed).trans ((state v).originalWord_complete input read.work)
  have actual := extracted_compatible slabs mult N cell siteID state host birthWidth owners q raw.val v j rfl i k
  have canonical := read.chosen j rfl i k
  exact actual.symm.trans ((congrArg (fun bits => extendWork bits (i.val*(slabs j).stride+k.val)) recovered).trans canonical)

/-- With the true tagged site observations, every staged routed assignment
is in bijection with independent bottom choices and one complete cube path. -/
noncomputable def taggedCellsEquiv :
    CheckedCells N cell siteID size owners expected (extractBottom N cell siteID size owners slabs mult whereAt) ≃
      (BottomChoices slabs mult × Physical.Path N cell n d blocks b h K s) :=
  checkedPathEquiv N cell edgeID siteID size owners expected (extractBottom N cell siteID size owners slabs mult whereAt)
    (fun q z raw => taggedExpected_recovers N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model z q raw)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPrivatePathRead.lean
section

/-! # Reading a full mathematical cube path directly from physical private cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Packing.Inherited.Placement Diagonal.CellEntries
open Scatter.Assignment
open private wire_ends supplied_at from OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
open scoped Classical

variable {D ns ne np n d blocks b h K s : ℕ} {P Cell Team : Type} [Fintype P] [DecidableEq Cell]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Cell)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (bank : Ports bits')
    (q : Routed (b:=b) (s:=s) owners)

local notation3 "size" => placedSize N state

/-- The physical cube path obtained before checking any staging or
reports. It reads exactly the real within-cell cables and routed bits. -/
noncomputable def rawPath (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    Path N cell n d blocks b h K s :=
  (adaptivePathEquiv N cell n d blocks b h K s owners).symm
    (fun c => guessedWords N cell c edgeID (privateWires N cell size c (raw c)),q)

/-- The independent two endpoint words provided by one distributed
assignment at the selected public packed slots. -/
def routedEnds (direction : Bool) (i : LiveBit N cell) : Bool :=
  let z := (payloadEquiv (D:=D) q.1).symm (lookup q.2)
  readEnd z.1 z.2.1 direction (slot i)

/-- The actual per-cell logical supply vector in sorted physical ordinal
order, including its independent source and destination ends. -/
noncomputable def pathSupply (c : Cell) : Fin (suppliedSize N cell c) → Bool :=
  endSupply N cell c edgeID portID bank (routedEnds N cell owners slot q)

/-- Every private or supplied cable digit in the candidate cell is the
corresponding factor input of the decoded full path, even when two
different ends of an opened wire carry different bits. -/
theorem localWire_path (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (c : Cell) (v : {v : N.Site // cell v=c}) :
    localWire N cell edgeID portID owners (pathSupply N cell edgeID portID owners slot bank) q c
      (privateWires N cell size c (raw c)) v = pathEdges slot (rawPath N cell edgeID state owners q raw) v.val := by
  let old := fun v : N.Site => (state v).program
  let g := fun c => privateWires N cell size c (raw c)
  let prior : RawWork N cell old := fun c => Fin.append (g c) (fun _ => false)
  have prefixEq (c : Cell) : privateWires N cell (fun v => (old v).work) c (prior c) = g c := by
    funext i
    exact Fin.append_left _ _ i
  have interior : insideOfRaw N cell edgeID old prior = fun c => guessedWords N cell c edgeID (g c) := by
    funext c
    exact congrArg (guessedWords N cell c edgeID) (prefixEq c)
  funext e j
  have hw := wire_ends N cell c edgeID portID old bank (routedEnds N cell owners slot q) prior v e j
  change (wire N cell c edgeID portID v e j).elim (privateWires N cell (fun u => (old u).work) c (prior c))
      (pathSupply N cell edgeID portID owners slot bank q c) =
    siteWord N cell v.val e (insideOfRaw N cell edgeID old prior) (routedEnds N cell owners slot q) j at hw
  rw [prefixEq,interior] at hw
  exact hw

/-- Every supplied exterior bit of this site's sparse table agrees with
the separately delivered free-group word used in the tagged expansion. -/
theorem localPort_path (c : Cell) (v : {v : N.Site // cell v=c}) :
    localPort N cell edgeID portID owners (pathSupply N cell edgeID portID owners slot bank) q c v =
      fun (p : Attached N v.val) => bank p.val := by
  funext p j
  exact supplied_at N cell c edgeID portID bank (routedEnds N cell owners slot q)
    (.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩) j

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPrivateCoreEquiv.lean
section

/-! # Recovering one fully tagged mathematical assignment from the checked private banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D ns ne np n d blocks b h K s : ℕ} {P Cell J Param Gadget Team : Type} [Fintype P] [Fintype Cell]
    [DecidableEq Cell] {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Cell)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (bank : Ports bits')
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))

local notation3 "size" => placedSize N state
local notation3 "supply" => pathSupply N cell edgeID portID owners slot bank
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)
local notation3 "expected" => taggedExpected N cell edgeID portID state host slabs mult owners supply number tags model
local notation3 "extract" => extractBottom N cell siteID size owners slabs mult whereAt
local notation3 "Bank" => (c : Cell) → Fin (externalBase N cell c size) → Bool
local notation3 "full" => taggedCellsEquiv N cell siteID edgeID portID state host slabs mult birthWidth owners supply number tags model

/-- The physical prefix supplied both endpoint zero pins and a successful
original site table with its uniquely completed staging bank in every cell. -/
def CorePassed (q : Routed (b:=b) (s:=s) owners) (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    Prop :=
  let z := extract q raw
  let g := fun c => privateWires N cell size c (raw c)
  Path.Pins N cell slot (rawPath N cell edgeID state owners q raw) ∧
    ∀ c (v : {v : N.Site // cell v=c}), (tags z) v.val (localWire N cell edgeID portID owners supply q c (g c) v)
      (localPort N cell edgeID portID owners supply q c v) ≠ 0 ∧
      siteWords N cell c siteID size (privateStaging N cell size c (raw c)) v = expected z q c (g c) v

local notation3 "passes" => CorePassed N cell siteID edgeID portID state host slabs mult birthWidth owners slot bank number tags model

variable (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- The physical predicate splits into its stage-image condition and
the very tag guard used in the polynomial expansion. -/
theorem corePassed_iff (q : Routed (b:=b) (s:=s) owners) (raw : Bank) :
    passes q raw ↔
      (∀ c, siteWords N cell c siteID size (privateStaging N cell size c (raw c)) =
        expected (extract q raw) q c (privateWires N cell size c (raw c))) ∧
      pathTag N cell slot (tags (extract q raw)) bank pos (rawPath N cell edgeID state owners q raw) ≠ 0 := by
  let z := extract q raw
  let path := rawPath N cell edgeID state owners q raw
  rw [pathTag_nonzero_iff]
  constructor
  · rintro ⟨pad,good⟩
    refine ⟨fun c => funext fun v => (good c v).2,pad,?_⟩
    intro v
    have live := (good (cell v) ⟨v,rfl⟩).1
    rw [localWire_path,localPort_path] at live
    exact live
  · rintro ⟨staging,pad,alive⟩
    refine ⟨pad,fun c v => ⟨?_,congrFun (staging c) v⟩⟩
    rw [localWire_path,localPort_path]
    exact alive v.val

/-- Every true physical core with all pads, cells and staged words checked
has exactly one bottom witness and one passing cube path, and conversely.
No field evaluation or total-count hypothesis is used by this bijection. -/
noncomputable def coreEquiv :
    {a : Routed (b:=b) (s:=s) owners × Bank // passes a.1 a.2} ≃
      (Σ z : BottomChoices slabs mult, {p : Path N cell n d blocks b h K s // pathTag N cell slot (tags z) bank pos p ≠ 0}) := by
  let Native := CheckedCells N cell siteID size owners expected extract
  let good := fun p : BottomChoices slabs mult × Path N cell n d blocks b h K s =>
    pathTag N cell slot (tags p.1) bank pos p.2 ≠ 0
  let e : {a : Routed (b:=b) (s:=s) owners × Bank // passes a.1 a.2} ≃ {u : Native // good (full u)} :=
    { toFun a := by
        have ok := (corePassed_iff N cell siteID edgeID portID state host slabs mult birthWidth owners slot bank number tags
          model pos a.val.1 a.val.2).mp a.property
        exact ⟨⟨a.val.1,a.val.2,ok.1⟩,ok.2⟩
      invFun u := ⟨(u.val.1,u.val.2.val),(corePassed_iff N cell siteID edgeID portID state host slabs mult birthWidth
        owners slot bank number tags model pos u.val.1 u.val.2.val).mpr ⟨u.val.2.property,u.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let rest : {p // good p} ≃ (Σ z : BottomChoices slabs mult, {p : Path N cell n d blocks b h K s //
      pathTag N cell slot (tags z) bank pos p ≠ 0}) :=
    ⟨fun p => ⟨p.val.1,p.val.2,p.property⟩,fun p => ⟨(p.1,p.2.val),p.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact (e.trans (Equiv.subtypeEquivOfSubtype (p:=good) full)).trans rest

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRegisteredRoutedEnds.lean
section

/-! # Recovering both routed endpoints at the original receiving team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Packing.Inherited.Placement Diagonal.CellEntries

variable {n d blocks K h b s : ℕ} {Team : Type}
    {registered resident : (Packet n d blocks → Selector n K h) → Fin d → Team}

/-- The entire returned route, including every assigned word, indexed by the equal registered owner. -/
def Routed.atRegisteredOwner (physical : Routed (b:=b) (s:=s) resident) (names : registered=resident) :
    Routed (b:=b) (s:=s) registered := by
  cases names
  exact physical

/-- The heterogeneously equal physical return recovers the submitted route at its original type. -/
theorem Routed.atRegisteredOwner_eq (physical : Routed (b:=b) (s:=s) resident)
    (names : registered=resident) {original : Routed (b:=b) (s:=s) registered} (same : HEq physical original) :
    physical.atRegisteredOwner names=original := by
  cases names
  exact eq_of_heq same

/-- Both endpoint words at every live bit agree after changing the owner index of the original route. -/
theorem Routed.ends_atRegisteredOwner {D : ℕ} {P Cell : Type}
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (physical : Routed (b:=b) (s:=s) resident) (names : registered=resident) :
    routedEnds N cell registered slot (physical.atRegisteredOwner names)=routedEnds N cell resident slot physical := by
  cases names
  rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalCellFiniteTagged.lean
section

/-! # The native cell guard classifies the true finite owner's staged physical term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse Diagonal.CellEntries
open scoped Classical

variable {D m np ns C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (c : Fin C)
variable (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np)
variable (state : Site.Programs N) (owner : Fin ns → ℕ)
local notation3 "key" => fun v => (cell v).val
local notation3 "progs" => fun v => (state v).program
local notation3 "size" => fun v => (state v).program.size
local notation3 "widths" => FinalReports.bank_sizes N cell progs c

private def recast {s : Site} {x y : Fin s.incoming → Bool} {Param Gadget : Type*}
    {ok : (Fin s.work → Bool) → Prop} {tag : Entry Param Gadget} {num : Gadget ↪ ℕ}
    (eq : x=y) (h : s.TagRead y ok tag num) : s.TagRead x ok tag num where
  work := h.work
  observations := h.observations
  chosen := h.chosen
  read g os good := eq ▸ h.read g os good
  count := h.count

/-- Every site of the finite cell appears in its native sorted owner list. -/
theorem mem_sites_of_owner {V : Type} (id : V ↪ Fin ns) (owner : Fin ns → ℕ) (v : V) (c : ℕ) (atCell : owner (id v)=c) :
    v ∈ sites id owner c :=
  List.mem_filterMap.mpr ⟨id v,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [atCell]⟩,Function.partialInv_left id.injective v⟩

/-- The actual merged directory reads the supplied, wire and site banks of the
original finite cell. Passing characterizes all its owned physical sites, even
when its public row list is empty or some site emits no observations. -/
theorem guarded_finite_tagged_iff {Param Gadget : Type*} (number : Gadget ↪ ℕ)
    (tag : N.Site → Entry Param Gadget) (compatible : (v : N.Site) → (Fin (state v).birth.work → Bool) → Prop)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c size) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (read : (v : {v : N.Site // cell v=c}) → (state v.val).birth.TagRead
      ((state v.val).retention.readInput (Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size))
      (compatible v.val) (tag v.val) number)
    (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (selected : ∀ v : {v : N.Site // cell v=c}, compatible v.val ((state v.val).originalWord (siteWords N cell c siteID size a v)))
    (out : List (Bool × Option ℕ)) :
    let live := sites siteID owner c.val
    let obs := fun v : N.Site => if hv : cell v=c then (read ⟨v,hv⟩).observations else []
    (directory owner N key siteID edgeID portID progs c.val reports).guardedObservations
      (lookup (bank N cell c size g a x)) = some out ↔
      live.flatMap obs=out ∧ ∀ v : {v : N.Site // cell v=c},
        let inputs := Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size
        tag v.val ≠ 0 ∧ siteWords N cell c siteID size a v =
          Fin.append ((state v.val).retention.complete inputs (read v).work) inputs := by
  intro live obs
  let fromNat (v : {v : N.Site // key v=c.val}) : {v : N.Site // cell v=c} := ⟨v.val,Fin.ext v.property⟩
  let gn := g ∘ Fin.cast widths.1
  let xn := x ∘ Fin.cast widths.2.2
  let an := a ∘ Fin.cast widths.2.1
  let actual (v : {v : N.Site // cell v=c}) := Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size
  let native (v : {v : N.Site // key v=c.val}) := currentInput N key edgeID portID state c.val gn xn v
  have inputEq (v : {v : N.Site // key v=c.val}) : native v = actual (fromNat v) :=
    congrArg (· ∘ Fin.cast (state v.val).size) (FinalTies.canonical_nat N cell c progs edgeID portID (fromNat v) g x)
  let numRead (v : {v : N.Site // key v=c.val}) :=
    recast (congrArg (state v.val).retention.readInput (inputEq v)) (read (fromNat v))
  have siteEq (v : {v : N.Site // key v=c.val}) :
      siteWords N key c.val siteID size an v = siteWords N cell c siteID size a (fromNat v) :=
    FinalTies.siteWords_nat N cell c progs siteID a (fromNat v)
  have sel (v : {v : N.Site // key v=c.val}) :
      compatible v.val ((state v.val).originalWord (siteWords N key c.val siteID size an v)) := by
    rw [siteEq v]
    exact selected (fromNat v)
  have checked := guarded_tagged_iff N key siteID edgeID portID state owner c.val gn xn number tag compatible
    numRead reports ho birthLocal schema relative an sel out
  let chunks := fun v : N.Site => if hv : key v=c.val then (numRead ⟨v,hv⟩).observations else []
  have same : live.flatMap chunks=live.flatMap obs := by
    apply List.flatMap_congr
    intro v hv
    have he := (ho v).symm.trans (site_owner siteID owner hv)
    have eqn : cell v=c := Fin.ext he
    simp only [chunks,obs,dite_eq_left (show key v=c.val from he),dite_eq_left eqn]
    rfl
  have banks := FinalTies.bank_nat N cell c progs g a x
  change bank N key c.val size gn an xn=bank N cell c size g a x at banks
  constructor
  · intro returned
    obtain ⟨flat,all⟩ := checked.mp (banks ▸ returned)
    refine ⟨same.symm.trans flat,?_⟩
    intro v
    have hv := mem_sites_of_owner siteID owner v.val c.val ((ho v.val).trans (congrArg Fin.val v.property))
    let vn : {v : N.Site // key v=c.val} := ⟨v.val,congrArg Fin.val v.property⟩
    have one := all v.val hv
    change tag v.val≠0 ∧ siteWords N key c.val siteID size an vn =
      Fin.append ((state v.val).retention.complete (native vn) (read v).work) (native vn) at one
    rw [siteEq vn,inputEq vn] at one
    exact one
  · rintro ⟨flat,all⟩
    rw [← banks]
    apply checked.mpr
    refine ⟨same.trans flat,?_⟩
    intro v hv
    let vn : {v : N.Site // key v=c.val} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
    change tag v≠0 ∧ siteWords N key c.val siteID size an vn =
      Fin.append ((state v).retention.complete (native vn) (read (fromNat vn)).work) (native vn)
    rw [siteEq vn,inputEq vn]
    exact all (fromNat vn)

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTaggedNativeCellGuard.lean
section

/-! # The native cell guard for arbitrary, initially unvalidated raw private bits

The source witness is extracted from the actual finite private vector. Its
carried birth predicate holds even if the vector fails a later wiring check.
The merged checked directory then recognizes exactly the physical nonzero
tags and the expected complete site words for that extracted witness.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open scoped Classical

variable {D ns ne np C : ℕ} {P J Param Gadget : Type} [Fintype P]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (supply : Routed (b:=b) (s:=s) owners → ∀ c, Fin (suppliedSize N cell c) → Bool)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))
    (q : Routed (b:=b) (s:=s) owners) (c : Fin C)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 "size" => placedSize N state
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)
local notation3 "z" => extractBottom N cell siteID size owners slabs mult whereAt q raw
local notation3 "g" => privateWires N cell size c (raw c)
local notation3 "a" => privateStaging N cell size c (raw c)
local notation3 "here" => tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g
local notation3 "entry" => (fun v : {v : N.Site // cell v=c} =>
  tags z v.val (localWire N cell edgeID portID owners supply q c g v) (localPort N cell edgeID portID owners supply q c v))
local notation3 "expected" => taggedExpected N cell edgeID portID state host slabs mult owners supply number tags model

private def retag {s : Site} {x : Fin s.incoming → Bool} {ok : (Fin s.work → Bool) → Prop}
    {newTag oldTag : Entry Param Gadget} {number : Gadget ↪ ℕ} (eq : newTag=oldTag) (r : Site.TagRead s x ok oldTag number) : Site.TagRead s x ok newTag number where
  work := r.work
  observations := r.observations
  chosen := r.chosen
  read u os h := eq ▸ r.read u os h
  count := eq ▸ r.count

/-- For each finite cell, the authentic compact guard pins the unique complete
staging words of the extracted source and the exact true tag observations. -/
theorem tagged_native_cell_guard (owner : Fin ns → ℕ) (reports : List (List ℕ))
    (ho : ∀ v, owner (siteID v)=(cell v).val) (birthLocal : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes)
    (out : List (Bool × Option ℕ)) :
    let live := FinalCell.sites siteID owner c.val
    let chunks := fun v : N.Site => if hv : cell v=c then (here ⟨v,hv⟩).observations else []
    (FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program)
      c.val reports).guardedObservations (lookup (bank N cell c size g a (supply q c))) = some out ↔
      live.flatMap chunks=out ∧ (∀ v : {v : N.Site // cell v=c}, entry v ≠ 0) ∧
        siteWords N cell c siteID size a = expected z q c g := by
  intro live chunks
  let tag := fun v : N.Site => if hv : cell v=c then entry ⟨v,hv⟩ else 0
  let ok := fun (v : N.Site) (w : Fin (state v).birth.work → Bool) =>
    carryPred host (birthPredicate slabs mult z) v (extendWork w)
  let read := fun v : {v : N.Site // cell v=c} =>
    retag (show tag v.val=entry v from dite_eq_left v.property) (here v)
  have sel (v : {v : N.Site // cell v=c}) : ok v.val ((state v.val).originalWord (siteWords N cell c siteID size a v)) := by
    obtain ⟨v,rfl⟩ := v
    exact extracted_compatible slabs mult N cell siteID state host birthWidth owners q raw v
  have native := FinalCell.guarded_finite_tagged_iff N cell c siteID edgeID portID state owner number tag ok g a (supply q c)
    read reports ho birthLocal schema relative sel out
  apply native.trans
  constructor
  · rintro ⟨flat,each⟩
    refine ⟨flat,?_,funext fun v => (each v).2⟩
    intro v
    have nz := (each v).1
    simpa only [tag,dite_eq_left v.property] using nz
  · rintro ⟨flat,nonzero,staging⟩
    refine ⟨flat,fun v => ⟨?_,congrFun staging v⟩⟩
    simpa only [tag,dite_eq_left v.property] using nonzero v

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeCorePaths.lean
section

/-! # Bijection between actual guarded private cores and the tagged cube paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open scoped Classical

set_option maxHeartbeats 1600000

variable {D C ns ne np n d blocks b h K s : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits')
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))

local notation3 "size" => placedSize N state
local notation3 "supply" => pathSupply N cell edgeID portID owners slot ports
local notation3 "Bank" => (c : Fin C) → Fin (externalBase N cell c size) → Bool
local notation3 "passes" => CorePassed N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number tags model

variable (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))

/-- The actual zero padding and successful compact cell guards on a
complete distributed choice and its initially unchecked private vectors. -/
def GuardedCores (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    Prop :=
  Path.Pins N cell slot (rawPath N cell edgeID state owners q raw) ∧ ∀ c : Fin C, ∃ out,
    (FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program)
      c.val (reports c)).guardedObservations (lookup (bank N cell c size (privateWires N cell size c (raw c))
        (privateStaging N cell size c (raw c)) (supply q c))) = some out

local notation3 "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports
variable (ho : ∀ v, owner (siteID v)=(cell v).val) (birthLocal : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes)

include ho birthLocal schema relative in
/-- All emitted private directories pass exactly on the canonical staged
vectors of the nonzero mathematical source sites. -/
theorem guardedCores_iff (q : Routed (b:=b) (s:=s) owners) (raw : Bank) :
    guard q raw ↔ passes q raw := by
  constructor
  · rintro ⟨pads,guarded⟩
    refine ⟨pads,?_⟩
    intro c v
    obtain ⟨out,ok⟩ := guarded c
    have result := (tagged_native_cell_guard N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model q c raw owner (reports c) ho birthLocal schema relative out).mp ok
    exact ⟨result.2.1 v,congrFun result.2.2 v⟩
  · rintro ⟨pads,sites⟩
    refine ⟨pads,?_⟩
    intro c
    let z := extractBottom N cell siteID size owners slabs mult (fun _ j => retainedLocation N state host slabs mult birthWidth j) q raw
    let g := privateWires N cell size c (raw c)
    let read := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g
    let out := (FinalCell.sites siteID owner c.val).flatMap (fun v => if hv : cell v=c then (read ⟨v,hv⟩).observations else [])
    refine ⟨out,(tagged_native_cell_guard N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model q c raw owner (reports c) ho birthLocal schema relative out).mpr ?_⟩
    exact ⟨rfl,fun v => (sites c v).1,funext fun v => (sites c v).2⟩

variable (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- Reindex the genuine physical cell-core domain by precisely the passing
tagged paths of (11.2). Every private original and every allocated packet
choice appears once, even when its eventual field coefficient is zero. -/
noncomputable def nativeCoreEquiv :
    {a : Routed (b:=b) (s:=s) owners × Bank // guard a.1 a.2} ≃
      (Σ z : BottomChoices slabs mult, {p : Path N cell n d blocks b h K s // pathTag N cell slot (tags z) ports pos p ≠ 0}) :=
  (Equiv.subtypeEquivRight (p:=fun a : Routed (b:=b) (s:=s) owners × Bank => guard a.1 a.2)
    (q:=fun a : Routed (b:=b) (s:=s) owners × Bank => passes a.1 a.2) fun a => guardedCores_iff N cell siteID edgeID portID state host slabs mult birthWidth
    owners slot ports number tags model owner reports ho birthLocal schema relative a.1 a.2).trans
    (coreEquiv N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number tags model pos)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedGuards.lean
section

/-! # The padded routed domain of the physical private-cell checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited

variable {D C ns ne np n d blocks b h K s : ℕ} {P Team : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))

/-- The exact two native padding checks on the shared/private words of a
distributed selector assignment. This is the predicate used by the physical
control-family cut before report and private choices are indexed. -/
def RoutedPins (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (q : Routed (b:=b) (s:=s) owners) : Prop :=
  ∀ i ∉ Set.range slot,readEnd (fun z => Scatter.Assignment.lookup q.2 (.inl z))
    (fun v e j => Scatter.Assignment.lookup q.2 (.inr (.inl (v,e,j)))) false i=false ∧
    readEnd (fun z => Scatter.Assignment.lookup q.2 (.inl z))
      (fun v e j => Scatter.Assignment.lookup q.2 (.inr (.inl (v,e,j)))) true i=false

/-- All proposed original private core vectors at the already pinned routed
assignments. No staging or private cell guard is tested in this domain. -/
abbrev PinnedRaw := {q : Routed (b:=b) (s:=s) owners // RoutedPins N cell owners slot q} ×
  ((c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

theorem routedPins_iff (q : Routed (b:=b) (s:=s) owners)
    (z : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    RoutedPins N cell owners slot q ↔ Path.Pins N cell slot (rawPath N cell edgeID state owners q z) := Iff.rfl

local notation3 (prettyPrint := false) "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports

/-- Subtotal address lists are consumed by the subsequent count check.
The endpoint and local factor guards depend only on the private bank,
the factor boxes, and their ordered records. -/
theorem guardedCores_report_irrel (other : Fin C → List (List ℕ))
    (a : Routed (b := b) (s := s) owners) (z : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    guard a z ↔ GuardedCores N cell siteID edgeID portID state owners slot ports owner other a z := Iff.rfl

/-- The successful private directory already certifies the endpoint padding of
its routed input. Forgetting the repeated proof preserves both the whole routed
assignment and the original unchecked bank on each physical cell. -/
def pinnedGuardsEquiv :
    {a : PinnedRaw (s := s) N cell state owners slot // guard a.1.val a.2} ≃
      {a : Routed (b:=b) (s:=s) owners × ((c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) //
        guard a.1 a.2} where
  toFun a := ⟨(a.val.1.val,a.val.2),a.property⟩
  invFun a := ⟨(⟨a.val.1,(routedPins_iff N cell edgeID state owners slot a.val.1 a.val.2).mpr a.property.1⟩,a.val.2),a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeCoreDirectory.lean
section

/-! # Shared physical coordinates for a signed column on a fixed public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited
open scoped Classical

/-- The private sites, rows, live slots, and team scheduler shared by the
public preparation and the path decoder. A concrete signed history computes
all fields from its retained rows and its physical packet. -/
structure CoreDirectory {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (n d blocks b h K r : ℕ) where
  /-- Public reduced cells, including empty cells. -/
  cells : ℕ
  /-- Padded row directories of the terminal machine. -/
  siteRows : ℕ
  /-- Padded number of cable directory entries. -/
  edgeRows : ℕ
  /-- Padded number of external word identifiers. -/
  portRows : ℕ
  /-- Cell ordinal of each present site. -/
  cell : N.Site → Fin cells
  /-- Public sparse names of each present site, cable and external word. -/
  siteID : N.Site ↪ Fin siteRows
  /-- Address of a retained cable. -/
  edgeID : N.Edge ↪ Fin edgeRows
  /-- Address of a placed external word. -/
  portID : P ↪ Fin portRows
  /-- Actual private program, including retained original work ranges. -/
  programs : Site.Programs N
  /-- Team charged for each group on the chosen selectors. -/
  owners : (Packet n d blocks → Selector n K h) → Fin d → Fin (r+1)
  /-- Occupied live slots in the publicly allocated padded block rectangle. -/
  slot : LiveBit N cell ↪ Slot n d blocks (h*b)

namespace CoreDirectory

variable {D n d blocks b h K r : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (B : CoreDirectory N n d blocks b h K r)

/-- The routed cube bits after the two actual endpoint padding tests. -/
abbrev Route (symbols : ℕ) := {u : Routed (b:=b) (s:=symbols) B.owners // RoutedPins N B.cell B.owners B.slot u}

/-- Arbitrary guessed original wires and proposed retained work bits before the cell checks. -/
abbrev Bank := (c : Fin B.cells) → Fin (externalBase N B.cell c (placedSize N B.programs)) → Bool

/-- Read owners on occupied sparse rows. Empty row addresses have no private cells. -/
noncomputable def owner (i : Fin B.siteRows) : ℕ := ((Function.partialInv B.siteID i).map (fun v => (B.cell v).val)).getD 0

@[simp] theorem owner_site (v : N.Site) : B.owner (B.siteID v) = (B.cell v).val := by
  simp [owner,Function.partialInv_left B.siteID.injective]

/-- At a fixed raw pin the guard tests the routed endpoint bits and each
original ordered factor check on the same local bank. The report count
addresses enter when a returning report is checked against its observations. -/
def Guard {symbols : ℕ} (pin : Ports bits) (x : B.Route symbols × B.Bank) : Prop :=
  GuardedCores N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin B.owner (fun _ => []) x.1.val x.2

end CoreDirectory
end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalGuardedOwnerCongr.lean
section

/-! # Guard evaluation is independent of unused public owner rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellSparse BankBoxOrdinal
open scoped Classical

variable {V : Type} {ns : ℕ} (row : V ↪ Fin ns) (owner owner' : Fin ns → ℕ)
    (same : ∀ v, owner (row v) = owner' (row v))

include same in
/-- Reading a physical owner table in row order selects the same site list
whenever its entries at occupied indices agree. -/
theorem sites_congr_occupied (c : ℕ) : sites row owner c = sites row owner' c := by
  unfold sites
  generalize List.finRange ns = indices
  induction indices with
  | nil => rfl
  | cons i is ih =>
    cases hi : Function.partialInv row i with
    | none =>
      by_cases h : owner i = c <;> by_cases h' : owner' i = c <;> simp [h,h',hi,ih]
    | some v =>
      have live : row v = i := (row.injective.isPartialInv v i).mp hi
      have eqn : owner i = owner' i := live ▸ same v
      by_cases h : owner' i = c <;> simp [eqn,h,hi,ih]

include same in
/-- The stable prefix of boxes counts only occupied slots preceding the
selected site and therefore has the same absolute directory ordinal. -/
theorem firstBox_congr_occupied (state : V → Site) (v : V) :
    firstBox row owner state v = firstBox row owner' state v := by
  unfold firstBox base
  apply Finset.sum_congr rfl
  intro i _
  cases hi : Function.partialInv row i with
  | none => simp [slots,hi]
  | some u =>
    have live : row u = i := (row.injective.isPartialInv u i).mp hi
    rw [←live,same u,same v]

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : N.Site → Site)

/-- The whole compiled cell directory is unchanged on varying owner bits
outside the physical site's image. All merged box references remain correct. -/
theorem directory_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (c : ℕ) (reports : List (List ℕ)) :
    directory owner N cell siteID edgeID portID state c reports =
      directory owner' N cell siteID edgeID portID state c reports := by
  unfold directory
  rw [sites_congr_occupied siteID owner owner' agree,funext (firstBox_congr_occupied siteID owner owner' agree state)]

/-- The private record guard reads the compiled box and record sections;
changing the later subtotal address vectors leaves its observations equal. -/
theorem guardedObservations_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (c : ℕ) (reports reports' : List (List ℕ)) (bank : ℕ → Bool) :
    (directory owner N cell siteID edgeID portID state c reports).guardedObservations bank =
      (directory owner' N cell siteID edgeID portID state c reports').guardedObservations bank := by
  rw [directory_congr_occupied N cell siteID edgeID portID state owner owner' agree c reports]
  rfl

end Packing.Inherited.FinalCell

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Diagonal.CellEntries CellSparse
open scoped Classical

variable {D C ns ne np n d blocks b h K s : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)

/-- The joint raw-bank guard on each real cell can be frozen at the true
owner of each occupied vertex; all unused owner rows and all later tally
address vectors are immaterial to this exact Boolean path predicate. -/
theorem guardedCores_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (reports reports' : Fin C → List (List ℕ)) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    GuardedCores N cell siteID edgeID portID state owners slot ports owner reports q raw ↔
      GuardedCores N cell siteID edgeID portID state owners slot ports owner' reports' q raw := by
  unfold GuardedCores
  apply and_congr_right
  intro _
  apply forall_congr'
  intro c
  rw [FinalCell.guardedObservations_congr_occupied N (fun v => (cell v).val) siteID edgeID portID
    (fun v => (state v).program) owner owner' agree c.val (reports c) (reports' c)]

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDirectoryGuardedPaths.lean
section

/-! # Reconstruction inside an addressed private cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D n d blocks b h K s r : ℕ} {P J Param Gadget Hidden : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K r)

/-- The path guard of the actual addressed slot table, independent of where
the final tally is written. -/
abbrev Passing (table : N.Tables (Entry Param Gadget)) (x : Ports bits) (pos : TableEntry n b h K s → Gadget) :=
  {v : Path N B.cell n d blocks b h K s // pathTag N B.cell B.slot table x (fun _ => pos) v ≠ 0}

variable (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (num : Gadget ↪ ℕ) (hidden : BottomChoices slabs mult ≃ Hidden)
    (table : Hidden → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N B.edgeID B.portID B.programs (table (hidden z)) num
      (carryPred host (birthPredicate slabs mult z)))
    (legal : ∀ x, (B.programs x).birth.Local ∧ (B.programs x).program.Schema ∧ (B.programs x).program.RelativeBoxes)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget)

/-- Decode from the common named directory without expanding the public
route's gate or label computation. -/
noncomputable def guardedPathEquiv :
    {u : B.Route s × B.Bank // B.Guard x u} ≃ (Σ z : Hidden, B.Passing (table z) x pos) :=
  (pinnedGuardsEquiv N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot x B.owner (fun _ => [])).trans
    ((nativeCoreEquiv N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths B.owners B.slot x
      num (fun z => table (hidden z)) model B.owner (fun _ => []) B.owner_site (fun i => (legal i).1)
      (fun i => (legal i).2.1) (fun i => (legal i).2.2) (fun _ => pos)).trans
        (Equiv.sigmaCongrLeft (β := fun z => B.Passing (table z) x pos) hidden))

/-- The retained work and physical route read back from one private bank,
with no evaluation of the finite-field reader or of any scalar. -/
def Reads (v : B.Route s × B.Bank) (z : Hidden) (path : Path N B.cell n d blocks b h K s) : Prop :=
  z = hidden (extractBottom N B.cell B.siteID (placedSize N B.programs) B.owners slabs mult
    (fun _ j => retainedLocation N B.programs host slabs mult widths j) v.1.val v.2) ∧
    path = rawPath N B.cell B.edgeID B.programs B.owners v.1.val v.2

/-- The recovered original and cube coordinates are the retained work prefix
and the routed slot/private-wire payload read from the source bank. -/
theorem guardedPathEquiv_reads (v : {u : B.Route s × B.Bank // B.Guard x u}) :
    let out := B.guardedPathEquiv host slabs mult widths num hidden table model legal x pos v
    out.1 = hidden (extractBottom N B.cell B.siteID (placedSize N B.programs) B.owners slabs mult
      (fun _ j => retainedLocation N B.programs host slabs mult widths j) v.val.1.val v.val.2) ∧
    out.2.val = rawPath N B.cell B.edgeID B.programs B.owners v.val.1.val v.val.2 := ⟨rfl,rfl⟩

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeMeanPaths.lean
section

/-! # Recovered original witnesses and passing paths on the selected native cube placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

set_option maxHeartbeats 1600000

variable {D C ns ne np n d b h K s exp r : ℕ} {P J Param Gadget Team Hidden A : Type}
    [Fintype P] [Fintype Team] [Fintype Param] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (teams : Fin (r+1) ≃ Team) (recv : A → Fin C) (w : A → ℕ)
    {eCount : ℕ} (ord : N.CrossingEdge cell ≃ Fin eCount) (cs : List (Fin C)) (nodup : cs.Nodup)
    (cover : cs.toFinset=Finset.univ) (hd : 0<d) (hb : 0<h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (d^(n+1)))
    (ports : Ports bits) (number : Gadget ↪ ℕ) (hidden : BottomChoices slabs mult ≃ Hidden)
    (terms : Hidden → Tracked Team Param Gadget exp N)
    (model : ∀ z, TagModels N edgeID portID state (terms (hidden z)).tags number (carryPred host (birthPredicate slabs mult z)))
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))
    (ho : ∀ v, owner (siteID v)=(cell v).val) (birthLocal : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes)
    (pos : TableEntry n b h K s → Gadget)

local notation3 "packet" => PacketPlacement.ofNativeMean (K:=K) teams s N cell recv w ord cs nodup cover hd hb budget
local notation3 "slot" => meanPackedEmbedding N cell recv w ord cs nodup cover n d hd hb budget
local notation3 "owns" => (fun sel : Packet n d (blocksFor W (h*b) (d^(n+1))) → Selector n K h => greedyOwner r b s (meanPackedLabel N cell recv w cs n d hd) recv w sel)
local notation3 "size" => placedSize N state
local notation3 "Bank" => (c : Fin C) → Fin (externalBase N cell c size) → Bool
local notation3 "checks" => GuardedCores N cell siteID edgeID portID state owns slot ports owner reports

/-- For the exact bins and first-minimum ownership scanned by the native
program, recover the original fine witnesses and the full passing packet path.
The team numbering belongs to the mathematical tensor. The routed payloads
use the actual physical team numbers. -/
noncomputable def nativeMeanCoreEquiv :
    {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2} ≃
      (Σ z : Hidden, PacketPlacement.Passing packet (terms z) ports pos) := by
  let changeWitness := Equiv.sigmaCongrLeft (β:=fun z : Hidden => PacketPlacement.Passing packet (terms z) ports pos) hidden
  exact (nativeCoreEquiv N cell siteID edgeID portID state host slabs mult birthWidth owns slot ports
    number (fun z => (terms (hidden z)).tags) model owner reports ho birthLocal schema relative (fun _ => pos)).trans changeWitness

local notation3 "decoded" => nativeMeanCoreEquiv N cell siteID edgeID portID state host slabs mult birthWidth teams recv w
  ord cs nodup cover hd hb budget ports number hidden terms model owner reports ho birthLocal schema relative pos

/-- The map reads the actual independent original fine bits from the retained
physical work prefixes, in the selected bottom witness enumeration. -/
theorem nativeMeanCoreEquiv_hidden (a : {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2}) :
    (decoded a).1 = hidden (extractBottom N cell siteID size owns slabs mult
      (fun _ j => retainedLocation N state host slabs mult birthWidth j) a.val.1 a.val.2) := rfl

/-- The recovered path uses the received payload itself and the actually
guessed private wires of every cell. -/
theorem nativeMeanCoreEquiv_path (a : {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2}) :
    (decoded a).2.val = rawPath N cell edgeID state owns a.val.1 a.val.2 := rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedGuardedHistory.lean
section

/-! # Original verifier choices on a fixed accepted public history

The positive program first chooses one shared history. Within its fiber the
guarded integer cell assignments are equivalent to the actual summands of the
numbered expansion. The raw field values do not affect this equivalence. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance guardedHistoryBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open BorderVNP.Cube.Physical NativeAssignments Packing.CellAddresses Packing.BottomReports
open Packing.Inherited Site.Programs ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar

variable (q : (packHistory bottom M.epoch T).Index)
    (code : PairedParameters k s ↪ ℕ) {ns se np : ℕ} (origSite : (W.routedFine position).Site ↪ Fin ns)
    (origEdge : (W.routedFine position).Edge ↪ Fin se) (origPort : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)

local notation3 (prettyPrint := false) "net" => network p fit position free count M bottom installed q
local notation3 (prettyPrint := false) "occurrences" => tags p fit W position free count M bottom installed y hy pos hg q
local notation3 (prettyPrint := false) "leaves" => (EnrichedOuter.fan S)^T
local notation3 (prettyPrint := false) "origins" => Fin leaves × (Fin axes → Deck (gridDepth+2))
local notation3 (prettyPrint := false) "slabs" => fun j : origins => W.seedSlab position code origSite origEdge origPort j.2
local notation3 (prettyPrint := false) "decode" => W.bottomChoicesEquiv position origEdge slabs (fun _ => rfl)
local notation3 (prettyPrint := false) "teams" => (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count).symm

variable {cells cn cd cb ch cK cs sv ed pt demand : ℕ}
    (tile : (network p fit position free count M bottom installed q).Site → Fin cells)
    (siteID : (network p fit position free count M bottom installed q).Site ↪ Fin sv)
    (edgeID : (network p fit position free count M bottom installed q).Edge ↪ Fin ed)
    (portID : FreeBlock R (tileCount axes gridDepth) ↪ Fin pt)
    (state : Site.Programs (network p fit position free count M bottom installed q))
    (host : (Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2))) ↪
      (network p fit position free count M bottom installed q).Site)
    (recv : Fin demand → Fin cells) (demandWidth : Fin demand → ℕ)
    {edges : ℕ} (cross : (network p fit position free count M bottom installed q).CrossingEdge tile ≃ Fin edges)
    (hd : 0 < cd) (hb : 0 < ch*cb) {load : ℝ} {cellBound : ℕ}
    (budget : PackedLabelBudget (network p fit position free count M bottom installed q) tile recv demandWidth
      load cellBound (cd^(cn+1)))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))
    (num : Gadget ↪ ℕ) (owner : Fin sv → ℕ) (report : Fin cells → List (List ℕ))

local notation3 (prettyPrint := false) "orderC" => List.finRange cells
private theorem all_cells (c : ℕ) : (List.finRange c).toFinset = Finset.univ := by ext; simp
local notation3 (prettyPrint := false) "placement" => PacketPlacement.ofNativeMean (K := cK) teams cs net tile recv demandWidth cross orderC
  (List.nodup_finRange _) (all_cells _) hd hb budget
local notation3 (prettyPrint := false) "slots" => meanPackedEmbedding net tile recv demandWidth cross orderC (List.nodup_finRange _)
  (all_cells _) cn cd hd hb budget
local notation3 (prettyPrint := false) "owners" => fun sel : Packet cn cd (blocksFor load (ch*cb) (cd^(cn+1))) → Selector cn cK ch =>
  greedyOwner R cb cs (meanPackedLabel net tile recv demandWidth orderC cn cd hd) recv demandWidth sel
local notation3 (prettyPrint := false) "cellBank" => (c : Fin cells) → Fin (externalBase net tile c (placedSize net state)) → Bool
local notation3 (prettyPrint := false) "guard" => GuardedCores net tile siteID edgeID portID state owners slots bank owner report

/-- Recover the original private assignment of every verifier copy and one
passing path of the exact packet on this history. Both directions use the
same original fine cable numbering and physical shared payload. -/
noncomputable def guardedMeanHistoryEquiv
    (widths : ∀ j : origins, (state (host j)).birth.work = copies*(slabs j).stride)
    (model : ∀ z, TagModels net edgeID portID state (occurrences (decode z)).tags num
      (carryPred host (birthPredicate slabs (fun _ => copies) z)))
    (stored : ∀ v, owner (siteID v) = (tile v).val)
    (locality : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes) :
    {a : Routed (b := cb) (s := cs) owners × cellBank // guard a.1 a.2} ≃
      (Σ z : Fin leaves → Fin copies → W.Hidden position, (placement).Passing (occurrences z) bank cubePos) :=
  nativeMeanCoreEquiv net tile siteID edgeID portID state host slabs (fun _ => copies) widths teams recv
    demandWidth cross orderC (List.nodup_finRange _) (all_cells _) hd hb budget bank num decode occurrences model
    owner report stored locality schema relative cubePos


local notation3 (prettyPrint := false) "pinned" => PinnedRaw (s := cs) net tile state owners slots

/-- On the actual routing domain, remove the duplicate endpoint padding
proof and recover the original assignments. The chosen exterior payload and
the local unverified core vectors pass unchanged to the inverse cell map. -/
noncomputable def guardedPinnedMeanHistoryEquiv
    (widths : ∀ j : origins, (state (host j)).birth.work = copies*(slabs j).stride)
    (model : ∀ z, TagModels net edgeID portID state (occurrences (decode z)).tags num
      (carryPred host (birthPredicate slabs (fun _ => copies) z)))
    (stored : ∀ v, owner (siteID v) = (tile v).val)
    (locality : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes) :
    {a : pinned // guard a.1.val a.2} ≃
      (Σ z : Fin leaves → Fin copies → W.Hidden position, (placement).Passing (occurrences z) bank cubePos) :=
  (pinnedGuardsEquiv net tile siteID edgeID portID state owners slots bank owner report).trans
    (nativeMeanCoreEquiv net tile siteID edgeID portID state host slabs (fun _ => copies) widths teams recv
      demandWidth cross orderC (List.nodup_finRange _) (all_cells _) hd hb budget bank num decode occurrences model
      owner report stored locality schema relative cubePos)

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedProfileHeader.lean
section

/-! # The actual profile and cube declaration of a jointly prepared row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing TeamContraction.JointHeader

variable {D n d blocks b h K s r : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (B : CoreDirectory N n d blocks b h K r)

/-- The pinned selectors determine the unique physical cube declaration.
The preparation supplies its original profile verbatim. Each proposed report
claim subsequently overwrites the placeholder subtotal digits. -/
def issuedHeader {reserve dim digits : ℕ} (profile : Fin reserve → Bool) (v : B.Route s × B.Bank) :
    PositiveFields reserve n d (declarationCap n d blocks b h s) (r+1) dim digits :=
  ⟨profile,broadcast b s v.1.val.1,fun _ => false⟩

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end
