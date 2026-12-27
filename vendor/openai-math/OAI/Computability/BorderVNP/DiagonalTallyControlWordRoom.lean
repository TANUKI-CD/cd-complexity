-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.PackedCompleteInnerHistory
import OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
import OAI.Computability.BorderVNP.PackedSewnTileImage
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.PackedInheritedWorkSave
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources

-- OAI/Computability/BorderVNP/PackedFinalCellObservationTail.lean
section

/-! # The original signed observation list is independent of the guessed report tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing
open scoped Classical
open private region sizes off off_fits read_prefix tie_read rows_observations from OAI.Computability.BorderVNP.PackedCompleteInnerHistory

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (sizes N state)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private theorem site_checked (merged : List (List Factor)) (base : N.Site → ℕ)
    (v : {v : N.Site // cell v=c}) (bank : ℕ → Bool) :
    (⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ : Directory).guardedObservations bank =
      if ∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged bank then
        (state v.val).placedObserve merged (off N cell c siteID state v) (base v.val) bank else none := by
  rw [Directory.guardedObservations,rows_observations]
  unfold Site.placedObserve
  simp only [siteRows,List.forall_mem_append,Site.placedDirectory]
  split_ifs <;> simp_all
  symm
  apply ite_eq_right
  intro hg
  exfalso
  have hn : ¬ ∀ r ∈ (state v.val).placedRows (off N cell c siteID state v) (base v.val), r.Valid merged bank := by
    push Not
    assumption
  exact hn hg

/-- The original ordered signed/gadget observations and all site checks
persist across *any* trailing binary reports, even malformed ones. -/
theorem checked_site_tail (merged : List (List Factor)) (base : N.Site → ℕ)
    (hs : ∀ v, (state v).incoming=incoming N v) (v : {v : N.Site // cell v=c})
    (locality : (state v.val).Local) (fit : ∀ r ∈ (state v.val).rows, r.BoxRefFits (state v.val).boxes.length)
    (span : base v.val+(state v.val).boxes.length ≤ merged.length)
    (get : ∀ j < (state v.val).boxes.length, merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (relative : (state v.val).RelativeBoxes) (tail : List Bool) :
    let dir := (⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ : Directory)
    let pre := region N cell c state g a x
    dir.guardedObservations (lookup (pre++tail)) = dir.guardedObservations (lookup pre) := by
  dsimp only
  let pre := region N cell c state g a x
  let shift := off N cell c siteID state v
  have ht : (∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged (lookup (pre++tail))) ↔
      ∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged (lookup pre) := by
    simp only [ties,List.forall_mem_map]
    exact forall_congr' fun r => imp_congr_right fun _ =>
      tie_read N cell c siteID edgeID portID state hs g a x v r merged tail
  rw [site_checked,site_checked]
  apply if_congr ht _ rfl
  rw [(state v.val).placed_observe merged shift (base v.val) fit span get (relative.reachable shift),
      (state v.val).placed_observe merged shift (base v.val) fit span get (relative.reachable shift)]
  apply locality
  intro j hj
  exact read_prefix N cell c state g a x tail _ ((Nat.add_lt_add_left hj shift).trans_le (off_fits N cell c siteID state v))

end Packing.Inherited.Placement

namespace Packing.Inherited.FinalCell

open CellSparse CellAddresses Crossing BankBoxOrdinal
open scoped Classical
open private entries before_length split_table from OAI.Computability.BorderVNP.PackedBankBoxOrdinal
open private slot_live off from OAI.Computability.BorderVNP.TransmissionStartupRate
open private region from OAI.Computability.BorderVNP.PackedCompleteInnerHistory

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (c : ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (owner : Fin ns → ℕ) (state : N.Site → Site)

omit [Fintype P] in
private theorem firstBox_span {v : N.Site} (hv : v ∈ sites siteID owner c) :
    firstBox siteID owner state v + (state v).boxes.length ≤
      ((sites siteID owner c).flatMap fun u => (state u).boxes).length := by
  let bs := slots siteID fun u => (state u).boxes
  rw [← sorted_fragments siteID owner (fun u => (state u).boxes) c,← site_owner siteID owner hv]
  change _ ≤ (table owner bs (owner (siteID v))).length
  rw [split_table,List.length_append,List.length_append,before_length]
  have live : bs (siteID v) = (state v).boxes := slot_live siteID _ v
  rw [live]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

/-- All passing site wiring and actual gadget row identities are fixed before
the all-team report guesses. The proof uses the selected stable box ordinals
and the true finite region occupied by every retained site and endpoint. -/
theorem guarded_tail (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=cell v)
    (hin : ∀ v, (state v).incoming=incoming N v) (schema : ∀ v, (state v).Schema)
    (locality : ∀ v, (state v).Local) (relative : ∀ v, (state v).RelativeBoxes)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (tail : List Bool) :
    let dir := directory owner N cell siteID edgeID portID state c reports
    let pre := region N cell c state g a x
    dir.guardedObservations (lookup (pre++tail)) = dir.guardedObservations (lookup pre) := by
  dsimp only
  let live := sites siteID owner c
  let merged := live.flatMap fun v => (state v).boxes
  let base := firstBox siteID owner state
  let rs := fun v => (state v).placedRows (off N cell siteID state v) (base v) ++ binding N cell siteID edgeID portID state v
  apply Directory.flatMap_guarded_congr live merged rs
  intro v hv
  have eq := (ho v).symm.trans (site_owner siteID owner hv)
  let vv : {v : N.Site // cell v=c} := ⟨v,eq⟩
  have h := Placement.checked_site_tail N cell c siteID edgeID portID state g a x merged base hin vv
    (locality v) (fun r hr => (schema v r hr).1) (firstBox_span N c siteID owner state hv)
    (fun _ hi => box_get siteID owner state hv _ hi) (relative v) tail
  subst c
  exact h

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalCellRetainedGuard.lean
section

/-! # A placed guard recovers the birth work and the true incident words

The actual sparse row group contains the terminal site's translated records
and the final cable and port ties. At a fixed cell bank, its checked observations
recover the original site's work and every forced retained and incident lane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical


variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') {Cell : Type} (cell : N.Site → Cell) (c : Cell)
variable (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np)
variable (state : Site.Programs N)
private abbrev prog := fun v : N.Site => (state v).program
private abbrev sizes := fun v : N.Site => (state v).program.size

/-- A site's successful placed rows are equivalent to one birth work vector,
with the same observation list, whose forced extension and true local input
exactly occupy this site's slice of the original guessed cell bank. -/
theorem checked_site_birth_iff (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (sizes N state)) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (merged : List (List Factor)) (base : N.Site → ℕ) (v : {v : N.Site // cell v=c})
    (loc : (state v.val).birth.Local) (schema : (state v.val).program.Schema)
    (span : base v.val+(state v.val).program.boxes.length ≤ merged.length)
    (get : ∀ j < (state v.val).program.boxes.length, merged.getD (base v.val+j) [] = (state v.val).program.boxes.getD j [])
    (relative : (state v.val).program.RelativeBoxes) (os : List (Bool × Option ℕ)) :
    let L := state v.val
    let inputs := canonical N cell c edgeID portID v g x ∘ Fin.cast L.size
    let z := siteWords N cell c siteID (sizes N state) a v
    let dir := (⟨merged,siteRows N cell c siteID edgeID portID (prog N state) base v,[]⟩ : Directory)
    dir.guardedObservations (lookup (bank N cell c (sizes N state) g a x)) = some os ↔
      ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some os ∧
        z = Fin.append (L.retention.complete inputs orig) inputs := by
  intro L inputs z dir
  let program := prog N state
  let s := L.program
  let mem := lookup (bank N cell c (sizes N state) g a x)
  let shift := siteBase N cell c siteID (sizes N state) v
  let work : Fin s.work → Bool := fun j => z (Fin.castAdd s.incoming j)
  have tiesSpec : (∀ r ∈ ties N cell c siteID edgeID portID program v, r.Valid merged mem) ↔ z = Fin.append work inputs := by
    have both := ties_valid N cell c siteID edgeID portID program v L.size g a x merged
    constructor
    · intro all
      have same := both.mp all
      funext j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · exact (Fin.append_left work inputs k).symm
      · rw [Fin.append_right]
        exact congrFun same (Fin.cast L.size k)
    · intro eq
      apply both.mpr
      funext j
      change z (Fin.natAdd s.work (Fin.cast L.size.symm j)) = _
      rw [eq,Fin.append_right]
      simp [inputs]
  have result (placed : z=Fin.append work inputs) :
      s.placedObserve merged shift (base v.val) mem = s.observe (bits work inputs) := by
    rw [s.placed_observe merged shift (base v.val) (fun r hr => (schema r hr).1) span get (relative.reachable shift)]
    apply L.retention.locality loc
    intro j hj
    change j < s.work+L.program.incoming at hj
    rw [bits,dite_eq_left hj]
    exact (site_at N cell c (sizes N state) siteID g a x v ⟨j,hj⟩).trans (congrFun placed ⟨j,hj⟩)
  change (⟨merged,siteRows N cell c siteID edgeID portID program base v,[]⟩ : Directory).guardedObservations mem = _ ↔ _
  rw [site_checked]
  by_cases hz : z=Fin.append work inputs
  · rw [ite_eq_left (tiesSpec.mpr hz)]
    change s.placedObserve merged shift (base v.val) mem = some os ↔ _
    rw [result hz,L.retention.observe_iff loc]
    constructor
    · rintro ⟨orig,birth,complete⟩
      exact ⟨orig,birth,complete ▸ hz⟩
    · rintro ⟨orig,birth,complete⟩
      refine ⟨orig,birth,funext fun j => ?_⟩
      exact (Fin.append_left _ _ j).symm.trans (congrFun complete (Fin.castAdd _ j)).symm
  · rw [ite_eq_right (mt tiesSpec.mp hz)]
    constructor
    · intro bad; cases bad
    · rintro ⟨orig,_,complete⟩
      apply hz.elim
      have eq : work = L.retention.complete inputs orig := funext fun j =>
        (congrFun complete (Fin.castAdd _ j)).trans (Fin.append_left _ _ j)
      exact eq.symm ▸ complete

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalInnerBirthInputs.lean
section

/-! # Private birth inputs at the tracked power slots of a normalized epoch

Following one physical site through the saved histogram tree recovers the input
of its original program on the same edge and port words as the tracked table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Adaptive Packing Packing.Inherited Epoch.Round
open Diagonal.CellEntries Diagonal.ExternalSew Site.Lineage
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

private theorem birthInput_cast {D ne np : ℕ} {Q : Type} {bits : Q → ℕ} {f g : Fintype Q}
    (N : Network D Q bits) (edge : N.Edge ↪ Fin ne) (port : Q ↪ Fin np) (v : N.Site)
    (p : Site.Lineage (@Inherited.incoming D Q f bits N v)) (x : PowerInput N) :
    @birthInput D ne np Q g bits N edge port v (p.castWidth (incoming_instances N v)) x =
      @birthInput D ne np Q f bits N edge port v p x := by
  obtain rfl : g = f := Subsingleton.elim _ _
  rfl

variable {D m k b exp : ℕ} [NeZero D] {K I P E Team Param Gadget : Type}
    [Field K] [Field E] [Fintype I] [Fintype P] [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
    (layout : F.SiteModelRows store rows) (number : e.Entry → ℕ) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

local notation3 "leaf₀" => (fun a => (view 0 a).pack)
local notation3 "net₀" => (fun n a => (view n a).pack.layout)
local notation3 "save₀" => namesStorage F store
local notation3 "move₀" => DenseReplay.move (Team := Team) (Param := Param) (exp := exp) F y hy pos save₀

/-- Every lane of the private birth input at the tracked owner agrees with its
original leaf's input on the words reconstructed through the selected inner history. -/
theorem replayPrivatePrograms_birthInput (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (input : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (q : (F.system.histories n hn (leavesEquiv k _ n flat)).Index)
    (w : PowerSlot (Port k Team n) Param exp)
    (x : PowerInput (net₀ n (RowTrace.state F.system n hn (leavesEquiv k _ n flat) q))) :
    let a := leavesEquiv k _ n flat
    let state := RowTrace.state F.system n hn a q
    let tracked := Replay.publicReplay F.system net₀ move₀ n hn a (Replay.flatInputs (net₀ 0) n flat input) q
    let v := let : Fintype (Port k Team n) := Replay.batchFinite k Team n; tracked.words.site w
    let bank := F.replayPrivatePrograms store rows number n hn a (nestedPrivatePrograms leaf₀ n flat initial) q
    let idx := portEquiv k Team n w.1
    let u := (input idx.1).words.site (idx.2,w.2)
    birthInput (net₀ n state) (layout.edges n state) (rows.ports n) v (bank v) x =
      birthInput (net₀ 0 (flat idx.1)) (layout.edges 0 (flat idx.1)) (rows.ports 0) u (initial idx.1 u)
        (DenseReplay.replayPowerInput F y hy pos save₀ n hn flat input q w x) := by
  induction n with
  | zero =>
    let v := (input 0).words.site w
    exact birthInput_cast (g := portFintype (k := k) (P := P) (b := 0))
      (net₀ 0 (flat 0)) (layout.edges 0 (flat 0)) (rows.ports 0) v (initial 0 v) x
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,h⟩
    let a := leavesEquiv k _ (n+1) flat
    let sub (j : Fin k) (l : Fin (k^n)) := flat (copyIndex k n (j,l))
    let lower (j : Fin k) (l : Fin (k^n)) := input (copyIndex k n (j,l))
    let c (j : Fin k) := RowTrace.state F.system n h.le (a j) (q.1 j)
    let tag (j : Fin k) := Replay.publicReplay F.system net₀ move₀ n h.le (a j)
      (Replay.flatInputs (net₀ 0) n (sub j) (lower j)) (q.1 j)
    let bank := nestedPrivatePrograms leaf₀ (n+1) flat initial
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n h.le (a j)
      (subInitial (view := view) n a bank j) (q.1 j)
    let child := w.1.1
    let u := let : Fintype (Port k Team n) := Replay.batchFinite k Team n; (tag child).words.site (w.1.2,w.2)
    let v : (raw (fun j => view n (c j))).layout.Site := ⟨child,u⟩
    let pre := DenseReplay.childPowerInput (F.stage i c) e q.2 v ((save₀ i c q.2).powerInput x)
    have step := F.savePrivatePrograms_birthInput store rows layout number i c q.2 old v x
    exact step.trans (ih h.le (sub child) (fun l => initial (copyIndex k n (child,l)))
      (lower child) (q.1 child) (w.1.2,w.2) pre)

/-- On the flat terminal, the checker at the selected power slot reads the entire
original birth input on the inverse row-major edge and port assignment. -/
theorem flatPrivatePrograms_birthInput (flat : Fin (k^b) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (input : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (q : F.Hist flat) (w : PowerSlot (Fin (k^b) × Team) Param exp)
    (x : PowerInput (flattenPack b (F.terminal flat q).pack).layout) :
    let state := RowTrace.state F.system b le_rfl (leavesEquiv k _ b flat) q
    let tracked := Replay.publicFlat F.system net₀ move₀ b le_rfl flat input q
    let v := tracked.words.site w
    let u := (input w.1.1).words.site (w.1.2,w.2)
    birthInput (flattenPack b (F.terminal flat q).pack).layout (layout.edges b state) (Flat.portRows b (rows.ports b))
      v (F.flatPrivatePrograms store rows number flat initial q v) x =
      birthInput (net₀ 0 (flat w.1.1)) (layout.edges 0 (flat w.1.1)) (rows.ports 0) u (initial w.1.1 u)
        (DenseReplay.flatPowerInput F y hy pos save₀ flat input q w x) := by
  let a := leavesEquiv k _ b flat
  let state := RowTrace.state F.system b le_rfl a q
  let prior := F.replayPrivatePrograms store rows number b le_rfl a (nestedPrivatePrograms leaf₀ b flat initial) q
  let tracked := Replay.publicReplay F.system net₀ move₀ b le_rfl a (Replay.flatInputs (net₀ 0) b flat input) q
  let idx := portEquiv k Team b
  let w' := (idx.symm w.1,w.2)
  let v := let : Fintype (Port k Team b) := Replay.batchFinite k Team b; tracked.words.site w'
  let z : PowerInput (net₀ b state) := ⟨x.edges,nestedPorts bits k b x.ports⟩
  have flatRead := birthInput_flat b (F.terminal flat q).pack (layout.edges b state) (rows.ports b) v (prior v) x
  have hist := F.replayPrivatePrograms_birthInput store rows layout number y hy pos b le_rfl flat initial input q w' z
  let val (j : Fin (k^b) × Team) (r : PowerInput (net₀ 0 (flat j.1))) :=
    let u := (input j.1).words.site (j.2,w.2)
    birthInput (net₀ 0 (flat j.1)) (layout.edges 0 (flat j.1)) (rows.ports 0) u (initial j.1 u) r
  have castRead {j j' : Fin (k^b) × Team} (h : j=j') (r : PowerInput (net₀ 0 (flat j.1))) :
      val j r = val j' (Eq.mp (congrArg (fun l : Fin (k^b) × Team => PowerInput (net₀ 0 (flat l.1))) h) r) := by
    subst j'
    rfl
  exact flatRead.trans (hist.trans (castRead (idx.apply_symm_apply w.1) _))

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOuterBirthInputs.lean
section

/-! # Original physical birth lanes through the attained enriched outer history

At each tracked power slot, its private program and its mathematical selected
table pull the very same incidence words back through the entire replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Diagonal.ExternalSew Diagonal.CellEntries Diagonal.CellEntries.EnrichedOuterReplay
open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Lineage PublicCapacity
open private move from OAI.Computability.BorderVNP.DiagonalExternalTileLookup
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

universe u
variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- Enumerate the tracked team labels in the same nested order as the replay. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {width : ℕ → ℕ}
    (M : Epoch.{u} deep ht good V width) (rows : M.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (fieldRows : M.FieldRows rows oldPort nextPort) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t)
    (old : ∀ j, @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := t)) _ (c j).val.pack.layout)
    (tag : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

include fieldRows in
/-- Every saved birth input lane at the selected power slot is the lane
read by the same retained child program before this epoch. -/
theorem privatePrograms_birthInput (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P t) := portFintype
    let : Fintype (Port (fan S) P (t+1)) := portFintype
    let v := (emit M y hy pos c tag q).words.site w
    let v' := (tag w.1.1).words.site (w.1.2,w.2)
    birthInput ((M.choice c).term q).val.pack.layout ((M.choice c).term q).val.rows.edge nextPort
      v (M.privatePrograms rows c old number q v) x =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge oldPort v' (old w.1.1 v')
        (emitPowerInput y hy pos M c tag q w x) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let : Fintype (Port (fan S) P (t+1)) := portFintype
  let run := M.run c
  let init := M.installedPrivatePrograms rows c old
  let input := fun i => EnrichedSiteReplay.installed run i (tag i)
  let final := ((M.choice c).term q).val.pack.layout
  let v := (emit M y hy pos c tag q).words.site w
  let v' := (tag w.1.1).words.site (w.1.2,w.2)
  let edge := fieldRows.layout.edges S.rounds (run.root q)
  let port := Flat.portRows S.rounds (rows.ports S.rounds)
  let progs := M.privatePrograms rows c old number q
  let f₁ := portFintype (k := fan S) (P := P) (b := t+1)
  let f₀ := instFintypeProd (Fin (fan S)) (Port (fan S) P t)
  let flatProgs := M.F.flatPrivatePrograms M.saveNames rows number run.flat init q
  have atFinal := birthInput_numbered final edge nextPort v (progs v) _ fieldRows.outputCap (fieldRows.outputRows c q) x
  have atPorts := birthInput_portNumbered final edge port progs nextPort fieldRows.outputPortCap fieldRows.outputPorts v x
  have changed := birthInput_instance f₀ f₁ final edge port flatProgs v x
  let before := DenseReplay.flatPowerInput M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat input q w x
  have hi := M.installedPrivatePrograms_birthInput rows oldPort nextPort fieldRows c old w.1.1 v' before
  have hs := installed_power_site M c tag w.1.1 (w.1.2,w.2)
  have atInit : birthInput (M.view 0 (run.flat w.1.1)).pack.layout (fieldRows.layout.edges 0 (run.flat w.1.1)) (rows.ports 0)
      ((input w.1.1).words.site (w.1.2,w.2)) (init w.1.1 _) before =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge oldPort v' (old w.1.1 v')
        (EnrichedSiteReplay.installedPowerInput run w.1.1 v' before) :=
    (congrArg (fun s => birthInput (M.view 0 (run.flat w.1.1)).pack.layout (fieldRows.layout.edges 0 (run.flat w.1.1))
      (rows.ports 0) s (init w.1.1 s) before) hs).trans hi
  have pulled := M.F.flatPrivatePrograms_birthInput M.saveNames rows fieldRows.layout number y hy pos run.flat init input q w x
  exact (atFinal.trans (atPorts.trans changed)).trans (pulled.trans atInit)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V width) (rows : ∀ n hn, (M n hn).F.SiteRows)
    {cap : ℕ → ℕ} (ports : ∀ n, Port (fan S) P n ↪ Fin (cap n))
    (fieldRows : ∀ n hn, (M n hn).FieldRows (rows n hn) (ports n) (ports (n+1)))
    (number : e.Entry → ℕ)

private abbrev geometry (n : ℕ) (a : Admissible good n) := a.val.pack.layout

include fieldRows in
/-- The physical birth input at a power slot after the actual indexed outer step. -/
theorem stepPrivatePrograms_birthInput (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := n)) _ (c j).val.pack.layout)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (q : (M.epoch n c).Index) (w : PowerSlot (Port (fan S) Team (n+1)) Param exp)
    (x : PowerInput ((M.epoch n c).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P n) := portFintype
    let : Fintype (Port (fan S) P (n+1)) := portFintype
    let v := (advance M y hy pos n c tag q).words.site w
    let v' := (tag w.1.1).words.site (w.1.2,w.2)
    birthInput ((M.epoch n c).term q).val.pack.layout ((M.epoch n c).term q).val.rows.edge (ports (n+1))
      v (M.stepPrivatePrograms rows number hn c old q v) x =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge (ports n) v' (old w.1.1 v')
        (advancePowerInput y hy pos M n hn c tag w q x) := by
  let : Fintype (Port (fan S) P n) := portFintype
  let : Fintype (Port (fan S) P (n+1)) := portFintype
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let env := fun a : Admissible good (n+1) => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let value (a : Admissible good (n+1)) (t : state a) (p : Site.Programs a.val.pack.layout) (x' : PowerInput a.val.pack.layout) :=
    birthInput a.val.pack.layout a.val.rows.edge (ports (n+1)) (t.words.site w) (p _) x'
  let prior (x' : PowerInput (c w.1.1).val.pack.layout) := birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge
    (ports n) ((tag w.1.1).words.site (w.1.2,w.2)) (old w.1.1 _) x'
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j))
      (g : ∀ j, env (z'.term j)) (p : family z') (ok : ∀ j x', value _ (f j) (p j) x' = prior (g j x')) :
      ∀ j x', value _ (move (V := state) he.symm f j) (Eq.mpr (congrArg family he) p j) x' =
        prior (move (V := env) he.symm g j x') := by
    subst z'
    exact ok
  unfold advance
  rw [dite_eq_left hn]
  exact carry (dite_eq_left hn) (emit (M n hn) y hy pos c tag)
    (fun j => emitPowerInput y hy pos (M n hn) c tag j w) ((M n hn).privatePrograms (rows n hn) c old number)
    (fun j => (M n hn).privatePrograms_birthInput y hy pos (rows n hn) (ports n) (ports (n+1)) (fieldRows n hn) number c old tag j w) q x

variable {Hidden : Type} (bottom : Admissible good 0)
    (base : @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := 0)) _ bottom.val.pack.layout)
    (seed : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

include fieldRows in
/-- All original birth lanes agree on the actual retained owner and row-major
leaf through the complete selected outer history. -/
theorem historyPrivatePrograms_birthInput (n : ℕ) (hn : n≤T) (z : Fin ((fan S)^n) → Hidden)
    (q : (packHistory bottom M.epoch n).Index) (w : PowerSlot (Port (fan S) Team n) Param exp)
    (x : PowerInput ((packHistory bottom M.epoch n).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P n) := portFintype
    let a := (packHistory bottom M.epoch n).term q
    let v := (Outer.term (geometry (good := good)) bottom M.epoch seed (advance M y hy pos) n z q).words.site w
    let : Fintype (Port (fan S) P 0) := portFintype
    let idx := portEquiv (fan S) Team n w.1
    let old := (seed (z idx.1)).words.site (idx.2,w.2)
    birthInput a.val.pack.layout a.val.rows.edge (ports n) v (M.historyPrivatePrograms rows number bottom base n hn q v) x =
      birthInput bottom.val.pack.layout bottom.val.rows.edge (ports 0) old (base old)
        (historyPowerInput y hy pos M bottom seed n hn z q w x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let sub := fun j : Fin (fan S) => fun i => z (copyIndex (fan S) n (j,i))
    let tag := fun j => Outer.term (geometry (good := good)) bottom M.epoch seed (advance M y hy pos) n (sub j) (q.1 j)
    let old := fun j => M.historyPrivatePrograms rows number bottom base n h.le (q.1 j)
    exact (M.stepPrivatePrograms_birthInput y hy pos rows ports fieldRows number n h c old tag q.2 w x).trans
      (ih h.le (sub w.1.1) (q.1 w.1.1) (w.1.2,w.2) _)

include fieldRows in
/-- In the flattened outer directory each retained native birth lane equals its
original input lane on the reconstructed original leaf. -/
theorem terminalPrivatePrograms_birthInput (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp)
    (x : PowerInput (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout) :
    let : Fintype (Port (fan S) P T) := portFintype
    let a := (packHistory bottom M.epoch T).term q
    let v := (terminal M y hy pos bottom seed q z).words.site w
    let : Fintype (Port (fan S) P 0) := portFintype
    let idx := portEquiv (fan S) Team T w.1
    let old := (seed (z idx.1)).words.site (idx.2,w.2)
    birthInput (flattenPack T a.val.pack).layout a.val.rows.edge (Flat.portRows T (ports T))
      v (M.terminalPrivatePrograms rows number bottom base q v) x =
      birthInput bottom.val.pack.layout bottom.val.rows.edge (ports 0) old (base old)
        (historyPowerInput y hy pos M bottom seed T le_rfl z q w ⟨x.edges,nestedPorts bits (fan S) T x.ports⟩) := by
  let : Fintype (Port (fan S) P T) := portFintype
  let a := (packHistory bottom M.epoch T).term q
  let v := (terminal M y hy pos bottom seed q z).words.site w
  exact (birthInput_flat T a.val.pack a.val.rows.edge (ports T) v
    (M.historyPrivatePrograms rows number bottom base T le_rfl q v) x).trans
    (M.historyPrivatePrograms_birthInput y hy pos rows ports fieldRows number bottom base seed T le_rfl z q w _)

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyControlWordRoom.lean
section

/-! # Word bounds for the native report controls -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace DiagonalTallyAllocation

/-- The reference and operand reservations for one cell contain the gadget
bits and the gadget-coordinate words counted by control 16. -/
theorem AfterTasks.stride_le_localBase (a : AfterTasks) (cells : 0 < a.bound.cells) :
    1 + a.bound.gadgets*(1+a.bound.countWidth) ≤ a.localBase := by
  have one := Nat.le_mul_of_pos_left a.bound.gadgets cells
  have bits := Nat.mul_le_mul_right a.bound.countWidth one
  rw [localBase, a.footprint]
  simp only [Bounds.operands, Nat.mul_add, Nat.mul_one]
  omega

/-- The before-task control addresses fit below the physical limit.
Control 16 takes its count stride from the same layout as the post-task bank. -/
theorem BeforeTasks.controls_fit {w : ℕ} (a : BeforeTasks) (post : AfterTasks)
    (bounds : post.bound = a.bound) (cells : 0 < a.bound.cells)
    (beforeFits : a.limit < 2^w) (postFits : post.localBase < 2^w)
    (previous : ℕ → ℕ) (prevFits : ∀ i < 37, previous i < 2^w) :
    ∀ i < 37, a.controls previous i < 2^w := by
  have supplement := Nat.le_mul_of_pos_left a.bound.supplementStride cells
  have stride : a.bound.supplementStride < 2^w := by
    rw [a.footprint] at beforeFits
    omega
  have digit := post.stride_le_localBase (bounds.symm ▸ cells)
  rw [bounds] at digit
  unfold BeforeTasks.limit BeforeTasks.bundleTable BeforeTasks.ranges BeforeTasks.six BeforeTasks.four
    BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement at beforeFits
  intro i hi
  unfold BeforeTasks.controls
  split <;> first
    | exact prevFits _ hi
    | exact stride
    | exact digit.trans_lt postFits
    | omega
    | (simp only [BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
        BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement]; omega)

/-- The post-task pointer fields and gadget count fit the allocated post-task
bank, while the two scanner format words and count bit width fit their types. -/
theorem AfterTasks.controls_fit {w : ℕ} (a : AfterTasks)
    (cells : 0 < a.bound.cells) (count : a.bound.countWidth ≤ w) {fieldWidth bodyCap : ℕ}
    (fieldFits : fieldWidth < 2^w) (bodyFits : bodyCap < 2^w) (postFits : a.localBase < 2^w)
    (previous : ℕ → ℕ) (prevFits : ∀ i < 37, previous i < 2^w) :
    ∀ i < 37, a.controls fieldWidth bodyCap previous i < 2^w := by
  have countFits : a.bound.countWidth < 2^w := count.trans_lt Nat.lt_two_pow_self
  have gadgetsFit : a.bound.gadgets < 2^w := by
    have stride := a.stride_le_localBase cells
    have gadget := Nat.le_mul_of_pos_right a.bound.gadgets (by omega : 0 < 1+a.bound.countWidth)
    omega
  unfold AfterTasks.localBase AfterTasks.fresh AfterTasks.descriptors AfterTasks.refs at postFits
  intro i hi
  unfold AfterTasks.controls
  split <;> first
    | exact prevFits _ hi
    | exact fieldFits
    | exact bodyFits
    | exact countFits
    | exact gadgetsFit
    | omega
    | (simp only [AfterTasks.refs]; omega)

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end
