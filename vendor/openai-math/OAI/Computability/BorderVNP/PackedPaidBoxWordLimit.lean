-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.CellDirectoryLiteralLoops
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.CellProfileWeaken
import OAI.Computability.BorderVNP.PackedBankEmitBound
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords
import OAI.Computability.BorderVNP.ShortenPublicRelativeBatch
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.PackedDeckMean
import OAI.Computability.BorderVNP.CellPacketSourceSize

-- OAI/Computability/BorderVNP/CellDirectoryObservationLedger.lean
section

/-! # The observation ledger of the merged cell directory

The actual private box sweeps concatenate the ordered observations of every site
in the cell. Relocating a site's box ordinals preserves these observations. Once the
merged checker passes, each externally supplied gadget count is therefore exactly
the sum of the individual site ID frequencies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open DiagonalTallyMaterialize

variable {ι : Type*}

/-- The occurrences of the merged private directory, in their actual sweep order.
Each site's rows are interpreted against the same final box table. -/
theorem Directory.mergeSites_occurrences (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (Directory.mergeSites sites tables rows reports).occurrences =
      sites.flatMap (fun i => (⟨sites.flatMap tables,rows i,[]⟩ : Directory).occurrences) := by
  unfold mergeSites occurrences
  simp only [List.flatMap_assoc]

/-- Rebased records retain their site-local observation sequence on the actual
physical bank, including the choice of a zero-valued gadget ID. -/
theorem Directory.observations_rebased (D : Directory) (merged : List (List Factor)) (offset : ℕ)
    (bank : ℕ → Bool) (fit : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length)
    (get : ∀ i < D.boxes.length, merged.getD (offset+i) [] = D.boxes.getD i []) :
    (D.rebaseBoxes merged offset).observations bank = D.observations bank := by
  unfold observations
  rw [← Directory.blocks_visits,← D.blocks_visits,D.blocks_rebaseBoxes_of_getD merged offset fit get]

private theorem observe_flatMap (sites : List ι) (localDir : ι → Directory) (bank : ℕ → Bool)
    (obs : ι → List (Bool × Option ℕ))
    (read : ∀ i ∈ sites, (localDir i).observations bank = some (obs i)) :
    (sites.flatMap (fun i => (localDir i).occurrences)).mapM
        (fun o => o.factor.observe bank o.offset o.copy) = some (sites.flatMap obs) := by
  induction sites with
  | nil => rfl
  | cons i xs ih =>
    have head := read i (by simp)
    have tail := ih (fun j hj => read j (by simp [hj]))
    change (localDir i).occurrences.mapM _ = some (obs i) at head
    simp [List.flatMap_cons,List.mapM_append,head,tail]

/-- The merged checker reads the original site observations once each, in the
stable site ordering used to place its box references. -/
theorem Directory.mergeSites_observations (sites : List ι) (source : ι → Directory) (offset : ι → ℕ)
    (reports : List (List ℕ)) (bank : ℕ → Bool) (obs : ι → List (Bool × Option ℕ))
    (fit : ∀ i ∈ sites, ∀ r ∈ (source i).records, r.BoxRefFits (source i).boxes.length)
    (get : ∀ i ∈ sites, ∀ k < (source i).boxes.length,
      (sites.flatMap fun j => (source j).boxes).getD (offset i+k) [] = (source i).boxes.getD k [])
    (read : ∀ i ∈ sites, (source i).observations bank = some (obs i)) :
    let tables := fun i => (source i).boxes
    let rows := fun i => (source i).records.map (Record.rebaseBox (offset i))
    (mergeSites sites tables rows reports).observations bank = some (sites.flatMap obs) := by
  intro tables rows
  unfold observations
  rw [mergeSites_occurrences]
  apply observe_flatMap
  intro i hi
  exact ((source i).observations_rebased _ (offset i) bank (fit i hi) (get i hi)).trans (read i hi)

/-- Count one fixed gadget ID in the concatenated observations of a complete cell. -/
theorem count_site_ids (sites : List ι) (obs : ι → List (Bool × Option ℕ)) (g : ℕ) :
    ((sites.flatMap obs).filterMap Prod.snd).count g =
      (sites.map fun i => ((obs i).filterMap Prod.snd).count g).sum := by
  induction sites with
  | nil => rfl
  | cons i xs ih => simp [List.flatMap_cons,List.filterMap_append,ih]

/-- Every physical count operand for a passing merged private call contains the
total ID frequency of its original sites. The statement reads actual reported bits. -/
theorem merged_countOperand_pair (D : Directory) (bank : ℕ → Bool) (sites : List ι)
    (obs : ι → List (Bool × Option ℕ)) (read : D.observations bank = some (sites.flatMap obs))
    (pass : D.weight bank ≠ 0) (h zeroAddr refAddr : ℕ) (g : Fin D.reportedCounts.length) :
    (countOperand h zeroAddr refAddr D bank g).pair =
      (h+g.val,(sites.map fun i => ((obs i).filterMap Prod.snd).count g.val).sum) := by
  obtain ⟨seen,es,eq⟩ := countOperands_of_passing h zeroAddr refAddr D bank pass
  obtain rfl := Option.some.inj (es.symm.trans read)
  rw [eq,count_site_ids]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellGuardedObservations.lean
section

/-! # Ordered signed observation lists after the public wiring checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- Complete observed list for a private assignment whose public rows pass.
Subtotal words are checked separately against this list. -/
noncomputable def Directory.guardedObservations (D : Directory) (bank : ℕ → Bool) :
    Option (List (Bool × Option ℕ)) :=
  if ∀ r ∈ D.records, r.Valid D.boxes bank then D.observations bank else none

theorem Directory.guarded_some {D : Directory} {bank : ℕ → Bool} {os : List (Bool × Option ℕ)} :
    D.guardedObservations bank = some os ↔ (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ D.observations bank=some os := by
  classical
  unfold guardedObservations
  split_ifs <;> simp_all

private def combine {α : Type*} (x y : Option (List α)) : Option (List α) := do
  return (← x)++(← y)

/-- Two row groups on a common box table concatenate their checked observations
exactly when both groups succeed. -/
private theorem append_groups (tables : List (List Factor)) (xs ys : List Record) (bank : ℕ → Bool) :
    (⟨tables,xs++ys,[]⟩ : Directory).guardedObservations bank =
      combine ((⟨tables,xs,[]⟩ : Directory).guardedObservations bank)
        ((⟨tables,ys,[]⟩ : Directory).guardedObservations bank) := by
  classical
  have splitRead : (⟨tables,xs++ys,[]⟩ : Directory).observations bank =
      combine ((⟨tables,xs,[]⟩ : Directory).observations bank)
        ((⟨tables,ys,[]⟩ : Directory).observations bank) := by
    simp only [Directory.observations,Directory.occurrences,List.flatMap_append,List.mapM_append,combine]
  have right (v : Option (List (Bool × Option ℕ))) : combine v none = none := by cases v <;> rfl
  have left (v : Option (List (Bool × Option ℕ))) : combine none v = none := rfl
  simp only [Directory.guardedObservations,List.forall_mem_append,splitRead]
  split_ifs <;> first | rfl | exact (right _).symm | exact (left _).symm | tauto

/-- Replacing each row group's bank by one with the same complete checked
observations preserves the exact merged list, in row order. -/
theorem Directory.flatMap_guarded_congr {ι : Type*} (sites : List ι) (tables : List (List Factor))
    (rows : ι → List Record) (a b : ℕ → Bool) (h : ∀ v ∈ sites,
      (⟨tables,rows v,[]⟩ : Directory).guardedObservations a =
        (⟨tables,rows v,[]⟩ : Directory).guardedObservations b) :
    (⟨tables,sites.flatMap rows,[]⟩ : Directory).guardedObservations a =
      (⟨tables,sites.flatMap rows,[]⟩ : Directory).guardedObservations b := by
  induction sites with
  | nil => simp [Directory.guardedObservations,Directory.observations,Directory.occurrences]
  | cons v vs ih =>
    rw [List.flatMap_cons,append_groups,append_groups,h v List.mem_cons_self,ih (fun j hj => h j (.tail _ hj))]

theorem Directory.SignFree.weight_guarded {D : Directory} (h : D.SignFree) (bank : ℕ → Bool) :
    D.weight bank = if ∃ os, D.guardedObservations bank = some os ∧ countsValid bank D.reportedCounts os then 1 else 0 := by
  rw [h.weight_eq]
  congr 1
  apply propext
  simp only [Directory.guarded_some]
  constructor <;> rintro ⟨os,hs⟩
  · exact ⟨os,⟨hs.2.1,hs.1⟩,hs.2.2⟩
  · exact ⟨os,hs.1.2,hs.1.1,hs.2⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellReportObservationFacts.lean
section

/-! # Range and size of a genuine observed scalar count word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every stored named scalar is one of the declared report coordinates. -/
def Factor.IDRange (n : ℕ) : Factor → Prop
  | .gadget _ ids => ∀ i ∈ ids, i<n
  | _ => True

theorem Factor.IDBound.range {f : Factor} {n : ℕ} (h : f.IDBound (n-1)) (positive : 0<n) : f.IDRange n := by
  cases f with
  | gadget => intro i hi; exact (h i hi).trans_lt (by omega)
  | _ => trivial

private theorem factor_seen {f : Factor} {n : ℕ} (hf : f.IDRange n) (bank : ℕ → Bool)
    (off copy : ℕ) {o : Bool × Option ℕ} (run : f.observe bank off copy = some o) :
    ∀ i, o.2=some i → i<n := by
  cases f with
  | gadget ws ids =>
    cases ha : ids[word bank (ws.map (off+·))]? with
    | none => simp [Factor.observe,ha] at run
    | some k =>
      have eq := Option.some.inj (show some (false,some k)=some o by simpa only [Factor.observe,ha,Option.map_some] using run)
      subst o
      intro i hki
      have e : k=i := Option.some.inj hki
      exact e ▸ hf k (List.mem_of_getElem? ha)
  | sign ws rs =>
    cases ha : rs[word bank (ws.map (off+·))]? <;> simp only [Factor.observe,ha,Option.map_none,Option.map_some] at run
    all_goals cases run <;> simp
  | truth | unary =>
    simp only [Factor.observe] at run
    split at run <;> cases run
    simp

private theorem list_seen {n : ℕ} (os : List Occurrence) (h : ∀ o ∈ os, o.factor.IDRange n) (bank : ℕ → Bool)
    {out : List (Bool × Option ℕ)}
    (seen : os.mapM (fun o => o.factor.observe bank o.offset o.copy) = some out) :
    (∀ i ∈ out.filterMap Prod.snd, i<n) ∧ out.length=os.length := by
  induction os generalizing out with
  | nil => simp at seen; subst out; simp
  | cons o os ih =>
    cases first : o.factor.observe bank o.offset o.copy with
    | none => simp [List.mapM_cons,first] at seen
    | some a =>
      cases tail : os.mapM (fun o => o.factor.observe bank o.offset o.copy) with
      | none => simp [List.mapM_cons,first,tail] at seen
      | some rest =>
        simp [List.mapM_cons,first,tail] at seen
        subst out
        obtain ⟨ids,length⟩ := ih (fun x hx => h x (.tail _ hx)) tail
        refine ⟨?_,by simp [length]⟩
        intro i hi
        rcases a with ⟨b,tag⟩
        cases tag with
        | none => exact ids i hi
        | some j =>
          rcases List.mem_cons.mp hi with eq|hi
          · exact eq ▸ factor_seen (h o List.mem_cons_self) bank o.offset o.copy first j rfl
          · exact ids i hi

/-- The observed IDs are in the true table directory and each multiplicity
is at most the actual number of factor visits. -/
theorem Directory.observed_range_counts {D : Directory} {n : ℕ}
    (stored : ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.IDRange n) (bank : ℕ → Bool) {out : List (Bool × Option ℕ)}
    (seen : D.guardedObservations bank=some out) :
    (∀ i ∈ out.filterMap Prod.snd, i<n) ∧ ∀ i, (out.filterMap Prod.snd).count i ≤ D.visitCount := by
  have oc (o : Occurrence) (ho : o ∈ D.occurrences) : o.factor.IDRange n := by
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp ho
    cases r with
    | box id base copies stride =>
      change o ∈ (List.range copies).flatMap (fun i => (D.boxes.getD id []).map
        (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hr
      obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨f,hf,e⟩ := List.mem_map.mp hm
      subst o
      by_cases hi : id < D.boxes.length
      · rw [List.getD_eq_getElem _ _ hi] at hf
        exact stored _ (List.getElem_mem hi) f hf
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)] at hf
        cases hf
    | _ => cases hr
  obtain ⟨hr,hl⟩ := list_seen D.occurrences oc bank (Directory.guarded_some.mp seen).2
  refine ⟨hr,fun i => (List.count_le_length ..).trans ?_⟩
  have bound := List.length_filterMap_le Prod.snd out
  rw [hl] at bound
  exact bound.trans_eq D.visitCount_eq.symm

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedState.lean
section

/-! # Persistent site-local sparse histories

A site keeps its one-copy tables and earlier row blocks once. Every new layer
contributes only its interval ties. Local addresses start at zero. Each round
reserves the previous incident word area directly after the previous private
area, so a retained row continues to use exactly the same site-local integers.
A final cell gives the whole site one offset and its one-copy list one box
prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- A site-local private area, current incident area and persistent public row blocks.
The newest block is consed onto a shared list; older blocks are stored only once. -/
structure Site where
  /-- Size of the private and previously staged portion. -/
  work : ℕ
  /-- Number of bits in the current canonical incidence words of this site. -/
  incoming : ℕ
  /-- Opaque one-copy local tables, independent of movement and subsequent histograms. -/
  boxes : List (List Factor)
  /-- Newest-first history of concrete, site-local sparse record blocks. -/
  layers : List (List Record)

/-- Physical rows in chronological order, as expected by the factor sweep. -/
def Site.rows (s : Site) : List Record := s.layers.reverse.flatten

/-- Whole size of the intrinsic site-local bank, before final placement in a cell. -/
def Site.size (s : Site) : ℕ := s.work + s.incoming

/-- The actual unmerged site directory. Count reports are aggregated at the final cell. -/
def Site.directory (s : Site) : Directory := ⟨s.boxes,s.rows,[]⟩

/-- A compressed equality interval between two adjacent generations of the site's inputs. -/
structure Slice where
  /-- Start within the previous generation's concatenated incidence words. -/
  oldStart : ℕ
  /-- Start within the next generation's concatenated incidence words. -/
  newStart : ℕ
  /-- Number of consecutive bits tied by this single public record. -/
  width : ℕ
  deriving DecidableEq

/-- One equality row on two actual ranges in the persistent site-local bank. -/
def Slice.record (s : Site) (p : Slice) : Record :=
  .equal 1 p.width ⟨s.work+p.oldStart,0,1⟩ ⟨s.size+p.newStart,0,1⟩

/-- A retained site acquires exactly its old incidence words as private staging, and
shares all prior table and row data. -/
def Site.retain (s : Site) (newInput : ℕ) (cuts : List Slice) : Site :=
  ⟨s.size,newInput,s.boxes,(cuts.map (Slice.record s)) :: s.layers⟩

/-- Every prior row is retained once, followed by exactly one command per incoming interval. -/
theorem Site.retain_rows (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).rows = s.rows ++ cuts.map (Slice.record s) := by
  simp [Site.retain,Site.rows,List.flatten_append]

/-- New rows never create a one-copy factor visit. Earlier visits, including their
relative address, copy ordinal, sign and selected table position, retain their order. -/
theorem Site.retain_occurrences (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).directory.occurrences = s.directory.occurrences := by
  have hn : (cuts.flatMap (fun _ => ([] : List Occurrence))) = [] := by induction cuts <;> simp_all
  simp only [Site.directory,Directory.occurrences,Site.retain_rows,List.flatMap_append,List.flatMap_map,
    Slice.record,hn,List.append_nil]
  rfl

/-- The result seen by a local signed/tally table before aggregation of cell-wide
count reports. Absence denotes rejection; every successful factor observation is
retained, even a zero-valued gadget position. -/
noncomputable def Site.observe (s : Site) (bank : ℕ → Bool) : Option (List (Bool × Option ℕ)) :=
  if ∀ r ∈ s.rows, r.Valid s.boxes bank then s.directory.observations bank else none

/-- The new layer restricts only its interval equalities. All other checks and
all actual one-copy observations belong to the retained program. -/
theorem Site.observe_retain (s : Site) (n : ℕ) (cuts : List Slice) (bank : ℕ → Bool) :
    (s.retain n cuts).observe bank =
      if ∀ p ∈ cuts, (p.record s).Valid s.boxes bank then s.observe bank else none := by
  have obs : (s.retain n cuts).directory.observations bank = s.directory.observations bank := by
    unfold Directory.observations
    rw [s.retain_occurrences]
  simp only [Site.observe,Site.retain_rows,List.forall_mem_append,List.forall_mem_map,obs]
  change (if (∀ r ∈ s.rows, r.Valid s.boxes bank) ∧ (∀ p ∈ cuts, (p.record s).Valid s.boxes bank) then
      s.directory.observations bank else none) = _
  split_ifs <;> simp_all

/-- Row count grows additively along a retained history. -/
theorem Site.retain_count (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).rows.length = s.rows.length + cuts.length := by
  rw [s.retain_rows,List.length_append,List.length_map]

/-- Final absolute records use the owning cell's bit prefix and merged one-copy box ordinal. -/
def Site.placedRows (s : Site) (offset boxOffset : ℕ) : List Record :=
  s.rows.map (fun r => (r.shift offset).rebaseBox boxOffset)

/-- A retained layer compiles by one reference to its predecessor's row block plus
the current translated slice commands. No table literal is duplicated. -/
theorem Site.placedRows_retain (s : Site) (n : ℕ) (cuts : List Slice) (offset boxOffset : ℕ) :
    (s.retain n cuts).placedRows offset boxOffset = s.placedRows offset boxOffset ++
      cuts.map (fun p => (p.record s).shift offset) := by
  simp only [Site.placedRows,Site.retain_rows,List.map_append,List.map_map]
  rfl

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedStaging.lean
section

/-! # Unique staging for an inherited interval layer

The old site can still have its own nondeterministic private choices. For each
such choice and each current physical input there is exactly one extension
to the added old incidence slots. Summing the actual sparse interpreter over
the larger bank therefore recovers its old table on the reconstructed words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- A complete site-local finite bank, extended by zero outside its allocated extent. -/
def bits {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (k : ℕ) : Bool :=
  if h : k < a+b then Fin.append work input ⟨k,h⟩ else false

private theorem bits_left {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (i : Fin a) :
    bits work input i.val = work i := by
  rw [bits,dite_eq_left (i.isLt.trans_le (Nat.le_add_right _ _))]
  exact Fin.append_left work input i

private theorem bits_right {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (i : Fin b) :
    bits work input (a+i.val) = input i := by
  rw [bits,dite_eq_left (Nat.add_lt_add_left i.isLt a)]
  exact Fin.append_right work input i

/-- Evidence that the static interval list copies precisely the named old input from
the new incidence array. Many lanes can share one compressed record. -/
structure Covers (old next : ℕ) (cuts : List Slice) (read : Fin old → Fin next) : Prop where
  /-- Each clipped interval stays inside the old input. -/
  oldFit : ∀ p ∈ cuts, p.oldStart+p.width ≤ old
  /-- Each canonical source slice stays inside the new input. -/
  newFit : ∀ p ∈ cuts, p.newStart+p.width ≤ next
  /-- Every lane in the interval denotes the specified physical source. -/
  agrees : ∀ p (hp : p ∈ cuts) (i : Fin p.width),
    (read ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (oldFit p hp)⟩).val = p.newStart+i.val
  /-- Every old lane occurs in at least one emitted row. -/
  covers : ∀ k : Fin old, ∃ p ∈ cuts, ∃ i : Fin p.width, p.oldStart+i.val = k.val

/-- The site's complete observable behavior depends only on its own finite bank.
This locality is preserved when more sparse layers are added. -/
def Site.Local (s : Site) : Prop :=
  ∀ (a b : ℕ → Bool), (∀ i < s.size, a i = b i) → s.observe a = s.observe b

private theorem tie_iff (s : Site) {n : ℕ} (p : Slice)
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n)
    (g : Fin s.work → Bool) (old : Fin s.incoming → Bool) (new : Fin n → Bool) :
    (p.record s).Valid s.boxes (bits (Fin.append g old) new) ↔
      ∀ i : Fin p.width,
        old ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩ =
        new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩ := by
  have left (i : Fin p.width) :
      bits (Fin.append g old) new (s.work + (p.oldStart+i.val)) =
      old ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩ := by
    let j : Fin s.incoming := ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩
    exact (bits_left (Fin.append g old) new (j.natAdd s.work)).trans (Fin.append_right g old j)
  have right (i : Fin p.width) :
      bits (Fin.append g old) new (s.size + (p.newStart+i.val)) =
      new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩ :=
    bits_right (Fin.append g old) new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩
  constructor
  · intro h i
    have he := h 0 (by decide) i i.isLt
    simp only [Port.atBit,zero_mul,add_zero,mul_one,Nat.add_assoc] at he
    exact (left i).symm.trans (he.trans (right i))
  · intro h copy hcopy k hk
    let i : Fin p.width := ⟨k,hk⟩
    simpa only [Slice.record,Port.atBit,mul_zero,add_zero,mul_one,Nat.add_assoc] using
      (left i).trans ((h i).trans (right i).symm)

/-- The genuine interval checks uniquely determine all added staging bits. -/
theorem ties_iff (s : Site) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read)
    (g : Fin s.work → Bool) (old : Fin s.incoming → Bool) (new : Fin n → Bool) :
    (∀ p ∈ cuts, (p.record s).Valid s.boxes (bits (Fin.append g old) new)) ↔ old = new ∘ read := by
  constructor
  · intro h
    funext k
    obtain ⟨p,hp,i,hk⟩ := cover.covers k
    have ht := (tie_iff s p (cover.oldFit p hp) (cover.newFit p hp) g old new).mp (h p hp) i
    let o : Fin s.incoming := ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (cover.oldFit p hp)⟩
    have he : o = k := Fin.ext hk
    have hn : read o = ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (cover.newFit p hp)⟩ := Fin.ext (cover.agrees p hp i)
    exact (congrArg old he).symm.trans (ht.trans ((congrArg new hn).symm.trans (congrArg (new ∘ read) he)))
  · rintro rfl p hp
    apply (tie_iff s p (cover.oldFit p hp) (cover.newFit p hp) g _ new).mpr
    intro i
    exact congrArg new (Fin.ext (cover.agrees p hp i))

/-- A correctly staged site has exactly the old observation, while any incorrect
extension is rejected by the actual interval records. -/
theorem observe_layer (s : Site) (locality : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (g : Fin s.work → Bool) (old : Fin s.incoming → Bool)
    (new : Fin n → Bool) :
    (s.retain n cuts).observe (bits (Fin.append g old) new) =
      if old = new ∘ read then s.observe (bits g old) else none := by
  rw [s.observe_retain]
  have he := ties_iff s cuts read cover g old new
  by_cases h : old = new ∘ read
  · rw [ite_eq_left (he.mpr h),ite_eq_left h]
    apply locality
    intro i hi
    change i < s.work + s.incoming at hi
    rw [bits_left (Fin.append g old) new ⟨i,hi⟩,bits,dite_eq_left hi]
  · simp only [ite_eq_right (fun y => h (he.mp y)),ite_eq_right h]

/-- The older checks, observations, and new incidence equalities all remain local to the enlarged bank. -/
theorem Site.local_retain (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) : (s.retain n cuts).Local := by
  intro a b h
  have old := loc a b (fun i hi => h i (hi.trans_le (Nat.le_add_right _ _)))
  have agrees (p : Slice) (hp : p ∈ cuts) : (p.record s).Valid s.boxes a ↔ (p.record s).Valid s.boxes b := by
    change (∀ c < 1, ∀ k < p.width, a _ = a _) ↔ (∀ c < 1, ∀ k < p.width, b _ = b _)
    apply forall_congr'; intro c
    apply imp_congr_right; intro _
    apply forall_congr'; intro k
    apply imp_congr_right; intro hk
    have h₁ := (Nat.add_lt_add_left hk p.oldStart).trans_le (cover.oldFit p hp)
    have h₂ := (Nat.add_lt_add_left hk p.newStart).trans_le (cover.newFit p hp)
    simp only [Port.atBit,mul_zero,add_zero,mul_one,Nat.add_assoc]
    rw [h _ ((Nat.add_lt_add_left h₁ s.work).trans_le (Nat.le_add_right s.size n)),h _ (Nat.add_lt_add_left h₂ s.size)]
  simp only [Site.observe_retain,old]
  congr 1
  exact propext (forall_congr' fun p => forall_congr' fun hp => agrees p hp)

/-- Local table read after summing its own private choices. Signed and tagged values
can interpret the same successful observation sequence. -/
noncomputable def Site.value {R : Type*} [AddCommMonoid R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) : R :=
  ∑ work : Fin s.work → Bool, (s.observe (bits work input)).elim 0 weight

/-- The physical value of a retained sparse site is exactly its former table on the
reconstructed old wires. The equality holds for all exterior assignments and arbitrary
commutative additive target values. -/
theorem value_retain {R : Type*} [AddCommMonoid R] (s : Site) (loc : s.Local) {n : ℕ}
    (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read)
    (weight : List (Bool × Option ℕ) → R) (new : Fin n → Bool) :
    (s.retain n cuts).value weight new = s.value weight (new ∘ read) := by
  classical
  let term (work : Fin (s.work+s.incoming) → Bool) := ((s.retain n cuts).observe (bits work new)).elim 0 weight
  change (∑ work, term work) = _
  rw [← (Fin.appendEquiv (α := Bool) s.work s.incoming).sum_comp term,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  change (∑ old, ((s.retain n cuts).observe (bits (Fin.append g old) new)).elim 0 weight) = _
  simp_rw [observe_layer s loc cuts read cover]
  rw [Finset.sum_eq_single (new ∘ read)]
  · simp
  · intro old _ h; simp [h]
  · simp

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedPaidState.lean
section

/-! # Persistent private state of a newly inserted paid term

The auxiliary bits are guessed first; the incident word array follows them.
The strided site fragment uses zero as its intrinsic offset and a single
private factor at local ordinal zero. Only one auxiliary string is accepted
for each incident input. These facts remain true for an empty multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing CellSparse PaidBox
open scoped Classical


variable {n : ℕ} (w : Fin n → ℕ) (c incoming : ℕ) (starts : Fin n → ℕ)

/-- Two equal-size regions, cable-major and copy-major, of the intrinsic paid-site work bank. -/
def work := c*(∑ r,w r) + c*(∑ r,w r)

/-- Addresses of the actual cable bundles in the current incoming array. -/
def source (r : Fin n) := work w c + starts r

/-- A fresh persistent site with one local box, one layer, and the certified work extent. -/
def born (f : Factor) : Site :=
  ⟨work w c,incoming,[[f]],[(PaidBinding.fragment w c 0 0 (source w c starts) [[f]]).records]⟩

/-- The initial state exposes the true paid fragment, including its whole-bundle ties. -/
theorem directory (f : Factor) :
    (born w c incoming starts f).directory = PaidBinding.fragment w c 0 0 (source w c starts) [[f]] := by
  simp [Site.directory,Site.rows,born,PaidBinding.fragment]

/-- Every canonical incoming bundle lies in the site's current incidence area. -/
def Room : Prop := ∀ r, starts r + c*w r ≤ incoming

private theorem data_fits (room : Room w c incoming starts) (i : Fin c) (k : Fin (∑ r,w r)) :
    let b := (finSigmaFinEquiv (n := w)).symm k
    source w c starts b.1 + i.val*w b.1 + b.2.val < work w c + incoming := by
  intro b
  have h := (finProdFinEquiv (i,b.2)).isLt
  have hi : i.val*w b.1+b.2.val < c*w b.1 := by simpa [Nat.mul_comm,Nat.add_comm] using h
  have hr := room b.1
  unfold source
  omega

private theorem data_congr (room : Room w c incoming starts) {a b : ℕ → Bool}
    (h : ∀ k < work w c + incoming, a k = b k) :
    PaidBinding.data w c (source w c starts) a = PaidBinding.data w c (source w c starts) b := by
  funext i k
  exact h _ (data_fits w c incoming starts room i k)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)
    (starts : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)

local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "f₀" => tableFactor e position a v
local notation3 "source₀" => source ws c starts
local notation3 "born₀" => born ws c incoming starts f₀
local notation3 "dir₀" => PaidBinding.fragment ws c 0 0 source₀ [[f₀]]

/-- On an arbitrary bit bank, the paid site succeeds precisely when its whole
work block is canonical. Each successful copy observes its actual paid-entry address. -/
theorem observe (bank : ℕ → Bool) :
    (born₀).observe bank = if ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t then
      some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ bank i)))) else none := by
  have hrows : (born₀).rows = (dir₀).records := by simp [Site.rows,born]
  have iff' : (∀ r ∈ (born₀).rows, r.Valid (born₀).boxes bank) ↔
      ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t := by
    rw [hrows]
    simpa only [work,born,PaidBinding.fragment,List.length_cons,List.length_nil,zero_lt_one,true_and,Nat.zero_add] using
      PaidBinding.valid_iff ws c 0 0 source₀ [[f₀]] bank
  unfold Site.observe
  by_cases h : ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t
  · have hv := iff'.2 h
    rw [ite_eq_left hv,ite_eq_left h,directory]
    exact PaidBinding.observations c 0 0 e position a v source₀ [[f₀]] bank (by rfl) (hrows ▸ hv)
  · rw [ite_eq_right (mt iff'.1 h),ite_eq_right h]

/-- Every recorded entry and validity test of a newly born paid site depends only
on its complete finite bank. This is the locality invariant needed for inheritance. -/
theorem local_born (room : Room ws c incoming starts) : (born₀).Local := by
  intro b₁ b₂ h
  have hd := data_congr ws c incoming starts room h
  have hc : PaidBinding.canonical ws c source₀ b₁ = PaidBinding.canonical ws c source₀ b₂ := by
    unfold PaidBinding.canonical
    rw [hd]
  have ht : (∀ k < work ws c, b₁ k = PaidBinding.canonical ws c source₀ b₁ k) ↔
      ∀ k < work ws c, b₂ k = PaidBinding.canonical ws c source₀ b₂ k := by
    rw [hc]
    apply forall_congr'; intro k
    apply imp_congr_right; intro hk
    rw [h k (hk.trans_le (Nat.le_add_right _ _))]
  rw [observe,observe]
  by_cases hvalid : ∀ k < work ws c, b₁ k = PaidBinding.canonical ws c source₀ b₁ k
  · rw [ite_eq_left hvalid,ite_eq_left (ht.mp hvalid)]
    congr 2
    funext i
    unfold PaidBinding.entryAt
    rw [hd]
  · rw [ite_eq_right hvalid,ite_eq_right (mt ht.mpr hvalid)]

/-- With a fixed incoming vector, all physical source reads are independent of
the current private work guess. -/
theorem data_fixed (room : Room ws c incoming starts) (input : Fin incoming → Bool)
    (g₁ g₂ : Fin (work ws c) → Bool) :
    PaidBinding.data ws c source₀ (bits g₁ input) = PaidBinding.data ws c source₀ (bits g₂ input) := by
  funext i k
  let b := (finSigmaFinEquiv (n := ws)).symm k
  let off := starts b.1 + i.val*ws b.1 + b.2.val
  have ht : off < incoming := by
    have h := data_fits ws c incoming starts room i k
    change work ws c + starts b.1 + i.val*ws b.1 + b.2.val < work ws c + incoming at h
    dsimp only [off]
    omega
  let l : Fin incoming := ⟨off,ht⟩
  have hpos : work ws c + starts b.1 + i.val*ws b.1 + b.2.val = work ws c + l.val := by
    dsimp only [l,off]
    omega
  change bits g₁ input (work ws c + starts b.1 + i.val*ws b.1 + b.2.val) =
    bits g₂ input (work ws c + starts b.1 + i.val*ws b.1 + b.2.val)
  rw [hpos]
  exact (bits_right g₁ input l).trans (bits_right g₂ input l).symm

/-- The unique choice of all intrinsic paid work bits at a fixed input. -/
noncomputable def canonicalWork (input : Fin incoming → Bool) (t : Fin (work ws c)) : Bool :=
  PaidBinding.canonical ws c source₀ (bits (fun _ : Fin (work ws c) => false) input) t.val

/-- At fixed input the actual accepted work is exactly the canonical work vector,
and its entire list is returned before any specialization of an entry. -/
theorem observe_work (room : Room ws c incoming starts) (input : Fin incoming → Bool)
    (g : Fin (work ws c) → Bool) :
    let b := bits (fun _ : Fin (work ws c) => false) input
    (born₀).observe (bits g input) =
      if g = canonicalWork c incoming e a v starts input then
        some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ b i)))) else none := by
  intro b
  let workBits := canonicalWork c incoming e a v starts input
  have hd := data_fixed c incoming e a v starts room input g (fun _ => false)
  have hc : PaidBinding.canonical ws c source₀ (bits g input) = PaidBinding.canonical ws c source₀ b := by
    unfold PaidBinding.canonical
    exact congrArg (fun f => Crossing.CellBox.stageBank (copies := c) (inputBank ws f) (c*∑ r,ws r) (src ws c)) hd
  have hcond : (∀ k < work ws c, bits g input k = PaidBinding.canonical ws c source₀ (bits g input) k) ↔
      g = workBits := by
    rw [hc]
    constructor
    · intro h
      funext k
      exact (bits_left g input k).symm.trans (h k.val k.isLt)
    · rintro rfl k hk
      exact bits_left workBits input ⟨k,hk⟩
  rw [observe]
  by_cases hg : g = workBits
  · rw [ite_eq_left (hcond.mpr hg),ite_eq_left hg]
    congr 2
    funext i
    unfold PaidBinding.entryAt
    exact congrArg (fun f => (false,some (position (⟨a,v,(fun u k => f i ((laneOrder (e.net a) v) (.inl ⟨u,k⟩))),
      (fun u k => f i ((laneOrder (e.net a) v) (.inr ⟨u,k⟩)))⟩ : e.Entry)))) hd
  · rw [ite_eq_right (mt hcond.mp hg),ite_eq_right hg]

/-- Summation over the entire fresh work block leaves exactly one observation
sequence with one genuine position per copy, for any additive interpretation. -/
theorem value_born {R : Type*} [AddCommMonoid R] (room : Room ws c incoming starts)
    (weight : List (Bool × Option ℕ) → R) (input : Fin incoming → Bool) :
    let b := bits (fun _ : Fin (work ws c) => false) input
    (born₀).value weight input =
      weight (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ b i)))) := by
  intro b
  change (∑ g : Fin (work ws c) → Bool, ((born₀).observe (bits g input)).elim 0 weight) = _
  simp_rw [observe_work c incoming e position a v starts room input]
  simp [apply_ite (fun o => Option.elim o 0 weight),b]

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedPieces.lean
section

/-! # Physical interval list for a retained site

Each original cable contributes its compressed bands, using the chosen
source or destination hook when cut. A loop uses the source hook once.
Each attached exterior port contributes one intact interval. Both endpoints
of a slice are stable local addresses in consecutive incidence generations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- The clipped descriptor actually emitted for a charged or uncharged old cable. -/
noncomputable def priorDescriptor (z : p.layout.Edge) (b : Band D) : CutDescriptor :=
  match h : bin z with
  | none => frozenDescriptor p.layout 0 z b
  | some c => descriptor p.layout bin perm m binName (⟨z,h⟩ : {u // bin u = some c}) b

variable (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)

omit [Fintype P] [Fintype S] [Field K] in
/-- The emitted interval width is exactly the live physical band width. -/
theorem priorSpan : (layout p.layout bin perm m).width (z.val,b) = (priorDescriptor (m := m) p bin perm binName z.val b).span := by
  unfold priorDescriptor
  split
  · rename_i h
    exact frozen_width p.layout bin perm m 0 z.val h b
  · rename_i c h
    exact descriptor_width p.layout bin perm m binName (⟨z.val,h⟩ : {u // bin u = some c}) b

omit [Fintype P] [Fintype S] [Field K] in
/-- Clipping preserves the public within-cable order, including empty frozen bands. -/
theorem priorOrdinal (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    ((p.layout.bandOrder (label p.layout bin perm m) z.val b k).val).val =
      (priorDescriptor (m := m) p bin perm binName z.val b).localStart+k.val := by
  unfold priorDescriptor
  split
  · rename_i h
    cases b with
    | none => simpa [frozenDescriptor,CutDescriptor.localStart,cutOffset] using frozen_oldBit p.layout bin perm m z.val h k
    | some u =>
      have hk := k.isLt.trans_eq (frozen_width p.layout bin perm m 0 z.val h (some u))
      simp [frozenDescriptor,CutDescriptor.span,overlapWidth,cutOffset] at hk
  · rename_i c h
    exact bandOrder_eq_oldBit p.layout bin perm m binName (⟨z.val,h⟩ : {u // bin u = some c}) b k

omit [Fintype P] [Fintype S] [Field K] in
/-- The end of a clipped descriptor fits even if its band is empty. -/
theorem priorEnd :
    let row := priorDescriptor (m := m) p bin perm binName z.val b
    row.localStart+row.span ≤ p.layout.width z.val := by
  intro row
  have hw : row.width = p.layout.width z.val := by dsimp only [row,priorDescriptor]; split <;> rfl
  rw [← hw]
  simp only [CutDescriptor.localStart,CutDescriptor.span,overlapWidth,cutOffset]
  omega

variable {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old)
variable (nextID : (G e p bin perm positive first q).Edge ↪ Fin next) (portID : P ↪ Fin np)

/-- All compact equality rows of the site: one per incident cable band and one per attached port. -/
abbrev LayerRow := (Incident p.layout v × Band D) ⊕ Attached p.layout v

/-- Exterior attachments are inherited by the same old fine site. -/
def portOfOld (u : Attached p.layout v) : Attached (G e p bin perm positive first q) (.inl v) :=
  ⟨u.val,congrArg Sum.inl u.property⟩

/-- Public interval between the exact old and successor incidence arrays. -/
noncomputable def layerSlice : LayerRow p v → Slice
  | .inl (z,b) =>
    let d := priorDescriptor (m := m) p bin perm binName z.val b
    ⟨wireStart p.layout oldID portID v z + d.localStart,
      wireStart (G e p bin perm positive first q) nextID portID (.inl v)
        (oldBandWire e p bin perm positive first q v z b),d.span⟩
  | .inr u =>
    ⟨portStart p.layout oldID portID v u,portStart (G e p bin perm positive first q) nextID portID
      (.inl v) (portOfOld e p bin perm positive first q v u),bits u.val⟩

/-- The lane in the new physical array which the old tensor table reads. -/
noncomputable def laneOfOld : InputLane p.layout v → InputLane (G e p bin perm positive first q) (.inl v)
  | .inl ⟨z,k⟩ =>
    let u := (p.layout.bandIndex (label p.layout bin perm m) z.val).symm k
    .inl ⟨oldBandWire e p bin perm positive first q v z u.1,Fin.cast
      (oldBandWire_width e p bin perm positive first q v z u.1).symm u.2⟩
  | .inr ⟨u,k⟩ => .inr ⟨portOfOld e p bin perm positive first q v u,k⟩

omit [Fintype P] in
/-- The physical source selected at a specific compressed band is exactly that successor cable and lane. -/
theorem lane_band (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    laneOfOld e p bin perm positive first q v (.inl ⟨z,(p.layout.bandOrder (label p.layout bin perm m) z.val b k).val⟩) =
      .inl ⟨oldBandWire e p bin perm positive first q v z b,
        Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k⟩ := by
  let E := p.layout.bandIndex (label p.layout bin perm m) z.val
  let g (u : Σ b : Band D, Fin ((layout p.layout bin perm m).width (z.val,b))) :
      InputLane (G e p bin perm positive first q) (.inl v) :=
    .inl ⟨oldBandWire e p bin perm positive first q v z u.1,
      Fin.cast (oldBandWire_width e p bin perm positive first q v z u.1).symm u.2⟩
  exact congrArg g (E.symm_apply_apply ⟨b,k⟩)

/-- The physical reconstruction map between flattened incidence words. -/
noncomputable def layerRead : Fin (incoming p.layout v) → Fin (incoming (G e p bin perm positive first q) (.inl v)) :=
  (sourceOrder (G e p bin perm positive first q) nextID portID (.inl v)) ∘
    (laneOfOld e p bin perm positive first q v) ∘ (sourceOrder p.layout oldID portID v).symm

/-- The whole compressed interval table of a retained site. -/
noncomputable def layerCuts : List Slice :=
  List.ofFn fun i : Fin (Fintype.card (LayerRow p v)) =>
    layerSlice e p bin perm binName positive first q v oldID nextID portID ((Fintype.equivFin _).symm i)

/-- Every actual old-site row occurs in this table, and all table rows come from such a physical interval. -/
theorem mem_layerCuts {x : Slice} :
    x ∈ layerCuts e p bin perm binName positive first q v oldID nextID portID ↔
      ∃ r, x = layerSlice e p bin perm binName positive first q v oldID nextID portID r := by
  simp only [layerCuts,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨Fintype.equivFin _ r,by simp⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInheritedValue.lean
section

/-! # Retaining the contraction of a nondeterministic private site

A site's value is the sum over its private choices. The new interval rows
determine exactly one copy of its old incident words for each successor
assignment, while the old private choices and their weights are preserved.
The reconstruction is expressed in the physical virtual-cell input order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- Pack the actual old incident words and attached exterior ports in virtual-cell order. -/
noncomputable def inputWords (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (k : Fin (incoming N v)) : Bool :=
  ((sourceOrder N edgeID portID v).symm k).elim (fun b => z b.1 b.2) (fun b => x b.1 b.2)

/-- The stored input vector returns the physical cable at its exact source ordinal. -/
theorem inputWords_wire (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (c : Incident N v) (k : Fin (N.width c.val)) :
    inputWords N edgeID portID v z x (sourceOrder N edgeID portID v (.inl ⟨c,k⟩)) = z c k := by
  rw [inputWords,(sourceOrder N edgeID portID v).symm_apply_apply]; rfl

/-- The stored input vector returns the external port at its exact source ordinal. -/
theorem inputWords_port (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (u : Attached N v) (k : Fin (bits u.val)) :
    inputWords N edgeID portID v z x (sourceOrder N edgeID portID v (.inr ⟨u,k⟩)) = x u k := by
  rw [inputWords,(sourceOrder N edgeID portID v).symm_apply_apply]; rfl

/-- A private program realizes the physical local table after summing all of its
old work bits for every cable and port input. -/
def Site.Models {R : Type*} [AddCommMonoid R] (s : Site) (hsize : s.incoming = Inherited.incoming N v)
    (weight : List (Bool × Option ℕ) → R) (table : N.Tables R) : Prop :=
  ∀ z x, s.value weight (fun k => inputWords N edgeID portID v z x (Fin.cast hsize k)) = table v z x

variable [NeZero D] {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm)

private noncomputable abbrev out := output e p bin perm positive first q

/-- Once the concrete interval cover reads the physical successor bits, retaining
the older sparse state realizes the actual old-site entry of the sewn pack.
This includes arbitrary multiplicity of successful old private assignments. -/
theorem value_retain_read (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (s : Site) (hsize : s.incoming = incoming p.layout v) (locality : s.Local)
    (weight : List (Bool × Option ℕ) → K) (models : s.Models p.layout oldID portID v hsize weight p.table)
    {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read)
    (input : Fin n → Bool) (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (hread : ∀ k, input (read k) = inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hsize k)) :
    (s.retain n cuts).value weight input =
      (out e p bin perm positive first q).layout.read (out e p bin perm positive first q).table y x (.inl v) := by
  rw [value_retain s locality cuts read cover,old_table_read]
  exact (congrArg (s.value weight) (funext hread)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedDenseOrder.lean
section

/-! # Virtual-site incidence order under a dense cable save

Compacting the occupied cable rows changes the type of an edge. Each live
edge keeps its original public ID, so the width preceding a loop, crossing
endpoint, or attached port stays the same. This holds for empty words as well.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses
open private endRow from OAI.Computability.BorderVNP.DiagonalPostInputMap
open scoped Classical

variable {D M np : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (rows : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (v : N.Site)

private noncomputable abbrev dense := Names.denseLayout N rows

private theorem source (e : N.Edge) : (dense N rows).src (Names.denseSlot N rows e) = N.src e :=
  Names.src_slot N _ _ e

private theorem dest (e : N.Edge) : (dense N rows).dst (Names.denseSlot N rows e) = N.dst e :=
  Names.dst_slot N _ _ e

/-- A compacted live edge carries every original lane. -/
theorem dense_width (e : N.Edge) : (Names.denseLayout N rows).width (Names.denseSlot N rows e) = N.width e :=
  Names.width_slot N _ _ e

/-- The bijection of live incidence rows, counting a loop only once. -/
noncomputable def denseIncident : Incident N v ≃ Incident (Names.denseLayout N rows) v :=
  (Names.denseSlot N rows).subtypeEquiv (fun e => by
    change (N.src e = v ∨ N.dst e = v) ↔ ((dense N rows).src (Names.denseSlot N rows e) = v ∨ (dense N rows).dst (Names.denseSlot N rows e) = v)
    rw [source,dest])

private noncomputable def inside : N.InsideEdge id v ≃ (dense N rows).InsideEdge id v :=
  (Names.denseSlot N rows).subtypeEquiv (fun e => by
    change (N.src e = v ∧ N.dst e = v) ↔ ((dense N rows).src (Names.denseSlot N rows e) = v ∧ (dense N rows).dst (Names.denseSlot N rows e) = v)
    rw [source,dest])

private noncomputable def crossing : N.CrossingEdge id ≃ (dense N rows).CrossingEdge id :=
  (Names.denseSlot N rows).subtypeEquiv (fun e => by
    change (N.src e ≠ N.dst e) ↔ (dense N rows).src (Names.denseSlot N rows e) ≠ (dense N rows).dst (Names.denseSlot N rows e)
    rw [source,dest])

private noncomputable def boundary : Boundary N id v ≃ Boundary (dense N rows) id v :=
  (crossing N rows).subtypeEquiv (fun e => by
    change (N.src e.val = v ∨ N.dst e.val = v) ↔ ((dense N rows).src (Names.denseSlot N rows e.val) = v ∨ (dense N rows).dst (Names.denseSlot N rows e.val) = v)
    rw [source,dest])

private noncomputable def supplied : Supplied N id v ≃ Supplied (dense N rows) id v :=
  Equiv.sumCongr (boundary N rows v) (Equiv.refl _)

private theorem supplied_width (u : Supplied N id v) :
    suppliedWidth (dense N rows) id v (supplied N rows v u) = suppliedWidth N id v u := by
  rcases u with e|p
  · exact dense_width N rows e.val.val
  · rfl

private theorem publicID (e : N.Edge) : CutCircuit.denseRows N rows (Names.denseSlot N rows e) = rows e :=
  congrArg rows ((Names.denseSlot N rows).symm_apply_apply e)

private theorem supplied_row (u : Supplied N id v) :
    suppliedRow (dense N rows) id v (CutCircuit.denseRows N rows) portID (supplied N rows v u) =
      suppliedRow N id v rows portID u := by
  rcases u with e|p
  · have he : endRow (dense N rows) id v (CutCircuit.denseRows N rows) (boundary N rows v e) =
        endRow N id v rows e := by
      change (if (dense N rows).src (Names.denseSlot N rows e.val.val) = v then
        Sum.inl (CutCircuit.denseRows N rows (Names.denseSlot N rows e.val.val)) else
        Sum.inr (CutCircuit.denseRows N rows (Names.denseSlot N rows e.val.val))) = _
      rw [source,publicID]
      rfl
    exact congrArg (fun k : Fin M ⊕ Fin M =>
      (finSumFinEquiv (Sum.inl (finSumFinEquiv k) : Fin (M+M) ⊕ Fin np)).val) he
  · rfl

private theorem guessed_size :
    guessedSize (dense N rows) id v = guessedSize N id v := by
  unfold guessedSize
  rw [← (inside N rows v).sum_comp]
  exact Finset.sum_congr rfl (fun e _ => dense_width N rows e.val)

variable [Fintype P]

/-- The compacted virtual site has exactly its old incoming bit count. -/
theorem dense_incoming : incoming (Names.denseLayout N rows) v = incoming N v := by
  unfold incoming
  rw [guessed_size N rows v]
  congr 1
  unfold suppliedSize
  rw [← (supplied N rows v).sum_comp]
  exact Finset.sum_congr rfl (fun u _ => supplied_width N rows v u)

private theorem start_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (a : A ↪ ℕ) (b : B ↪ ℕ) (wa : A → ℕ) (wb : B → ℕ)
    (row : ∀ x, b (e x) = a x) (width : ∀ x, wb (e x) = wa x) (x : A) :
    CellSlabs.start b wb (e x) = CellSlabs.start a wa x := by
  unfold CellSlabs.start
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  rw [row x, row y, width y]

private theorem supplied_start (u : Supplied N id v) :
    CellSlabs.start (suppliedRow (dense N rows) id v (CutCircuit.denseRows N rows) portID)
      (suppliedWidth (dense N rows) id v) (supplied N rows v u) =
    CellSlabs.start (suppliedRow N id v rows portID) (suppliedWidth N id v) u :=
  start_equiv (supplied N rows v) _ _ _ _ (supplied_row N rows portID v) (supplied_width N rows v) u

omit [Fintype P] in
private theorem ext_base :
    externalBase (dense N rows) id v (fun _ => 0) = externalBase N id v (fun _ => 0) := by
  simp [externalBase,siteSize,guessed_size N rows v]

/-- The start of a live cable, including a zero-width cable, is invariant under compacting. -/
theorem dense_wireStart (z : Incident N v) :
    wireStart (Names.denseLayout N rows) (CutCircuit.denseRows N rows) portID v (denseIncident N rows v z) =
      wireStart N rows portID v z := by
  unfold wireStart wireBase
  by_cases h : N.src z.val = N.dst z.val
  · have h' : id ((dense N rows).src (denseIncident N rows v z).val) =
        id ((dense N rows).dst (denseIncident N rows v z).val) := (source N rows z.val).trans (h.trans (dest N rows z.val).symm)
    rw [dite_eq_left h',dite_eq_left (show id (N.src z.val) = id (N.dst z.val) from h)]
    have both : N.src z.val = v ∧ N.dst z.val = v := by rcases z.property with hv|hv <;> simp_all
    exact start_equiv (inside N rows v) _ _ _ _ (fun e => congrArg Fin.val (publicID N rows e.val))
      (fun e => dense_width N rows e.val) ⟨z.val,both⟩
  · have h' : id ((dense N rows).src (denseIncident N rows v z).val) ≠
        id ((dense N rows).dst (denseIncident N rows v z).val) :=
        fun eqn => h ((source N rows z.val).symm.trans (eqn.trans (dest N rows z.val)))
    rw [dite_eq_right h',dite_eq_right (show id (N.src z.val) ≠ id (N.dst z.val) from h),ext_base N rows v]
    exact congrArg (_ + ·) (supplied_start N rows portID v (.inl ⟨⟨z.val,h⟩,z.property⟩))

/-- The start of each external port is invariant under compacting the cable array. -/
theorem dense_portStart (u : Attached N v) :
    portStart (Names.denseLayout N rows) (CutCircuit.denseRows N rows) portID v u =
      portStart N rows portID v u := by
  unfold portStart portBase
  rw [ext_base N rows v]
  exact congrArg (_ + ·) (supplied_start N rows portID v (.inr u))

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedFields.lean
section

/-! # Address and directory tags on frozen site-local packet words

The public site history marks precisely the fields to be relocated. A final
pass adds the site's absolute bit offset or its merged one-copy directory
offset to those words. Other scalar fields are copied verbatim. The tag order
is fixed by the sparse record schema, including all routes in a profile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse BankPacket Word

/-- Whether a stored public word is copied, shifted in the local bit bank, or
shifted in the merged one-copy box directory. -/
inductive Kind where | plain | bitAddress | boxID
  deriving DecidableEq

/-- Execute the relocation designated for one stored word. -/
def Kind.move (offset boxOffset : ℕ) : Kind → ℕ → ℕ
  | .plain,n => n
  | .bitAddress,n => offset+n
  | .boxID,n => boxOffset+n

private def plain (xs : List ℕ) := xs.map (fun n => (Kind.plain,n))

private def port (p : Port) : List (Kind × ℕ) :=
  [(.bitAddress,p.base),(.plain,p.copyStride),(.plain,p.laneStride)]

private def route (r : Route) : List (Kind × ℕ) := plain [r.term,r.lanes] ++ port r.original ++ port r.compact

/-- Annotate the actual packet fields of one frozen local row. -/
def marked : Record → List (Kind × ℕ)
  | .zero n w p => plain [0,n,w] ++ port p
  | .equal n w p q => plain [1,n,w] ++ port p ++ port q
  | .box i b n d => [(.plain,2),(.boxID,i),(.bitAddress,b),(.plain,n),(.plain,d)]
  | .profile n s w h rs => plain [3,n] ++ port s ++ plain [w] ++ plain (h.length :: h) ++
      ((.plain,rs.length) :: rs.flatMap route)

private theorem plain_move (off id : ℕ) (xs : List ℕ) :
    (plain xs).map (fun w => w.1.move off id w.2) = xs := by
  simp [plain,List.map_map,Function.comp_def,Kind.move]

private theorem route_move (off id : ℕ) (r : Route) :
    (route r).map (fun w => w.1.move off id w.2) = Packet.route (r.shift off) := rfl

/-- The final address pass writes the exact canonical words of the relocated row. -/
theorem marked_move (off id : ℕ) (r : Record) :
    (marked r).map (fun w => w.1.move off id w.2) = Packet.record ((r.shift off).rebaseBox id) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [marked,Record.shift,Record.rebaseBox,Packet.record,Packet.fieldList,Packet.vector,
      List.map_append,List.map_cons,plain_move,List.map_flatMap,List.flatMap_map,List.length_map]
    congr 2

/-- All stored site blocks carry their own relocation information, independent of which
final cell receives the site. -/
def Site.markedWords (s : Site) := s.rows.flatMap marked

/-- Applying the scalar relocator to the flattened history gives precisely the body's
actual tagged packet payload, in its stable observation order. -/
theorem Site.markedWords_move (s : Site) (off id : ℕ) :
    s.markedWords.map (fun w => w.1.move off id w.2) = (s.placedRows off id).flatMap Packet.record := by
  simp only [Site.markedWords,Site.placedRows,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro r _
  exact marked_move off id r

/-- Growing the retained history preserves all prior marked words and appends only
the concrete new interval descriptors. -/
theorem Site.markedWords_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).markedWords = s.markedWords ++ cuts.flatMap (marked ∘ Slice.record s) := by
  simp only [Site.markedWords,Site.retain_rows,List.flatMap_append,List.flatMap_map,Function.comp_def]

/-- Number of frozen public words added by an interval layer. -/
theorem Site.markedWords_growth (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).markedWords.length = s.markedWords.length + 9*cuts.length := by
  rw [s.markedWords_retain,List.length_append,List.length_flatMap]
  change _ + (cuts.map (fun _ => 9)).sum = _
  simp [Nat.mul_comm]

variable {I : Type*}

private def rawCode (xs : List (WidthExpr I)) := xs.map (fun v => (Kind.plain,v))

private def portCode (p : PortCode I) : List (Kind × WidthExpr I) :=
  [(.bitAddress,p.base),(.plain,p.copyStride),(.plain,p.laneStride)]

private def routeCode (r : RouteCode I) : List (Kind × WidthExpr I) :=
  rawCode [r.term,r.lanes] ++ portCode r.original ++ portCode r.compact

/-- Tags and expressions emitted by the same circuit that creates a seed packet. -/
def markedCode : RecordCode I → List (Kind × WidthExpr I)
  | .zero n w p => rawCode [.const 0,n,w] ++ portCode p
  | .equal n w s t => rawCode [.const 1,n,w] ++ portCode s ++ portCode t
  | .box i b n d => [(.plain,.const 2),(.boxID,i),(.bitAddress,b),(.plain,n),(.plain,d)]
  | .profile n s w h rs => rawCode [.const 3,n] ++ portCode s ++ rawCode [w] ++
      rawCode (.const h.length :: h) ++ ((.plain,.const rs.length) :: rs.flatMap routeCode)

/-- The compiled seed packet's plain numeric operands are exactly the projection of
the frozen, tagged program. -/
theorem markedCode_words (r : RecordCode I) : (markedCode r).map Prod.snd = r.words := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [markedCode,RecordCode.words,rawCode,List.map_append,List.map_map,Function.comp_def,
      List.map_cons,List.map_nil,List.map_flatMap]
    congr 2
    simp

/-- Evaluating the annotated program produces exactly the tags of the real local record.
Thus a previously generated seed site can later be retained without reparsing a private box. -/
theorem markedCode_eval (r : RecordCode I) (x : I → ℕ) :
    (markedCode r).map (fun w => (w.1,w.2.eval x)) = marked (r.read x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [markedCode,RecordCode.read,marked,plain,rawCode,List.map_append,List.map_map,
      List.map_cons,List.map_nil,List.map_flatMap,List.flatMap_map,List.length_map,Function.comp_def,WidthExpr.eval]
    congr 2

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWordCircuit.lean
section

/-! # Batched final relocation of frozen public site words

The two tag bits select the site's bit prefix, its merged box ordinal, or zero.
One checked binary addition writes the final ABI word. Stable named-site lookups
supply both prefixes even when many stored rows belong to the same moved site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Word ParseBatchSort VPVNP.VerifierNetwork PackedHistogram
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Fixed binary tag representation for a frozen site word. -/
def Kind.flag (k : Kind) (bit : Bool) : Bool :=
  match k, bit with
  | .bitAddress,false | .boxID,true => true
  | _,_ => false

/-- The three word inputs followed by the two relocation flags. -/
abbrev RelocInput (w : ℕ) := (Fin 3 × Fin w) ⊕ Bool

private def pick {w : ℕ} (j : Fin w ⊕ Fin w) : Expr (RelocInput w) :=
  match j with
  | .inl i => .input (.inl (0,i))
  | .inr i => mux (.input (.inr false)) (.input (.inl (1,i)))
      (mux (.input (.inr true)) (.input (.inl (2,i))) (.const false))

/-- Local relocation circuit, without any inspection of the original one-copy tables. -/
noncomputable def relocFrame (w : ℕ) : Frame (RelocInput w) (Fin w) :=
  let flags := (Frame.initial (id : RelocInput w → _)).step pick
  let words := flags.select (fun i : Bool × Fin w => if i.1 then .inr i.2 else .inl i.2)
  (WidthExpr.frame w (.binary .add (.field false) (.field true))).subst words

private theorem zero_value {w : ℕ} : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value,Bool.toNat_false,zero_mul,zero_add] using ih

/-- Execution returns the designated relocated word and respects leading zeroes. -/
theorem relocFrame_value (w : ℕ) (x : RelocInput w → Bool) (k : Kind) (tag : ∀ b, x (.inr b) = k.flag b)
    (fit : k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
      (value (fun j => x (.inl (0,j)))) < 2^w) :
    value ((relocFrame w).eval x) =
      k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
        (value (fun j => x (.inl (0,j)))) := by
  let initial := (Frame.initial (id : RelocInput w → _)).step pick
  let words := initial.select (fun i : Bool × Fin w => if i.1 then .inr i.2 else .inl i.2)
  let a (b : Bool) := value (fun j => words.eval x (b,j))
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  have hd : a true + a false = k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
        (value (fun j => x (.inl (0,j)))) := by
    cases k <;> simp [a,words,initial,pick,StatementCircuit.Expr.eval,mux_eval,tag,Kind.flag,Kind.move,zero_value]
  have hfits : expr.Fits w a := ⟨value_lt _,value_lt _,by change a false + a true < 2^w; rw [Nat.add_comm,hd]; exact fit⟩
  have hw : (relocFrame w).eval x = (expr.frame w).eval (words.eval x) :=
    funext fun i => Frame.subst_eval _ _ _ _
  rw [hw, expr.frame_value w _ hfits]
  exact (Nat.add_comm _ _).trans hd

/-- Relocating one word costs a quadratic number of elementary gates. -/
theorem relocFrame_size (w : ℕ) : (relocFrame w).size ≤ 400*(w+1)^2 := by
  let flags := (Frame.initial (id : RelocInput w → _)).step pick
  have hp (j : Fin w ⊕ Fin w) : (pick j).size ≤ 20 := by
    cases j <;> simp [pick,mux,StatementCircuit.Expr.size]
  have hs := Frame.step_size_le (Frame.initial (id : RelocInput w → _)) pick 20 hp
  have ha := (WidthExpr.binary .add (.field false) (.field true)).frame_size w
  simp only [Frame.initial_size,Fintype.card_sum,Fintype.card_fin,zero_add] at hs
  simp only [WidthExpr.nodes] at ha
  simp only [relocFrame,Frame.subst_size,Frame.select_size]
  nlinarith

/-- Read both true site prefixes, relocate each marked word and preserve its row position.
The two lookup circuits and the local arithmetic have explicit finite gate counts. -/
theorem exists_relocatedWords {S Q σ : Type*} [Fintype S] [Fintype Q] [Fintype σ] {k w : ℕ}
    (index : S ↪ Fin (2^k)) (owner : Q → Fin k → σ) (payload : Q → Fin w → σ) (tag : Q → Bool → σ)
    (siteOffset boxOffset : S → Fin w → σ) :
    let lookup := fun (offset : S → Fin w → σ) =>
      PackedLookup.lookup (layout S Q) index (fun s i => .input (offset s i)) (fun q j => .input (owner q j))
    ∃ f : Frame σ (Q × Fin w),
      f.size ≤ (lookup siteOffset).size + (lookup boxOffset).size + 1 + Fintype.card Q*(400*(w+1)^2) ∧
      ∀ (x : σ → Bool) (q : Q) (s : S) (kind : Kind),
        value (x ∘ owner q) = (index s).val → (∀ b, x (tag q b) = kind.flag b) →
        let moved := kind.move (value (x ∘ siteOffset s)) (value (x ∘ boxOffset s)) (value (x ∘ payload q))
        moved < 2^w → value (fun j => f.eval x (q,j)) = moved := by
  intro lookup
  let both := Crossing.parallelFrame (lookup siteOffset) (lookup boxOffset)
  let pins (q : Q) : RelocInput w → σ ⊕ ((Q × Fin w) ⊕ (Q × Fin w))
    | .inl (f,i) => ![Sum.inl (payload q i),Sum.inr (.inl (q,i)),Sum.inr (.inr (q,i))] f
    | .inr b => .inl (tag q b)
  let one (q : Q) := (relocFrame w).subst (Frame.initial (pins q))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames one
  let result := (joint.select fun i : Q × Fin w => ⟨i.1,i.2⟩).subst both.withInput
  refine ⟨result,?_,?_⟩
  · have hl (q : Q) : (one q).size ≤ 400*(w+1)^2 := by simpa [one] using relocFrame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hl q)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hsum
    simp only [result,Frame.subst_size,Frame.select_size,Frame.withInput_size,both,Crossing.parallelFrame_size]
    omega
  · intro x q s kind howner htag moved hfit
    let z := (Frame.initial (pins q)).eval (both.withInput.eval x)
    have hv (offset : S → Fin w → σ) : value (fun j => (lookup offset).eval x (q,j)) = value (x ∘ offset s) :=
      PackedLookup.lookup_value _ _ _ _ _ _ _ howner
    have hs : value (fun j => z (.inl (1,j))) = value (x ∘ siteOffset s) := by
      simpa [z,pins,both] using hv siteOffset
    have hb : value (fun j => z (.inl (2,j))) = value (x ∘ boxOffset s) := by
      simpa [z,pins,both] using hv boxOffset
    have hp : value (fun j => z (.inl (0,j))) = value (x ∘ payload q) := by simp [z,pins,Function.comp_def]
    have ht (b : Bool) : z (.inr b) = kind.flag b := by simpa [z,pins] using htag b
    have hfit' : kind.move (value (fun j => z (.inl (1,j)))) (value (fun j => z (.inl (2,j))))
      (value (fun j => z (.inl (0,j)))) < 2^w := by rwa [hs,hb,hp]
    have out : (fun j => result.eval x (q,j)) = (relocFrame w).eval z := by
      funext j
      simp [result,he,one,z]
    rw [out,relocFrame_value w z kind ht hfit',hs,hb,hp]

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedPaidBoxWordLimit.lean
section

/-! # A fixed public word bound for each paid box of a crossing identity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing CellSparse CellPacketGeometry
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Maximum encoded length of a single known paid box. One word counts its
factor and the next three describe the truth table before its lanes and entries. -/
noncomputable def paidWordLimit : ℕ :=
  Finset.univ.sup fun a : Fin e.count => Finset.univ.sup fun v : (e.net a).Site =>
    (3 + PaidBox.arity e a v + 2^PaidBox.arity e a v) + 1

/-- The complete public one-copy factor stream obeys the fixed identity's
word bound for every numbering of its scalar table entries. -/
theorem paidBoxWords_le {Orig : Type} (number : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (SiteWords.boxWords (Orig := Orig) [Sum.inl [PaidBox.tableFactor e number a v]]).length ≤ paidWordLimit e := by
  simp only [SiteWords.boxWords,List.map_cons,List.map_nil,Packet.Source.boxPart,List.flatMap_cons,
    Packet.Source.Part.publicBuffer,List.flatMap_nil,List.append_nil,Packet.fieldList,List.length_cons,
    BankCharges.factor_length]
  exact (Finset.le_sup (s := Finset.univ)
    (f := fun z : (e.net a).Site => (3 + PaidBox.arity e a z + 2^PaidBox.arity e a z) + 1)
    (Finset.mem_univ v)).trans (Finset.le_sup (s := Finset.univ)
      (f := fun b : Fin e.count => Finset.univ.sup fun z : (e.net b).Site =>
        (3 + PaidBox.arity e b z + 2^PaidBox.arity e b z) + 1) (Finset.mem_univ a))

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI

end
