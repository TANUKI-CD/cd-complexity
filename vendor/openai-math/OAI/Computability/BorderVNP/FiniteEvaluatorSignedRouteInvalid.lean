-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.PackedCompleteInnerHistory
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.CubeRouteCalibratedPinned
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
import OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskMatrices
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries
import OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsSources
import OAI.Computability.BorderVNP.PackedSewnWireRoute
import OAI.Computability.BorderVNP.DiagonalFundedWriterCableIndex
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/PackedInheritedMergedOrdinal.lean
section

/-! # The checked merged packet is the actual sparse owner-sorted cell directory

The public scan works on padded site slots. Empty slots contain no boxes or
rows. Filtering the owner slots and decoding occupied IDs gives the same
order as sorting the true owned sites. The scanned box prefix is the length
of the original site's preceding one-copy fragments in this order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellSparse
open scoped Classical

variable {D ns : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → ℕ) (c : ℕ)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (aligned : ∀ v, owner (siteID v) = cell v)

private abbrev Owned := {v : N.Site // cell v = c}

private def name : Owned N cell c ↪ Fin ns := (Function.Embedding.subtype _).trans siteID

private theorem ordered_lt :
    (orderedSites N cell c siteID).Pairwise (fun u v => siteID u.val < siteID v.val) := by
  let _ := LinearOrder.lift' (name N cell c siteID) (name N cell c siteID).injective
  let fin : Fintype (Owned N cell c) := @Subtype.fintype _ (fun v => cell v = c) (fun _ => Classical.propDecidable _) N.finiteSite
  exact (Finset.sortedLT_sort (@Finset.univ _ fin)).pairwise

private theorem padded_lt : (FinalCell.sites siteID owner c).Pairwise (fun u v => siteID u < siteID v) := by
  apply List.Pairwise.filterMap (Function.partialInv siteID) _
    ((List.pairwise_lt_finRange ns).filter (fun i => decide (owner i = c)))
  intro i j hij u hu v hv
  have hi := (siteID.injective.isPartialInv u i).mp hu
  have hj := (siteID.injective.isPartialInv v j).mp hv
  simpa only [hi,hj] using hij

include aligned in
private theorem mem_padded (v : N.Site) : v ∈ FinalCell.sites siteID owner c ↔ cell v = c := by
  constructor
  · exact fun hv => (aligned v).symm.trans (FinalCell.site_owner siteID owner hv)
  · intro hv
    refine List.mem_filterMap.mpr ⟨siteID v,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,
      Function.partialInv_left siteID.injective v⟩
    simp [aligned v,hv]

include aligned in
/-- The ID-ordered real-site list agrees with the actual padded slot filter and decoder. -/
theorem orderedSites_public : (orderedSites N cell c siteID).map Subtype.val = FinalCell.sites siteID owner c := by
  let left := (orderedSites N cell c siteID).map Subtype.val
  have hl : left.Nodup := (Finset.sort_nodup _ _).map Subtype.val_injective
  have perm : left.Perm (FinalCell.sites siteID owner c) := (List.perm_ext_iff_of_nodup hl (FinalCell.sites_nodup siteID owner c)).2 (by
    intro v
    rw [mem_padded N cell c siteID owner aligned v]
    constructor
    · rintro hv
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
      exact u.property
    · intro hv
      exact List.mem_map.mpr ⟨⟨v,hv⟩,by simp [orderedSites],rfl⟩)
  let _ := LinearOrder.lift' siteID siteID.injective
  have hs₁ : left.Pairwise (· ≤ ·) := List.pairwise_map.mpr ((ordered_lt N cell c siteID).imp (fun h => le_of_lt h))
  have hs₂ : (FinalCell.sites siteID owner c).Pairwise (· ≤ ·) := (padded_lt N c siteID owner).imp (fun h => le_of_lt h)
  exact perm.eq_of_pairwise' hs₁ hs₂

private theorem prefix_sum {A : Type*} [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A] (row : A → Fin ns) (xs : List A)
    (nodup : xs.Nodup) (whole : xs.toFinset = Finset.univ) (sorted : xs.Pairwise (fun x y => row x < row y))
    (f : A → ℕ) (v : A) (hv : v ∈ xs) :
    ((xs.take (xs.idxOf v)).map f).sum = ∑ u : A, if row u < row v then f u else 0 := by
  let j := xs.idxOf v
  let pre := xs.take j
  let post := xs.drop (j+1)
  have hj : j < xs.length := List.idxOf_lt_length_iff.mpr hv
  have split : pre ++ v :: post = xs := by
    have h := List.take_append_drop j xs
    rw [List.drop_eq_getElem_cons hj,show xs[j] = v from List.getElem_idxOf hj] at h
    exact h
  have hs := List.pairwise_append.mp (split.symm ▸ sorted)
  have hp (x : A) (hx : x ∈ pre) : row x < row v := hs.2.2 x hx v List.mem_cons_self
  have hq (x : A) (hx : x ∈ post) : ¬row x < row v := lt_asymm ((List.pairwise_cons.mp hs.2.1).1 x hx)
  let val := fun x => if row x < row v then f x else 0
  have prior : pre.map val = pre.map f := List.map_congr_left (fun x hx => ite_eq_left (hp x hx))
  have later : post.map val = post.map (fun _ => 0) := List.map_congr_left (fun x hx => ite_eq_right (hq x hx))
  have total := List.sum_toFinset val nodup
  rw [whole] at total
  change (pre.map f).sum = ∑ u : A, val u
  rw [total,← split,List.map_append,List.sum_append,prior,List.map_cons,List.sum_cons,later]
  simp [val]

variable (state : N.Site → Site)

include aligned in
/-- The public segmented first-box scan computes the precise prefix used by the checked packet. -/
theorem boxBase_public (v : Owned N cell c) :
    boxBase N cell c siteID state v.val = FinalCell.firstBox siteID owner state v.val := by
  let xs := orderedSites N cell c siteID
  let data := fun u : Owned N cell c => (state u.val).boxes.length
  have h₁ : boxBase N cell c siteID state v.val =
      ∑ u : Owned N cell c, if siteID u.val < siteID v.val then data u else 0 := by
    rw [boxBase,dite_eq_left v.property,List.length_flatMap]
    have whole : xs.toFinset = Finset.univ := by ext u; simp [xs,orderedSites]
    exact prefix_sum (name N cell c siteID) xs (Finset.sort_nodup _ _) whole
      (ordered_lt N cell c siteID) data v (by simp [xs,orderedSites])
  refine h₁.trans ?_
  let slot := name N cell c siteID
  unfold FinalCell.firstBox BankBoxOrdinal.base
  apply Fintype.sum_of_injective slot slot.injective
  · intro t ht
    by_cases ho : owner t = owner (siteID v.val)
    · have hnone : Function.partialInv siteID t = none := by
        cases he : Function.partialInv siteID t with
        | none => rfl
        | some u =>
          have hu := (siteID.injective.isPartialInv u t).mp he
          have owned : cell u = c := (aligned u).symm.trans ((congrArg owner hu).trans (ho.trans ((aligned _).trans v.property)))
          exact False.elim (ht ⟨⟨u,owned⟩,hu⟩)
      simp [FinalCell.slots,hnone]
    · simp [ho]
  · intro u
    have ho : owner (slot u) = owner (siteID v.val) := (aligned _).trans (u.property.trans (v.property.symm.trans (aligned _).symm))
    have hv : FinalCell.slots siteID (fun t => (state t).boxes) (slot u) = (state u.val).boxes := by
      change (Function.partialInv siteID (siteID u.val)).elim [] _ = _
      rw [Function.partialInv_left siteID.injective]
      rfl
    simp only [ho,true_and,hv]
    rfl

include aligned in
/-- The real sorted owner packet checked on arbitrary assignments is the final public directory. -/
theorem packet_public [Fintype P] {M np : ℕ} (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np)
    (reports : List (List ℕ)) :
    packet N cell c siteID edgeID portID state reports =
      FinalCell.directory owner N cell siteID edgeID portID state c reports := by
  let xs := orderedSites N cell c siteID
  have hs := orderedSites_public N cell c siteID owner aligned
  unfold packet FinalCell.directory mergedSiteDirectory Directory.mergeSites
  rw [←hs,List.flatMap_map,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro v _
  have hb := boxBase_public N cell c siteID owner aligned state v
  rcases v with ⟨v,hv⟩
  subst c
  unfold siteRows FinalCell.binding
  rw [hb]

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCellKeyDirectory.lean
section

/-! # Identifying the real natural-numbered packet with an arbitrarily named field cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged.CellKey

open Crossing Packing Packing.Inherited Packing.Inherited.Placement CellSparse
open OAI.Computability.BorderVNP.Packing.Inherited.Placement (padded_lt mem_padded prefix_sum)
open scoped Classical

variable {D ns : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)

private abbrev Resident := {v : N.Site // cell v=c}
private def slot : Resident N cell c ↪ Fin ns := (Function.Embedding.subtype _).trans siteID

private theorem ordered :
    (orderedSites N cell c siteID).Pairwise (fun x y => siteID x.val < siteID y.val) := by
  let id := slot N cell c siteID
  let _ := LinearOrder.lift' id id.injective
  let fin : Fintype (Resident N cell c) := @Subtype.fintype _ (fun v => cell v=c)
    (fun _ => Classical.propDecidable _) N.finiteSite
  exact (Finset.sortedLT_sort (@Finset.univ _ fin)).pairwise

private theorem prefix_total (state : N.Site → Site) (v : Resident N cell c) :
    boxBase N cell c siteID state v.val = ∑ u : Resident N cell c,
      if siteID u.val < siteID v.val then (state u.val).boxes.length else 0 := by
  let xs := orderedSites N cell c siteID
  rw [boxBase,dite_eq_left v.property,List.length_flatMap]
  have whole : xs.toFinset=Finset.univ := by ext u; simp [xs,orderedSites]
  exact prefix_sum (slot N cell c siteID) xs (Finset.sort_nodup _ _) whole (ordered N cell c siteID)
    (fun u => (state u.val).boxes.length) v (by simp [xs,orderedSites])

variable (code : C ↪ ℕ) (owner : Fin ns → ℕ) (aligned : ∀ v, owner (siteID v)=code (cell v))

include aligned in
/-- Filtering the padded public table returns the original sites in their actual sparse ID order. -/
theorem ordered_public : (orderedSites N cell c siteID).map Subtype.val = FinalCell.sites siteID owner (code c) := by
  let left := (orderedSites N cell c siteID).map Subtype.val
  have hleft : left.Nodup := (Finset.sort_nodup _ _).map Subtype.val_injective
  have perm : left.Perm (FinalCell.sites siteID owner (code c)) :=
    (List.perm_ext_iff_of_nodup hleft (FinalCell.sites_nodup siteID owner _)).2 (by
      intro v
      rw [mem_padded N (fun v => code (cell v)) (code c) siteID owner aligned v,code.injective.eq_iff]
      constructor
      · rintro h
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
        exact u.property
      · intro h
        exact List.mem_map.mpr ⟨⟨v,h⟩,by simp [orderedSites],rfl⟩)
  let _ := LinearOrder.lift' siteID siteID.injective
  have a : left.Pairwise (· ≤ ·) := List.pairwise_map.mpr ((ordered N cell c siteID).imp (fun h => le_of_lt h))
  have b : (FinalCell.sites siteID owner (code c)).Pairwise (· ≤ ·) := (padded_lt N (code c) siteID owner).imp (fun h => le_of_lt h)
  exact perm.eq_of_pairwise' a b

include aligned in
/-- The true sparse box ordinal computed in the numeric cell equals the original site's box prefix. -/
theorem first_box (state : N.Site → Site) (v : Resident N cell c) :
    boxBase N cell c siteID state v.val=FinalCell.firstBox siteID owner state v.val := by
  let key := fun u => code (cell u)
  let ev : Resident N cell c ≃ Resident N key (code c) :=
    Equiv.subtypeEquivRight (fun _ => code.injective.eq_iff.symm)
  let vn := ev v
  have h := boxBase_public N key (code c) siteID owner aligned state vn
  have both := (prefix_total N key (code c) siteID state vn).symm.trans h
  refine (prefix_total N cell c siteID state v).trans (Eq.trans ?_ both)
  let term (u : N.Site) := if siteID u < siteID v.val then (state u).boxes.length else 0
  convert! Fintype.sum_equiv ev (fun u => term u.val) (fun u => term u.val) (fun _ => rfl) using 1
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

include aligned in
/-- The complete physically numbered field directory equals the merged mathematical packet
at the original named cell. This includes rebased interval records, private box IDs and every report address. -/
theorem packet_directory [Fintype P] {M np : ℕ} (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np)
    (state : N.Site → Site) (reports : List (List ℕ)) :
    Placement.packet N cell c siteID edgeID portID state reports =
      FinalCell.directory owner N (fun v => code (cell v)) siteID edgeID portID state (code c) reports := by
  let xs := orderedSites N cell c siteID
  have order := ordered_public N cell c siteID code owner aligned
  unfold Placement.packet FinalCell.directory mergedSiteDirectory Directory.mergeSites
  rw [←order,List.flatMap_map,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro v _
  have box := first_box N cell c siteID code owner aligned state v
  rcases v with ⟨v,hv⟩
  subst c
  unfold siteRows FinalCell.binding
  rw [box,binding_key N cell code siteID edgeID portID state v]
  have slab := site N cell code (cell v) siteID state ⟨v,rfl⟩
  exact congrArg (fun a => (state v).placedRows a (FinalCell.firstBox siteID owner state v) ++
    Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩) slab.symm

end FiniteEvaluator.Merged.CellKey

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorMergedHostScore.lean
section

/-! # The post-splice native host product at the routed physical cell inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube BorderVNP.Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})
  {Orig : Type} {w : ℕ} (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
  (supplied : ℕ → List Bool) (claim : ℕ → Fin (Fintype.card F) → Fin digits → Bool)

private noncomputable abbrev X := Reports.inputs l raw owned supplied (fun _ => digits) claim
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i

/-- The true placed typed input and the merged validator coincide, from the
original sparse geometry fields, the delivered boundary order and the
same scalar report stream that the checker and scalar macro share. -/
theorem placed_validator {i : Fin rows.length}
    (geometry : (owned i.val).placed.directory = Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : (owned i.val).placed.privateWires=(site₀ i).work)
    (external : (owned i.val).placed.external=supplied i.val++FiniteScalarRounds.stream F (claim i.val))
    (delivered : supplied i.val=List.ofFn (input₀ i)) :
    TypedBatch.cellInput (owned i.val).placed = validator (site₀ i) digits (input₀ i) (claim i.val) := by
  rw [← report_directory N L.cell (order i).val V.siteID S.edgeID S.portID S.site] at geometry
  unfold TypedBatch.cellInput validator
  rw [geometry,work,external,delivered]
  rfl

/-- Each actual native owned-row contribution is the physical merged row
score on its true public endpoints and chronological field-report matrix. -/
theorem hostFactor_rowScore (pub : Arg → Word w) (m : Memory w) (published : readings m=l.published raw)
    (apart : Reports.MetaOutside l (l.before raw l.cells) owned) {n : ℕ}
    (ready : Cells.Prepared (X digits l raw owned supplied claim) pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) n)
    (count : l.before raw l.cells=rows.length)
    (geometry : ∀ i : Fin rows.length, (owned i.val).placed.directory = Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : ∀ i : Fin rows.length, (owned i.val).placed.privateWires=(site₀ i).work)
    (delivered : ∀ i : Fin rows.length, supplied i.val=List.ofFn (input₀ i)) :
    (X digits l raw owned supplied claim).hostFactor pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) =
      ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i.val) := by
  rw [Reports.hostFactor_after_splice _ _ _ _ _ _ _ _ published apart ready]
  have cast : (∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
      reportScalar digits (claim i.val)) = ∏ i : Fin rows.length, ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
      reportScalar digits (claim i.val) :=
    (finCongr count).prod_comp (fun i => ((TypedBatch.cellInput (owned i.val).placed).weight : F) * reportScalar digits (claim i.val))
  rw [cast]
  apply Finset.prod_congr rfl
  intro i _
  have data := ready.bank i.val (i.isLt.trans_eq count.symm)
  have hv := placed_validator V R bank z u digits rows order owned supplied claim (geometry i) (work i) data (delivered i)
  rw [hv]
  rfl

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorMergedLogicalRows.lean
section

/-! # Host factors on decoded logical cells for both real argument formats -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {Orig : Type} {w : ℕ}

/-- The true global owner scan and compact scalar scan on any physical
memory with the current frame and owner-column readback. -/
theorem hostFactor_rows_for (X : Cells.Inputs F) (pub : Arg → Word w) (after : Memory w)
    (frame : CellDispatch.Frame.ofMemory pub after=⟨X.layout.team,X.layout.calls,X.layout.cells⟩)
    (owners : ∀ c < X.layout.cells, (after (X.layout.call c)).val=X.layout.owner X.publicMem c) :
    X.hostFactor pub after = ∏ i : Fin X.count,
      ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
        Merged.reportScalar (X.digits i.val) (X.claim i.val) := by
  let l := X.layout
  let raw := X.publicMem
  let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
  let val := fun j => (X.cells (TypedTaskBuilder.globalCell l raw j)).weight
  have owned : ((f.ownedRows after 0 f.count).map (fun c => (X.cells c).weight)).prod =
      ∏ i : Fin X.count, val i.val := by
    refine (congrArg List.prod (List.map_congr_left ?_)).trans (owned_product l raw after val owners)
    intro c hc
    obtain ⟨pos,test⟩ := List.mem_filter.mp hc
    obtain ⟨j,hj,eq⟩ := List.mem_range'.mp pos
    have cn : c < l.cells := by simpa [eq,f] using hj
    have addr : f.address c=l.call c := by simp [f,CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
    have ownedHere := of_decide_eq_true test
    change (after (f.address c)).val=l.team at ownedHere
    rw [addr,owners c cn] at ownedHere
    simp only [val,TypedTaskBuilder.global_at l raw cn ownedHere]
  change X.hostFactor pub after=_
  rw [Cells.Inputs.hostFactor,frame,owned,Int.cast_prod]
  have rng : List.range X.count=List.ofFn (fun i : Fin X.count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [Cells.Inputs.outputs,rng,List.map_ofFn,List.prod_ofFn,← Finset.prod_mul_distrib]
  rfl

/-- The native signed and scalar scans use the same globally numbered logical
cell for every compact owned task. This result applies to the actual sparse
decoder and to dense packets. -/
theorem hostFactor_after_splice_for (X : Cells.Inputs F) (codec : Cells.Codec) (pub : Arg → Word w) (m : Memory w)
    (owned : ℕ → Batch.Owned Orig) (published : readings m=X.layout.published X.publicMem)
    (apart : MetaOutside X.layout X.count owned) {n : ℕ}
    (ready : Cells.Prepared X pub (Batch.written m (fun j => (owned j).cell) X.count) n codec) :
    X.hostFactor pub (Batch.written m (fun j => (owned j).cell) X.count) =
      ∏ i : Fin X.count, ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
        Merged.reportScalar (X.digits i.val) (X.claim i.val) := by
  let l := X.layout
  let raw := X.publicMem
  let after := Batch.written m (fun j => (owned j).cell) X.count
  let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
  have frame : CellDispatch.Frame.ofMemory pub after=f := by
    unfold CellDispatch.Frame.ofMemory
    rw [ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  have owners (c : ℕ) (hc : c < l.cells) : (after (l.call c)).val=l.owner raw c := by
    have kept := Batch.preserve m (fun j => (owned j).cell) (i:=0) (Nat.zero_le X.count)
      (l.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
    change readings after (l.call c)=_
    rw [show readings after (l.call c)=readings m (l.call c) from congrArg Fin.val kept,published]
    exact l.published_owner raw ready.room hc
  exact hostFactor_rows_for X pub after frame owners

end FiniteEvaluator.Reports

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})
  (X : Cells.Inputs F) (claim : ∀ _ : Fin rows.length, Fin (Fintype.card F) → Fin digits → Bool)
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i
local notation "cell₀" i => X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem (Fin.val i))

/-- Logical field inputs at their real compact task ordinals. Sparse packet bytes
are decoded before taking the logical supplied bank below. -/
structure RowInputs : Prop where
  /-- Number of true owned cells, published in frame word 90. -/
  count : X.count=rows.length
  /-- Genuine boxes, rebased bindings and field count addresses of each merged cell. -/
  directory : ∀ i : Fin rows.length, (cell₀ i).directory=Placement.packet N L.cell (order i).val
    V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits)
  /-- Exact count of internal and staged private bits. -/
  wires : ∀ i : Fin rows.length, (cell₀ i).privateWires=(site₀ i).work
  /-- The physical endpoint values and true chronological report suffix after decoding. -/
  external : ∀ i : Fin rows.length, (cell₀ i).external=List.ofFn (input₀ i)++FiniteScalarRounds.stream F (claim i)
  /-- The scalar scanner uses the fixed number of binary places of these reports. -/
  digitsAt : ∀ i : Fin rows.length, X.digits i.val=digits
  /-- Every physical report digit is the corresponding bit of the indexed matrix. -/
  claimsAt : ∀ (i : Fin rows.length) v j, X.claim i.val v j=claim i v (Fin.cast (digitsAt i) j)

private theorem cast_scalar {a b : ℕ} (h : a=b) (p : Fin (Fintype.card F) → Fin a → Bool)
    (q : Fin (Fintype.card F) → Fin b → Bool) (same : ∀ v j, p v j=q v (Fin.cast h j)) :
    reportScalar a p=reportScalar b q := by
  subst b
  exact congrArg _ (funext fun v => funext fun j => same v j)

private theorem rowProduct (h : RowInputs V R bank z u digits rows order X claim) :
    (∏ i : Fin X.count, ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
      reportScalar (X.digits i.val) (X.claim i.val)) =
    ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  let term := fun j => ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem j)).weight : F) *
    reportScalar (X.digits j) (X.claim j)
  change (∏ i : Fin X.count, term i.val)=_
  refine ((finCongr h.count).prod_comp (fun i => term i.val)).trans (Finset.prod_congr rfl ?_)
  intro i _
  have dir := h.directory i
  rw [← report_directory N L.cell (order i).val V.siteID S.edgeID S.portID S.site] at dir
  have hv : (cell₀ i)=validator (site₀ i) digits (input₀ i) (claim i) := by
    cases eq : (cell₀ i) with
    | mk d k bs =>
      have work := h.wires i
      have ext := h.external i
      rw [eq] at dir work ext
      unfold validator
      change d=_ at dir
      change k=_ at work
      change bs=_ at ext
      rw [dir,work,ext]
      rfl
  change ((cell₀ i).weight : F)*reportScalar (X.digits i.val) (X.claim i.val)=_
  rw [hv,cast_scalar (h.digitsAt i) _ (claim i) (h.claimsAt i)]
  rfl

/-- Host field weight on an arbitrary genuine runtime memory, including
the rewritten external task pointers produced by the sparse prepass. -/
theorem hostFactor_rowScore_memory (h : RowInputs V R bank z u digits rows order X claim)
    {w : ℕ} (pub : Arg → Word w) (after : Memory w)
    (frame : CellDispatch.Frame.ofMemory pub after=⟨X.layout.team,X.layout.calls,X.layout.cells⟩)
    (owners : ∀ c < X.layout.cells, (after (X.layout.call c)).val=X.layout.owner X.publicMem c) :
    X.hostFactor pub after=∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  rw [Reports.hostFactor_rows_for X pub after frame owners]
  exact rowProduct V R bank z u digits rows order X claim h

/-- Full owned host weight on the real post-splice memory for either decoder,
using decoded endpoint and field-matrix data at their true physical rows. -/
theorem hostFactor_rowScore_for (h : RowInputs V R bank z u digits rows order X claim) (codec : Cells.Codec)
    {w n : ℕ} {Orig : Type} (pub : Arg → Word w) (m : Memory w) (owned : ℕ → Batch.Owned Orig)
    (published : readings m=X.layout.published X.publicMem) (apart : Reports.MetaOutside X.layout X.count owned)
    (ready : Cells.Prepared X pub (Batch.written m (fun j => (owned j).cell) X.count) n codec) :
    X.hostFactor pub (Batch.written m (fun j => (owned j).cell) X.count) =
      ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  rw [Reports.hostFactor_after_splice_for X codec pub m owned published apart ready]
  exact rowProduct V R bank z u digits rows order X claim h

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorMergedEmitted.lean
section

/-! # The genuine geometry-emitted field validator in the numeric owned-cell table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening CellSparse Packet Packing Packing.Inherited FrozenTape LiveWords SiteWords
open FiniteEvaluator FiniteEvaluator.Merged RoutingISA
open scoped Classical

variable {a C cap d t : ℕ} {R B U V E Orig A : Type}
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → A) (number : A ≃ Fin C) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n)
    (portID : P ↪ Fin p) (state : N.Site → Site)
local notation3 "code" => number.toEmbedding.trans Fin.valEmbedding
local notation3 "key" => fun v => (number (cell v)).val
local notation3 "s₀" c => Merged.site N cell c siteID edgeID portID state

/-- The true sparse geometry compiler writes the merged validator of the
original field cell, even when that cell is named by an arbitrary semantic
type. Its literal box roster, immutable history records, rebased bindings
and bit-major report addresses are read in native row order. -/
theorem emitted_validator {F : Type*} [Fintype F] (c : A) (digits H : ℕ)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ)
    (input : Fin (s₀ c).incoming → Bool) (claim : Fin (Fintype.card F) → Fin digits → Bool)
    (named : ∀ v, cells (siteID v)=number (cell v))
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N key siteID edgeID portID state))
    (table : ∀ i, (boxes i).map (Source.factors fs)=FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N key (key v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v)
    (privateWidth : (G₀).privateWires (number c).castSucc=(s₀ c).work)
    (report : (G₀).reports (number c).castSucc=Reports.fields (s₀ c).size (Fintype.card F) digits) :
    TypedBatch.cellInput ((G₀).placed (number c).castSucc H slot fs pub desc ext scratch burst
      (List.ofFn input++FiniteScalarRounds.stream F claim))=Merged.validator (s₀ c) digits input claim := by
  have body := placed_directory S L boxes sh lh priv rep args x y cells off box N key siteID edgeID portID state
    (number c) H slot fs pub desc ext scratch burst (List.ofFn input++FiniteScalarRounds.stream F claim)
    historical final table bitBase boxBase
  rw [report] at body
  have source := body.trans (CellKey.packet_directory N cell c siteID code (fun j => (cells j).val)
    (fun v => congrArg Fin.val (named v)) edgeID portID state _).symm
  rw [← Merged.report_directory] at source
  unfold TypedBatch.cellInput Merged.validator
  rw [source]
  exact congrArg (fun k => (⟨_,k,List.ofFn input++FiniteScalarRounds.stream F claim⟩ : CompactMachine.CellInput)) privateWidth

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorOwnedSources.lean
section

/-! # Source words for the returned owned-cell evaluator

The opening uses the actual task, report, and supplemental regions. The
native row sources below identify the cell packet, the supplied end bits,
and the scalar stream that is shared by the validator and scalar routines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped Classical BigOperators

variable {w n b h K s : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The authenticated opening, report, and task tables of one physical team. -/
structure Opening (pub : Arg → Word w) (mem : Memory w) (Y : CubePacket.Inputs n b h K s F) where
  /-- The physical pin tests, cell copies and bundle-control writer. -/
  stage : OpenSuffix.Inputs
  /-- Addresses of the received packet, cell and selector banks. -/
  arena : CubeArena.Layout
  /-- The task allocation following the fragment and fixed-field storage. -/
  reserved : DiagonalTallyAllocation.BeforeTasks
  /-- Exclusive end of the constant field table. -/
  deckEnd : ℕ
  /-- Pointers to the report rows and subtotal counters. -/
  report : Reports.Layout
  /-- Owned report rows in native visit order. -/
  rows : List Reports.Row
  /-- Shared call table and local task source pointers. -/
  tasks : TypedTaskBuilder.Layout
  /-- The supplemental row metadata for each owned ordinal. -/
  supp : ℕ → Batch.Cell
  /-- Number of supplemental cells physically visited. -/
  count : ℕ
  /-- Base of the four-word supplemental controls. -/
  controls : ℕ
  ready : OpenSuffix.Ready stage (pub 0).val (readings mem) w
  openPlace : OpenSuffix.Placement stage arena reserved (pub 0).val (readings mem)
  writePlace : TaskReadback.Placement pub Y report rows tasks supp count arena.header.packetBase arena.cellBank arena.stop deckEnd
  gap : deckEnd ≤ reserved.start
  source : ∀ out : Memory w, readings out=stage.image (pub 0).val (readings mem) →
    TaskReadback.Setup pub out report rows tasks supp count controls
  scalarCount : report.scalars=Fintype.card F

private theorem written_congr (middle : Memory w) (a b : ℕ → Batch.Cell) {count : ℕ}
    (same : ∀ i < count, a i=b i) : Batch.written middle a count=Batch.written middle b count := by
  induction count with
  | zero => rfl
  | succ i ih => rw [Batch.written,Batch.written,same i i.lt_succ_self,ih (fun j hj => same j (hj.trans i.lt_succ_self))]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  {pub : Arg → Word w} {mem : Memory w} {Y : CubePacket.Inputs n b h K s F} (A : Opening pub mem Y)
  (order : Fin A.rows.length ≃ {c : L.Cell // V.cellOwner R z c=u})
  {Orig : Type} (codec : Cells.Codec) (raw : ℕ → ℕ) (c : TaskReadback.Matrices F A.report.digits A.rows)
  (X : Cells.Inputs F) (owned : ℕ → Batch.Owned Orig)

/-- The genuine geometry and delivered logical bits at the image before the
supplemental splice. The field scanner's physical reports are read from the
same real task bank. -/
structure PacketSources (out : Memory w) (length : ℕ) : Prop where
  prepared : Cells.Prepared X pub out length codec
  cube : CubePacket.Sources Y X.layout
  /-- Owned report rows in native visit order. -/
  rows : Merged.RowInputs V R bank z u A.report.digits A.rows order X c
  layout : X.layout=A.tasks
  publicMem : X.publicMem=raw
  /-- Number of supplemental cells physically visited. -/
  count : A.count=X.count
  same : ∀ i < A.count, A.supp i=(owned i).cell
  apart : Reports.MetaOutside X.layout X.count owned

/-- Numerical field weight of these physically delivered rows, from their
actual decoded directories, their endpoint bits, and their scalar stream. -/
theorem PacketSources.host_rows {out middle : Memory w} {length : ℕ}
    (H : PacketSources V R bank z u A order codec raw c X owned out length)
    (published : readings middle=A.tasks.published raw) (splice : out=Batch.written middle A.supp A.count) :
    X.hostFactor pub out=∏ i, Merged.rowScore V R bank z u A.report.digits A.rows order i (c i) := by
  have post := splice.trans (written_congr middle _ _ H.same)
  rw [H.count] at post
  refine (congrArg (X.hostFactor pub) post).trans ?_
  exact Merged.hostFactor_rowScore_for V R bank z u A.report.digits A.rows order X c H.rows codec pub middle owned
    (by rw [H.layout,H.publicMem]; exact published) H.apart (post ▸ H.prepared)

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorOwnedPublic.lean
section

/-! # The actual field value returned by one owned public assignment

On a passing endpoint pin check, each returned physical report history
recovers its preceding typed RAM. Its logical packet data determine the
corresponding field summand. Summing over all matrices gives the checked
public team value, including reports and cube entries with value zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (routed : V.Raw R) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
  (codec : Cells.Codec) (pub : Arg → Word w) (regs : Bank w) (mem : Memory w)
  (length ticks burst clock : ℕ)

local_atom "Y" => V.signedInputs R routed u header profile cells cables maxRows stride entry params
local_atom "lib" => Cells.library F codec
local_atom "ret" => Cells.terminals F codec
local_atom "fuel" => CompactMachine.nativeClock length
local_atom "mac" => TeamSiteEvents.macros (w:=w) lib fuel

/-- Actual source rows, native readback and measured private and team clocks
at the returned signed allocator. The packet hypotheses are on the concrete
middle memory and the physical report tape consumed at this endpoint. -/
structure Physical where
  /-- The authenticated opening and task tables before the report choices. -/
  opening : Opening pub mem Y
  /-- Physical ordinal of each host cell assigned to this team. -/
  order : Fin opening.rows.length ≃ {c : L.Cell // V.cellOwner R z c=u}
  /-- Type of the source site identifiers in the placed packets. -/
  Orig : Type
  localSites : ∀ v, (S.site v).Local
  schemas : ∀ v, (S.site v).Schema
  relative : ∀ v, (S.site v).RelativeBoxes
  fieldCodes : S.values=FieldPowers.entry (Fintype.equivFin F).symm
  locality : ∀ i, (Merged.rowSite V R z u opening.rows order i).Local
  range : ∀ i, let site := Merged.rowSite V R z u opening.rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u opening.rows order i))=some obs →
      ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F
  fit : ∀ i, let site := Merged.rowSite V R z u opening.rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u opening.rows order i))=some obs →
      (obs.filterMap Prod.snd).length < 2^opening.report.digits
  openingTime : opening.stage.cost (pub 0).val (readings mem) ≤ ticks
  wide : 2*Fintype.card F<w
  privateRoom : 2*Fintype.card F<fuel
  oneWord : 1 ≤ TeamScales.width length (1/2)
  wordCap : TeamScales.width length (1/2) ≤ burst
  choiceCap : length^25 ≤ clock
  sources : ∀ opened : Evaluator.Returns OpenSuffix.code pub mac regs mem,
    readings opened.val.2.2=opening.stage.image (pub 0).val (readings mem) →
    ∀ (c : TaskReadback.Matrices F opening.report.digits opening.rows)
      (out : Evaluator.Returns prepareTasks pub mac opened.val.2.1 opened.val.2.2),
    let observed := Reports.rebit opening.rows (out.val.1.flatMap TeamRAM.Event.choices)
    let raw := Reports.image opening.report observed (readings opened.val.2.2)
    (∀ i : Fin opening.rows.length, (observed[i.val]'(by simp [observed])).bits=FiniteScalarRounds.stream F (c i)) →
    ∀ middle : Memory w, readings middle=opening.tasks.published raw → out.val.2.2=Batch.written middle opening.supp opening.count →
    ∃ (X : Cells.Inputs F) (owned : ℕ → Batch.Owned Orig),
      PacketSources V R bank z u opening order codec raw c X owned out.val.2.2 length ∧
      traceCost opened.val.1+traceCost out.val.1+X.validatorCost pub out.val.2.2+X.scalarCost+(Y).cost ≤ ticks

variable {V R routed bank z u header profile cells cables maxRows stride entry params codec pub regs mem length ticks burst clock}

/-- Exact bounded field contribution of this passing team. The proof uses
only the native return history, the actual report sources and measured clocks. -/
theorem Physical.passing_public
    (H : Physical V R routed bank z u header profile cells cables maxRows stride entry params codec pub regs mem length ticks burst clock)
    (fixed : ∀ p, L.table p=entry) (decoded : V.readPublic R z=routed.1) (original : CubePacket.Prepared Y pub mem)
    (pad : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem)) :
    boundedWeight pub lib ret fuel code regs mem ticks burst clock=V.ownedPublicValue R entry bank z u := by
  let A := H.opening
  obtain ⟨opened,E,image,bits,calcValue⟩ := passing_factors_for pub length regs mem A.stage A.ready A.arena A.reserved A.deckEnd Y
    original A.report A.rows A.tasks A.supp A.count A.controls A.openPlace A.writePlace A.gap A.source A.scalarCount codec
    ticks burst clock pad H.openingTime H.wide H.privateRoom H.oneWord H.wordCap H.choiceCap
  have held := original.transfer Y (OpenSuffix.placed_words A.stage A.arena A.reserved A.deckEnd Y A.ready A.openPlace opened.property
    A.writePlace.ordered.1 A.writePlace.ordered.2.2.2 A.gap A.writePlace.operands)
  let raw (c) := Reports.image A.report (Reports.rebit A.rows ((E c).val.1.flatMap TeamRAM.Event.choices)) (readings opened.val.2.2)
  have middle (c) := TaskReadback.return_image pub mac Y A.report A.rows A.tasks A.supp A.count A.controls
    opened.val.2.1 opened.val.2.2 (A.source _ image) A.writePlace held (E c)
  choose mid published splice using middle
  have receipt (c) := H.sources opened image c (E c) (bits c) (mid c) (published c) (splice c)
  choose X owned hX time using receipt
  have native := calcValue X fun c => ⟨(hX c).prepared,(hX c).cube,time c⟩
  have scores (c) := (hX c).host_rows V R bank z u A H.order codec (raw c) c (X c) (owned c) (published c) (splice c)
  have host := Merged.owned_validators V R bank z u A.report.digits A.rows H.order H.localSites H.schemas H.relative H.fieldCodes
    H.locality H.range H.fit
  refine native.trans ?_
  rw [V.ownedPublicValue_signed R routed u header profile cells cables maxRows stride entry params fixed bank z decoded]
  apply congrArg (· * ∏ i,(Y).scalar i)
  exact (Finset.sum_congr rfl fun c _ => scores c).trans (by simpa only [← decoded] using host)

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPreparedTeam.lean
section

/-! # Checked public values after an actual physical task preparation

The supplied preparation can include stable fragment bucketing and sparse
exterior emission. The numerical proof uses the frame, call owners, logical
cell inputs and field reports of the RAM actually returned by that program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (routed : V.Raw R) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
  (codec : Cells.Codec) (prep : Code) (pub : Arg → Word w) (regs : Bank w) (mem : Memory w)
  (length ticks burst clock : ℕ)

local_atom "Y" => V.signedInputs R routed u header profile cells cables maxRows stride entry params
local_atom "lib" => Cells.library F codec
local_atom "ret" => Cells.terminals F codec
local_atom "fuel" => CompactMachine.nativeClock length
local_atom "mac" => TeamSiteEvents.macros (w:=w) lib fuel

/-- Physical report chronology and the decoded operands at a team's actual
returned preparation, including its separate private, burst and outer clocks. -/
structure PreparedTeam where
  /-- The physical pin tests, cell copies and bundle-control writer. -/
  stage : OpenSuffix.Inputs
  ready : OpenSuffix.Ready stage (pub 0).val (readings mem) w
  /-- Owned report rows in native visit order. -/
  rows : List Reports.Row
  /-- Number of binary digits in each reported field-element count. -/
  digits : ℕ
  /-- Physical ordinal of each host cell assigned to this team. -/
  order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c=u}
  localSites : ∀ v, (S.site v).Local
  schemas : ∀ v, (S.site v).Schema
  relative : ∀ v, (S.site v).RelativeBoxes
  fieldCodes : S.values=FieldPowers.entry (Fintype.equivFin F).symm
  locality : ∀ i, (Merged.rowSite V R z u rows order i).Local
  range : ∀ i, let site := Merged.rowSite V R z u rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u rows order i))=some obs →
      ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F
  fit : ∀ i, let site := Merged.rowSite V R z u rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u rows order i))=some obs →
      (obs.filterMap Prod.snd).length < 2^digits
  openingTime : stage.cost (pub 0).val (readings mem) ≤ ticks
  native : prep.nativeOnly=true
  wide : 2*Fintype.card F<w
  privateRoom : 2*Fintype.card F<fuel
  oneWord : 1 ≤ TeamScales.width length (1/2)
  wordCap : TeamScales.width length (1/2) ≤ burst
  choiceCap : length^25 ≤ clock
  reports : ∀ opened : Evaluator.Returns OpenSuffix.code pub mac regs mem,
    readings opened.val.2.2=stage.image (pub 0).val (readings mem) → CubePacket.Prepared Y pub mem →
    ∃ E : TaskReadback.Matrices F digits rows ≃ Evaluator.Returns prep pub mac opened.val.2.1 opened.val.2.2,
    ∀ c, let out := E c
      (∀ i : Fin rows.length, ((Reports.rebit rows (out.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits =
        FiniteScalarRounds.stream F (c i)) ∧
      ∃ (X : Cells.Inputs F) (fields : ℕ → SparseExterior.Field), Cells.Prepared X pub out.val.2.2 length (codec.withFields fields) ∧ CubePacket.Prepared Y pub out.val.2.2 ∧
        CubePacket.Sources Y X.layout ∧ Merged.RowInputs V R bank z u digits rows order X c ∧
        CellDispatch.Frame.ofMemory pub out.val.2.2=⟨X.layout.team,X.layout.calls,X.layout.cells⟩ ∧
        (∀ i < X.layout.cells, (out.val.2.2 (X.layout.call i)).val=X.layout.owner X.publicMem i) ∧
        traceCost opened.val.1+traceCost out.val.1+X.validatorCost pub out.val.2.2+X.scalarCost+(Y).cost ≤ ticks

variable {V R routed bank z u header profile cells cables maxRows stride entry params codec prep pub regs mem length ticks burst clock}

/-- The field contribution of the actual preparation and both native private
routines at a passing routed team equals its checked public factor. -/
theorem PreparedTeam.passing_public
    (H : PreparedTeam V R routed bank z u header profile cells cables maxRows stride entry params codec prep pub regs mem length ticks burst clock)
    (fixed : ∀ p, L.table p=entry) (decoded : V.readPublic R z=routed.1) (original : CubePacket.Prepared Y pub mem)
    (pad : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem)) :
    boundedWeight pub lib ret fuel (codeFor prep) regs mem ticks burst clock=V.ownedPublicValue R entry bank z u := by
  obtain ⟨opened,image,_,after⟩ := passing_stage (F:=F) pub length regs mem codec prep H.stage H.ready ticks burst clock pad H.openingTime
  obtain ⟨E,receipt⟩ := H.reports opened image original
  choose X fields prepared held loc rowInputs frame owner costs using fun c => (receipt c).2
  let Bnd := Evaluator.BoundedReturns prep pub mac opened.val.2.1 opened.val.2.2 (ticks-traceCost opened.val.1) burst clock
  let := Fintype.ofFinite Bnd
  have clockOne : 1 ≤ clock := by
    have nonzero : length≠0 := by
      intro h
      have one := H.oneWord
      rw [h] at one
      norm_num [TeamScales.width,Real.zero_rpow] at one
    exact (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero nonzero)).trans H.choiceCap
  have within c : Within (ticks-traceCost opened.val.1) burst clock (E c).val.1 :=
    ((E c).property.nativeOnly_limits H.native).mono (by have := costs c; omega) (Nat.zero_le _) clockOne
  let real : TaskReadback.Matrices F H.digits H.rows ≃ Bnd := E.trans
    ⟨fun out => ⟨out,by simpa only [Equiv.apply_symm_apply] using within (E.symm out)⟩,
      Subtype.val,fun _ => rfl,fun _ => rfl⟩
  have scored (c) := Merged.hostFactor_rowScore_memory V R bank z u H.digits H.rows H.order (X c) c (rowInputs c)
    pub (E c).val.2.2 (frame c) (owner c)
  have native c : weight pub lib ret fuel prep opened.val.2.1 (E c).val.1 *
      boundedWeight pub lib ret fuel privateReturns (E c).val.2.1 (E c).val.2.2
        (ticks-traceCost opened.val.1-traceCost (E c).val.1) burst clock =
        (∏ i, Merged.rowScore V R bank z u H.digits H.rows H.order i (c i)) * ∏ i,(Y).scalar i := by
    rw [weight_native pub lib ret fuel (E c).property H.native,one_mul,← scored c]
    refine (codec.bounded_withFields (F:=F) (fields c) pub fuel privateReturns (E c).val.2.1 (E c).val.2.2
      (ticks-traceCost opened.val.1-traceCost (E c).val.1) burst clock).symm.trans ?_
    exact CellsCube.bounded_prepared_for (X c) Y pub (codec.withFields (fields c)) (E c).val.2.1 (E c).val.2.2 length _ _ _ (prepared c)
      (CubePacket.Prepared.post (X c) (prepared c) Y (held c) (loc c)) H.wide H.privateRoom H.oneWord
      (by have := costs c; omega) H.wordCap H.choiceCap
  have host := Merged.owned_validators V R bank z u H.digits H.rows H.order H.localSites H.schemas H.relative H.fieldCodes
    H.locality H.range H.fit
  let hostValue (q : Cube.Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    ∏ c : {c : L.Cell // V.cellOwner R z c=u}, ∑ g, S.rawCell L V.siteID (V.owners R) bank q c.val g
  have counted : (∑ c : TaskReadback.Matrices F H.digits H.rows,
    ∏ i, Merged.rowScore V R bank z u H.digits H.rows H.order i (c i))=hostValue routed.1 :=
    host.trans (congrArg hostValue decoded)
  refine Eq.trans ?_ (V.ownedPublicValue_signed R routed u header profile cells cables maxRows stride entry params fixed bank z decoded).symm
  refine Eq.trans ?_ (congrArg (· * ∏ i,(Y).scalar i) counted)
  rw [after,boundedWeight_seq,← real.sum_comp,Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => native c

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedRouteValue.lean
section

/-! # Exact field contraction after the distributed routing return

The genuine installer and owned-group paths exhaust the private words over
the received common broadcast. Their local continuation clocks begin at the
actual returned memory. An unused slot with a nonzero end kills its whole
team product. On the remaining paths, the local validators and the scalar
calls compute the corresponding public word's field value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open Padding.Banks NativeIntervals FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec} (a : SignedRouteReceipt V R raw codec)

local_atom "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "group" => V.owners R (Sigma.fst (Prod.fst raw))
local_atom "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local_atom "Choice" => CubeTriple.Fiber (Sigma.snd (Prod.fst raw))
local_atom "lib" => Cells.library F codec
local_atom "ret" => Cells.terminals F codec
local_atom "fuel" => CompactMachine.nativeClock (SignedRouteReceipt.length a)

/-- One genuine return of the installed field deck and owned-group traversal per team. -/
abbrev Returns := (u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups a.table)
  (a.pub u) a.macros (a.regs u) (a.original u)

/-- The returned physical history for a particular private assignment, including
the actual choice bits, charged local clock, signed input addresses and native bank words. -/
structure Reached (f : Choice) (paths : a.Returns) : Prop where
  trace : ∀ u, DiagonalResidueRAM.TraceOK (paths u).val.1 (((enc f.val).2 u).val) (paths u).val.1.length
  cost : ∀ u, traceCost (paths u).val.1 ≤ (CubeDeck.install a.table).slots+
    V.ownedTicks R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.pub u
  prepared : ∀ u, CubePacket.Prepared (a.inputs f u) (a.pub u) (paths u).val.2.2
  sources : ∀ u, CubePacket.Sources (a.inputs f u) (a.signedArena.tasks u.val (readings (a.pub u) 0) (a.offsets u) (a.control u))
  views : ∀ u x, group (x.row axis).1=u →
    (V.bankData R (V.withPrivate R raw f) a.arena.header.packetBase a.arena.singleBank).Holds (paths u).val.2.2 x

variable (interval : NativeIntervals.Layout) (dir : ℕ → ℕ)
variable (paths : a.Returns)
local_atom "ram" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (paths u)))
local_atom "pad" => fun u : Fin (R+1) => Padding.Layout.fromFrame (Fin.val (SignedRouteReceipt.pub a u 0)) (readings (ram u))

/-- Input words checked by the padding guards even on rejecting paths. They
are independent of the existence of a passing report or cell-call continuation. -/
structure PaddingReads where
  /-- Actual inputs of the four opening instructions at each team. -/
  stage : Fin (R+1) → OpenSuffix.Inputs
  ready : ∀ u, OpenSuffix.Ready (stage u) (a.pub u 0).val (readings (ram u)) a.w
  packets : ∀ u, (pad u).packets=a.arena.header.packetBase
  singles : ∀ u, (pad u).singles=a.arena.singleBank
  header : ∀ u, Padding.TailHeader axis group Fin.valEmbedding u (pad u) (readings (ram u))
    (fun j => dir (interval.widths+j)) L.blocks L.bitWidth L.copies L.alternatives L.supply

variable {row : Fin L.count ↪o Fin interval.count} {cells : L.Cell ↪ ℕ} {hz : L.alphabet^(L.dimension+1)=interval.alphabet}
variable {before : ℕ → ℕ}
variable (physical : PhysicalRows N L.cell interval before L.order row cells L.label (productCode L.dimension L.alphabet interval.alphabet hz))
variable (widths : interval.Image before interval.count dir)
variable (bank : Ports bits) (prep : Code)

local_atom "assembled" => Code.seq (openCells (SignedRouteReceipt.table a)) (Code.seq prep privateReturns)

/-- Native per-team source records required only once every unused bit of the
recovered public assignment passes. The record carries the report-path
bijection, operand reads, call budgets and finite field labels. -/
noncomputable abbrev TeamPreparation (f : Choice) (u : Fin (R+1)) :=
  OwnedContinuation.PreparedTeam V R (V.withPrivate R raw f) bank (V.publicFiberEquiv R raw f).val u
    a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params codec prep (a.pub u)
    (paths u).val.2.1 (paths u).val.2.2 a.length (a.ticks u-traceCost (paths u).val.1) a.burst a.clock

include physical widths in
/-- The product at this reached native family is the public word's value,
including vanishing when a nonzero padded end fails at its responsible team. -/
theorem private_product (f : Choice) (reach : a.Reached f paths) (head : a.PaddingReads interval dir paths) (hw : 0<a.w)
    (passing : FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation paths bank prep f u)) :
    (∏ u, boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) (paths u).val.2.1 (paths u).val.2.2
      (a.ticks u-traceCost (paths u).val.1) a.burst a.clock)=V.publicValue R bank (V.publicFiberEquiv R raw f).val := by
  let next := V.withPrivate R raw f
  let z := (V.publicFiberEquiv R raw f).val
  have decode : V.readPublic R z=next.1 := V.readPublic_fiber R raw f
  have seen (u : Fin (R+1)) (v : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth))
      (owns : group (v.row axis).1=u) : (V.bankData R next (pad u).packets (pad u).singles).Holds (ram u) v := by
    rw [head.packets u,head.singles u]
    exact reach.views u v owns
  have guards := V.padding_valid_iff R next physical widths a.pub ram hw seen head.header
  rw [V.public_eq_owned R a.table a.fixed bank z,decode]
  by_cases ok : FieldSiteDirectory.pinsPass L (V.owners R) next.1
  · rw [ite_eq_left ok]
    apply Finset.prod_congr rfl
    intro u _
    obtain ⟨team⟩ := passing ok u
    exact team.passing_public a.fixed decode (reach.prepared u) ((guards.mpr ok) u)
  · rw [ite_eq_right ok]
    obtain ⟨u,fail⟩ := not_forall.mp (mt guards.mp ok)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (OwnedContinuation.rejected_stage (F:=F) (a.pub u) a.length
      (paths u).val.2.1 (paths u).val.2.2 codec prep (head.stage u) (head.ready u) (a.ticks u-traceCost (paths u).val.1)
      a.burst a.clock fail)

/-- Reindex the complete reached history family by the accepted word fiber.
The attained prefix certifies the exact memory and residual clock at each team. -/
theorem sum_reached
    (localValue : ∀ f (h : a.Returns), a.Reached f h →
      (∏ u, boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) (h u).val.2.1 (h u).val.2.2
        (a.ticks u-traceCost (h u).val.1) a.burst a.clock)=V.publicValue R bank (V.publicFiberEquiv R raw f).val) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel assembled (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=
      ∑ z : V.PublicFiber R raw, V.publicValue R bank z.val := by
  let := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
  obtain ⟨E,actual,value⟩ := a.product_stage prep
  rw [value]
  refine (Finset.sum_congr rfl fun f _ => ?_).trans ((V.publicFiberEquiv R raw).sum_comp (fun z => V.publicValue R bank z.val))
  have cut := (actual f).1
  exact localValue f (E f) ⟨fun u => (cut u).1,fun u => (cut u).2.1,fun u => (cut u).2.2.1,
    fun u => (cut u).2.2.2.1,fun u => (cut u).2.2.2.2⟩

include physical widths in
/-- The all-team field weight of the remaining actual native program is the
sum over exactly the checked public words with this declaration and these
transmitted common lists. The theorem applies to the executed preparation
code and its selected slot-zero decoder. -/
theorem value_stage (hw : 0<a.w)
    (padding : ∀ f (h : a.Returns), a.Reached f h → Nonempty (a.PaddingReads interval dir h))
    (passing : ∀ f (h : a.Returns), a.Reached f h → FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation h bank prep f u)) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel assembled (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=
      ∑ z : V.PublicFiber R raw, V.publicValue R bank z.val := by
  apply a.sum_reached bank prep
  intro f h reached
  obtain ⟨head⟩ := padding f h reached
  exact a.private_product interval dir h physical widths bank prep f reached head hw (passing f h reached)

include physical widths in
/-- On the program's actual entry point the chosen cell decoder fixes its
preparation instructions. In particular, the sparse driver uses its native
fragment collection, bucketing and physical exterior encoder. -/
theorem value_for (hw : 0<a.w)
    (padding : ∀ f (h : a.Returns), a.Reached f h → Nonempty (a.PaddingReads interval dir h))
    (passing : ∀ f (h : a.Returns), a.Reached f h → FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation h bank (prepareTasksFor codec) f u)) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel (.seq (openCells a.table) (.seq (prepareTasksFor codec) privateReturns))
      (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=∑ z : V.PublicFiber R raw, V.publicValue R bank z.val :=
  a.value_stage interval dir physical widths bank (prepareTasksFor codec) hw padding passing

end FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedRouteSplit.lean
section

/-! # The owned-group traversal inside a returned field route

Splitting a returning installer and traversal at the instruction boundary
recovers the actual intermediate registers and memory. The installer makes
no private choices, so the traversal carries the entire private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Tally RoutingISA VPVNP.BurstRAM

variable {Team F : Type*} [Fintype F] (ar : CubeArena.Layout)
variable (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F)
variable {w : ℕ} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
variable {regs : Team → Bank w} {original : Team → Memory w}
variable (paths : ∀ u, Evaluator.Returns (installGroups table) (pub u) (mac u) (regs u) (original u))

private structure SplitAt (u : Team) where
  middleRegs : Bank w
  mem : Memory w
  first : List (TeamRAM.Event w)
  last : List (TeamRAM.Event w)
  events : (paths u).val.1=first++last
  installed : Runs (pub u) (mac u) (CubeDeck.install table) (regs u) (original u) first middleRegs mem
  traversed : Runs (pub u) (mac u) (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s) middleRegs mem last
    (paths u).val.2.1 (paths u).val.2.2

private noncomputable def splitAt (u : Team) : SplitAt ar table paths u := Classical.choice (by
  obtain ⟨s,m,es,fs,eq,first,last⟩ := Runs.seq_iff.mp (paths u).property
  exact ⟨⟨s,m,es,fs,eq,first,last⟩⟩)

/-- The returning owned traversals reached after the actual field installers.
The final registers and output RAM are the endpoints of the original programs. -/
noncomputable def splitTeams : TeamRows.Returns Team ar w where
  pub := pub
  macros := mac
  initialRegs u := (splitAt ar table paths u).middleRegs
  input u := (splitAt ar table paths u).mem
  events u := (splitAt ar table paths u).last
  finalRegs u := (paths u).val.2.1
  output u := (paths u).val.2.2
  path u := (splitAt ar table paths u).traversed

/-- The intermediate bank and RAM are reached by a real installer run. -/
theorem split_install (u : Team) : ∃ es, Runs (pub u) (mac u) (CubeDeck.install table) (regs u) (original u)
    es ((splitTeams ar table paths).initialRegs u) ((splitTeams ar table paths).input u) :=
  ⟨(splitAt ar table paths u).first,(splitAt ar table paths u).installed⟩

/-- Every private choice of the combined run belongs to the owned traversal. -/
theorem split_tape (u : Team) :
    (splitTeams ar table paths).tape ar u=(paths u).val.1.flatMap TeamRAM.Event.choices := by
  let cut := splitAt ar table paths u
  have empty : cut.first.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun e he =>
    (cut.installed.unsigned_events (CubeConstants.install_unsigned (CubeDeck.entry table)).1 e he).1
  change cut.last.flatMap _=_
  rw [cut.events,List.flatMap_append,empty,List.nil_append]

end FiniteEvaluator.CubeTriple

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {F : Type*} [Fintype F]

/-- A returned writer and the source's scanner and installer words supply the physical
handoff at any declaration, including declarations with invalid common bit strings. -/
theorem SharedWriters.splitHandoff (writer : SharedWriters delivery g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F) (template : Frame) (count : ℕ)
    {mc : Fin (R+1) → TeamOpcode.Macros w 8}
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) (H u).pub (mc u)
      (H u).history.val.2.1 (H u).history.val.2.2) (model : ∀ u, (H u).macros=mc u)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (tab : ∀ u, delivery.table=ar.table (readings (H u).pub 0) count)
    (frame : ∀ u, g.frame=readings (H u).pub 0)
    (scanner : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (wide : CubeDeck.minimumWidth F ar.n ar.b ar.h ar.K ar.s ≤ w)
    (deck : CubeConstants.arenaEnd ar.stop (CubeDeck.entry table)<2^w)
    (fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
      (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) (src u)) :
    OwnedHandoff delivery g src ar decl group template (CubeDeck.entry table) count (CubeTriple.splitTeams ar table paths) := by
  refine ⟨fun _ => rfl,fun u => (model u).symm,banks,spacing,room,tab,frame,scanner,?_,?_,?_⟩
  · intro u
    have header := LocalRow.header_le_publicBase ar
    have separate := ar.separated
    have primary := (room u).primary
    exact CubeDeck.fits table template ar.stop (readings (H u).pub 0) (by omega) deck wide
  · intro u
    exact writer.returned_constant_fields ar (readings (H u).pub 0) count (tab u) (room u).primary
      (frame u) _ _ u (fields u)
  · intro u
    obtain ⟨es,run⟩ := CubeTriple.split_install ar table paths u
    exact ⟨es,(congrArg (fun macros => Runs (H u).pub macros (CubeDeck.install table)
      (H u).history.val.2.1 (H u).history.val.2.2 es ((CubeTriple.splitTeams ar table paths).initialRegs u)
      ((CubeTriple.splitTeams ar table paths).input u)) (model u)).mpr run⟩

end TeamContraction

namespace FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open FiniteEvaluator RoutingISA TeamContraction VPVNP.BurstRAM

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec} (a : SignedRouteReceipt V R raw codec)
variable (paths : a.Returns)

local_atom "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "group" => V.owners R (Sigma.fst (Prod.fst raw))

/-- Owned-group returns on the signed route's actual register and memory histories. -/
noncomputable abbrev split : TeamRows.Returns (Fin (R+1)) a.arena a.w :=
  CubeTriple.splitTeams a.arena a.table paths

/-- Splitting this signed route preserves each team's exact private choices. -/
theorem split_tape (u : Fin (R+1)) :
    (a.split paths).tape a.arena u=(paths u).val.1.flatMap TeamRAM.Event.choices :=
  CubeTriple.split_tape a.arena a.table paths u

set_option maxHeartbeats 1200000 in
/-- The physical delivery, four surviving installer pointers, and actual installer
returns provide the scanner handoff for the complete family of split team paths. -/
theorem split_handoff : OwnedHandoff a.delivery a.g a.src a.arena decl group
    (a.signedArena.lookupFrame 0) (CubeDeck.entry a.table) a.count (a.split paths) := by
  apply a.writer.splitHandoff a.arena decl group a.table (a.signedArena.lookupFrame 0) a.count paths
    a.model a.banks a.spacing a.room a.tab a.frame a.scanner a.wide _ (a.fields ·)
  let A := V.bankData R raw a.arena.header.packetBase a.arena.singleBank
  obtain ⟨_,ds,_,_,rf,ids,top⟩ := a.signedArena.lookup_rooms (count:=0) A rfl (Nat.zero_le _) (Nat.zero_le _)
    a.digits (a.room 0).primary a.word
  exact ds.trans_lt (by omega)

end FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedRouteInvalid.lean
section

/-! # Rejection of a malformed received row family by the finite field evaluator

The header parser, minimum check and shared writer all refer to the advertised
declaration, before any assignment has been recovered. If the constant installers
and owned traversals subsequently return on every team, their chronological tapes
and physical row banks recover one assignment with those exact received words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open BorderVNP.Cube BorderVNP.Cube.Physical RoutingISA VPVNP.BurstRAM

/-- The actual parser and subsequent first-minimum return, together with the
locations, fitted arithmetic and decoded lengths of the advertised declaration. -/
structure DeclarationReturn {n d w : ℕ} (decl : LengthDeclaration n d) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) where
  /-- Physical locations and widths read by the declaration parser. -/
  layout : HeaderDecode.Layout
  /-- Registers immediately before decoding the copied public declaration. -/
  regs : Bank w
  /-- Shared memory after the static header was installed. -/
  input : Memory w
  /-- The decoder trace and its returned registers and shared RAM. -/
  decoded : Evaluator.Returns HeaderDecode.program pub mac regs input
  /-- The minimum check starts at the endpoint of this same decoder trace. -/
  minimum : Evaluator.Returns CubeLengths.minimum pub mac decoded.val.2.1 decoded.val.2.2
  fits : HeaderDecode.Fits layout w
  atFrame : HeaderDecode.AtFrame layout (readings pub) (readings input)
  primary : readings pub 0+63 < 2^w
  header : layout.header+12 < 2^w
  totalsRoom : layout.totals+layout.a ≤ 2^w
  separate : layout.dense+layout.entries ≤ layout.totals ∨ layout.totals+layout.a ≤ layout.dense
  sumRoom : layout.d*layout.d*layout.cap < 2^w
  radix : layout.d=d
  axes : layout.a=n+1
  bounds : CubeLengths.Fits w (readings pub) (readings decoded.val.2.2)
  claimed : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).claimed=layout.dense
  totals : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).totals=layout.totals
  coordinates : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).coordinates=layout.a
  chosen : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).chosen=decl.1.val
  stored : CubeLengths.StoredRows (readings decoded.val.2.2) layout.dense decl.2

end FiniteEvaluator

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- Source operands of the shared writer and field installer. Their addresses
and word bounds are independent of a subsequent all-team owned return. -/
structure SharedCubeSource (delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins)
    (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    {F : Type*} [Fintype F] (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F) where
  /-- Reference team whose common row metadata the writer uses. -/
  anchor : Fin (R+1)
  /-- Placement of the field table, recipes, literals and result operands. -/
  template : Frame
  /-- Number of records in the public transmission table. -/
  count : ℕ
  symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group
  banks : g.banks=ar.pairBase
  spacing : g.stride=ar.pairStride
  room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)
  tab : ∀ u, delivery.table=ar.table (readings (H u).pub 0) count
  frame : ∀ u, g.frame=readings (H u).pub 0
  scanner : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
    (readings (H u).pub) (src u) decl.2
  wide : CubeDeck.minimumWidth F ar.n ar.b ar.h ar.K ar.s ≤ w
  deck : CubeConstants.arenaEnd ar.stop (CubeDeck.entry table)<2^w
  fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) (src u)

end TeamContraction

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R header profile cells cables maxRows stride : ℕ)
variable (decl : LengthDeclaration L.dimension L.alphabet) (group : Fin L.alphabet → Fin (R+1))
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
local_atom "ar" => planArena L R header profile cells cables maxRows stride
local_atom "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local_atom "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local_atom "ram" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local_atom "seen" => ReturnedDelivery.receivedRows delivery g group

variable (writer : SharedWriters delivery g src) (source : SharedCubeSource delivery g src (planArena L R header profile cells cables maxRows stride) decl group table)
variable (check : DeclarationReturn decl (H source.anchor).pub (H source.anchor).macros)
variable (scheduled : group = declaredTeam (planArena L R header profile cells cables maxRows stride) decl L.label V.recv V.dataWidth R) (alternatives : 1 ≤ L.alternatives)

include writer source check scheduled alternatives in
/-- Every jointly returning field-deck installer and owned traversal recovers a
unique routed assignment on its actual split memory and chronological events. -/
theorem observed_of_route_returns {mc : Fin (R+1) → TeamOpcode.Macros w 8} (model : ∀ u, (H u).macros=mc u)
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) (mc u) ((regs) u) ((ram) u)) :
    ∃! q, ObservedOwned ar decl group (CubeTriple.splitTeams ar table paths) (V.owners R) seen q := by
  have handoff := writer.splitHandoff ar decl group table source.template source.count paths model
    source.banks source.spacing source.room source.tab source.frame source.scanner source.wide source.deck source.fields
  have room := source.room source.anchor
  have blocks := Nat.pos_of_mul_pos_right room.payload
  have before := room.primary
  have space := LocalRow.space_of_arena ar w (readings (H source.anchor).pub 0) room.axes room.alphabet blocks
    (by omega) room.stopFit room.fixedFit room.positive
  exact (writer.recover_owned_family ar decl L.label V.recv V.dataWidth group (CubeTriple.splitTeams ar table paths)
    scheduled source.symbols handoff alternatives space.2.1.le space.2.2 check.layout check.decoded.property check.minimum.property
    check.fits check.atFrame check.primary check.header check.totalsRoom check.separate check.sumRoom check.radix check.axes
    check.bounds check.claimed check.totals check.coordinates check.chosen (check.claimed.symm ▸ check.stored)).1

include writer source check scheduled alternatives in
/-- Joint returns force membership of the literal delivered declaration and common
word lists in the range of the field network's received-word map. -/
theorem received_of_route_returns {mc : Fin (R+1) → TeamOpcode.Macros w 8} (model : ∀ u, (H u).macros=mc u)
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) (mc u) ((regs) u) ((ram) u)) :
    (decl,seen) ∈ Set.range (V.receivedWords R) := by
  obtain ⟨q,obs,_⟩ := V.observed_of_route_returns R header profile cells cables maxRows stride decl group table
    writer source check scheduled alternatives model paths
  exact V.observed_received R header profile cells cables maxRows stride decl group seen _ obs

variable (length : ℕ) (codec : Cells.Codec) (prep : RoutingISA.Code)
variable (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local_atom "lib" => Cells.library F codec
local_atom "ret" => Cells.terminals F codec
local_atom "fuel" => CompactMachine.nativeClock length
local_atom "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local_atom "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)

include writer source check scheduled alternatives in
/-- A physical route whose received pair is absent contributes zero to the
all-team product for every residual clock and private preparation program. -/
theorem malformed_route_zero (model : ∀ u, (H u).macros=mac) (invalid : (decl,seen) ∉ Set.range (V.receivedWords R)) :
    (∏ u, boundedWeight ((pub) u) lib ret fuel assembled ((regs) u) ((ram) u) (ticks u) burst clock)=0 := by
  apply V.invalid_received_zero R header profile cells cables maxRows stride decl group seen table length codec prep
    pub regs ram ticks burst clock _ invalid
  intro paths
  obtain ⟨q,obs,_⟩ := V.observed_of_route_returns R header profile cells cables maxRows stride decl group table
    writer source check scheduled alternatives model paths
  exact ⟨_,q,obs⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end
