-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.CellPacketSourceSize

-- OAI/Computability/BorderVNP/CellPacketGeometryReferences.lean
section

/-! # Global descriptor ordinals of the sparse cell packet

The two word ordinals of each public chunk come from its typed public span. Private
boxes name their original delivery operand. Stable filtering recovers the actual
canonical schedule and the three reserved descriptors in every cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Part Box boxPart plan)
open BorderVNP.CellPacketGeometry
open private filter_one from OAI.Computability.BorderVNP.CellPacketSourceSize

variable {C : ℕ} {S Orig E : Type}

/-- First and last raw public ordinal of a typed span. -/
def Span.reference {raw : List (Fin C × ℕ)} {c : Fin C} {pos size : ℕ}
    (sp : Span raw c pos size) : Reference raw.length E :=
  .words sp.first.ordinal sp.last.ordinal

/-- Row-major reference for the box at one actual site and box index. -/
def Directory.boxReference (D : Directory S Orig C) (pin : Orig → E)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) : Reference D.words.length E :=
  match h : (D.boxes D.sites[i.val])[j.val] with
  | .inl fs => (D.boxSpan i j fs h).reference
  | .inr a => .site (pin a)

/-- Descriptor source rows for one site's boxes, before any cell selection. -/
def Directory.siteReferences (D : Directory S Orig C) (pin : Orig → E) (i : Fin D.sites.length) :=
  List.ofFn (D.boxReference pin i)

/-- The complete second-sort source directory, including the reserved descriptor
triples following the static final chunk of each cell. -/
def Directory.referenceRows (D : Directory S Orig C) (pin : Orig → E) :
    List (Fin C × Reference D.words.length E) :=
  (List.ofFn fun c : Fin C => (c,(D.headerSpan c).reference)) ++
    (List.ofFn fun i : Fin D.sites.length =>
      (D.siteReferences pin i).map (Prod.mk (D.owner D.sites[i.val]))).flatten ++
    (List.ofFn fun c : Fin C => [(c,(D.tailSpan c).reference),(c,.blank),(c,.blank),(c,.blank)]).flatten

private def keep {α : Type*} (c : Fin C) (xs : List (Fin C × α)) : List α :=
  (xs.filter fun x => decide (x.1 = c)).map Prod.snd

private theorem keep_tag {α : Type*} (c a : Fin C) (xs : List α) :
    keep c (xs.map (Prod.mk a)) = if a = c then xs else [] := by
  induction xs with
  | nil => simp [keep]
  | cons x xs ih =>
    by_cases h : a=c <;> simp [keep,h] at ih ⊢
    exact ih

private theorem keep_append {α : Type*} (c : Fin C) (xs ys : List (Fin C × α)) :
    keep c (xs++ys) = keep c xs ++ keep c ys := by simp [keep]

private theorem keep_groups {α β : Type*} (c : Fin C) (xs : List β) (f : β → List (Fin C × α)) :
    keep c (xs.flatMap f) = xs.flatMap (fun i => keep c (f i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,keep_append,ih]

private theorem flat_ofFn {α : Type*} {n : ℕ} (f : Fin n → List α) :
    (List.ofFn f).flatten = (List.finRange n).flatMap f := by
  simp only [List.flatMap_def,List.finRange,List.map_ofFn,Function.comp_def]

private theorem singleton_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
  rw [flat_ofFn,← List.map_eq_flatMap]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]

private theorem by_cell {α : Type*} (c : Fin C) (f : Fin C → List α) :
    keep c ((List.ofFn fun a : Fin C => (f a).map (Prod.mk a)).flatten) = f c := by
  rw [flat_ofFn,keep_groups]
  simp only [keep_tag]
  have h : ∀ xs : List (Fin C), xs.flatMap (fun a => if a=c then f a else []) =
      (owned c id xs).flatMap f := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases eq : a=c <;> simp [owned,eq] at ih ⊢ <;> exact ih
  rw [h]
  rw [filter_one _ _ (List.nodup_finRange C)]
  simp

/-- Native-order references of one cell, before its three local scan reservations. -/
def Directory.cellReferences (D : Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    List (Reference D.words.length E) :=
  (D.headerSpan c).reference ::
    (List.ofFn fun i : Fin D.sites.length =>
      if D.owner D.sites[i.val] = c then D.siteReferences pin i else []).flatten ++
    [(D.tailSpan c).reference]

/-- Stable filtering by the evaluated owner leaves the native schedule followed
by exactly three all-zero descriptors. -/
theorem Directory.filter_referenceRows (D : Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    ((D.referenceRows pin).filter (fun x => decide (x.1=c))).map Prod.snd =
      D.cellReferences pin c ++ [.blank,.blank,.blank] := by
  change keep c _ = _
  simp only [Directory.referenceRows,keep_append]
  have head := by_cell c (fun a => [(D.headerSpan a).reference (E := E)])
  have tail := by_cell c (fun a => [(D.tailSpan a).reference (E := E),.blank,.blank,.blank])
  simp only [List.map_cons,List.map_nil,singleton_ofFn] at head
  simp only [List.map_cons,List.map_nil] at tail
  rw [head,tail]
  simp only [flat_ofFn,keep_groups,keep_tag,
    Directory.cellReferences,List.cons_append,List.nil_append,List.append_assoc]

private theorem concatenate {N : ℕ} {owner : Fin N → Fin C} {c : Fin C}
    {arg : E → ℕ} {slot : Orig → ℕ} {n : ℕ} (pos : ℕ → ℕ)
    (ps : Fin n → List (Source.Part Orig)) (rs : Fin n → List (Reference N E))
    (step : ∀ i : Fin n, ∀ {p r}, Links owner c arg slot (pos (i.val+1)) p r →
      Links owner c arg slot (pos i.val) (ps i ++ p) (rs i ++ r))
    {p r} (last : Links owner c arg slot (pos n) p r) :
    Links owner c arg slot (pos 0) ((List.ofFn ps).flatten ++ p) ((List.ofFn rs).flatten ++ r) := by
  induction n generalizing pos with
  | zero => simpa using last
  | succ n ih =>
    have s := ih (fun t => pos (t+1)) (fun i => ps i.succ) (fun i => rs i.succ)
      (fun i => step i.succ) last
    simpa only [List.ofFn_succ,List.flatten_cons,List.append_assoc,Fin.val_zero] using step 0 s

private def Directory.sitePos (D : Directory S Orig C) (c : Fin C) (i : ℕ) :=
  (select c (D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.take i))).length

private theorem sitePos_succ (D : Directory S Orig C) (c : Fin C) (i : Fin D.sites.length) :
    D.sitePos c (i.val+1) = D.sitePos c i.val +
      (if D.owner D.sites[i.val] = c then boxWords (D.boxes D.sites[i.val]) else []).length := by
  unfold Directory.sitePos
  rw [List.take_succ_eq_append_getElem i.isLt]
  simp only [siteRows,List.flatMap_append,List.flatMap_singleton,select_append,select_tag,
    List.length_append,Nat.add_assoc]

private theorem boxWords_succ (xs : List (Box Orig)) (i : Fin xs.length) :
    boxWords (xs.take (i.val+1)) = boxWords (xs.take i.val) ++ (boxPart xs[i.val]).publicBuffer := by
  have h := congrArg (boxWords (Orig := Orig)) (List.take_succ_eq_append_getElem i.isLt)
  simpa only [boxWords,List.map_append,List.map_cons,List.map_nil,List.flatMap_append,List.flatMap_singleton] using h

private theorem link_site (D : Directory S Orig C) (pin : Orig → E) (arg : E → ℕ)
    (slot : Orig → ℕ) (addr : ∀ a, arg (pin a) = slot a) (c : Fin C) (i : Fin D.sites.length)
    {ps rs} (next : Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c (i.val+1)) ps rs) :
    Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c i.val)
      ((if D.owner D.sites[i.val]=c then (D.boxes D.sites[i.val]).map boxPart else []) ++ ps)
      ((if D.owner D.sites[i.val]=c then D.siteReferences pin i else []) ++ rs) := by
  rw [sitePos_succ] at next
  split_ifs with h
  · subst c
    let c := D.owner D.sites[i.val]
    let boxes := D.boxes D.sites[i.val]
    let pos := fun j => D.sitePos c i.val + (boxWords (boxes.take j)).length
    have last : Links (fun z => D.words[z.val].1) c arg slot (pos boxes.length) ps rs := by
      simpa [pos,boxes,c] using next
    have step (j : Fin boxes.length) {p r}
        (rest : Links (fun z => D.words[z.val].1) c arg slot (pos (j.val+1)) p r) :
        Links (fun z => D.words[z.val].1) c arg slot (pos j.val)
          ([boxPart boxes[j.val]] ++ p) ([D.boxReference pin i j] ++ r) := by
      have advance : pos (j.val+1) = pos j.val + (boxPart boxes[j.val]).publicBuffer.length := by
        simp only [pos,boxWords_succ boxes j,List.length_append,Nat.add_assoc]
      rw [advance] at rest
      cases hb : boxes[j.val] with
      | inr a =>
        rw [hb] at rest
        have br : D.boxReference pin i j = .site (pin a) := by
          unfold Directory.boxReference
          split <;> rename_i e <;> rw [show (D.boxes D.sites[i.val])[j.val] = .inr a from hb] at e <;> cases e
          rfl
        simpa [br,boxPart,Part.publicBuffer] using
          (Links.site a (pin a) (addr a) (by simpa [boxPart,Part.publicBuffer] using rest) :
            Links _ c arg slot (pos j.val) (.original a :: p) (.site (pin a) :: r))
      | inl fs =>
        rw [hb] at rest
        let sp := D.boxSpan i j fs hb
        have prior : (select c (D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s))
            (D.sites.take i.val) ++ tag c (boxWords (boxes.take j.val)))).length = pos j.val := by
          simp [pos,Directory.sitePos,Nat.add_assoc]
        have br : D.boxReference pin i j = sp.reference := by
          unfold Directory.boxReference
          split <;> rename_i e <;> rw [show (D.boxes D.sites[i.val])[j.val] = .inl fs from hb] at e <;> cases e
          rfl
        simp only [br,boxPart,List.singleton_append]
        exact prior ▸ Links.of_span sp (by simp [fieldList])
          (by rw [prior]; simpa [boxPart,Part.publicBuffer] using rest)
    have all := concatenate pos (fun j : Fin boxes.length => [boxPart boxes[j.val]])
      (fun j => [D.boxReference pin i j]) (fun j => step j) last
    simp only [singleton_ofFn,List.ofFn_getElem_eq_map] at all
    simpa [pos,boxes,boxWords,Directory.siteReferences] using all
  · simpa [h] using next

/-- Every selected reference is linked to its true native part, with the local
word offset advanced by exactly the number of public words of earlier boxes. -/
theorem Directory.links_cellReferences (D : Directory S Orig C) (pin : Orig → E) (arg : E → ℕ)
    (slot : Orig → ℕ) (addr : ∀ a, arg (pin a) = slot a) (c : Fin C) :
    Links (fun z => D.words[z.val].1) c arg slot 0
      (plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c))
      (D.cellReferences pin c) := by
  let ps := fun i : Fin D.sites.length =>
    if D.owner D.sites[i.val]=c then (D.boxes D.sites[i.val]).map boxPart else []
  let rs := fun i : Fin D.sites.length =>
    if D.owner D.sites[i.val]=c then D.siteReferences pin i else []
  have merge (sites : List S) : sites.flatMap (fun s =>
      if D.owner s = c then (D.boxes s).map boxPart else []) =
      ((owned c D.owner sites).flatMap D.boxes).map boxPart := by
    induction sites with
    | nil => rfl
    | cons s sites ih => by_cases eq : D.owner s = c <;> simp [owned,eq] at ih ⊢ <;> exact ih
  have hps : (List.ofFn ps).flatten = (D.cellBoxes c).map boxPart := by
    rw [flat_ofFn]
    have eqn := congrArg (fun ys : List S => ys.flatMap (fun s =>
      if D.owner s=c then (D.boxes s).map boxPart else [])) (List.map_get_finRange D.sites)
    apply Eq.trans _ (merge D.sites)
    simpa only [ps,List.flatMap_map,Function.comp_def,List.get_eq_getElem] using eqn
  have ht : D.sitePos c D.sites.length = D.tailStart c := by simp [Directory.sitePos,Directory.tailStart,Directory.boxRows]
  have hh : D.sitePos c 0 = 2 := by simp [Directory.sitePos,Directory.headers,select_cells,siteRows]
  let tail := fieldList record (D.cellRecords c) ++ fieldList vector (D.reports c)
  have tailLinks : Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c D.sites.length)
      [.publicWords tail] [(D.tailSpan c).reference] := by
    rw [ht]
    exact Links.of_span (D.tailSpan c) (by simp [fieldList]) (.nil _)
  have boxes := concatenate (D.sitePos c) ps rs (fun i => link_site D pin arg slot addr c i) tailLinks
  rw [hh,hps] at boxes
  exact Links.of_span (xs := [D.privateWires c,(D.cellBoxes c).length]) (D.headerSpan c) (by simp) boxes

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySpanShape.lean
section

/-! # Static geometry ordinal formulas

The actual absolute indices used as the public descriptor operands depend only on
the lengths of the local public encodings in their original order. A change of cell
labels or of scalar payloads at fixed lengths leaves these indices fixed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box boxPart)

variable {C : ℕ} {S Orig : Type}

/-- Length of a source block in raw order ignores all current cell labels. -/
theorem siteRows_length (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) :
    (siteRows owner emit sites).length = (sites.map fun s => (emit s).length).sum := by
  simp [siteRows,List.length_flatMap,tag]

private theorem constant_length (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) (n : ℕ)
    (shape : ∀ s, (emit s).length = n) : (siteRows owner emit sites).length = sites.length*n := by
  rw [siteRows_length]
  simp only [shape]
  rw [show (fun _ : S => n) = Function.const S n from rfl,List.map_const,List.sum_replicate_nat]

private theorem pos_cast {raw : List (Fin C × ℕ)} {c : Fin C} {a b : ℕ} (ab : a=b)
    (x : Position raw c a) (t : Position raw c a = Position raw c b) :
    (t.mp x).ordinal = x.ordinal := by subst b; rfl

private theorem pos_rec {raw : List (Fin C × ℕ)} {c : Fin C} {a b : ℕ} (h : a=b)
    (x : Position raw c a) : (h ▸ x : Position raw c b).ordinal = x.ordinal := by subst b; rfl

private theorem span_rec {raw : List (Fin C × ℕ)} {c : Fin C} {a b n : ℕ} (h : a=b)
    (x : Span raw c a n) :
    (h ▸ x : Span raw c b n).first.ordinal = x.first.ordinal ∧
    (h ▸ x : Span raw c b n).last.ordinal = x.last.ordinal := by subst b; exact ⟨rfl,rfl⟩

private theorem position_val {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (i : Fin xs.length) :
    (position c pre xs post split i).ordinal.val = pre.length+i.val := by subst raw; rfl

private theorem span_first {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (ne : 0<xs.length) :
    (span c pre xs post split ne).first.ordinal.val = pre.length := by
  exact position_val c pre xs post split ⟨0,ne⟩

private theorem span_last {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (ne : 0<xs.length) :
    (span c pre xs post split ne).last.ordinal.val = pre.length+(xs.length-1) := by
  unfold span
  simp only
  rw [pos_cast (by dsimp only; omega)]
  exact position_val c pre xs post split ⟨xs.length-1,by omega⟩

/-- Each cell header occupies exactly two raw words at its hardwired cell offset. -/
theorem Directory.header_ordinals (D : Directory S Orig C) (c : Fin C) :
    (D.headerSpan c).first.ordinal.val = c.val*2 ∧ (D.headerSpan c).last.ordinal.val = c.val*2+1 := by
  unfold Directory.headerSpan
  simp only
  rw [(span_rec _ _).1,(span_rec _ _).2,span_first,span_last]
  rw [constant_length _ _ _ 2 (fun _ => rfl)]
  simp

/-- Sum of public word lengths of all preceding sites and the preceding boxes at
this site. It counts the global source columns after the two-word cell headers. -/
def Directory.boxOffset (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) :=
  C*2 + ((D.sites.take i.val).map fun s => (boxWords (D.boxes s)).length).sum +
    (boxWords ((D.boxes D.sites[i.val]).take j.val)).length

private theorem headers_length (D : Directory S Orig C) : D.headers.length = C*2 := by
  unfold Directory.headers cellRows
  rw [constant_length _ _ _ 2 (fun _ => rfl),List.length_finRange]

private theorem counts_length (D : Directory S Orig C) : D.counts.length = C := by
  unfold Directory.counts cellRows
  rw [constant_length _ _ _ 1 (fun _ => rfl),List.length_finRange,Nat.mul_one]

/-- A known box always occupies its static public range regardless of its cell. -/
theorem Directory.box_ordinals (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (known : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    (D.boxSpan i j fs known).first.ordinal.val = D.boxOffset i j ∧
    (D.boxSpan i j fs known).last.ordinal.val = D.boxOffset i j + ((fieldList factor fs).length-1) := by
  unfold Directory.boxSpan
  simp only [span_first,span_last,List.length_append,siteRows_length,headers_length,tag,List.length_map,
    Directory.boxOffset,true_and]

/-- Index of the record-list count in the global unsorted public word stream. -/
def Directory.countOffset (D : Directory S Orig C) (c : Fin C) :=
  C*2 + (D.sites.map fun s => (boxWords (D.boxes s)).length).sum + c.val

/-- First raw word of the report for the specified cell. -/
def Directory.reportOffset (D : Directory S Orig C) (c : Fin C) :=
  C*2 + (D.sites.map fun s => (boxWords (D.boxes s)).length).sum + C +
    (D.sites.map fun s => ((D.rows s).flatMap record).length).sum +
    (((List.finRange C).take c.val).map fun a => (fieldList vector (D.reports a)).length).sum

/-- The final reference joins raw ordinals in the static count and report sections. -/
theorem Directory.tail_ordinals (D : Directory S Orig C) (c : Fin C) :
    (D.tailSpan c).first.ordinal.val = D.countOffset c ∧
    (D.tailSpan c).last.ordinal.val = D.reportOffset c + ((fieldList vector (D.reports c)).length-1) := by
  unfold Directory.tailSpan
  simp only
  rw [pos_rec,pos_rec,span_first,span_last]
  simp only [List.length_append]
  rw [constant_length id (fun a => [(D.cellRecords a).length]) _ 1 (fun _ => rfl)]
  simp [Directory.countOffset,Directory.reportOffset,headers_length,counts_length,Directory.boxRows,
    Directory.recordRows,siteRows_length]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryLiveOwners.lean
section

/-! # Fixed origin tags of the second sort's sparse chunk rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse Packet

variable {E I Orig Q : Type} {s C : ℕ}

/-- Descriptor origin tags: all cell headers, one per original or paid site box,
then the four tail reservations per cell. These are pinned before the site
owners are evaluated. -/
def Template.chunkLabels (T : Template E I Orig s C) : List (Owner s C) :=
  (List.finRange C).map Sum.inr ++
    (List.finRange s).flatMap (fun i => List.replicate (T.boxes i).length (.inl i)) ++
    (List.finRange C).flatMap (fun c => List.replicate 4 (.inr c))

private theorem referenceOwners (D : SiteWords.Directory I Orig C) (pin : Orig → Q) :
    (D.referenceRows pin).map Prod.fst = List.finRange C ++
      D.sites.flatMap (fun i => List.replicate (D.boxes i).length (D.owner i)) ++
      (List.finRange C).flatMap (fun c => List.replicate 4 c) := by
  have hs (i : Fin D.sites.length) : ((D.siteReferences pin i).map (Prod.mk (D.owner D.sites[i.val]))).map Prod.fst =
      List.replicate (D.boxes D.sites[i.val]).length (D.owner D.sites[i.val]) := by
    simp [SiteWords.Directory.siteReferences,Function.comp_def]
  have sites : (List.ofFn (fun i : Fin D.sites.length => List.replicate (D.boxes D.sites[i.val]).length
      (D.owner D.sites[i.val]))).flatten =
      D.sites.flatMap (fun i => List.replicate (D.boxes i).length (D.owner i)) := by
    rw [List.flatMap_def]
    exact congrArg List.flatten (List.ofFn_getElem_eq_map D.sites fun i => List.replicate (D.boxes i).length (D.owner i))
  simp only [SiteWords.Directory.referenceRows,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,
    hs,sites]
  simp only [List.ofFn_eq_map,←List.flatMap_def]
  change (List.finRange C).map id ++ _ ++ _ = _
  rw [List.map_id]
  rfl

/-- The actual evaluated labels are exactly the cell-owner column of the concrete
canonical reference table, including the three initially blank descriptors. -/
theorem Template.chunkLabels_eval (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) (pin : Orig → Q) :
    T.chunkLabels.map (Sum.elim owner id) =
      ((T.directory owner args fields).referenceRows pin).map Prod.fst := by
  rw [referenceOwners]
  simp [Template.chunkLabels,Template.directory,List.map_flatMap,List.map_map,Function.comp_def]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryFixedReferences.lean
section

/-! # Branch-independent descriptor operands of the live geometry frame

The row labels depend on the current site placement. The first/last word indices,
private operand pins, and blank reservations are the same for every placement and
every scalar input to a fixed record-code template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

variable {N M : ℕ} {Q : Type}

/-- Transport the fixed public ordinals of a reference across an equality of
word-bank capacities; the private slot operands are retained verbatim. -/
def Reference.reindex (h : N=M) : Reference N Q → Reference M Q
  | .words a b => .words (a.cast h) (b.cast h)
  | .site q => .site q
  | .blank => .blank

/-- The public-index transport is the ordinary type cast along the size equality. -/
theorem Reference.reindex_eq_cast (h : N=M) (r : Reference N Q) :
    r.reindex h = cast (congrArg (fun n => Reference n Q) h) r := by
  subst M
  cases r <;> rfl

namespace LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords

variable {E I Orig : Type} {s C : ℕ}

/-- The public bank capacity equals the same number of source pins on every branch. -/
theorem Template.wordCapacity (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) : (T.directory owner args fields).words.length = T.atoms.length := by
  simpa only [List.length_map] using (congrArg List.length (T.atoms_eval owner args fields)).symm

private theorem reindex_span {raw raw' : List (Fin C × ℕ)} {pos pos' n n' K : ℕ} {a b : Fin C}
    (sp : Span raw a pos n) (sp' : Span raw' b pos' n')
    (h : raw.length=K) (h' : raw'.length=K) (first : sp.first.ordinal.val=sp'.first.ordinal.val)
    (last : sp.last.ordinal.val=sp'.last.ordinal.val) :
    (sp.reference (E := Q)).reindex h = sp'.reference.reindex h' :=
  congrArg₂ Reference.words (Fin.ext first) (Fin.ext last)

private theorem original_ref (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) (q : Orig)
    (eqn : (D.boxes D.sites[i.val])[j.val] = Sum.inr q) : D.boxReference pin i j = .site (pin q) := by
  unfold Directory.boxReference
  split <;> rename_i e <;> rw [eqn] at e <;> cases e
  rfl

private theorem known_ref (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (eqn : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    D.boxReference pin i j = (D.boxSpan i j fs eqn).reference := by
  unfold Directory.boxReference
  split <;> rename_i e <;> rw [eqn] at e <;> cases e
  rfl

private theorem report_length (T : Template E I Orig s C) (args : E → ℕ) (c : Fin C) :
    (fieldList vector ((T.reports c).map (List.map args))).length =
      1+((T.reports c).map (fun v => v.length+1)).sum := by
  simp [fieldList,vector,List.length_flatMap,List.map_map,Function.comp_def,Nat.add_comm]

private theorem row_length (T : Template E I Orig s C) (fields : Fin s → I → ℕ) (i : Fin s) :
    (((T.format i).map (RecordCode.read (fields i))).flatMap record).length = (tape (T.format i)).length-1 := by
  have h := congrArg List.length (tape_eval (fields i) (T.format i))
  simp only [fieldList,List.length_map,List.length_cons] at h
  omega

private theorem reference_payloads (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    {K : ℕ} (h : D.words.length=K) :
    (D.referenceRows pin).map (fun x => x.2.reindex h) =
      List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
      (List.ofFn (fun i : Fin D.sites.length => List.ofFn (fun j =>
        (D.boxReference pin i j).reindex h))).flatten ++
      (List.ofFn fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank]).flatten := by
  simp only [Directory.referenceRows,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,
    Directory.siteReferences,List.map_cons,List.map_nil,Reference.reindex,Span.reference]

/-- All public chunk intervals and private operand pins agree across every two
evaluations of the same template. The proof computes their raw source offsets. -/
theorem Template.reference_payloads_eq (T : Template E I Orig s C) (pin : Orig → Q)
    (o o' : Fin s → Fin C) (a a' : E → ℕ) (f f' : Fin s → I → ℕ) :
    ((T.directory o a f).referenceRows pin).map
      (fun x => x.2.reindex (T.wordCapacity o a f)) =
    ((T.directory o' a' f').referenceRows pin).map
      (fun x => x.2.reindex (T.wordCapacity o' a' f')) := by
  let D := T.directory o a f
  let G := T.directory o' a' f'
  let h := T.wordCapacity o a f
  let h' := T.wordCapacity o' a' f'
  have heads (c : Fin C) : (D.headerSpan c).reference.reindex h =
      ((G.headerSpan c).reference (E := Q)).reindex h' :=
    reindex_span _ _ _ _ ((D.header_ordinals c).1.trans (G.header_ordinals c).1.symm)
      ((D.header_ordinals c).2.trans (G.header_ordinals c).2.symm)
  have boxes (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) :
      (D.boxReference pin i j).reindex h = (G.boxReference pin i j).reindex h' := by
    cases eqn : (D.boxes D.sites[i.val])[j.val] with
    | inr q => rw [original_ref D pin i j q eqn,original_ref G pin i j q eqn]; rfl
    | inl fs =>
      rw [known_ref D pin i j fs eqn,known_ref G pin i j fs eqn]
      apply reindex_span
      · exact (D.box_ordinals i j fs eqn).1.trans (G.box_ordinals i j fs eqn).1.symm
      · exact (D.box_ordinals i j fs eqn).2.trans (G.box_ordinals i j fs eqn).2.symm
  have tails (c : Fin C) : (D.tailSpan c).reference.reindex h =
      ((G.tailSpan c).reference (E := Q)).reindex h' := by
    apply reindex_span
    · exact (D.tail_ordinals c).1.trans (G.tail_ordinals c).1.symm
    · rw [(D.tail_ordinals c).2,(G.tail_ordinals c).2]
      simp only [D,G,Directory.reportOffset,Template.directory,row_length,report_length]
  rw [reference_payloads,reference_payloads]
  change (List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
    (List.ofFn (fun i => List.ofFn (fun j => (D.boxReference pin i j).reindex h))).flatten ++
    (List.ofFn (fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank])).flatten) = _
  simp only [heads,boxes,tails]
  rfl

/-- Descriptor operand table chosen once, before site labels or word values are
known. Any fixed initial placement gives the same list. -/
def Template.fixedReferences (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) (pin : Orig → Q) :
    List (Reference T.atoms.length Q) :=
  ((T.directory baseOwner (fun _ => 0) (fun _ _ => 0)).referenceRows pin).map fun x =>
    x.2.reindex (T.wordCapacity baseOwner (fun _ => 0) (fun _ _ => 0))

/-- The fixed operands denote the true linked public intervals of every input. -/
theorem Template.fixedReferences_eq (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.fixedReferences baseOwner pin = ((T.directory owner args fields).referenceRows pin).map fun x =>
      x.2.reindex (T.wordCapacity owner args fields) :=
  T.reference_payloads_eq pin baseOwner owner _ _ _ _

/-- The two static descriptor columns have the same length. -/
theorem Template.fixedReferences_length (T : Template E I Orig s C) (baseOwner : Fin s → Fin C)
    (pin : Orig → Q) : (T.fixedReferences baseOwner pin).length = T.chunkLabels.length := by
  have eqn := congrArg List.length (T.chunkLabels_eval baseOwner (fun _ => 0) (fun _ _ => 0) pin)
  simpa only [Template.fixedReferences,List.length_map] using eqn.symm

/-- Raw row count on any branch equals the static descriptor-label count. -/
theorem Template.referenceCapacity (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.chunkLabels.length = ((T.directory owner args fields).referenceRows pin).length := by
  simpa only [List.length_map] using congrArg List.length (T.chunkLabels_eval owner args fields pin)

/-- Pointwise identification of the hardwired descriptor operand used in the physical
gate table with the reference proved linked on the actual runtime branch. -/
theorem Template.fixedReference_get (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) (i : Fin T.chunkLabels.length) :
    let D := T.directory owner args fields
    let nEq := (T.wordCapacity owner args fields).symm
    let mEq := T.referenceCapacity owner pin args fields
    cast (congrArg (fun n => Reference n Q) nEq)
      ((T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)) =
      ((D.referenceRows pin).get (i.cast mEq)).2 := by
  intro D nEq mEq
  have e := List.getElem_of_eq (T.fixedReferences_eq baseOwner owner pin args fields)
    (i.cast (T.fixedReferences_length baseOwner pin).symm).isLt
  simp only [List.getElem_map,Reference.reindex_eq_cast,Fin.val_cast] at e
  simp only [List.get_eq_getElem,Fin.val_cast,e,cast_cast]
  rfl

end LiveWords
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryTotals.lean
section

/-! # Charging disjoint real cell packet sections to their global source arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {C : ℕ} {S Orig : Type} {A : Type*}

/-- Every word of the true geometry source has a unique cell label. -/
theorem select_sum (rows : List (Fin C × ℕ)) : ∑ c : Fin C, (select c rows).length = rows.length := by
  induction rows with
  | nil => simp [select]
  | cons a rows ih =>
    have step (c : Fin C) : (select c (a::rows)).length = (if c=a.1 then 1 else 0) + (select c rows).length := by
      by_cases h : c=a.1 <;> simp [select,h,Eq.comm (a:=a.1),Nat.add_comm]
    simp only [step,Finset.sum_add_distrib,ih,List.length_cons]
    simp [Nat.add_comm]

/-- Sum of the genuine packet public buffers equals the length of the actual
global sparse word array, even when some cells have no owned sites. -/
theorem Directory.public_sum (D : Directory S Orig C) :
    (∑ c : Fin C, ((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      Source.Part.publicBuffer).length) = D.words.length := by
  simpa only [← D.select_words] using select_sum D.words

/-- Each owned site table contributes its real entries once across all cells.
One may filter for private entries before taking this sum. -/
theorem owned_sum (sites : List S) (owner : S → Fin C) (values : S → List A) :
    (∑ c : Fin C, ((owned c owner sites).flatMap values).length) = (sites.flatMap values).length := by
  induction sites with
  | nil => simp [owned]
  | cons a sites ih =>
    have step (c : Fin C) : ((owned c owner (a::sites)).flatMap values).length =
        (if c=owner a then (values a).length else 0) + ((owned c owner sites).flatMap values).length := by
      by_cases h : c=owner a <;> simp [owned,h,Eq.comm (a:=owner a)]
    simp only [step,Finset.sum_add_distrib,ih,List.flatMap_cons,List.length_append]
    simp

/-- All merged one-copy box counts sum to the number of actual static boxes. -/
theorem Directory.box_sum (D : Directory S Orig C) :
    (∑ c : Fin C, (D.cellBoxes c).length) = (D.sites.flatMap D.boxes).length :=
  owned_sum ..

/-- Sum of just the opaque source boxes, for the one-copy original transmission charge. -/
theorem Directory.private_sum (D : Directory S Orig C) :
    (∑ c : Fin C, ((D.cellBoxes c).filterMap Sum.getRight?).length) =
      (D.sites.flatMap fun s => (D.boxes s).filterMap Sum.getRight?).length := by
  simpa only [Directory.cellBoxes,List.filterMap_flatMap] using
    owned_sum D.sites D.owner (fun s => (D.boxes s).filterMap Sum.getRight?)

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet
variable {s C p d : ℕ} {E I Orig : Type}

/-- The sum of the true per-cell public word counts is bounded by the actual first
sort capacity; restricting to any one team's cells only reduces the sum. -/
theorem Template.public_sum_le (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) (fit : C+T.atoms.length+C ≤ 2^p) (cells : Finset (Fin C)) :
    let D := T.directory owner args fields
    (∑ c ∈ cells, ((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      Source.Part.publicBuffer).length) ≤ 2^p := by
  intro D
  have all := D.public_sum
  have shape : D.words.length = T.atoms.length := by
    simpa only [List.length_map] using (congrArg List.length (T.atoms_eval owner args fields)).symm
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ cells)).trans (all.le.trans (shape.le.trans (by omega)))

/-- The number of emitted header, box, and reserved tail descriptors, before grouping. -/
theorem Template.chunkLabels_length (T : Template E I Orig s C) :
    T.chunkLabels.length = 5*C+((List.finRange s).flatMap T.boxes).length := by
  simp [Template.chunkLabels,List.length_flatMap,Nat.mul_comm]
  omega

/-- The subset of cells owned by one team pays at most the true global directory
size, including the three spare triples for its supplemental record prepass. -/
theorem Template.descriptors_sum_le (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) (fit : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (cells : Finset (Fin C)) :
    let D := T.directory owner args fields
    (∑ c ∈ cells, 3*((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3)) ≤ 2^d := by
  intro D
  have n (c : Fin C) : (Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3 =
      5+(D.cellBoxes c).length := by simp [Source.plan]; omega
  have sum : (∑ c : Fin C, 3*(5+(D.cellBoxes c).length)) = 3*T.chunkLabels.length := by
    rw [← Finset.mul_sum,Finset.sum_add_distrib,D.box_sum,T.chunkLabels_length]
    simp [D,Template.directory,Nat.mul_comm]
  simp only [n]
  apply (Finset.sum_le_sum_of_subset (Finset.subset_univ cells)).trans
  rw [sum]
  have len : (Schema.coords T.chunkLabels.length).length = 3*T.chunkLabels.length := by
    simp [Schema.coords,List.length_flatMap,Nat.mul_comm]
  omega

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryRegroup.lean
section

/-! # The true site-major directory after stable sorting the record section -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {s C : ℕ} {Orig : Type} {A : Type*}

/-- Gather each chronological row piece at its real final site. Anchors occur
in increasing final site order and all other public sections retain their slots. -/
def Directory.regroup (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) : Directory (Fin s) Orig C :=
  {D with rows := fun a => (owned a anchor D.sites).flatMap D.rows}

private theorem cell_group_counts (owner : Fin s → Fin C) (atSite : Fin s → Fin s)
    (vals : Fin s → List A) (xs : List (Fin s)) (c : Fin C) :
    (∑ a : Fin s, if owner a=c then ((owned a atSite xs).flatMap vals).length else 0) =
      ((owned c (owner ∘ atSite) xs).flatMap vals).length := by
  induction xs with
  | nil => simp [owned]
  | cons z xs ih =>
    have eqn (a : Fin s) : (if owner a=c then ((owned a atSite (z::xs)).flatMap vals).length else 0) =
        (if a=atSite z then (if owner (atSite z)=c then (vals z).length else 0) else 0) +
        (if owner a=c then ((owned a atSite xs).flatMap vals).length else 0) := by
      by_cases same : a=atSite z
      · subst a; by_cases h : owner (atSite z)=c <;> simp [owned,h]
      · simp [owned,same,Ne.symm same]
    simp only [eqn,Finset.sum_add_distrib,ih]
    by_cases h : owner (atSite z)=c <;> simp [owned,h]

/-- The regrouped directory has exactly the actual original merged number of rows
per cell. The key lookup binds each piece to the cell of its true site anchor. -/
theorem Directory.regroup_counts (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i) = D.owner i) (c : Fin C) :
    ((D.regroup anchor).cellRecords c).length = (D.cellRecords c).length := by
  have ow : D.owner ∘ anchor = D.owner := funext owner
  change ((owned c D.owner D.sites).flatMap (fun a => (owned a anchor D.sites).flatMap D.rows)).length = _
  rw [sites,← LiveWords.merged_length]
  unfold LiveWords.total
  rw [cell_group_counts,ow,←sites]
  rfl

/-- The source suffix and all box/header/count sections are literally preserved. -/
theorem Directory.regroup_sections (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i) = D.owner i) :
    (D.regroup anchor).headers = D.headers ∧ (D.regroup anchor).boxRows = D.boxRows ∧
      (D.regroup anchor).counts = D.counts ∧ (D.regroup anchor).reportRows = D.reportRows := by
  refine ⟨rfl,rfl,?_,rfl⟩
  simp only [Directory.counts,D.regroup_counts anchor sites owner]

/-- Record fields of each individual source piece in source order, labeled
with the final site that owns it and its actual final cell. -/
def Directory.recordPieces (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) :
    List (Fin s × (Fin C × ℕ)) :=
  D.sites.flatMap fun i => (tag (D.owner i) ((D.rows i).flatMap record)).map (Prod.mk (anchor i))

/-- Erasing the site key gives exactly the original chronological word stream. -/
theorem Directory.recordPieces_words (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) :
    (D.recordPieces anchor).map Prod.snd = D.recordRows := by
  simp [Directory.recordPieces,Directory.recordRows,siteRows,List.map_flatMap,List.map_map,Function.comp_def]

private theorem select_piece (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) (a : Fin s)
    (owner : ∀ i, D.owner (anchor i)=D.owner i) :
    ((D.recordPieces anchor).filterMap fun z => if z.1=a then some z.2 else none) =
      tag (D.owner a) (((D.regroup anchor).rows a).flatMap record) := by
  unfold Directory.recordPieces Directory.regroup
  generalize D.sites = xs
  induction xs with
  | nil => simp [owned,tag]
  | cons i xs ih =>
    by_cases h : anchor i=a
    · have ow : D.owner i = D.owner a := (owner i).symm.trans (congrArg D.owner h)
      simp [List.filterMap_map,Function.comp_def,h,owned,tag,ow,List.flatMap_append]
      simpa [tag,owned,Function.comp_def] using ih
    · simp [List.filterMap_map,h,owned,ih]

/-- The exact site-major target of the Batcher pass, with chronological scalar
order within every site and its actual merged cell key. -/
theorem Directory.recordPieces_sorted (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i)=D.owner i) :
    (List.finRange s).flatMap (fun a => (D.recordPieces anchor).filterMap fun z => if z.1=a then some z.2 else none) =
      (D.regroup anchor).recordRows := by
  simp only [select_piece D anchor _ owner,Directory.recordRows,siteRows]
  change _ = D.sites.flatMap _
  rw [sites]
  rfl

/-- Both streams have the same number of scalar row words. -/
theorem Directory.regroup_record_length (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) : (D.regroup anchor).recordRows.length = D.recordRows.length := by
  let vals := fun i => (D.rows i).flatMap record
  have groups := owned_sum D.sites anchor vals
  have all : ((List.finRange s).flatMap (fun a => (owned a anchor D.sites).flatMap vals)).length =
      ∑ a : Fin s, ((owned a anchor D.sites).flatMap vals).length := by
    simp [List.length_flatMap,List.sum_ofFn,←List.ofFn_eq_map]
  simp only [Directory.recordRows,siteRows_length,Directory.regroup,List.flatMap_assoc]
  change (D.sites.map (fun a => ((owned a anchor D.sites).flatMap vals).length)).sum = _
  rw [show (D.sites.map (fun a => ((owned a anchor D.sites).flatMap vals).length)).sum =
      ((List.finRange s).flatMap fun a => (owned a anchor D.sites).flatMap vals).length by simp only [List.length_flatMap]; rw [sites]]
  rw [all,groups,List.length_flatMap]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryRegroupRefs.lean
section

/-! # Invariance of public descriptor references under stable site-major grouping -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet LiveWords
open OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords (reindex_span original_ref known_ref reference_payloads)
open OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords (referenceOwners)

variable {s C : ℕ} {Orig E : Type}
variable (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
variable (allSites : D.sites = List.finRange s) (owns : ∀ i, D.owner (anchor i)=D.owner i)

include allSites owns in
/-- Sorting only the record block preserves the actual source capacity. -/
theorem Directory.regroup_wordCapacity : (D.regroup anchor).words.length = D.words.length := by
  obtain ⟨h,b,c,r⟩ := D.regroup_sections anchor allSites owns
  simp only [Directory.words,List.length_append,h,b,c,r,D.regroup_record_length anchor allSites]

/-- Every native descriptor belongs to the same real cell after the record sort,
including opaque private boxes and the three supplemental reservations. -/
theorem Directory.regroup_owners (pin : Orig → E) :
    ((D.regroup anchor).referenceRows pin).map Prod.fst = (D.referenceRows pin).map Prod.fst := by
  rw [referenceOwners,referenceOwners]
  rfl

include allSites in
/-- Stable reordering preserves every hardwired reference ordinal, the private
slot operand, the owner labels, and the numerical descriptor array capacity. -/
theorem Directory.regroup_refPayloads (pin : Orig → E) {K : ℕ} (h : D.words.length=K)
    (g : (D.regroup anchor).words.length=K) :
    (D.referenceRows pin).map (fun a => a.2.reindex h) =
      ((D.regroup anchor).referenceRows pin).map (fun a => a.2.reindex g) := by
  let G := D.regroup anchor
  have heads (c : Fin C) : (D.headerSpan c).reference.reindex h = ((G.headerSpan c).reference (E := E)).reindex g :=
    reindex_span _ _ _ _ ((D.header_ordinals c).1.trans (G.header_ordinals c).1.symm)
      ((D.header_ordinals c).2.trans (G.header_ordinals c).2.symm)
  have boxes (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) :
      (D.boxReference pin i j).reindex h = (G.boxReference pin i j).reindex g := by
    cases eqn : (D.boxes D.sites[i.val])[j.val] with
    | inr a =>
      rw [original_ref D pin i j a eqn,original_ref G pin i j a eqn]
      rfl
    | inl fs =>
      rw [known_ref D pin i j fs eqn,known_ref G pin i j fs eqn]
      exact reindex_span _ _ _ _ ((D.box_ordinals i j fs eqn).1.trans (G.box_ordinals i j fs eqn).1.symm)
        ((D.box_ordinals i j fs eqn).2.trans (G.box_ordinals i j fs eqn).2.symm)
  have lengths : (G.sites.map (fun i => ((G.rows i).flatMap record).length)).sum =
      (D.sites.map (fun i => ((D.rows i).flatMap record).length)).sum := by
    simpa only [Directory.recordRows,siteRows_length] using D.regroup_record_length anchor allSites
  have tails (c : Fin C) : (D.tailSpan c).reference.reindex h = ((G.tailSpan c).reference (E := E)).reindex g := by
    apply reindex_span
    · exact (D.tail_ordinals c).1.trans (G.tail_ordinals c).1.symm
    · rw [(D.tail_ordinals c).2,(G.tail_ordinals c).2]
      simp only [Directory.reportOffset,lengths]
      rfl
  rw [reference_payloads,reference_payloads]
  change (List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
    (List.ofFn (fun i => List.ofFn (fun j => (D.boxReference pin i j).reindex h))).flatten ++
    (List.ofFn (fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank])).flatten) = _
  simp only [heads,boxes,tails]
  rfl

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open SiteWords
variable {s C : ℕ} {E I Orig Q : Type}

/-- The physical descriptor and private-slot gate table from the original fixed
template therefore also agrees exactly with the final site-major physical directory. -/
theorem Template.fixedReference_regroup (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) (anchor : Fin s → Fin s)
    (cell : ∀ i, owner (anchor i) = owner i) (i : Fin T.chunkLabels.length) :
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let nEq := ((D.regroup_wordCapacity anchor rfl cell).trans (T.wordCapacity owner args fields)).symm
    let mEq : T.chunkLabels.length = (G.referenceRows pin).length := by
      simpa only [List.length_map] using congrArg List.length
        ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    cast (congrArg (fun n => Reference n Q) nEq)
      ((T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)) =
        ((G.referenceRows pin).get (i.cast mEq)).2 := by
  intro D G nEq mEq
  have eqn := (T.fixedReferences_eq baseOwner owner pin args fields).trans
    (D.regroup_refPayloads anchor rfl pin (T.wordCapacity owner args fields) nEq.symm)
  have word := List.getElem_of_eq eqn (i.cast (T.fixedReferences_length baseOwner pin).symm).isLt
  simp only [List.getElem_map,Reference.reindex_eq_cast,Fin.val_cast] at word
  simp only [List.get_eq_getElem,Fin.val_cast,word,cast_cast]
  rfl

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryNative.lean
section

/-! # Physical geometry reconstruction for the typed packet source layout

One evaluation from the striped geometry tape constructs both arrays. Each cell's
natural words and its chunk table have actual absolute RAM addresses obtained from
its two fixed marker pairs. The validity input and accepted trace are the original
geometry frame's, and the cost counts both sorts and every addressed output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C p d k w u M : ℕ}

/-- Rank, source data, descriptor data, and lengths of the geometry output in one
team's true RAM. All word fields include their actual current owner key. -/
structure Buffers (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (dest H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (arg : E → ℕ) (mem : ℕ → ℕ) (π : Equiv.Perm (Fin (2^p))) : Prop where
  /-- The forward permutation preserves stable source order. -/
  sorted : Monotone fun i => 2*Markers.key (fun z : Fin D.words.length => D.words[z.val].1)
    (Markers.row C D.words.length (π i).val)*2^p+(π i).val
  /-- Inverse positions used by the private chunk address encoder. -/
  positions : ∀ i, mem (dest+(2^p+i.val)) = (π.symm i).val
  /-- The sorted natural-word stream before private strings are inserted. -/
  publicWords : ∀ c, let range := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let words := (CellSparse.Packet.Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c)
      (D.reports c)).flatMap CellSparse.Packet.Source.Part.publicBuffer
    range.2 = words.length ∧ WordsAt mem range.1 words
  /-- Actual ordered three-word chunk records; the final reservations are present. -/
  chunks : ∀ c, let range := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let selected := ((List.finRange M).filter fun i => decide (own i=c)).map refs
    let rows := selected.flatMap (Reference.values fit dest H (Sum.elim arg (fun j => (π.symm j).val)))
    range.2 = 3*selected.length ∧ WordsAt mem range.1 rows

omit [Fintype E] in
private theorem values_length {N : ℕ} (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (op : E ⊕ Fin (2^p) → ℕ) (xs : List (Reference N E)) :
    (xs.flatMap (Reference.values fit dest H op)).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Reference.values]; omega

set_option maxRecDepth 5000 in
/-- Execute the shared public frame with the concrete marker and descriptor wiring.
The source hypotheses refer only to the individual upstream geometry pins. In
particular the team starts without either completed packet-source RAM array. -/
theorem execute_buffers (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (upstream : Frame σ (Pins D.words.length M k w E)) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) :
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let srcFrame := source C p d upstream
    let expressions := expression C d fit l.dest H refs
    let t := compile (joint srcFrame expressions) pins
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    upstream.eval input (.inr (.inr (.inr ()))) = true →
    (∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inl j))) = D.words[i.val].1.val) →
    (∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inr j))) = D.words[i.val].2) →
    (∀ i : Fin M, value (fun j => upstream.eval input (.inr (.inl (i,j)))) = (own i).val) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Buffers D fit space l.dest H refs own
        (fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro input srcFrame expressions t layout physical accepted pw words pr
  let up := srcFrame.eval input
  let raw := fun i => up (.inl i)
  let owner := fun i : Fin D.words.length => D.words[i.val].1
  let down := fun q : Fin (coords M).length => own ((coords M)[q.val]).1
  let arg := fun e => value (fun j => upstream.eval input (.inr (.inr (.inl (e,j)))))
  obtain ⟨pkey,pword,dkey,rest⟩ := source_values (p := p) (d := d) upstream input owner own keysFit pw pr
  have hp : 2^p ≤ 2^w := by omega
  have valid : up (.inr (.inr (.inr ()))) = true := (rest _).trans accepted
  have safe (π : Equiv.Perm (Fin (2^p))) (i : Fin (2^d)) := expression_fits fit l.dest H refs up π i sourceFit header one
  obtain ⟨es,z,mz,π,run,ticks,rank,pos,pu,de,unique⟩ := execute_directory srcFrame expressions
    pub mac s m f a L P l base start src pins x frameFits stripeFits hp hd layout physical valid safe
  have pk : Stable.key raw = fun i => Markers.key owner (Markers.row C D.words.length i.val) := funext pkey
  have pv : Stable.weight raw = fun i => Markers.word (fun j : Fin D.words.length => D.words[j.val].2)
      (Markers.row C D.words.length i.val) := funext fun i => (pword i).trans
        (congrArg (fun g => Markers.word g (Markers.row C D.words.length i.val)) (funext words))
  have dk : (fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))) =
      fun i => Markers.key down (Markers.row C (coords M).length i.val) := funext dkey
  change Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) at rank
  rw [pk] at rank
  have op : operands up π = Sum.elim arg (fun j => (π.symm j).val) := by
    funext e
    cases e with
    | inl a => exact congrArg value (funext fun j => rest (.inl (a,j)))
    | inr j => rfl
  refine ⟨es,z,mz,π,run,ticks,⟨rank,pos,?_,?_⟩,unique⟩
  · intro c
    have same : Stable.key raw (Markers.start fit c) = Stable.key raw (Markers.stop fit c) := by rw [pk]; simp [Markers.key]
    obtain ⟨size,stored⟩ := pu _ _ same
    change WordsAt (readings mz) _ ((inside (Stable.key raw) _ _).map (Stable.weight raw)) at stored
    change _ = (inside (Stable.key raw) _ _).length at size
    rw [pk,pv,publicArray] at stored
    rw [pk] at size
    have len := congrArg List.length (publicArray D fit c)
    simp only [List.length_map] at len
    exact ⟨size.trans len,stored⟩
  · intro c
    let K := fun i : Fin (2^d) => value (fun j => up (.inr (.inl (i,j))))
    let A := Markers.start space c
    let B := Markers.stop space c
    change K = _ at dk
    have same : K A = K B := by rw [dk]; simp [A,B,Markers.key]
    obtain ⟨size,stored⟩ := de A B same
    change WordsAt (readings mz) _ ((inside K A B).map (fun i => (expressions i).eval (operands up π))) at stored
    change _ = (inside K A B).length at size
    rw [dk,op] at stored
    have selected := descriptorSection fit space l.dest H own refs c (Sum.elim arg (fun j => (π.symm j).val))
    rw [selected] at stored
    rw [dk] at size
    have len := congrArg List.length selected
    simp only [List.length_map,values_length] at len
    exact ⟨by simpa only [List.length_map] using size.trans len,stored⟩

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryReserved.lean
section

/-! # Physical source arrays before the supplemental record prepass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (boxPart plan chunks)
open RoutingISA.CellPacket

variable {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
variable {pin : Orig → E} {arg : E → ℕ} {slot : Orig → ℕ} {mem : ℕ → ℕ}
variable {fit : C+D.words.length+C ≤ 2^p} {space : C+(coords (D.referenceRows pin).length).length+C ≤ 2^d}
variable {π : Equiv.Perm (Fin (2^p))}

private theorem selected_eq (D : SiteWords.Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    ((List.finRange (D.referenceRows pin).length).filter
      (fun i => decide (((D.referenceRows pin).get i).1 = c))).map (fun i => ((D.referenceRows pin).get i).2) =
    D.cellReferences pin c ++ [.blank,.blank,.blank] := by
  have eqn := congrArg (fun ys : List (Fin C × Reference D.words.length E) =>
    (ys.filter (fun r => decide (r.1=c))).map Prod.snd) (List.map_get_finRange (D.referenceRows pin))
  refine Eq.trans ?_ (D.filter_referenceRows pin c)
  simpa only [List.filter_map,List.map_map,Function.comp_def] using eqn

private theorem links_length {N : ℕ} {owner : Fin N → Fin C} {c : Fin C} {pos : ℕ}
    {ps : List (Source.Part Orig)} {rs : List (Reference N E)} (h : Links owner c arg slot pos ps rs) :
    rs.length = ps.length := by
  induction h with
  | nil => rfl
  | words _ _ _ _ _ _ _ _ ih | site _ _ _ _ ih => simp only [List.length_cons,ih]

/-- The physical descriptor interval contains the native chunks of this cell and
three all-zero reservations at the addresses read from its two marker banks. -/
theorem Buffers.reserved
    (h : Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (addr : ∀ a, arg (pin a) = slot a) (fs : Orig → List Factor) (c : Fin C) :
    let pub := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let tab := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let parts := plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)
    tab.2 = 3*(parts.length+3) ∧
      WordsAt mem tab.1 (descriptors (Source.chunks slot H fs pub.1 parts) ++ List.replicate 9 0) := by
  intro pub tab parts
  obtain ⟨length,stored⟩ := h.chunks c
  rw [selected_eq] at length stored
  have link := D.links_cellReferences pin arg slot addr c
  have base : pub.1 = dest+(π.symm (Markers.start fit c)).val+1 := by simp [pub,sectionRange,h.positions]
  refine ⟨by simpa only [List.length_append,links_length link,List.length_cons,List.length_nil] using length,?_⟩
  have desc := link.descriptors fit dest H fs π h.sorted
  simp only [Nat.add_zero,← base] at desc
  have blanks : ([0,0,0] ++ ([0,0,0] ++ ([0,0,0] ++ [])) : List ℕ) = List.replicate 9 0 := by decide
  simpa only [List.flatMap_append,desc,List.flatMap_cons,Reference.values_blank,List.flatMap_nil,blanks] using stored

/-- Initial header and box parts, before the combined record and report section. -/
def prefixParts (D : SiteWords.Directory S Orig C) (c : Fin C) : List (Source.Part Orig) :=
  .publicWords [D.privateWires c,(D.cellBoxes c).length] :: (D.cellBoxes c).map boxPart

private theorem chunks_append (fs : Orig → List Factor) (pre post : List (Source.Part Orig)) (base : ℕ) :
    chunks slot H fs base (pre++post) = chunks slot H fs base pre ++
      chunks slot H fs (base+(pre.flatMap Source.Part.publicBuffer).length) post := by
  induction pre generalizing base with
  | nil => simp [chunks]
  | cons x pre ih =>
    cases x <;> simp [chunks,Source.Part.publicBuffer,ih,Nat.add_assoc]

/-- The last ordinary descriptor, the three unused triples, and the record and
report data are all at the addresses used by the subsequent native prepass. -/
theorem Buffers.reserved_split
    (h : Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (addr : ∀ a, arg (pin a) = slot a) (fs : Orig → List Factor) (c : Fin C) :
    let pub := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let tab := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let pre := prefixParts D c
    let tailBase := pub.1+(pre.flatMap Source.Part.publicBuffer).length
    let rows := (D.cellRecords c).flatMap record
    let reports := fieldList vector (D.reports c)
    WordsAt mem tab.1 (descriptors (Source.chunks slot H fs pub.1 pre) ++
      [0,tailBase,1+rows.length+reports.length] ++ List.replicate 9 0) ∧
      mem tailBase = (D.cellRecords c).length ∧ WordsAt mem (tailBase+1) rows ∧
      WordsAt mem (tailBase+1+rows.length) reports := by
  intro pub tab pre tailBase rows reports
  have plan_eq : plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c) =
      pre ++ [.publicWords (fieldList record (D.cellRecords c) ++ reports)] := rfl
  have stored := (h.reserved addr fs c).2
  rw [plan_eq,chunks_append] at stored
  have data := (h.publicWords c).2
  rw [plan_eq] at data
  simp only [List.flatMap_append,List.flatMap_singleton,Source.Part.publicBuffer] at data
  have head := data.right
  have bytes : WordsAt mem tailBase ([(D.cellRecords c).length] ++ (rows++reports)) := head
  refine ⟨?_,?_,bytes.right.left,bytes.right.right⟩
  · simpa only [tailBase,rows,descriptors,List.flatMap_append,Source.chunks,List.flatMap_singleton,Chunk.descriptor,
      fieldList,List.length_append,List.length_cons,Nat.add_comm 1] using stored
  · simpa only [Nat.add_zero,List.getElem_cons_zero] using bytes.left ⟨0,by simp⟩

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryFixed.lean
section

/-! # Executing a fixed geometry gate table against the branch's sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C N M p d k w u : ℕ}

/-- A fixed gate table can be validated directly against the typed directory on
each input. Only the static reference operands must agree between branches.
Owner labels and numeric operands are evaluated by the shared source circuit. -/
theorem execute_fixed (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (H : ℕ) (refs : Fin M → Reference N E) (up : Frame σ (Pins N M k w E))
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w)
    (D : SiteWords.Directory S Orig C) (pin : Orig → E)
    (nEq : N = D.words.length) (mEq : M = (D.referenceRows pin).length)
    (same : ∀ i, (cast (congrArg (fun n => Reference n E) nEq) (refs i)) =
      ((D.referenceRows pin).get (i.cast mEq)).2) :
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let t := compile (joint (source C p d up) (expression C d fit l.dest H refs)) pins
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    up.eval input (.inr (.inr (.inr ()))) = true →
    (∀ i : Fin N, (D.words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (value (fun j => up.eval input (.inl (i,.inl j))),value (fun j => up.eval input (.inl (i,.inr j))))) →
    (∀ i : Fin M, value (fun j => up.eval input (.inr (.inl (i,j)))) =
      ((D.referenceRows pin).get (i.cast mEq)).1.val) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧ traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Buffers D (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((D.referenceRows pin).get i).2)
        (fun i => ((D.referenceRows pin).get i).1)
        (fun e => value fun j => up.eval input (.inr (.inr (.inl (e,j))))) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  subst N
  subst M
  have refs_eq : refs = fun i => ((D.referenceRows pin).get i).2 := funext same
  subst refs
  intro input t layout physical valid words owners
  have both i := words i
  simp only [List.getElem?_eq_getElem (Fin.isLt _),Option.map_some,Option.some.injEq,Prod.mk.injEq] at both
  exact execute_buffers D fit space H _ _ up pub mac s m f a L P l base start src pins x frameFits
    stripeFits keysFit sourceFit hd header one layout physical valid (fun i => (both i).1.symm)
    (fun i => (both i).2.symm) owners

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryBufferedOutput.lean
section

/-! # Reading the sparse cell buffers out of the joint Boolean geometry output

A larger native emitter may publish the cell-packet output as one of its banks.
The two sorting permutations and every section address then follow directly from
the words actually written by that emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding RoutingISA.CellPacket


variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C p d k w M N : ℕ}

/-- Decode the two sorted banks in RAM solely from the word-by-word output of
the true joint geometry frame. The header and descriptor positions are taken
from their inverse-permutation banks. -/
theorem buffers_of_output (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (dest H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (upstream : Frame σ (Pins D.words.length M k w E)) (input : σ → Bool)
    (keysFit : C < 2^k) (sourceFit : dest+2^p < 2^w) (hd : 2^d ≤ 2^w) (header : H<2^w) (one : 1<2^w)
    (pw : ∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inl j))) = D.words[i.val].1.val)
    (words : ∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inr j))) = D.words[i.val].2)
    (pr : ∀ i : Fin M, value (fun j => upstream.eval input (.inr (.inl (i,j)))) = (own i).val)
    (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint (source C p d upstream) (expression C d fit dest H refs)).eval input (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^p)), Buffers D fit space dest H refs own
      (fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))) mem π := by
  let sourceFrame := source C p d upstream
  let expr := expression C d fit dest H refs
  let up := sourceFrame.eval input
  let raw := fun i => up (.inl i)
  let owner := fun i : Fin D.words.length => D.words[i.val].1
  let down := fun i : Fin (coords M).length => own ((coords M)[i.val]).1
  let arg := fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))
  obtain ⟨pk,pv,dk,rest⟩ := source_values (p := p) (d := d) upstream input owner own keysFit pw pr
  have hp : 2^p ≤ 2^w := by omega
  obtain ⟨π,rank,wp,rp,second⟩ := joint_values sourceFrame expr input hp hd
  obtain ⟨τ,order,wd,rt⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  let K := fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))
  have pkey : Stable.key raw = fun i => Markers.key owner (Markers.row C D.words.length i.val) := funext pk
  have pword : Stable.weight raw = fun i => Markers.word (fun j : Fin D.words.length => D.words[j.val].2)
      (Markers.row C D.words.length i.val) := funext fun i => (pv i).trans
        (congrArg (fun g => Markers.word g (Markers.row C D.words.length i.val)) (funext words))
  have dkey : K = fun i => Markers.key down (Markers.row C (coords M).length i.val) := funext dk
  have op : operands up π = Sum.elim arg (fun j => (π.symm j).val) := by
    funext e
    cases e with
    | inl v => exact congrArg value (funext fun j => rest (.inl (v,j)))
    | inr j => rfl
  have pos (i : Fin (2^p)) : mem (dest+(2^p+i.val)) = (π.symm i).val :=
    (output (outputIndex (.inl (.inr i)))).trans (rp i)
  change Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) at rank
  refine ⟨π,⟨by simpa only [pkey] using rank,pos,?_,?_⟩⟩
  · intro c
    have same : Stable.key raw (Markers.start fit c) = Stable.key raw (Markers.stop fit c) := by rw [pkey]; simp [Markers.key]
    obtain ⟨size,stored⟩ := range_read (Stable.key raw) (Stable.weight raw) mem dest π rank
      (fun i => (output (outputIndex (.inl (.inl i)))).trans (wp i)) pos _ _ same
    rw [pkey,pword,publicArray] at stored
    rw [pkey] at size
    have len := congrArg List.length (publicArray D fit c)
    simp only [List.length_map] at len
    exact ⟨size.trans len,stored⟩
  · intro c
    have vals (i : Fin (2^d)) : mem (descriptorBank dest p+i.val) = (expr (τ i)).eval (operands up π) := by
      simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,Sum.map_inl,
        finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Fin.val_natAdd,Fin.val_castAdd] using
        (output (outputIndex (.inr (.inl i)))).trans (wd i)
    have positions (i : Fin (2^d)) : mem (descriptorBank dest p+(2^d+i.val)) = (τ.symm i).val := by
      simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
        (output (outputIndex (.inr (.inr i)))).trans (rt i)
    have same : K (Markers.start space c) = K (Markers.stop space c) := by rw [dkey]; simp [Markers.key]
    obtain ⟨size,stored⟩ := range_read K (fun i => (expr i).eval (operands up π)) mem (descriptorBank dest p)
      τ order vals positions _ _ same
    rw [dkey,op] at stored
    have selected := descriptorSection fit space dest H own refs c (Sum.elim arg (fun j => (π.symm j).val))
    rw [selected] at stored
    rw [dkey] at size
    have len := congrArg List.length selected
    simp only [List.length_map,values_length] at len
    exact ⟨by simpa only [List.length_map] using size.trans len,stored⟩

/-- Instantiate a fixed geometry frame on the branch whose source ordinals and
true descriptor operands it represents. The RAM evidence is only the frame's
public output words in their canonical bank order. -/
theorem fixed_buffers_of_output (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (up : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (D : SiteWords.Directory S Orig C) (pin : Orig → E)
    (nEq : N = D.words.length) (mEq : M = (D.referenceRows pin).length)
    (same : ∀ i, cast (congrArg (fun n => Reference n E) nEq) (refs i) = ((D.referenceRows pin).get (i.cast mEq)).2)
    (words : ∀ i : Fin N, (D.words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (value (fun j => up.eval x (.inl (i,.inl j))),value (fun j => up.eval x (.inl (i,.inr j)))))
    (owners : ∀ i, value (fun j => up.eval x (.inr (.inl (i,j)))) = ((D.referenceRows pin).get (i.cast mEq)).1.val)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint (source C p d up) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^p)), Buffers D (nEq ▸ fit) (mEq ▸ space) dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) (fun e => value fun j => up.eval x (.inr (.inr (.inl (e,j))))) mem π := by
  subst N
  subst M
  have href : refs = fun i => ((D.referenceRows pin).get i).2 := funext same
  subst refs
  have both i := words i
  simp only [List.getElem?_eq_getElem (Fin.isLt _),Option.map_some,Option.some.injEq,Prod.mk.injEq] at both
  exact buffers_of_output D fit space dest H _ _ up x keysFit sourceFit hd header one
    (fun i => (both i).1.symm) (fun i => (both i).2.symm) owners mem output

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockMergeRanks.lean
section

/-! # Separation of consecutive descriptor sections in the actual sorted bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding

/-- A stable sort places the stop marker of a smaller cell before the start
marker of a larger cell, regardless of their original input ordinals. -/
theorem marker_rank_lt {C N d : ℕ} (space : C+N+C ≤ 2^d) (owner : Fin N → Fin C)
    (π : Equiv.Perm (Fin (2^d)))
    (sorted : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^d+(π i).val)
    {c c' : Fin C} (h : c<c') : (π.symm (Markers.stop space c)).val < (π.symm (Markers.start space c')).val := by
  by_contra! rev
  have rank := sorted (show π.symm (Markers.start space c') ≤ π.symm (Markers.stop space c) from rev)
  simp only [Equiv.apply_symm_apply,Markers.row_start,Markers.row_stop,Markers.key] at rank
  have gap := Nat.mul_le_mul_right (2^d) (show 2*c.val+1 ≤ 2*c'.val by change c.val<c'.val at h; omega)
  rw [Nat.add_mul,one_mul] at gap
  have stop := (Markers.stop space c).isLt
  omega

/-- The descriptor sort writes its actual inverse permutation into the second
half of the descriptor bank. Reading those two words gives disjoint sections
for any two different cells in their native order. -/
theorem descriptor_ranks_of_output {σ E : Type} [Fintype σ] [Fintype E] {C N M p d k w : ℕ}
    (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (wordOwner : Fin N → Fin C) (partOwner : Fin M → Fin C)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (pw : ∀ i, value (fun j => upstream.eval x (.inl (i,.inl j)))=(wordOwner i).val)
    (pr : ∀ i, value (fun j => upstream.eval x (.inr (.inl (i,j))))=(partOwner i).val)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total p d), mem (dest+i.val)=
      value (fun j => (joint (source C p d upstream) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    ∀ c c' : Fin C, c<c' →
      mem (descriptorBank dest p+2^d+(C+(coords M).length+c.val)) <
      mem (descriptorBank dest p+2^d+c'.val) := by
  let sf := source C p d upstream
  let expr := expression C d fit dest H refs
  let up := sf.eval x
  let down := fun i : Fin (coords M).length => partOwner ((coords M)[i.val]).1
  have dk := (source_values (p:=p) (d:=d) upstream x wordOwner partOwner keysFit pw pr).2.2.1
  obtain ⟨π,_,_,_,second⟩ := joint_values sf expr x (by omega) hd
  obtain ⟨τ,order,_,ranks⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  have sorted : Monotone fun i => 2*Markers.key down (Markers.row C (coords M).length (τ i).val)*2^d+(τ i).val := by
    simpa only [sf,dk] using order
  have pos (i : Fin (2^d)) : mem (descriptorBank dest p+2^d+i.val)=(τ.symm i).val := by
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
      (output (outputIndex (.inr (.inr i)))).trans (ranks i)
  intro c c' h
  change mem (descriptorBank dest p+2^d+(Markers.stop space c).val) < mem (descriptorBank dest p+2^d+(Markers.start space c').val)
  rw [pos,pos]
  exact marker_rank_lt space down τ sorted h

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryDescriptorInverse.lean
section

/-! # Exact readback of the inverse descriptor permutation from the joint output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open ParseBatchSort Packing.Word VPVNP.VerifierNetwork
open private joint_second descRows pre from OAI.Computability.BorderVNP.CellPacketGeometryArrays

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w : ℕ}

/-- The actual inverse descriptor array is the inverse of the second
permutation in the joint geometry output. Its ordinal bound holds
independently of the descriptor payload values. -/
theorem descriptorInverse_of_output (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool) (dest : ℕ)
    (mem : ℕ → ℕ) (wide : 2^d ≤ 2^w)
    (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint source expr).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^d)), ∀ i, mem (descriptorBank dest p+2^d+i.val) = (π.symm i).val := by
  let rows := (descRows (k := k) (w := w) expr).eval ((pre source).eval x)
  obtain ⟨π,_,_,inverse⟩ := sortedFrame_values rows wide
  refine ⟨π,fun i => ?_⟩
  have atWord := output (outputIndex (.inr (.inr i)))
  have bits := funext (joint_second source expr x (.inr i))
  simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
    (atWord.trans ((congrArg value bits).trans (inverse i)))

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end
