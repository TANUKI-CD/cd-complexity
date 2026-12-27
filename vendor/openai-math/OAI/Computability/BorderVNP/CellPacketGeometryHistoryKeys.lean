-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.RoutingISATypedBudget
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

-- OAI/Computability/BorderVNP/CellPacketGeometryRecordPins.lean
section

/-! # Fixed positions of the scalar row block and its true site-owner source pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords
open private headers_length counts_length from OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse
open private row_length from OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse

variable {s C : ℕ} {E I Orig : Type}

/-- Start of the sole word block requiring a site-major stable sort. -/
def Template.recordStart (T : Template E I Orig s C) :=
  C*2+((List.finRange s).map fun i => (boxWords (T.boxes i)).length).sum+C

/-- One chronological piece-slot reference for each emitted scalar record word,
excluding the redundant count word of each piece. -/
def Template.recordSlots (T : Template E I Orig s C) : List (Fin s) :=
  (List.finRange s).flatMap fun i => List.replicate ((tape (T.format i)).length-1) i

/-- Numerical input and dynamic site labels never alter the block's first position. -/
theorem Template.recordStart_eq (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) :
    let D := T.directory owner args fields
    (D.headers++D.boxRows++D.counts).length = T.recordStart := by
  intro D
  simp only [List.length_append,headers_length,counts_length,Directory.boxRows,siteRows_length]
  rfl

/-- Reading the actual site owner of each fixed input reference recovers all
keys in the chronological physical scalar stream. -/
theorem Template.recordSlots_keys (T : Template E I Orig s C) (anchor : Fin s → Fin s)
    {cells : Fin s → Fin C} (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.recordSlots.map anchor = ((T.directory cells args fields).recordPieces anchor).map Prod.fst := by
  simp only [Template.recordSlots,Directory.recordPieces,List.map_flatMap,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro i _
  simp only [tag,Template.directory,List.map_replicate,List.map_map,Function.comp_def,List.map_const',row_length]

/-- Total input field count of the site sort, including the fields of every
live origin, terminal, retained layer and physical padding row. -/
theorem Template.recordSlots_length (T : Template E I Orig s C) (anchor : Fin s → Fin s)
    {owner : Fin s → Fin C} (args : E → ℕ) (fields : Fin s → I → ℕ) :
    ((T.directory owner args fields).recordPieces anchor).length = T.recordSlots.length := by
  simpa only [List.length_map] using (congrArg List.length (T.recordSlots_keys (cells := owner) anchor args fields)).symm

/-- The hardwired word block fits inside the global sparse public source bank. -/
theorem Template.recordRoom (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.recordStart+T.recordSlots.length ≤ T.atoms.length := by
  let D := T.directory baseOwner (fun _ => 0) (fun _ _ => 0)
  have hp : (D.headers++D.boxRows++D.counts).length = T.recordStart := T.recordStart_eq ..
  have hs : (D.recordPieces id).length = T.recordSlots.length := T.recordSlots_length id _ _
  have hr := congrArg List.length (D.recordPieces_words id)
  simp only [List.length_map] at hr
  have hw : D.words.length = T.atoms.length := T.wordCapacity ..
  simp only [Directory.words,List.length_append] at hp hw
  omega

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySiteSplice.lean
section

/-! # Physical correctness of the stable site-sort inside the public word stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteSort

open ParseBatchSort VPVNP.VerifierNetwork
variable {s C N M R p q k w start : ℕ} {E : Type*} [Fintype E]

/-- The numerical final cell label and row word at one physical public source slot. -/
def pair (pins : Schema.Pins N M k w E → Bool) (i : Fin N) : ℕ × ℕ :=
  (value (fun j => pins (.inl (i,.inl j))),value (fun j => pins (.inl (i,.inr j))))

private theorem middle {A : Type*} (pre body post : List A) (j : ℕ) (hj : j<body.length) :
    (pre++body++post)[pre.length+j]? = body[j]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

private theorem outer {A : Type*} (pre old new post : List A) (same : old.length=new.length) (i : ℕ)
    (outside : i < pre.length ∨ pre.length + old.length ≤ i) :
    (pre++old++post)[i]? = (pre++new++post)[i]? := by
  rcases outside with early | late
  · rw [List.append_assoc,List.append_assoc,List.getElem?_append_left early,List.getElem?_append_left early]
  · rw [List.getElem?_append_right (by simp only [List.length_append]; omega),
      List.getElem?_append_right (by simp only [List.length_append]; omega)]
    simp [same]

/-- Reconstruct the whole actual source column after the site sort, including
the unchanged source prefix and suffix. Only site IDs and the original physical
scalar words enter the table. The stable permutation is computed by its gates. -/
theorem splice_values (pre post : List (Fin C × ℕ)) (raw : List (Fin s × (Fin C × ℕ)))
    (nPre : pre.length=start) (nRaw : raw.length=R) (room : start+R ≤ N) (fit : R ≤ 2^p)
    (pad : s < 2^q) (x : Input N M R q k w E → Bool) (width : 2^p ≤ 2^(w+k))
    (fields : ∀ i : Fin N, (pre++raw.map Prod.snd++post)[i.val]?.map (fun z => (z.1.val,z.2)) =
      some (pair (fun z => x (.inl z)) i))
    (sites : ∀ i : Fin R, (raw[i.val]?).map (fun z => z.1.val) = some (value fun j => x (.inr (i,j)))) :
    let result := (frame room fit ⟨s,pad⟩).eval x
    let sorted := (List.finRange s).flatMap fun a => raw.filterMap fun z => if z.1=a then some z.2 else none
    (∀ i : Fin N, (pre++sorted++post)[i.val]?.map (fun z => (z.1.val,z.2)) = some (pair result i)) ∧
      ∀ z, result (.inr z) = x (.inl (.inr z)) := by
  subst start R
  intro result sorted
  obtain ⟨π,order,moved,kept,rest⟩ := frame_values room fit ⟨s,pad⟩ x width
  have row (i : Fin raw.length) : value (fun j => x (.inr (i,j))) = raw[i.val].1.val := by
    simpa only [List.getElem?_eq_getElem i.isLt,Option.map_some,Option.some.injEq] using (sites i).symm
  have keys (i : Fin (2^p)) : key s (fun a => value fun j => x (.inr (a,j))) i = SiteOrder.rowKey raw i.val := by
    simp only [key,SiteOrder.rowKey,row]
  simp only [keys] at order
  have len : sorted.length = raw.length := SiteOrder.sorted_prefix_length raw fit π order
  refine ⟨fun i => ?_,rest⟩
  by_cases h : pre.length ≤ i.val ∧ i.val-pre.length < raw.length
  · let j : Fin raw.length := ⟨i.val-pre.length,h.2⟩
    have dest : pos room j = i := Fin.ext (by simp [pos,j]; omega)
    obtain ⟨hi,selected⟩ := SiteOrder.sorted_prefix_get raw fit π order j
    let src : Fin raw.length := ⟨(π (j.castLE fit)).val,hi⟩
    have source := fields (pos room src)
    change (pre++raw.map Prod.snd++post)[pre.length+src.val]?.map _ = _ at source
    rw [middle _ _ _ _ (by simp),List.getElem?_map,List.getElem?_eq_getElem src.isLt,
      Option.map_some,Option.map_some,Option.some.injEq] at source
    rw [← dest]
    change (pre++sorted++post)[pre.length+j.val]?.map _ = _
    rw [middle _ _ _ _ (j.isLt.trans_le len.ge),selected,Option.map_some,Option.some.injEq]
    have eqn : pair result (pos room j) = pair (fun z => x (.inl z)) (pos room src) :=
      Prod.ext (congrArg value (funext fun a => moved j hi (.inl a)))
        (congrArg value (funext fun a => moved j hi (.inr a)))
    exact source.trans eqn.symm
  · have outside : i.val < pre.length ∨ pre.length+raw.length ≤ i.val := by omega
    have old := fields i
    rw [outer pre (raw.map Prod.snd) sorted post (by simpa using len.symm) i.val (by simpa using outside)] at old
    have eqn : pair result i = pair (fun z => x (.inl z)) i :=
      Prod.ext (congrArg value (funext fun a => kept i outside (.inl a)))
        (congrArg value (funext fun a => kept i outside (.inr a)))
    exact old.trans (congrArg some eqn.symm)

end CellPacketGeometry.SiteSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryOrderedPins.lean
section

/-! # Complete site-major sparse source frame for the final geometry pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork SiteWords
variable {s C k w q b : ℕ} {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I]

private noncomputable def withAnchors (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) :
    Frame σ (SiteSort.Input T.atoms.length T.chunkLabels.length T.recordSlots.length q k w T.Fields) :=
  (Crossing.parallelFrame (T.sourcePins up) anchors).select (Sum.map id (fun z => (T.recordSlots.get z.1,z.2)))

/-- The static source frame now includes the additional stable sort by real final
site ID. The source layout, capacity and selection pins are fixed once. -/
noncomputable def Template.orderedPins (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) :
    Frame σ (Schema.Pins T.atoms.length T.chunkLabels.length k w T.Fields) :=
  (SiteSort.frame (T.recordRoom baseOwner) fit ⟨s,pad⟩).subst (withAnchors T up anchors)

/-- Incremental cost beyond the live source pins and the actual site-anchor frame. -/
theorem Template.orderedPins_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) :
    (T.orderedPins up anchors baseOwner fit pad).size ≤ (T.sourcePins up).size+anchors.size+
      2^b*(q+(w+k))+(sortedFrame b q (w+k)).size := by
  have h := SiteSort.frame_size (M := T.chunkLabels.length) (k := k) (w := w) (E := T.Fields)
    (T.recordRoom baseOwner) fit ⟨s,pad⟩
  simp only [Template.orderedPins,Frame.subst_size,withAnchors,Frame.select_size,Crossing.parallelFrame_size]
  omega

/-- Each physical word is now the word of the true final site-major directory.
Only the original public numerical fields, real site ID pins and live cell
labels are needed. The record block may contain repeated equal words. -/
theorem Template.orderedPins_values (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (wide : 2^b ≤ 2^(w+k))
    (x : σ → Bool) (owner : Fin s → Fin C) (anchor : Fin s → Fin s)
    (linked : ∀ i, owner (anchor i) = owner i)
    (real : ∀ i, value (fun j => anchors.eval x (i,j)) = (anchor i).val) :
    let g := up.eval x
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let f := (T.orderedPins up anchors baseOwner fit pad).eval x
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) → C < 2^k →
    (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    (∀ i : Fin T.atoms.length, (G.words[i.val]?).map (fun z => (z.1.val,z.2)) = some (SiteSort.pair f i)) ∧
      ∀ z, f (.inr z) = (T.sourcePins up).eval x (.inr z) := by
  intro g args fields D G f keys keysFit boxes rows fits literals
  let data := (withAnchors T up anchors).eval x
  let pre := D.headers++D.boxRows++D.counts
  let raw := D.recordPieces anchor
  have left (z) : data (.inl z) = (T.sourcePins up).eval x z := by simp [data,withAnchors]
  have right (i : Fin T.recordSlots.length) (j) :
      data (.inr (i,j)) = anchors.eval x (T.recordSlots.get i,j) := by simp [data,withAnchors]
  have trueWord := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2 x owner keys keysFit boxes rows fits literals
  have nums (i : Fin T.atoms.length) :
      (pre++raw.map Prod.snd++D.reportRows)[i.val]?.map (fun z => (z.1.val,z.2)) =
        some (SiteSort.pair (fun z => data (.inl z)) i) := by
    simp only [raw,D.recordPieces_words,pre,SiteSort.pair,left]
    exact trueWord.1 i
  have ids (i : Fin T.recordSlots.length) : (raw[i.val]?).map (fun z => z.1.val) =
      some (value fun j => data (.inr (i,j))) := by
    have key := congrArg (fun ys : List (Fin s) => ys[i.val]?) (T.recordSlots_keys (cells := owner) anchor args fields)
    have bound : i.val < raw.length := (T.recordSlots_length (owner := owner) anchor args fields).symm ▸ i.isLt
    change (raw[i.val]?).map _ = _
    change (T.recordSlots.map anchor)[i.val]? = (raw.map Prod.fst)[i.val]? at key
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,Option.map_some,
      Option.some.injEq] at key
    simp only [List.getElem?_eq_getElem bound,Option.map_some,right,real,List.get_eq_getElem,key]
  obtain ⟨ordered,rest⟩ := SiteSort.splice_values pre D.reportRows raw (T.recordStart_eq owner args fields)
    (T.recordSlots_length anchor args fields) (T.recordRoom baseOwner) fit pad data wide nums ids
  obtain ⟨headers,boxRows,counts,report⟩ := D.regroup_sections anchor rfl linked
  have words : pre++((List.finRange s).flatMap (fun a => raw.filterMap (fun z => if z.1=a then some z.2 else none)))++
      D.reportRows = G.words := by
    rw [D.recordPieces_sorted anchor rfl linked]
    simp only [G,Directory.words,headers,boxRows,counts,report,pre]
  have ef : f = (SiteSort.frame (T.recordRoom baseOwner) fit ⟨s,pad⟩).eval data := by
    funext z
    exact Frame.subst_eval _ _ _ _
  rw [ef]
  refine ⟨?_,fun z => (rest z).trans (left (.inr z))⟩
  intro i
  have read := ordered i
  rw [words] at read
  exact read

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryOrderedRun.lean
section

/-! # Native execution with exact physical site-major record order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C p d b q k w u : ℕ}

/-- Literal gate table with the site sort, the cell sort, and the three-word
descriptor sort. It depends only on the public shape and static source frames. -/
noncomputable def Template.orderedGeometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :=
  compile (joint (Schema.source C p d (T.orderedPins up anchors baseOwner cap pad))
    (Schema.expression C d fit dest H (T.reference baseOwner pin))) pins

/-- The total charged geometry, including both true source frames and the
extra sort of the compact chronological record stream. -/
theorem Template.orderedGeometry_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :
    (T.orderedGeometry up anchors baseOwner pin cap pad d fit dest H pins).size ≤
      4*((T.sourcePins up).size+anchors.size+2^b*(q+(w+k))+(sortedFrame b q (w+k)).size+
        2^p*(k+w)+2^d*k+Fintype.card T.Fields*w+1+(sortedFrame p k w).size+(sortedFrame d k w).size+
        1+5*2^d*(100*(w+1)^2)) := by
  have first := T.orderedPins_size up anchors baseOwner cap pad
  have second := Schema.joint_budget (d := d) (T.orderedPins up anchors baseOwner cap pad) fit dest H
    (T.reference baseOwner pin)
  exact (GeometryFrameEncoding.size_le _ pins).trans (Nat.mul_le_mul_left 4 (second.trans (by omega)))

/-- On every genuine input branch, the same native gate table reconstructs the
true site-major records and the ordered physical descriptor buffer of each cell.
All stable tie ordinals, header addresses and reserved supplemental words agree
with the subsequent sparse cell initializer. -/
theorem Template.execute_orderedGeometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (wide : 2^b ≤ 2^(w+k))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d) (H : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : RoutingISA.Bank w) (mem : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) (owner : Fin s → Fin C) (anchor : Fin s → Fin s)
    (linked : ∀ i, owner (anchor i) = owner i) :
    let t := T.orderedGeometry up anchors baseOwner pin cap pad d fit l.dest H pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let g := up.eval input
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let nEq := ((D.regroup_wordCapacity anchor rfl linked).trans (T.wordCapacity owner args fields)).symm
    let mEq : T.chunkLabels.length = (G.referenceRows pin).length := by
      simpa only [List.length_map] using congrArg List.length
        ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub mem f a L P l base start src t x → g (.inl (.inr (.inr ()))) = true →
    (∀ i, value (fun j => anchors.eval input (i,j)) = (anchor i).val) →
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) →
    (∀ c, (G.cellBoxes c).length < 2^w) → (∀ c, (G.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)), Runs pub mac reconstruct bank mem es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Schema.Buffers G (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((G.referenceRows pin).get i).2)
        (fun i => ((G.referenceRows pin).get i).1) (T.arguments args fields) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ mem bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro t input g args fields D G nEq mEq layout physical valid actual keys boxFit rowFit fits lit
  have rows (c : Fin C) : (D.cellRecords c).length < 2^w := (D.regroup_counts anchor rfl linked c).symm.trans_lt (rowFit c)
  obtain ⟨_,labels,argsOk,ok⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    input owner keys keysFit boxFit rows fits lit
  obtain ⟨words,rest⟩ := T.orderedPins_values up anchors baseOwner cap pad wide input owner anchor linked actual
    keys keysFit boxFit rows fits lit
  let sorted := T.orderedPins up anchors baseOwner cap pad
  have ids (i : Fin T.chunkLabels.length) : value (fun j => sorted.eval input (.inr (.inl (i,j)))) =
      ((G.referenceRows pin).get (i.cast mEq)).1.val := by
    have eqn := congrArg (fun ys : List (Fin C) => ys[i.val]?)
      ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    have bound : i.val < (G.referenceRows pin).length := (i.cast mEq).isLt
    change (T.chunkLabels.map (Sum.elim owner id))[i.val]? = ((G.referenceRows pin).map Prod.fst)[i.val]? at eqn
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,
      Option.map_some,Option.some.injEq] at eqn
    exact (congrArg value (funext fun j => rest (.inl (i,j)))).trans ((labels i).trans (congrArg Fin.val eqn))
  obtain ⟨es,z,mz,π,run,time,buf,unique⟩ := Schema.execute_fixed fit space H (T.reference baseOwner pin)
    sorted pub mac bank mem f a L P l base start src pins x frameFits stripeFits keysFit sourceFit hd
    header one G pin nEq mEq (T.fixedReference_regroup baseOwner owner pin args fields anchor linked) layout physical
    ((rest _).trans (ok.trans valid)) words ids
  have he : (fun e => value fun j => sorted.eval input (.inr (.inr (.inl (e,j))))) = T.arguments args fields :=
    funext fun e => (congrArg value (funext fun j => rest (.inr (.inl (e,j))))).trans (argsOk e)
  exact ⟨es,z,mz,π,run,time,he ▸ buf,unique⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryRate.lean
section

/-! # Public volume and cubic logarithmic factor of the true native geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork

/-- Least power-of-two padding of a possibly empty physical table. -/
theorem pow_clog_le (n : ℕ) : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ j =>
    have smaller : 2^j < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
    rw [pow_succ]
    omega

/-- The sorter costs a cubic factor in a common index and operand width, per
actual padded row. A combined payload may contain two width-sized fields. -/
theorem sort_cubic {a k w W : ℕ} (ha : a≤W) (hk : k≤W) (hw : w≤2*W) :
    (sortedFrame a k w).size ≤ 1+2^a*(500*(W+1)^3) := by
  apply (sortedFrame_size a k w).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (((2*W+W)+1+W)+W^2*(24*((2*W+W)+1+W)+1)+(2*W+W)+W^2*(24*(2*W+W)+1)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]

/-- Same cubic factor for the two stable cell-count histograms. -/
theorem histogram_cubic {s C k w W : ℕ} (hb : Nat.clog 2 (s+C) ≤ W) (hk : k≤W) (hw : w≤W) :
    histogramBudget s C k w ≤ 2^(Nat.clog 2 (s+C))*(500*(W+1)^3) := by
  unfold histogramBudget
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ((W+1+W)+((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+16*W+33)+W^2*(24*(W+W)+1)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C k w q u : ℕ}

/-- Total public scalar volume before power-of-two padding. Private one-copy
body bits, multiplicities, and expanded repeated wire occurrences are excluded. -/
def Template.publicVolume (T : Template E I Orig s C) : ℕ :=
  1+s+C+T.atoms.length+T.recordSlots.length+T.chunkLabels.length+Fintype.card T.Fields+
    ∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes

/-- Canonical dimensions of the three native sorts. -/
def Template.publicDepth (T : Template E I Orig s C) := Nat.clog 2 (C+T.atoms.length+C)
/-- Power-of-two row width of the descriptor sort (three words per chunk). -/
def Template.chunkDepth (T : Template E I Orig s C) := Nat.clog 2 (C+3*T.chunkLabels.length+C)
/-- Power-of-two width of the chronological record-field source. -/
def Template.recordDepth (T : Template E I Orig s C) := Nat.clog 2 T.recordSlots.length

omit [Fintype I] in
/-- The exact geometry output arity is linear in the genuine public volume. -/
theorem Template.output_linear (T : Template E I Orig s C) :
    Total T.publicDepth T.chunkDepth ≤ 20*T.publicVolume := by
  have a := pow_clog_le (C+T.atoms.length+C)
  have b := pow_clog_le (C+3*T.chunkLabels.length+C)
  simp only [Total,Template.publicDepth,Template.chunkDepth,Template.publicVolume]
  omega

omit [Fintype E] [Fintype I] in
/-- The least padding dimensions always fit their three genuine public arrays. -/
theorem Template.sort_rooms (T : Template E I Orig s C) :
    C+T.atoms.length+C ≤ 2^T.publicDepth ∧ C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^T.chunkDepth ∧
      T.recordSlots.length ≤ 2^T.recordDepth := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_,Nat.le_pow_clog (by decide) _⟩
  simpa [Schema.coords,List.length_flatMap,Template.chunkDepth,Nat.mul_comm] using
    Nat.le_pow_clog (by decide : 1 < 2) (C+3*T.chunkLabels.length+C)

/-- The site-ordered packet frame before it is joined to the terminal routing
outputs. Keeping its shared Boolean gates here allows the combined geometry to
be lowered into a single native table. -/
noncomputable def Template.orderedFrame (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) : Frame σ (GeometryFrameEncoding.Outputs (Total T.publicDepth T.chunkDepth) w) :=
  joint (Schema.source C T.publicDepth T.chunkDepth (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad))
    (Schema.expression C T.chunkDepth T.sort_rooms.1 dest H (T.reference baseOwner pin))

/-- Shared cubic bound for the actual frame, including the site, descriptor
and cell sorts and both histograms. -/
theorem Template.orderedFrame_cubic (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : T.publicDepth≤W) (wd : T.chunkDepth≤W) (wb : T.recordDepth≤W)
    (wh : Nat.clog 2 (s+C) ≤ W) :
    (T.orderedFrame up anchors baseOwner pin pad dest H).size ≤
      up.size+anchors.size+250000*T.publicVolume*(W+1)^3 := by
  let V := T.publicVolume
  let B := 500*(W+1)^3
  have hv : 1 ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hN : T.atoms.length ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hM : T.chunkLabels.length ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hE : Fintype.card T.Fields ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hnodes : (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes) ≤ V := by dsimp [V,Template.publicVolume]; omega
  have capP : 2^T.publicDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capD : 2^T.chunkDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capB : 2^T.recordDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capH : 2^(Nat.clog 2 (s+C)) ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have sP := (sort_cubic wp wk (by omega : w≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capP) 1)
  have sD := (sort_cubic wd wk (by omega : w≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capD) 1)
  have sB := (sort_cubic wb wq (by omega : w+k≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capB) 1)
  have sH := (histogram_cubic wh wk ww).trans (Nat.mul_le_mul_right B capH)
  have cubic : 100*(w+1)^2 ≤ B := by dsimp [B]; nlinarith [Nat.mul_le_mul ww ww,Nat.zero_le (W^3)]
  have width : q+(w+k) ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have kw : k+w≤B := by omega
  have kc : k≤B := by omega
  have wc : w≤B := by omega
  have hb : 1 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)]
  have mass : 1 ≤ V*B := Nat.mul_le_mul hv hb
  have live := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.1
  change (T.sourcePins up).size ≤ _ at live
  have hn := Nat.mul_le_mul hnodes cubic
  have nh := Nat.mul_le_mul hN kw
  have md := Nat.mul_le_mul hM kc
  have eh := Nat.mul_le_mul hE wc
  have pb := Nat.mul_le_mul capB width
  have pn := Nat.mul_le_mul capP kw
  have dm := Nat.mul_le_mul capD kc
  have dcost := Nat.mul_le_mul (Nat.mul_le_mul_left 5 capD) cubic
  have dc : 5*2^T.chunkDepth*(100*(w+1)^2) ≤ 50*(V*B) := dcost.trans_eq (by ring)
  have first := T.orderedPins_size up anchors baseOwner T.sort_rooms.2.2 pad
  have second := Schema.joint_budget (d := T.chunkDepth) (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad)
    T.sort_rooms.1 dest H (T.reference baseOwner pin)
  have all : (T.orderedFrame up anchors baseOwner pin pad dest H).size ≤ up.size+anchors.size+500*(V*B) := by
    change (joint _ _).size ≤ _
    simp only [Nat.mul_assoc] at sP sD sB sH pb pn dm
    omega
  exact all.trans_eq (by dsimp [V,B]; ring)

/-- The true native table with least possible sort padding costs the two input
frames plus public scalar volume times a cubic logarithmic factor. -/
theorem Template.orderedGeometry_cubic (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : T.publicDepth≤W) (wd : T.chunkDepth≤W) (wb : T.recordDepth≤W)
    (wh : Nat.clog 2 (s+C) ≤ W) :
    (T.orderedGeometry up anchors baseOwner pin T.sort_rooms.2.2 pad T.chunkDepth T.sort_rooms.1 dest H pins).size ≤
      4*(up.size+anchors.size)+1000000*T.publicVolume*(W+1)^3 := by
  have h := T.orderedFrame_cubic up anchors baseOwner pin pad dest H W wk ww wq wp wd wb wh
  have compiled := GeometryFrameEncoding.size_le (T.orderedFrame up anchors baseOwner pin pad dest H) pins
  exact compiled.trans ((Nat.mul_le_mul_left 4 h).trans_eq (by ring))

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryTaskMarkers.lean
section

/-! # The actual two physical task-marker indices in a site-major packet sort -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort VPVNP.VerifierNetwork

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}

/-- The ordered template's second sort contains one start and one stop
marker for every cell, separated by the three physical words per chunk.
Both original indices and their returned positions fit the descriptor bank. -/
theorem Template.descriptorMarkerRanks (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) (x : σ → Bool) (wide : 2^T.chunkDepth ≤ 2^w) (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val) =
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    let padded := 2^T.chunkDepth
    let rank := descriptorBank dest T.publicDepth+padded
    let stops := C+3*T.chunkLabels.length
    (C ≤ stops ∧ stops+C ≤ padded) ∧
      ∀ c < C, mem (rank+c) < padded ∧ mem (rank+(stops+c)) < padded := by
  intro padded rank stops
  obtain ⟨π,inverse⟩ := descriptorInverse_of_output _ _ x dest mem wide output
  have cap := T.sort_rooms.2.1
  rw [Schema.coords_length] at cap
  refine ⟨⟨Nat.le_add_right ..,cap⟩,fun i hi => ?_⟩
  let c : Fin C := ⟨i,hi⟩
  let start := Markers.start T.sort_rooms.2.1 c
  let stop := Markers.stop T.sort_rooms.2.1 c
  have atStart := (inverse start).trans_lt (π.symm start).isLt
  have atStop := (inverse stop).trans_lt (π.symm stop).isLt
  exact ⟨atStart,by simpa only [stop,Markers.stop,Schema.coords_length] using atStop⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryFinalDirectory.lean
section

/-! # Identifying a sorted sparse cell with its actual network directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open Crossing Shortening CellSparse CellSparse.Packet Packing Packing.Inherited RoutingISA.CellPacket

variable {s C : ℕ} {Orig A : Type}

/-- The actual per-cell task constructed from its numeric source ranges,
externals, one-copy tables, and the site-major geometry output. -/
def Directory.placed (G : Directory (Fin s) Orig C) (c : Fin C) (H : ℕ) (slot : Orig → ℕ)
    (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ) (external : List Bool) : Placed Orig :=
  ⟨G.privateWires c,G.cellBoxes c,G.cellRecords c,G.reports c,slot,H,fs,pub,desc,ext,scratch,burst,external⟩

private theorem actual_table (owner : Fin s → Fin C) (c : Fin C) (xs ys : Fin s → List A)
    (cells : ∀ i, owner i = c → xs i = ys i) :
    (owned c owner (List.finRange s)).flatMap xs = BankBoxOrdinal.table (fun i => (owner i).val) ys c.val := by
  rw [BankBoxOrdinal.table_eq_filtered]
  simp only [Fin.val_inj]
  apply List.flatMap_congr
  intro i hi
  exact cells i (of_decide_eq_true (List.mem_filter.mp hi).2)

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- Per-slot identification of the actually emitted tables and anchored record blocks
identifies the entire public/opaque cell directory. Empty geometry slots outside
this cell (in particular the inactive sentinel) impose no constraint. -/
theorem Directory.placed_final (G : Directory (Fin s) Orig C) (c : Fin C) (H : ℕ) (slot : Orig → ℕ)
    (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ) (external : List Bool)
    (ordered : G.sites=List.finRange s)
    (tables : ∀ i, G.owner i=c → (G.boxes i).map (Source.factors fs) =
      FinalCell.slots siteID (fun v => (state v).boxes) i)
    (records : ∀ i, G.owner i=c → G.rows i = FinalCell.slots siteID
      (fun v => (state v).placedRows (CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
        (FinalCell.firstBox siteID (fun z => (G.owner z).val) state v) ++
        FinalCell.binding N cell siteID edgeID portID state v) i) :
    (G.placed c H slot fs pub desc ext scratch burst external).directory =
      FinalCell.directory (fun z => (G.owner z).val) N cell siteID edgeID portID state c.val (G.reports c) := by
  let target := FinalCell.directory (fun z => (G.owner z).val) N cell siteID edgeID portID state c.val (G.reports c)
  have bx : (G.cellBoxes c).map (Source.factors fs) = target.boxes := by
    rw [FinalCell.directory_boxes]
    simp only [Directory.cellBoxes,ordered,List.map_flatMap]
    exact actual_table G.owner c _ _ tables
  have rr : G.cellRecords c = target.records := by
    rw [FinalCell.directory_rows]
    simp only [Directory.cellRecords,ordered]
    exact actual_table G.owner c _ _ records
  change CellSparse.Directory.mk ((G.cellBoxes c).map (Source.factors fs)) (G.cellRecords c) (G.reports c) = target
  rw [bx,rr]
  rfl

end CellPacketGeometry.SiteWords

namespace RoutingISA.CellPacket.Supplement

open CellSparse
variable {Orig : Type}

/-- The actual supplemental call transports directly to the identified physical
network directory, preserving its private bank, external bits, and tail order. -/
theorem final_payload (p : Placed Orig) (D : Directory) (base : ℕ) (l : Layout) (extra : List Record)
    (physical : p.directory=D) :
    (task l p base extra).payload = Packet.input {D with records := D.records++extra} p.privateWires p.external := by
  have rr : p.rows = D.records := congrArg Directory.records physical
  rw [payload_eq,physical,rr]

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryOriginalSlots.lean
section

/-! # Injecting each per-cell original site occurrence into the global source directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse Packet
variable {s C : ℕ} {Orig : Type}

/-- Original entries in global stable site and local box order, retaining the
physical final-cell label of each entry. Public paid boxes contribute no entry. -/
def Directory.originalRows (D : Directory (Fin s) Orig C) : List (Fin C × Orig) :=
  D.sites.flatMap fun i => ((D.boxes i).filterMap Sum.getRight?).map (Prod.mk (D.owner i))

/-- Stable input ordinals of the private entries read by the indicated cell. -/
def Directory.originalOrdinals (D : Directory (Fin s) Orig C) (c : Fin C) :
    List (Fin D.originalRows.length) :=
  (List.finRange D.originalRows.length).filter fun j => decide (D.originalRows[j.val].1 = c)

private theorem filter_map {U V : Type} (p : U → Bool) (f : U → V) (xs : List U) :
    (xs.filter p).map f = xs.filterMap (fun x => if p x then some (f x) else none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

/-- Selecting the real original ordinals recovers the opaque part of the
actual per-cell box table. This includes sites at arbitrary positions in a
mixed public/private geometry roster. -/
theorem Directory.original_select (D : Directory (Fin s) Orig C) (c : Fin C) :
    (D.originalOrdinals c).map (fun j => D.originalRows[j.val].2) =
      (D.cellBoxes c).filterMap Sum.getRight? := by
  let r := D.originalRows
  let extract (ls : List (Fin C × Orig)) := ls.filterMap fun z => if z.1=c then some z.2 else none
  have canon : (D.originalOrdinals c).map (fun j => r[j.val].2) = extract r := by
    have eqn := congrArg extract (List.map_get_finRange r)
    simp only [extract,List.filterMap_map,Function.comp_def,List.get_eq_getElem] at eqn
    change ((List.finRange r.length).filter (fun i => decide (r[i.val].1=c))).map (fun j => r[j.val].2) =
      r.filterMap (fun z => if z.1=c then some z.2 else none)
    simpa only [filter_map,decide_eq_true_eq] using eqn
  rw [canon]
  unfold r Directory.originalRows Directory.cellBoxes
  generalize D.sites=xs
  induction xs with
  | nil => simp [extract,owned]
  | cons i xs ih =>
    by_cases live : D.owner i=c <;> simp [extract,owned,live,List.filterMap_map] at ih ⊢ <;> exact ih

/-- The actual globally stable ordinal of the cell-local opaque box occurrence. -/
def Directory.originalIndex (D : Directory (Fin s) Orig C)
    (z : Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) : Fin D.originalRows.length :=
  let len : ((D.cellBoxes z.1).filterMap Sum.getRight?).length = (D.originalOrdinals z.1).length := by
    simpa only [List.length_map] using (congrArg List.length (D.original_select z.1)).symm
  (D.originalOrdinals z.1).get (z.2.cast len)

/-- A physically selected original source has both the requested cell owner
and the exact named one-copy box delivered by the private packet ABI. -/
theorem Directory.originalIndex_get (D : Directory (Fin s) Orig C)
    (z : Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) :
    D.originalRows[(D.originalIndex z).val] = (z.1,((D.cellBoxes z.1).filterMap Sum.getRight?).get z.2) := by
  have mem : D.originalIndex z ∈ D.originalOrdinals z.1 := List.get_mem ..
  have own := of_decide_eq_true (List.mem_filter.mp mem).2
  have sz : z.2.val < (D.originalOrdinals z.1).length := by
    have eqn := congrArg List.length (D.original_select z.1)
    simp only [List.length_map] at eqn
    omega
  have hit := List.getElem_of_eq (D.original_select z.1) (by simpa using sz)
  simp only [List.getElem_map] at hit
  exact Prod.ext own hit

/-- All actual cell-local original entries inject into the flat private roster,
without any assumption of distinct numerical payloads or opaque source words. -/
def Directory.originalEmbedding (D : Directory (Fin s) Orig C) :
    (Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) ↪ Fin D.originalRows.length where
  toFun := D.originalIndex
  inj' := by
    rintro ⟨c,i⟩ ⟨d,j⟩ eqn
    have a := D.originalIndex_get ⟨c,i⟩
    have b := D.originalIndex_get ⟨d,j⟩
    have cd : c=d := congrArg Prod.fst (a.symm.trans ((congrArg D.originalRows.get eqn).trans b))
    subst d
    have dup : (D.originalOrdinals c).Nodup := (List.nodup_finRange _).filter _
    have equal := dup.get_inj_iff.mp eqn
    have ij : i=j := Fin.ext (congrArg (fun t : Fin (D.originalOrdinals c).length => t.val) equal)
    subst j
    rfl

/-- Named entry injection into the *actual* input type, when the transmitted
original name roster is a permutation of the physical flat entry indices. -/
def Directory.deliveryEmbedding {entries : ℕ} (D : Directory (Fin s) (Fin entries) C)
    (once : (D.originalRows.map Prod.snd).Nodup) :
    (Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) ↪ Fin entries where
  toFun z := D.originalRows[(D.originalIndex z).val].2
  inj' := by
    intro a b same
    apply D.originalEmbedding.injective
    let eqn := List.length_map (f := Prod.snd) (as := D.originalRows)
    let i := (D.originalIndex a).cast eqn.symm
    let j := (D.originalIndex b).cast eqn.symm
    have ij : (D.originalRows.map Prod.snd).get i = (D.originalRows.map Prod.snd).get j := by
      simpa [i,j,List.get_eq_getElem] using same
    exact Fin.ext (congrArg (fun t : Fin (D.originalRows.map Prod.snd).length => t.val) (once.get_inj_iff.mp ij))

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryTemplate.lean
section

/-! # Fixed geometry slots for the complete frozen history and final binding rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

/-- One anchor for every physical site ID, one spare anchor for all inactive
source slots, then the complete frozen history and the final incidence bindings. -/
abbrev Slot (a : ℕ) (R U : Type) := Fin a ⊕ Option (R ⊕ U)

/-- Public scalar field roles at a physical row piece: final bit and box
offsets followed by the immutable numerically encoded record columns. -/
abbrev Field (cap : ℕ) := Bool ⊕ Fin cap

/-- The global chronological order of public rows, with a separate anchor
slot for every physical private/public box table. -/
def roster (a : ℕ) (S : Schema R B) (L : Schema U V) : List (Slot a R U) :=
  (List.finRange a).map Sum.inl ++ [.inr none] ++ S.rows.map (fun r => .inr (some (.inl r))) ++
    L.rows.map (fun r => .inr (some (.inr r)))

/-- Global ordinal of the real site anchor. -/
def anchorSlot (S : Schema R B) (L : Schema U V) (j : Fin a) : Fin (roster a S L).length :=
  ⟨j.val,by simp [roster]; omega⟩

/-- Real records are grouped ahead of the inactive anchor, which is distinct
from every old or newly introduced network site. -/
def holeSlot (a : ℕ) (S : Schema R B) (L : Schema U V) : Fin (roster a S L).length :=
  ⟨a,by simp [roster]⟩

theorem anchorSlot_get (S : Schema R B) (L : Schema U V) (j : Fin a) :
    (roster a S L).get (anchorSlot S L j) = Sum.inl j := by
  simp [anchorSlot,roster,List.get_eq_getElem,List.append_assoc,List.getElem_append_left]

theorem holeSlot_get (a : ℕ) (S : Schema R B) (L : Schema U V) :
    (roster a S L).get (holeSlot a S L) = Sum.inr none := by
  simp [holeSlot,roster,List.get_eq_getElem,List.append_assoc,List.getElem_append_right]

/-- Active-owner interpretation of the native enable and sparse public owner words. -/
def name (a : ℕ) (x : Pins R B d → Bool) (r : R) : Option (Fin a) :=
  if h : x (.inl (r,.inl ())) ∧ owner x r < a then some ⟨owner x r,h.2⟩ else none

/-- A real index is selected exactly when both native source columns select it. -/
theorem name_eq (x : Pins R B d → Bool) (r : R) (j : Fin a) :
    name a x r = some j ↔ x (.inl (r,.inl ())) = true ∧ owner x r=j.val := by
  unfold name
  split <;> rename_i h
  · simp [h.1,Fin.ext_iff]
  · simp only [reduceCtorEq,false_iff]
    rintro ⟨yes,key⟩
    exact h ⟨yes,key ▸ j.isLt⟩

/-- Destination site of every real history piece; the spare slot carries padding. -/
def siteOf (x : Pins R B d → Bool) (y : Pins U V t → Bool) : Slot a R U → Option (Fin a)
  | .inl i => some i
  | .inr none => none
  | .inr (some (.inl r)) => name a x r
  | .inr (some (.inr u)) => name a y u

/-- Actual final site anchor of a complete public source piece. -/
def anchor (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (i : Fin (roster a S L).length) : Fin (roster a S L).length :=
  (siteOf x y ((roster a S L).get i)).elim (holeSlot a S L) (anchorSlot S L)

/-- Final cell of a public piece, with the one extra skipped cell for holes. -/
def cellOf (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (i : Fin (roster a S L).length) : Fin (C+1) :=
  (siteOf x y ((roster a S L).get i)).elim (Fin.last C) (fun j => (cells j).castSucc)

/-- The actual global cell key agrees with that of its regrouping anchor for
both live and inactive rows. -/
theorem anchored (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (i : Fin (roster a S L).length) :
    cellOf S L x y cells (anchor S L x y i) = cellOf S L x y cells i := by
  unfold anchor cellOf
  cases h : siteOf x y ((roster a S L).get i) with
  | none => simp only [Option.elim_none,holeSlot_get,siteOf]
  | some j => simp only [Option.elim_some,anchorSlot_get,siteOf]

/-- Positional scalar operands of an immutable physical row, inside the
fixed common scalar alphabet of the private initializer. -/
def pin (ts : List Kind) (room : ts.length≤cap) (i : Fin ts.length) : Field cap := .inr (i.castLE room)

/-- Frozen historical records receive both final prefixes. Absolute final wire
bindings read the same finite tagged ABI with their original absolute operands. -/
def format (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ r, (L.tags r).length≤cap) : Slot a R U → List (RecordCode (Field cap))
  | .inl _ | .inr none => []
  | .inr (some (.inl r)) => [(Stored.fromTags (S.tags r) (pin _ (sh r))).placed
      (.field (.inl false)) (.field (.inl true))]
  | .inr (some (.inr u)) => [Stored.fromTags (L.tags u) (pin _ (lh u))]

/-- Actual static template for the joined public geometry stage. Each original
opaque table is placed once, at its site anchor, independently of all row copies. -/
def template (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
    (privateWires : Fin (C+1) → E) (reports : Fin (C+1) → List (List E)) :
    Template E (Field cap) Orig (roster a S L).length (C+1) where
  boxes i := ((roster a S L).get i).elim boxes (fun _ => [])
  format i := format S L sh lh ((roster a S L).get i)
  privateWires := privateWires
  reports := reports

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryFields.lean
section

/-! # Numerical source operands for the cumulative history and final bindings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords
open private portAt routeAt from OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows

variable {a C cap d t : ℕ} {R B U V E Orig I J : Type}

private theorem code_congr (s : Stored.Shape) (f : ℕ → WidthExpr I) (g : ℕ → WidthExpr J) (x : I → ℕ) (y : J → ℕ)
    (eqn : ∀ n, (f n).eval x = (g n).eval y) :
    (s.code f).read x = (s.code g).read y := by
  cases s <;> simp [Stored.Shape.code,RecordCode.read,portAt,routeAt,PortCode.read,RouteCode.read,eqn,
    List.map_ofFn,Function.comp_def]

private def readScalar (S : Schema R B) (x : Pins R B d → Bool) (r : R) (j : ℕ) :=
  if h : j<(S.tags r).length then S.scalar x r ⟨j,h⟩ else 0

/-- The stored scalar field, or the shared final anchor offset. Final absolute
binding rows ignore the offset inputs. Inactive anchor operands can be zero. -/
def scalarArgs (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) (row : Slot a R U) : Field cap → ℕ
  | .inl b => (siteOf x y row).elim 0 (if b then box else off)
  | .inr j => match row with
    | .inr (some (.inl r)) => readScalar S x r j.val
    | .inr (some (.inr u)) => readScalar L y u j.val
    | _ => 0

private theorem decoded (S : Schema R B) (x : Pins R B d → Bool) (r : R) (sh : (S.tags r).length≤cap)
    (v : Field cap → ℕ) (vals : ∀ i : Fin (S.tags r).length, v (pin _ sh i) = S.scalar x r i) :
    (Stored.fromTags (S.tags r) (pin _ sh)).read v = S.typed x r := by
  apply code_congr
  intro j
  by_cases h : j<(S.tags r).length <;> simp [Stored.fieldOf,h,WidthExpr.eval,vals]

/-- Direct numeric interpretation of every static slot in the true history
template. It is defined for inactive slots as well as live ones. -/
def rowRecords (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) : Slot a R U → List Record
  | .inl _ | .inr none => []
  | .inr (some (.inl r)) => [((S.typed x r).shift ((name a x r).elim 0 off)).rebaseBox ((name a x r).elim 0 box)]
  | .inr (some (.inr u)) => [L.typed y u]

/-- Every native piece's geometry format has exactly its actual stored values.
All the old arithmetic intermediate operands were eliminated by freezing the row. -/
theorem format_read (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ u, (L.tags u).length≤cap) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) (r : Slot a R U) :
    (format S L sh lh r).map (RecordCode.read (scalarArgs S L x y off box r)) = rowRecords S L x y off box r := by
  rcases r with j | _ | r | u
  · rfl
  · rfl
  · have hr : (Stored.fromTags (S.tags r) (pin _ (sh r))).read
        (scalarArgs S L x y off box (.inr (some (.inl r)))) = S.typed x r :=
      decoded S x r _ _ (fun i => by simp [scalarArgs,pin,readScalar,i.isLt])
    simp only [format,List.map_cons,List.map_nil,RecordCode.placed_read,hr,rowRecords,WidthExpr.eval,scalarArgs,siteOf,
      Bool.false_eq_true,ite_false,ite_true]
  · have hu : (Stored.fromTags (L.tags u) (pin _ (lh u))).read
        (scalarArgs S L x y off box (.inr (some (.inr u)))) = L.typed y u :=
      decoded L y u _ _ (fun i => by simp [scalarArgs,pin,readScalar,i.isLt])
    simp only [format,List.map_cons,List.map_nil,hu,rowRecords]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryAnchors.lean
section

/-! # Site-major order of every genuine historical and final row in the native template -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

private theorem filter_flat {X A : Type*} (xs : List X) (test : X → Bool) (f : X → List A) :
    (xs.filter test).flatMap f = xs.flatMap (fun z => if test z then f z else []) := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases h : test z <;> simp [h,ih]

private theorem filter_single {X A : Type*} (xs : List X) (test : X → Bool) (f : X → A) :
    xs.flatMap (fun z => if test z then [f z] else []) = (xs.filter test).map f := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases h : test z <;> simp [h,ih]

private theorem addr_eq (S : Schema R B) (L : Schema U V) (z : Option (Fin a)) (j : Fin a) :
    z.elim (holeSlot a S L) (anchorSlot S L) = anchorSlot S L j ↔ z=some j := by
  cases z with
  | none =>
    simp only [Option.elim_none,reduceCtorEq,iff_false,Fin.ext_iff,holeSlot,anchorSlot]
    omega
  | some i =>
    simp [anchorSlot,Fin.ext_iff]

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

/-- The branch directory fed by the actual public numeric source columns,
then stably regrouped at the physical site anchors by the native geometry. -/
def directory : SiteWords.Directory (Fin (roster a S L).length) Orig (C+1) :=
  let T := template S L boxes sh lh priv rep
  let words := fun i => scalarArgs S L x y off box ((roster a S L).get i)
  (T.directory (cellOf S L x y cells) args words).regroup (anchor S L x y)

local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

/-- A real site's true historical rows precede all of its final absolute
cable/port bindings, regardless of their physical input rectangle positions. -/
theorem rows_at_anchor (j : Fin a) :
    (G₀).rows (anchorSlot S L j) =
      (S.selected x j.val).map (fun r => ((S.typed x r).shift (off j)).rebaseBox (box j)) ++
        (L.selected y j.val).map (L.typed y) := by
  let feed := fun z : Slot a R U => if siteOf x y z=some j then rowRecords S L x y off box z else []
  have slot (i : Fin (roster a S L).length) :
      (if decide (anchor S L x y i=anchorSlot S L j) then
        (format S L sh lh ((roster a S L).get i)).map
          (RecordCode.read (scalarArgs S L x y off box ((roster a S L).get i))) else []) =
        feed ((roster a S L).get i) := by
    simp [anchor,addr_eq,format_read,feed]
  change ((List.finRange _).filter _).flatMap _ = _
  rw [filter_flat]
  change (List.finRange _).flatMap (fun i => if decide (anchor S L x y i=anchorSlot S L j) then _ else []) = _
  refine (List.flatMap_congr (l := List.finRange (roster a S L).length) (fun i _ => slot i)).trans ?_
  have eqn := congrArg (List.flatMap feed) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at eqn
  rw [eqn]
  have aRows : ((List.finRange a).map Sum.inl).flatMap feed = [] :=
    List.flatMap_eq_nil_iff.mpr (fun z hz => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; simp [feed,rowRecords])
  have hole : feed (.inr none) = [] := by simp [feed,rowRecords]
  have hist (r : R) : feed (.inr (some (.inl r))) =
      if x (.inl (r,.inl ())) && decide (owner x r=j.val) then
        [((S.typed x r).shift (off j)).rebaseBox (box j)] else [] := by
    by_cases h : name a x r=some j
    · obtain ⟨live,atJ⟩ := (name_eq x r j).mp h
      simp [feed,siteOf,h,rowRecords,live,atJ]
    · have skip := (name_eq x r j).not.mp h
      simp [feed,siteOf,h,skip]
  have bind (u : U) : feed (.inr (some (.inr u))) =
      if y (.inl (u,.inl ())) && decide (owner y u=j.val) then [L.typed y u] else [] := by
    simp [feed,siteOf,rowRecords,name_eq]
  simp only [roster,List.flatMap_append,aRows,List.nil_append,List.flatMap_singleton,hole,List.flatMap_map,
     hist,bind,filter_single,Schema.selected]

/-- All true records at a live physical site coincide with the installed
network state and its genuine emitted final incidence bindings. -/
theorem rows_at_image {A : Type} (siteID : A ↪ Fin a) (states : A → Site) (binding : A → List Record)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) states)
    (final : ∀ v, L.atSite y (siteID v).val = (binding v).map marked) (v : A) :
    (G₀).rows (anchorSlot S L (siteID v)) =
      (states v).placedRows (off (siteID v)) (box (siteID v)) ++ binding v := by
  rw [rows_at_anchor]
  have first := S.placed_atSite x (siteID.trans Fin.valEmbedding) states historical v (off (siteID v)) (box (siteID v))
  exact congrArg₂ List.append first (L.typed_section y (siteID v).val _ (final v))

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryOriginalRoster.lean
section

/-! # One original opaque source entry at each genuine retained site host -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords

variable {a C cap d t entries : ℕ} {R B U V E : Type}

/-- An original site receives its immutable one-copy description. All other
anchors contain only public one-copy factor tables in their prescribed order. -/
noncomputable def originalBoxes (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
    (i : Fin a) : List (Source.Box (Fin entries)) :=
  (Function.partialInv entry i).elim ((known i).map Sum.inl) fun j => [.inr j]

/-- Exactly the host in the original transmission schedule has this opaque box. -/
theorem originalBoxes_at (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor)) (j : Fin entries) :
    originalBoxes entry known (entry j) = [.inr j] := by simp [originalBoxes,Function.partialInv_left entry.injective]

/-- Erasing public one-copy factors leaves precisely the inverse host lookup. -/
theorem originalBoxes_private (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor)) (i : Fin a) :
    (originalBoxes entry known i).filterMap Sum.getRight? = (Function.partialInv entry i).toList := by
  cases h : Function.partialInv entry i <;> simp [originalBoxes,h,List.filterMap_map]

variable (S : Schema R B) (L : Schema U V) (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "G₀" => directory S L (originalBoxes entry known) sh lh priv rep args x y cells off box

/-- The full selected box roster in the actual final geometry contains precisely
the original transmission IDs in increasing host order. No birth, retention,
subdivision or final-binding row slot carries an additional private box. -/
theorem original_roster :
    (G₀).originalRows.map Prod.snd = (List.finRange a).filterMap (Function.partialInv entry) := by
  let G := G₀
  let keys (z : Slot a R U) := z.elim (fun i => (Function.partialInv entry i).toList) (fun _ => [])
  have each (i : Fin (roster a S L).length) :
      (((G.boxes i).filterMap Sum.getRight?).map (Prod.mk (G.owner i))).map Prod.snd =
        keys ((roster a S L).get i) := by
    change (((((roster a S L).get i).elim (originalBoxes entry known) (fun _ => [])).filterMap Sum.getRight?).map (Prod.mk (G.owner i))).map Prod.snd = _
    cases h : (roster a S L).get i <;> simp [keys,originalBoxes_private,List.map_map,Function.comp_def]
  change (G.originalRows.map Prod.snd) = _
  rw [Directory.originalRows,List.map_flatMap]
  change (List.finRange (roster a S L).length).flatMap _ = _
  refine (List.flatMap_congr (fun i _ => each i)).trans ?_
  have eqn := congrArg (List.flatMap keys) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at eqn
  rw [eqn]
  simp [roster,List.flatMap_map,keys,List.filterMap_eq_flatMap_toList]

/-- In particular the source of every selected opaque box is an injectively
named entry of the actual distributed original-input directory. -/
theorem original_once : ((G₀).originalRows.map Prod.snd).Nodup := by
  rw [original_roster]
  apply List.Nodup.filterMap _ (List.nodup_finRange a)
  intro i j u left right
  exact ((entry.injective.isPartialInv u i).mp left).symm.trans ((entry.injective.isPartialInv u j).mp right)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryCells.lean
section

/-! # Removing inactive and non-anchor slots from a real cell's grouped source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords


variable {a C cap d t : ℕ} {R B U V E Orig : Type}

private theorem truncate {A : Type*} {n : ℕ} (room : a≤n) (f : Fin n → List A) (g : Fin a → List A)
    (small : ∀ i : Fin a, f (i.castLE room)=g i) (large : ∀ i : Fin n, (a ≤ i.val) → f i=[]) :
    (List.finRange n).flatMap f = (List.finRange a).flatMap g := by
  obtain ⟨tail,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [List.flatMap_def,List.flatMap_def,← List.ofFn_eq_map,← List.ofFn_eq_map,List.ofFn_add,List.flatten_append]
  have head : (fun i : Fin a => f (i.castLE room)) = g := funext small
  have rest : (fun i : Fin tail => f (Fin.natAdd a i)) = fun _ => [] := by
    funext i
    apply large
    simp
  rw [head,rest]
  simp

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem anchor_owner (j : Fin a) : (G₀).owner (anchorSlot S L j) = (cells j).castSucc := by
  change (siteOf x y ((roster a S L).get (anchorSlot S L j))).elim _ _ = _
  rw [anchorSlot_get]
  rfl

private theorem hole_owner : (G₀).owner (holeSlot a S L) = Fin.last C := by
  change (siteOf x y ((roster a S L).get (holeSlot a S L))).elim _ _ = _
  rw [holeSlot_get]
  rfl

private theorem rows_beyond (i : Fin (roster a S L).length) (hi : a < i.val) : (G₀).rows i=[] := by
  change ((List.finRange _).filter _).flatMap _ = _
  have empty : ((List.finRange (roster a S L).length).filter fun z => decide (anchor S L x y z=i))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _ eqn
    have h := congrArg Fin.val (of_decide_eq_true eqn)
    unfold anchor at h
    cases key : siteOf x y ((roster a S L).get z) with
    | none => simp only [key,Option.elim_none,holeSlot] at h; omega
    | some j => simp only [key,Option.elim_some,anchorSlot] at h; omega
  rw [empty,List.flatMap_nil]

/-- At a real cell only anchor rows contribute, in exactly the original
physical site-ID order. All dynamically assigned chronological piece slots
have been emptied by regrouping. -/
theorem cell_rows (c : Fin C) :
    (G₀).cellRecords c.castSucc =
      (owned c cells (List.finRange a)).flatMap (fun j => (G₀).rows (anchorSlot S L j)) := by
  let G := G₀
  change ((List.finRange (roster a S L).length).filter (fun i => decide (G.owner i=c.castSucc))).flatMap G.rows =
    ((List.finRange a).filter (fun i => decide (cells i=c))).flatMap _
  rw [filter_flat,filter_flat]
  have room : a ≤ (roster a S L).length := by simp [roster]
  apply truncate room
  · intro j
    change (if decide (G.owner (anchorSlot S L j)=c.castSucc) then _ else []) = _
    rw [anchor_owner]
    simp only [Fin.castSucc_inj,decide_eq_true_eq]
    rfl
  · intro i hi
    by_cases hole : i.val=a
    · have eqn : i=holeSlot a S L := Fin.ext hole
      rw [eqn,hole_owner]
      have ne : Fin.last C ≠ c.castSucc := by intro h; have h' := congrArg Fin.val h; simp at h'; omega
      simp [ne]
    · have past : a < i.val := by omega
      rw [rows_beyond S L boxes sh lh priv rep args x y cells off box i past]
      simp

/-- Real cells retain exactly the anchor box tables. Opaque original keys and
known paid factors therefore use the same ordinal prefix as the final network. -/
theorem cell_boxes (c : Fin C) :
    (G₀).cellBoxes c.castSucc = (owned c cells (List.finRange a)).flatMap boxes := by
  let G := G₀
  change ((List.finRange (roster a S L).length).filter (fun i => decide (G.owner i=c.castSucc))).flatMap G.boxes = _
  rw [filter_flat]
  let feed (z : Slot a R U) : List (Source.Box Orig) :=
    if (siteOf x y z).elim (Fin.last C) (fun j => (cells j).castSucc) = c.castSucc
    then z.elim boxes (fun _ => []) else []
  change (List.finRange (roster a S L).length).flatMap (fun i => if decide _ then _ else []) = _
  have same (i : Fin (roster a S L).length) :
      (if decide (G.owner i=c.castSucc) then G.boxes i else []) = feed ((roster a S L).get i) := by
    change (if decide _ then _ else []) = if _ then _ else []
    simp only [decide_eq_true_eq]
    rfl
  refine (List.flatMap_congr (fun i _ => same i)).trans ?_
  have he := congrArg (List.flatMap feed) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at he
  rw [he]
  have skip (z : Option (R ⊕ U)) : feed (.inr z) = [] := by simp [feed]
  have take (j : Fin a) : feed (.inl j) = if cells j=c then boxes j else [] := by simp [feed,siteOf]
  simp [roster,List.flatMap_map,skip,take,owned,filter_flat]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryFinal.lean
section

/-! # The real cell's stored history and final incidence rows identify its complete directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening CellSparse Packet Packing Packing.Inherited FrozenTape LiveWords SiteWords
open OAI.Computability.BorderVNP.CellPacketGeometry.SiteWords (actual_table)

variable {a C cap d t : ℕ} {R B U V E Orig A : Type}

private theorem inactive (S : Schema R B) (x : Pins R B d → Bool) (siteID : A ↪ Fin a)
    (allOwners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = (siteID v).val)
    (j : Fin a) (absent : j ∉ Set.range siteID) : S.selected x j.val = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr active
  obtain ⟨live,key⟩ := Bool.and_eq_true_iff.mp active
  obtain ⟨v,hit⟩ := allOwners r hr live
  exact absent ⟨v,Fin.ext (hit.symm.trans (of_decide_eq_true key))⟩

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- The native sparse initializer's site-major directory is exactly the
mathematical network directory on every genuine cell. The two actual frozen
tapes provide all records, including empty blocks on unused sparse IDs. -/
theorem placed_directory (c : Fin C) (H : ℕ) (slot : Orig → ℕ) (fs : Orig → List Factor)
    (pub desc ext scratch burst : ℕ) (external : List Bool)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N cell siteID edgeID portID state))
    (table : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v) :
    ((G₀).placed c.castSucc H slot fs pub desc ext scratch burst external).directory =
      FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val ((G₀).reports c.castSucc) := by
  let G := G₀
  let target := FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val (G.reports c.castSucc)
  have bx : (G.cellBoxes c.castSucc).map (Source.factors fs) = target.boxes := by
    rw [FinalCell.directory_boxes,cell_boxes,List.map_flatMap]
    exact actual_table cells c _ _ fun i _ => table i
  have rs : G.cellRecords c.castSucc = target.records := by
    rw [FinalCell.directory_rows,cell_rows]
    apply actual_table
    intro i _
    cases key : Function.partialInv siteID i with
    | none =>
      have absent : i ∉ Set.range siteID := by
        rintro ⟨v,rfl⟩
        rw [Function.partialInv_left siteID.injective] at key
        contradiction
      rw [rows_at_anchor,inactive S x siteID historical.owners i absent,inactive L y siteID final.owners i absent]
      simp [FinalCell.slots,key]
    | some v =>
      have eqn : siteID v=i := (siteID.injective.isPartialInv v i).mp key
      subst i
      rw [rows_at_image S L boxes sh lh priv rep args x y cells off box siteID state _ historical final.atSite v]
      simp [FinalCell.slots,key,bitBase,boxBase]
  change CellSparse.Directory.mk ((G.cellBoxes c.castSucc).map (Source.factors fs)) (G.cellRecords c.castSucc)
    (G.reports c.castSucc) = target
  rw [bx,rs]
  rfl

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryKeys.lean
section

/-! # Gate-level site requests from the enabled, numerically encoded frozen owner columns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private zero_value from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

variable {a k w d t q : ℕ} {R B U V E σ A : Type}

/-- Physical table for one real final site's cell, bit start, and merged box start. -/
abbrev Column (k w : ℕ) := Fin k ⊕ (Bool × Fin w)

/-- Static pin selections on the actual joined public upstream frame. -/
structure Access (R B U V E σ : Type) (a d t k w : ℕ) where
  /-- The saved numeric records and owner flags of the historical site program. -/
  history : Pins R B d → σ
  /-- The final absolute incidence record bus. -/
  binding : Pins U V t → σ
  /-- The final cell, bit start, and box start of each stable site ID. -/
  table : Fin a → Column k w → σ
  /-- The shared private-size, report-address, and original-site pointer words. -/
  field : E × Fin w → σ
  /-- The validity bit propagated to the packet frame. -/
  valid : σ
  /-- One shared false wire for zero extension and empty field slots. -/
  zero : σ

/-- Copy a narrower big-endian word onto the suffix of a wider bus. -/
def widen {s z : ℕ} (h : s≤z) (f : Fin s → Expr σ) : Fin z → Expr σ :=
  fun j => prepend (fun _ : Fin (z-s) => .const false) f (j.cast (by omega))

theorem widen_value {s z : ℕ} (h : s≤z) (f : Fin s → Expr σ) (x : σ → Bool) :
    wordValue x (widen h f) = wordValue x f := by
  have cast_value {n m : ℕ} (he : n=m) (v : Fin m → Bool) : value (v ∘ Fin.cast he)=value v := by
    cases he; rfl
  have e := prepend_map (StatementCircuit.Expr.eval x) (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ)) f
  have hc := cast_value (show z=s+(z-s) by omega)
    (fun j => (prepend (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ)) f j).eval x)
  exact hc.trans ((congrArg value e).trans (by simp [value_prepend,zero_value,Function.comp_def,StatementCircuit.Expr.eval,wordValue]))

theorem widen_pin_size {s z : ℕ} (h : s≤z) (f : Fin s → σ) (j : Fin z) :
    (widen h (fun i => .input (f i)) j).size = 1 := by
  let e := prepend_map StatementCircuit.Expr.size (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ))
    (fun i : Fin s => .input (f i))
  have he := prepend_map (fun _ : Unit => (1:ℕ)) (fun _ : Fin (z-s) => ()) (fun _ : Fin s => ())
  exact congrFun (e.trans he.symm) (j.cast (by omega))

variable (A₀ : Access R B U V E σ a d t k w) (hd : d≤q) (ht : t≤q) (room : a<2^q)

/-- Disabled row slots use the separate hole anchor. All original numeric owner
bits are forwarded, independently of how many old pieces share their site. -/
noncomputable def request : Slot a R U → Fin q → Expr σ
  | .inl i => fixed ⟨i.val,i.isLt.trans room⟩
  | .inr none => fixed ⟨a,room⟩
  | .inr (some (.inl r)) => fun j => mux (.input (A₀.history (.inl (r,.inl ()))))
      (widen hd (fun b => .input (A₀.history (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)
  | .inr (some (.inr u)) => fun j => mux (.input (A₀.binding (.inl (u,.inl ()))))
      (widen ht (fun b => .input (A₀.binding (.inl (u,.inr b)))) j) (fixed ⟨a,room⟩ j)

theorem request_size (r : Slot a R U) (j : Fin q) : (request A₀ hd ht room r j).size ≤ 8 := by
  rcases r with i | _ | r | u <;> simp [request,mux,StatementCircuit.Expr.size,widen_pin_size,fixed]

private theorem name_value {T X : Type} {d' : ℕ} (f : Pins T X d' → σ) (h : d'≤q)
    (x : σ → Bool) (r : T) (live : x (f (.inl (r,.inl ()))) = true → owner (x ∘ f) r < a) :
    wordValue x (fun j => mux (.input (f (.inl (r,.inl ()))))
      (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)) =
      (name a (x ∘ f) r).elim a Fin.val := by
  by_cases yes : x (f (.inl (r,.inl ()))) = true
  · have bit : (fun j => (mux (.input (f (.inl (r,.inl ()))))
        (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)).eval x) =
        fun j => (widen h (fun b => .input (f (.inl (r,.inr b)))) j).eval x := by
      funext j; simp [mux_eval,StatementCircuit.Expr.eval,yes]
    rw [wordValue,bit,← wordValue,widen_value]
    have hn : name a (x ∘ f) r = some ⟨owner (x ∘ f) r,live yes⟩ := dite_eq_left ⟨yes,live yes⟩
    rw [hn]
    rfl
  · have bit : (fun j => (mux (.input (f (.inl (r,.inl ()))))
        (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)).eval x) =
        fun j => (fixed (σ := σ) ⟨a,room⟩ j).eval x := by
      funext j; simp [mux_eval,StatementCircuit.Expr.eval,yes]
    rw [wordValue,bit,← wordValue,fixed_value]
    simp [name,Function.comp_def,yes]

/-- On all actual roster slots the native address is exactly the real grouping
anchor, including every disabled history/binding row. -/
theorem request_value (S : Schema R B) (L : Schema U V) (x : σ → Bool)
    (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
    (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
    (i : Fin (roster a S L).length) :
    wordValue x (request A₀ hd ht room ((roster a S L).get i)) =
      (anchor S L (x ∘ A₀.history) (x ∘ A₀.binding) i).val := by
  have mem := List.get_mem (roster a S L) i
  unfold anchor
  rcases z : (roster a S L).get i with j | _ | r | u
  · simp [request,siteOf,anchorSlot]
  · simp [request,siteOf,holeSlot]
  · rw [z] at mem
    have rm : r ∈ S.rows := by simpa [roster] using mem
    have key := name_value room A₀.history hd x r (old r rm)
    change _ = ((name a _ _).elim (holeSlot a S L) (anchorSlot S L)).val
    exact key.trans (by cases name a (x ∘ A₀.history) r <;> rfl)
  · rw [z] at mem
    have um : u ∈ L.rows := by simpa [roster] using mem
    have key := name_value room A₀.binding ht x u (last u um)
    change _ = ((name a _ _).elim (holeSlot a S L) (anchorSlot S L)).val
    exact key.trans (by cases name a (x ∘ A₀.binding) u <;> rfl)

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
