-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
import OAI.Computability.BorderVNP.RoutingISATypedBudget
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology
import OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension
import OAI.Computability.BorderVNP.PackedBottomGridBank
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import Mathlib.Data.List.NodupEquivFin
import OAI.Computability.BorderVNP.FragmentRows

-- OAI/Computability/BorderVNP/CellTeamReportCharge.lean
section

/-! # The sizes of the true supplemental cell reports in Section 11

There is one equality record per listed position in a delivered bottom-bundle
description and one padding row. Repetition enters the use-bit bank through
actual original power occurrences. Each count bit already has its own public
address word in the geometry packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Cube.TeamRowClock RoutingISA CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open Packing.BottomReports
open scoped Classical

/-- The exact ordered list of supplemental records produced by the original-bundle
loop. Each successive bundle reads the updated private-use cursor. -/
def bindingRows : List ReportBundle → LocalReportCursor → List Record
  | [],_ => []
  | b::bs,q => b.rows q ++ bindingRows bs (q.advance b)

/-- The native row writer emits nine public words per actual listed position and
six for the one bundle padding row, with no repetition of that row stream. -/
theorem binding_words (bs : List ReportBundle) (q : LocalReportCursor) :
    ((bindingRows bs q).flatMap record).length = (bs.map fun b => 9*b.positions.length+6).sum := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    rw [bindingRows,List.flatMap_append,List.length_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
    rfl

/-- Reading a genuine sidecar controls its marked position count even if a bundle
has zero expanded copies. -/
theorem ReportBundle.Input.marked_le {w desc p : ℕ} {l : ReportLayout} {b : ReportBundle}
    {q : LocalReportCursor} {m : ℕ → ℕ} (data : b.Input (w:=w) l q p desc m) :
    b.positions.length ≤ desc := by
  have room := data.descriptionRoom
  rw [TallySidecar.bits_length] at room
  by_cases h : l.fieldWidth = 0
  · have f := data.values b.positions.length (by simp [TallySidecar.fields])
    rw [h] at f
    omega
  · have hc := Nat.le_mul_of_pos_left (1+3*b.positions.length) (show 0 < l.fieldWidth by omega)
    omega

/-- The supplemental word count can be charged to the original delivered string
once per bottom bundle. The bound also covers an empty marked-position list. -/
theorem binding_words_le {w desc : ℕ} (l : ReportLayout) (bs : List ReportBundle)
    (q : LocalReportCursor) (p : ℕ) (m : ℕ → ℕ) (input : bundleInputs w l desc bs q p m) :
    ((bindingRows bs q).flatMap record).length ≤ 9*(desc+1)*bs.length := by
  rw [binding_words]
  induction bs generalizing q p m with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨h,rest⟩ := input
    have bound := h.marked_le
    have tail := ih _ _ _ rest
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.mul_succ (9*(desc+1))]
    exact Nat.add_le_add (by omega : 9*b.positions.length+6 ≤ 9*(desc+1)) tail |>.trans_eq (Nat.add_comm ..)

/-- The genuine one-copy count vectors' digit addresses are already public
words in the cell packet, independently of its other records and hidden boxes. -/
theorem count_digits_le_public {Site : Type} (p : Placed Site) :
    (p.reports.map List.length).sum ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have bound (rs : List (List ℕ)) : (rs.map List.length).sum ≤ (fieldList vector rs).length := by
    induction rs with
    | nil => simp [fieldList]
    | cons r rs ih =>
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,vector,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have h := bound p.reports
  simp only [Placed.parts,plan,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,Part.publicBuffer,
    List.length_append,List.length_cons,List.length_nil,List.append_nil]
  omega

/-- True report-use bits of a group of bundles, indexed by their physical bundle
ordinal and the position/copy ordinal consumed by its native writer. -/
abbrev UsePositions (bs : List ReportBundle) := (j : Fin bs.length) × Fin bs[j.val].useCount

/-- Counting these actual occurrence indices gives exactly the allocated use-bit width. -/
theorem use_card (bs : List ReportBundle) :
    Fintype.card (UsePositions bs) = (bs.map ReportBundle.useCount).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,←List.sum_ofFn]
  rw [List.ofFn_getElem_eq_map bs ReportBundle.useCount]

/-- A distinct original power slot pays each checked per-copy use bit. This
bound includes all batches, parameters and binary places in their original order. -/
theorem owned_use_le {C T H B : ℕ} (owner : Fin C → ℕ) (team : ℕ) (bs : Fin C → List ReportBundle)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (bs c.val)) ↪
      Diagonal.CellEntries.PowerSlot (Fin T) (Fin H) B) :
    assignedSum owner team (fun c => ((bs c).map ReportBundle.useCount).sum) ≤ T*(H*B) := by
  have card := Fintype.card_le_of_injective original original.injective
  rw [Fintype.card_sigma] at card
  simp only [use_card,Diagonal.CellEntries.PowerSlot,Fintype.card_prod,Fintype.card_fin] at card
  change ∑ c : Fin C, (if owner c=team then ((bs c).map ReportBundle.useCount).sum else 0) ≤ _
  rw [←Finset.sum_filter,Finset.sum_subtype (p:=fun c => owner c=team) _ (fun _ => by simp) _]
  exact card

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTeamGeometryCharge.lean
section

/-! # Public words, delivered sites and supplemental bindings of a team

The public words and the reserved descriptors are disjoint sections of the
true sparse geometry arrays. Delivered one-copy strings and bottom bundles
are indexed by their actual source ordinals. The additional count vectors
charge their existing public address words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry Cube.TeamRowClock DiagonalTallyCellReports
open scoped Classical

/-- Restriction of an actual group load to the team's selected cells. -/
theorem assigned_eq_sum {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (f : I → ℕ) :
    assignedSum owner team f = ∑ i ∈ Finset.univ.filter (fun i => owner i=team), f i := by
  rw [assignedSum,Finset.sum_filter]

/-- Each selected item ordinal occurs once in its declared delivery range. -/
theorem delivered_ordinals {C A : Type*} [Fintype C] [Fintype A]
    (owner : C → ℕ) (team desc : ℕ) (num : C → ℕ) (recv : A → C) (width : A → ℕ)
    (item : ((c : C) × Fin (num c)) ↪ A) (route : ∀ c j, recv (item ⟨c,j⟩)=c)
    (span : ∀ c j, desc ≤ width (item ⟨c,j⟩)) :
    desc*assignedSum owner team num ≤ assignedSum (owner ∘ recv) team width := by
  let I := (c : C) × Fin (num c)
  have h := assignedSum_subitems item (fun x : I => x.1) recv owner team (fun _ => desc) width
    (fun x => route x.1 x.2) (fun x => span x.1 x.2)
  apply le_trans _ h
  rw [assignedSum,assignedSum,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  by_cases own : owner c=team
  · simp [own,Nat.mul_comm]
  · simp [own]

/-- The word count of the geometry packet pays for both of the physical sorts,
including the bit-width cost of examining a public word in a cell initializer. -/
theorem geometry_words_le_ticks (p d k u b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    (w+1)*(2^p+2^d) ≤ GeometryAdviceRate.ticks k u (Total p d) b w := by
  let o := Total p d
  have oSize : o = 2*(2^p+2^d) := by dsimp [o,Total]; ring
  have oBits : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have words : o ≤ GeometryAdviceRate.packetWords k u o b := by unfold GeometryAdviceRate.packetWords; omega
  have copies : 1 ≤ GeometryAdvice.copyStripeBit.slots+1 := by omega
  have stripe := Nat.mul_le_mul (Nat.mul_le_mul_right w words) copies
  have base : (w+1)*(2^p+2^d) ≤ (o*w)*1 := by
    rw [oSize,mul_one]
    have c : 2^p+2^d ≤ (2^p+2^d)*w := Nat.le_mul_of_pos_right _ hw
    nlinarith only [c]
  apply base.trans (stripe.trans ?_)
  unfold GeometryAdviceRate.ticks
  change _ ≤ GeometryAdvice.beginStripe.slots + GeometryAdviceRate.packetWords k u o b*w*(GeometryAdvice.copyStripeBit.slots+1)+1+
    GeometryAdvicePrepare.stageTicks u k (GeometryAdviceRate.packetWords k u o b) w+GeometryOutput.ticks o b
  omega

/-- Agreement of the real per-cell public fields with their shared live geometry
sections. The four fields come from the frozen merged site streams. -/
structure SourceShape {Site S : Type} {C : ℕ} (p : Fin C → Placed Site) (D : SiteWords.Directory S Site C) : Prop where
  privateWires : ∀ c, (p c).privateWires=D.privateWires c
  boxes : ∀ c, (p c).boxes=D.cellBoxes c
  records : ∀ c, (p c).rows=D.cellRecords c
  reports : ∀ c, (p c).reports=D.reports c

/-- The public sort pays the full word count, and the descriptor sort pays
the box count of each cell. These counts allow a stable reorder of public
records within a cell, as performed by the frozen history emitter. -/
structure SourceFootprint {Site J : Type} {C : ℕ} (p : Fin C → Placed Site) (D : SiteWords.Directory J Site C) : Prop where
  /-- Total number of actual published source packet words. -/
  publicWords : (∑ c, ((p c).parts.flatMap Part.publicBuffer).length)=D.words.length
  /-- Actual one-copy box count at each original cell. -/
  boxes : ∀ c, (p c).boxes.length=(D.cellBoxes c).length

/-- Pointwise typed source replay supplies the public footprint immediately. -/
theorem SourceShape.footprint {Site J : Type} {C : ℕ} {p : Fin C → Placed Site} {D : SiteWords.Directory J Site C}
    (source : SourceShape p D) : SourceFootprint p D :=
  ⟨by simpa only [Placed.parts,source.privateWires,source.boxes,source.records,source.reports] using D.public_sum,
    fun c => congrArg List.length (source.boxes c)⟩

/-- Actual public field counts and all base and spare descriptors of the owned
cell array are bounded by the two geometry sort sizes. -/
theorem geometry_counts_of_footprint {s C p d : ℕ} {E I Site : Type}
    (T : LiveWords.Template E I Site s C) (cell : Fin s → Fin C) (args : E → ℕ) (fields : Fin s → I → ℕ)
    (places : Fin C → Placed Site) (shape : SourceFootprint places (T.directory cell args fields))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d := by
  let selected := Finset.univ.filter fun c => owner c=team
  let D := T.directory cell args fields
  have total := shape.publicWords.trans (T.wordCapacity cell args fields)
  have pub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ selected)
    (fun c _ _ => Nat.zero_le (((places c).parts.flatMap Part.publicBuffer).length))
  have paid := pub.trans_eq total
  have headers := T.descriptors_sum_le cell args fields space selected
  rw [assigned_eq_sum,assigned_eq_sum]
  constructor
  · exact paid.trans (by omega)
  · apply le_trans _ headers
    apply Finset.sum_le_sum
    intro c _
    change (places c).boxes.length+6 ≤ 3*((plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3)
    rw [shape.boxes c]
    change (D.cellBoxes c).length+6 ≤ _
    simp [plan]
    omega


/-- Actual public field counts and all base and spare descriptors of the owned
cell array are bounded by the two geometry sort sizes. -/
theorem geometry_counts {s C p d : ℕ} {E I Site : Type}
    (T : LiveWords.Template E I Site s C) (cell : Fin s → Fin C) (args : E → ℕ) (fields : Fin s → I → ℕ)
    (places : Fin C → Placed Site) (shape : SourceShape places (T.directory cell args fields))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d :=
  geometry_counts_of_footprint T cell args fields places shape.footprint fit space owner team

/-- The physical owner scan stops before the terminal emitter's spare row.
Give this sentinel a different owner to restrict the emitted buffer counts
exactly to the actual cells, including when there are no real cells. -/
theorem real_geometry_counts_of_footprint {s C p d : ℕ} {E I Site : Type} (T : LiveWords.Template E I Site s (C+1))
    (cell : Fin s → Fin (C+1)) (arg : E → ℕ) (fields : Fin s → I → ℕ) (places : ℕ → Placed Site)
    (shape : SourceFootprint (fun c : Fin (C+1) => places c.val) (T.directory cell arg fields))
    (pf : (C+1)+T.atoms.length+(C+1) ≤ 2^p)
    (df : (C+1)+(Schema.coords T.chunkLabels.length).length+(C+1) ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c.val).boxes.length+6) ≤ 2^d := by
  let full : Fin (C+1) → ℕ := Fin.lastCases (team+1) owner
  have eqn (size : ℕ → ℕ) : assignedSum full team (fun c => size c.val) = assignedSum owner team (fun c => size c.val) := by
    unfold assignedSum
    rw [Fin.sum_univ_castSucc]
    simp only [full,Fin.lastCases_castSucc,Fin.val_castSucc,Fin.lastCases_last,Nat.add_one_ne_self,ite_false,add_zero]
  obtain ⟨pub,box⟩ := geometry_counts_of_footprint T cell arg fields (fun c => places c.val) shape pf df full team
  exact ⟨(eqn (fun c => ((places c).parts.flatMap Part.publicBuffer).length)).symm.trans_le pub,
    (eqn (fun c => (places c).boxes.length+6)).symm.trans_le box⟩

/-- Restriction to emitted real cells of an exactly replayed public directory. -/
theorem real_geometry_counts {s C p d : ℕ} {E I Site : Type} (T : LiveWords.Template E I Site s (C+1))
    (cell : Fin s → Fin (C+1)) (arg : E → ℕ) (fields : Fin s → I → ℕ) (places : ℕ → Placed Site)
    (shape : SourceShape (fun c : Fin (C+1) => places c.val) (T.directory cell arg fields))
    (pf : (C+1)+T.atoms.length+(C+1) ≤ 2^p)
    (df : (C+1)+(Schema.coords T.chunkLabels.length).length+(C+1) ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c.val).boxes.length+6) ≤ 2^d :=
  real_geometry_counts_of_footprint T cell arg fields places shape.footprint pf df owner team

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTeamPreparedUnits.lean
section

/-! # Complete sparse input charge for the Section 11 owned cell tasks

The common geometry packet pays for its public words, its box ordinals and all
count addresses. Both original-site tables and per-bundle binding records charge
the delivered source intervals. Extra individual-use bits are indexed by their
original batch, parameter and binary place.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses CellPacket
open DiagonalTallyCellReports CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open scoped Classical

private theorem report_width {l : ReportLayout} {Site : Type} (p : Placed Site)
    (number : p.reports.length=l.gadgets) (widths : ∀ v ∈ p.reports, v.length=l.countWidth) :
    l.gadgets*l.countWidth ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have eq : (p.reports.map List.length).sum = p.reports.length*l.countWidth := by
    rw [List.map_congr_left (g := fun _ => l.countWidth) (fun v h => widths v h)]
    simp
  rw [←number,←eq]
  exact count_digits_le_public p

/-- Account for the genuine public and private parts of a supplemented packet.
The true external input may be either a contiguous field or a compressed stream. -/
theorem prepared_by_width {Site A : Type} [Fintype A] {dim blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration dim g.groups}
    {label : Fin g.cells → Label (dim+1) g.groups} {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (places : Fin g.cells → Placed Site) (p d : ℕ)
    (counts : ∀ owner team, assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d)
    (l : ReportLayout) (r : Fin g.cells → ReportCell l) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c, (places c).reports.length=l.gadgets)
    (digits : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (supply : Fin g.cells → ℕ) (limit : ℕ)
    (exterior : ∀ c, assigned (teams.owners+(label c D.1).val)=team.val →
      (places c).external.length=supply c+(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    assignedSum owner team.val supply ≤ limit →
    (∀ c, owner c=team.val → bundleInputs w l description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    assignedSum owner team.val (fun c => Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description) ≤
      2*(w+1)*(2^p+2^d) + 18*(w+1)*X + 2*X + limit + R*(H*B) := by
  intro owner supplied bundleInput original
  let selected := Finset.univ.filter fun c => owner c=team.val
  let Pwords (c : Fin g.cells) := ((places c).parts.flatMap Part.publicBuffer).length
  let Box (c : Fin g.cells) := (places c).boxes.length+6
  let O (c : Fin g.cells) := ((places c).boxes.filterMap Sum.getRight?).length
  let Fwords (c : Fin g.cells) := ((bindingRows (r c).bundles (cursor c)).flatMap record).length
  let U (c : Fin g.cells) := ((r c).bundles.map ReportBundle.useCount).sum
  let weight (f : Fin g.cells → ℕ) := ∑ c ∈ selected, f c
  have re (f : Fin g.cells → ℕ) : assignedSum owner team.val f = weight f := assigned_eq_sum ..
  obtain ⟨pub,box⟩ := counts owner team.val
  change assignedSum owner team.val Pwords ≤ 2^p at pub
  change assignedSum owner team.val Box ≤ 2^d at box
  rw [re] at pub box
  obtain ⟨del,_⟩ := assigned_input_bounds schedule image team X pass
  change assignedSum (owner ∘ recv) team.val incoming ≤ X at del
  have o := (hidden.ordinal_load O description owner team.val).trans del
  have ob := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team.val).trans del
  rw [re] at o ob
  have Fbound : weight Fwords ≤ 18*X := by
    have each (c : Fin g.cells) (hc : c ∈ selected) :
        Fwords c ≤ 18*description*(r c).bundles.length := by
      have h := binding_words_le l _ _ _ _ (bundleInput c (Finset.mem_filter.mp hc).2)
      exact h.trans (Nat.mul_le_mul_right _ (by omega))
    have h := Finset.sum_le_sum (s:=selected) each
    rw [←Finset.mul_sum,Nat.mul_assoc] at h
    exact h.trans (Nat.mul_le_mul_left 18 ob)
  have metadataCost : (description+1)*weight O ≤ 2*X := by
    have bound := Nat.le_mul_of_pos_left (weight O) positive
    rw [Nat.add_mul,Nat.one_mul]; omega
  rw [re] at supplied
  have uses := owned_use_le owner team.val (fun c => (r c).bundles) original
  change assignedSum owner team.val U ≤ R*(H*B) at uses
  rw [re] at uses
  have countBits : weight (fun _ => l.gadgets*l.countWidth) ≤ weight Pwords :=
    Finset.sum_le_sum (fun c _ => report_width (places c) (rc c) (digits c))
  have eq (c : Fin g.cells) (hc : owner c=team.val) : Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description =
      (w+1)*(Pwords c+Box c+Fwords c) + (description+1)*O c + supply c + l.gadgets*l.countWidth + U c := by
    rw [Supplement.units,Placed.units_plan,exterior c hc,ReportCell.tailWidth]
    dsimp only [Pwords,Box,Fwords,O,U]
    ring
  rw [assigned_eq_sum]
  change (∑ c ∈ selected, _) ≤ _
  rw [Finset.sum_congr rfl (fun c (hc : c ∈ selected) => eq c (Finset.mem_filter.mp hc).2)]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [show l.gadgets*(∑ _ ∈ selected,l.countWidth) = weight (fun _ => l.gadgets*l.countWidth) from Finset.mul_sum ..]
  change (w+1)*(weight Pwords+weight Box+weight Fwords)+(description+1)*weight O+weight supply+
    weight (fun _ => l.gadgets*l.countWidth)+weight U ≤ _
  have geom := Nat.mul_le_mul_left (w+1) (Nat.add_le_add pub box)
  have extra := Nat.mul_le_mul_left (w+1) Fbound
  have pay : weight Pwords ≤ (w+1)*(2^p+2^d) := pub.trans ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
  rw [Nat.mul_add (w+1) _ (weight Fwords)]
  calc
    _ ≤ (w+1)*(2^p+2^d)+(w+1)*(18*X)+2*X+limit+(w+1)*(2^p+2^d)+R*(H*B) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add geom extra) metadataCost) supplied)
        (countBits.trans pay)) uses
    _ = _ := by ring

/-- True source ordinals, geometry sections and group-schedule loads bound the sum
of every native input unit in the owned supplemental tasks. The hypothesis about
power slots is a map on individual marked uses and preserves their multiplicity. -/
theorem prepared_units {Site E I A P : Type} [Fintype A] [Fintype P] {z s dim edges blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration dim g.groups}
    {label : Fin g.cells → Label (dim+1) g.groups} {recv : A → Fin g.cells} {incoming : A → ℕ}
    {bits : P → ℕ} (N : Network z P bits) (cell : N.Site → Fin g.cells) (ord : N.CrossingEdge cell ≃ Fin edges)
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (capacity : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) pair ≤ blocks*(h*b))
    (portDelivery : BitDelivery (cell ∘ N.attach) bits recv incoming)
    (T : LiveWords.Template E I Site s g.cells) (site : Fin s → Fin g.cells) (arg : E → ℕ)
    (fields : Fin s → I → ℕ) (places : Fin g.cells → Placed Site) (shape : SourceShape places (T.directory site arg fields))
    (p d : ℕ) (pf : g.cells+T.atoms.length+g.cells ≤ 2^p)
    (df : g.cells+(Schema.coords T.chunkLabels.length).length+g.cells ≤ 2^d)
    (l : ReportLayout) (r : Fin g.cells → ReportCell l) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c, (places c).reports.length=l.gadgets)
    (digits : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (exterior : ∀ c, (places c).external.length=suppliedSize N cell c+(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    (∀ c, owner c=team.val → bundleInputs w l description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    assignedSum owner team.val (fun c => Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description) ≤
      2*(w+1)*(2^p+2^d) + 18*(w+1)*X + 3*X + 2*(1000000*X/256) + R*(H*B) := by
  intro owner bundleInput original
  have supplied := supplied_le N cell ord schedule image team X pass capacity portDelivery
  have paid := prepared_by_width schedule image team X w description positive pass places p d
    (geometry_counts T site arg fields places shape pf df) l r cursor bundleBase memory rc digits (fun c => suppliedSize N cell c) (2*(1000000*X/256)+X)
    (fun c _ => exterior c) hidden bundles R H B supplied bundleInput original
  dsimp only [owner]
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleSort.lean
section

/-! # Stable sorting of the six public fields of each bottom-bundle header

Start and stop markers bracket each cell's section. Within the section all six words
of each original bundle appear together, in the same order as the original site rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open VPVNP.VerifierNetwork CellPacketGeometry PackedHistogram ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private keyPin valuePin keyPin_value valuePin_value from OAI.Computability.BorderVNP.CellPacketGeometryArrays

/-- Site-major, field-minor word ordinals before grouping by final cell. -/
def coords (N : ℕ) : List (Fin N × Fin 6) :=
  (List.finRange N).flatMap fun i => [(i,0),(i,1),(i,2),(i,3),(i,4),(i,5)]

/-- The source contributes six scalar lanes per bundle. -/
theorem coords_length (N : ℕ) : (coords N).length = 6*N := by
  unfold coords
  have h (xs : List (Fin N)) :
      (xs.flatMap fun i => ([(i,0),(i,1),(i,2),(i,3),(i,4),(i,5)] : List (Fin N × Fin 6))).length =
        6*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  simpa using h (List.finRange N)

/-- Coordinates of one live scalar lane in the padded rectangle. -/
def coord {N : ℕ} (i : Fin (6*N)) : Fin N × Fin 6 :=
  (coords N)[i.val]'(by rw [coords_length]; exact i.isLt)

/-- Numerical field in the exact order consumed by the native writer. -/
def scalar (h : BundleHeader) (f : Fin 6) : ℕ := h.words[f.val]'(by simp [BundleHeader.words])

/-- The compact cell section, in original site order. -/
def selected {C N : ℕ} (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) : List ℕ :=
  ((List.finRange N).filter (fun i => decide (owner i=c))).flatMap (fun i => (header i).words)

/-- The number of scalar words in a cell is six times its number of assigned bundles. -/
theorem selected_length {C N : ℕ} (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) :
    (selected owner header c).length = 6*((List.finRange N).filter (fun i => decide (owner i=c))).length := by
  unfold selected
  generalize (List.finRange N).filter _ = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [BundleHeader.words]; omega

private theorem coords_words {N C : ℕ} (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) :
    ((coords N).filter (fun r => decide (owner r.1=c))).map (fun r => scalar (header r.1) r.2) =
      selected owner header c := by
  unfold coords selected
  generalize List.finRange N = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : owner a = c <;> simp [h,scalar,BundleHeader.words] <;> exact ih

private theorem filter_get {α β : Type*} (xs : List α) (n : ℕ) (hlen : xs.length = n)
    (keep : α → Bool) (v : α → β) :
    (((List.finRange n).filter (fun i => keep (xs[i.val]'(hlen.symm ▸ i.isLt)))).map
      (fun i => v (xs[i.val]'(hlen.symm ▸ i.isLt)))) = (xs.filter keep).map v := by
  subst n
  have h := congrArg (fun ys => (ys.filter keep).map v) (List.map_get_finRange xs)
  simpa only [List.filter_map,List.map_map,Function.comp_def,List.get_eq_getElem] using h

/-- The marker theorem for scalar rows produces whole headers for the indicated cell. -/
theorem inside_words {C N b : ℕ} (fit : C+6*N+C ≤ 2^b) (owner : Fin N → Fin C)
    (header : Fin N → BundleHeader) (c : Fin C) :
    let owners := fun i : Fin (6*N) => owner (coord i).1
    let words := fun i : Fin (6*N) => scalar (header (coord i).1) (coord i).2
    (inside (fun i => Markers.key owners (Markers.row C (6*N) i.val)) (Markers.start fit c) (Markers.stop fit c)).map
      (fun i => Markers.word words (Markers.row C (6*N) i.val)) = selected owner header c := by
  intro owners words
  rw [Markers.inside_words]
  exact (filter_get (coords N) (6*N) (coords_length N) (fun r => decide (owner r.1=c))
    (fun r => scalar (header r.1) r.2)).trans (coords_words owner header c)

/-- Dynamic key bits, six words at each original site row, and the geometry validity bit. -/
abbrev Pins (N k w : ℕ) := (Fin N × (Fin k ⊕ Fin 6 × Fin w)) ⊕ Unit

variable {σ : Type*} [Fintype σ] {C N b k w : ℕ}

private noncomputable def field (C N b k w : ℕ) : Stable.Input b k w ⊕ Unit → Expr (Pins N k w)
  | .inl (i,.inl j) => keyPin (fun (a : Fin (6*N)) q => .inl ((coord a).1,.inl q))
      (Markers.row C (6*N) i.val) j
  | .inl (i,.inr j) => valuePin (fun (a : Fin (6*N)) q => .inl ((coord a).1,.inr ((coord a).2,q)))
      (Markers.row C (6*N) i.val) j
  | .inr _ => .input (.inr ())

/-- Insert the markers and padding before executing the public stable sort. -/
noncomputable def source (C b : ℕ) (up : Frame σ (Pins N k w)) : Frame σ (Stable.Input b k w ⊕ Unit) :=
  up.step (field C N b k w)

/-- Emitting the raw sort input uses at most one gate per bit. -/
theorem source_size (C b : ℕ) (up : Frame σ (Pins N k w)) :
    (source C b up).size ≤ up.size + 2^b*(k+w) + 1 := by
  have h (i : Stable.Input b k w ⊕ Unit) : (field C N b k w i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | u
    · cases hr : Markers.row C (6*N) i.val <;> simp [field,keyPin,hr,StatementCircuit.Expr.size]
    · cases hr : Markers.row C (6*N) i.val <;> simp [field,valuePin,hr,StatementCircuit.Expr.size]
    · rfl
  simpa only [source,Stable.Input,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one,
    Nat.add_assoc] using Frame.step_size_le up (field C N b k w) 1 h

/-- Semantics of the concrete physical pins for every padded input lane. -/
theorem source_values (up : Frame σ (Pins N k w)) (x : σ → Bool) (owner : Fin N → Fin C)
    (header : Fin N → BundleHeader) (fit : C < 2^k)
    (keys : ∀ i, value (fun j => up.eval x (.inl (i,.inl j))) = (owner i).val)
    (values : ∀ i f, value (fun j => up.eval x (.inl (i,.inr (f,j)))) = scalar (header i) f) :
    let raw := fun i => (source C b up).eval x (.inl i)
    Stable.key raw = (fun i => Markers.key (fun z => owner (coord z).1) (Markers.row C (6*N) i.val)) ∧
    Stable.weight raw = (fun i => Markers.word (fun z => scalar (header (coord z).1) (coord z).2)
        (Markers.row C (6*N) i.val)) ∧ (source C b up).eval x (.inr ()) = up.eval x (.inr ()) := by
  intro raw
  refine ⟨funext fun i => ?_, funext fun i => ?_,?_⟩
  · simpa only [Stable.key,raw,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun (a : Fin (6*N)) q => .inl ((coord a).1,.inl q)) (up.eval x)
        (fun z => owner (coord z).1) (fun z => keys _) (Markers.row C (6*N) i.val) fit
  · let wire := fun (a : Fin (6*N)) (q : Fin w) => (Sum.inl ((coord a).1,Sum.inr ((coord a).2,q)) : Pins N k w)
    have h (a) : value (up.eval x ∘ wire a) = scalar (header (coord a).1) (coord a).2 := values _ _
    simpa only [Stable.weight,raw,source,Frame.step_eval,field,wordValue,funext h,wire] using
      valuePin_value wire (up.eval x) (Markers.row C (6*N) i.val)
  · simp [source,field,StatementCircuit.Expr.eval]

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleGroups.lean
section

/-! # Stable per-cell directory of bottom-bundle headers

The source row index identifies a retained bundle even when several bundles
have identical six-word headers. The prefix counts identify each cell's
half-open interval in the compacted directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open BottomReports

variable {N C : ℕ}

/-- Source ordinals in their original order, filtered by final cell. -/
def sourceRows (owner : Fin N → Fin C) (c : ℕ) : List (Fin N) :=
  (List.finRange N).filter fun i => decide ((owner i).val = c)

/-- Typed bundle rows in the same order as the physical stable section. -/
def groups (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : ℕ) : List BundleHeader :=
  (sourceRows owner c).map header

/-- The start ordinal for cell `c`, measured in bundles. -/
def «prefix» (g : ℕ → List BundleHeader) : ℕ → ℕ
  | 0 => 0
  | c+1 => «prefix» g c + (g c).length

@[simp] theorem prefix_zero (g : ℕ → List BundleHeader) : «prefix» g 0 = 0 := rfl

theorem prefix_succ (g : ℕ → List BundleHeader) (c : ℕ) :
    «prefix» g (c+1) = «prefix» g c + (g c).length := rfl

theorem prefix_mono (g : ℕ → List BundleHeader) : Monotone («prefix» g) :=
  monotone_nat_of_le_succ fun c => Nat.le_add_right («prefix» g c) _

@[simp] theorem mem_sourceRows {owner : Fin N → Fin C} {c : ℕ} {j : Fin N} :
    j ∈ sourceRows owner c ↔ (owner j).val = c := by simp [sourceRows]

theorem groups_of_ge (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    {c : ℕ} (hc : C ≤ c) : groups owner header c = [] := by
  have empty : sourceRows owner c = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi =>
    ((mem_sourceRows.mp hi) ▸ (owner i).isLt).not_ge hc
  simp [groups,empty]

/-- Flattening the stable groups covers every source ordinal exactly once. -/
theorem grouped_perm (owner : Fin N → Fin C) :
    ((List.range C).flatMap (sourceRows owner)).Perm (List.finRange N) := by
  have nd : ((List.range C).flatMap (sourceRows owner)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun c _ => (List.nodup_finRange N).filter _, List.nodup_range.imp ?_⟩
    intro c d hne
    exact List.disjoint_left.mpr fun j hc hd => hne ((mem_sourceRows.mp hc).symm.trans (mem_sourceRows.mp hd))
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange N)).mpr
  intro j
  simp only [List.mem_finRange, iff_true, List.mem_flatMap, List.mem_range, mem_sourceRows]
  exact ⟨(owner j).val,(owner j).isLt,rfl⟩

private theorem prefix_length (g : ℕ → List BundleHeader) (c : ℕ) :
    «prefix» g c = ((List.range c).flatMap g).length := by
  induction c with
  | zero => rfl
  | succ c ih => simp [prefix_succ, List.range_succ, ih]

/-- The past ordinal of the last group is the original number of bundles. -/
theorem prefix_groups (owner : Fin N → Fin C) (header : Fin N → BundleHeader) :
    «prefix» (groups owner header) C = N := by
  rw [prefix_length]
  change ((List.range C).flatMap fun c => (sourceRows owner c).map header).length = N
  rw [← List.map_flatMap, List.length_map, (grouped_perm owner).length_eq, List.length_finRange]

/-- Local row lookup in a cell and its inverse on source ordinals. -/
def sourceEquiv (owner : Fin N → Fin C) :
    (Σ c : Fin C, Fin (sourceRows owner c.val).length) ≃ Fin N :=
  (Equiv.sigmaCongrRight fun c =>
    ((List.nodup_finRange N).filter _).getEquiv (sourceRows owner c.val) |>.trans
      (Equiv.subtypeEquivRight fun _ => mem_sourceRows.trans Fin.ext_iff.symm)).trans
    (Equiv.sigmaFiberEquiv owner)

/-- Looking up a local ordinal in the compacted directory reads its original header. -/
theorem groups_get (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C)
    (i : Fin (sourceRows owner c.val).length) :
    (groups owner header c.val)[i.val]'(by simp [groups]) =
      header (sourceEquiv owner ⟨c,i⟩) := List.getElem_map header

/-- Within a cell, the local ordinals strictly preserve source order. -/
theorem source_order (owner : Fin N → Fin C) (c : Fin C) :
    StrictMono (fun i => sourceEquiv owner ⟨c,i⟩) := by
  change StrictMono (sourceRows owner c.val).get
  have h : (List.finRange N).SortedLT := by
    apply StrictMono.sortedLT
    intro i j hij
    simpa using hij
  exact (List.sortedLT_iff_pairwise.mpr (h.pairwise.filter _)).strictMono_get

/-- The six-word scalar payload used by the sort is the serialization of the typed group. -/
theorem selected_fields (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) :
    BundleSort.selected owner header c = (groups owner header c.val).flatMap BundleHeader.words := by
  simp only [BundleSort.selected, groups, sourceRows, List.flatMap_map, Fin.ext_iff]

/-- Six scalar words per compacted bundle, including when the section is empty. -/
theorem fields_length (rows : List BundleHeader) :
    (rows.flatMap BundleHeader.words).length = 6 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp [BundleHeader.words, Nat.mul_succ, ih]

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleSortPhysical.lean
section

/-! # Reading whole bottom-bundle headers from the geometry evaluator's return

The two marker ranks come from the RAM written by the physical geometry program.
Each cell's section contains exactly the six fields of its assigned source rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellPacketGeometry PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding GeometryAdvice RoutingISA.CellPacket
open private geometry_word from OAI.Computability.BorderVNP.CellPacketGeometryArrays

variable {σ : Type*} [Fintype σ] {C N b k w u : ℕ}

/-- The true output section bounds and words, read from physical returned memory. -/
structure SectionSpec (fit : C+6*N+C ≤ 2^b) (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    (mem : ℕ → ℕ) (dest : ℕ) : Prop where
  /-- All inverse rank words are legal addresses inside the returned payload bank. -/
  rankBound : ∀ i : Fin (2^b), mem (dest+(2^b+i.val)) < 2^b
  /-- The two rank words are strictly ordered even when the cell owns no bundles. -/
  markerOrder : ∀ c, mem (dest+(2^b+(Markers.start fit c).val)) < mem (dest+(2^b+(Markers.stop fit c).val))
  /-- Both bounds and all stored words agree with the stable cell subsequence. -/
  cell : ∀ c, let range := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    range.2 = (selected owner header c).length ∧ WordsAt mem range.1 (selected owner header c)

/-- Gate count of the full shared frame, including both forward sorting and restoring
marker addresses to source order. -/
theorem geometry_size_le (C b : ℕ) (up : Frame σ (Pins N k w)) :
    (geometry (source C b up)).size ≤ up.size + 2^b*(k+w) + 1 +
      (1 + 2^b * (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + (w+b) + b^2*(24*(w+b)+1))) :=
  (geometry_size _).le.trans (Nat.add_le_add (source_size C b up) (sortedFrame_size b k w))

/-- Read the same complete sections when the stable sort is one output block of a
larger joint geometry run. The hypothesis concerns only the physical scalar outputs. -/
theorem SectionSpec.of_words (up : Frame σ (Pins N k w)) (x : σ → Bool)
    (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    (rect : C+6*N+C ≤ 2^b) (keysFit : C < 2^k) (positionsFit : 2^b ≤ 2^w)
    (keys : ∀ i, value (fun j => up.eval x (.inl (i,.inl j))) = (owner i).val)
    (payload : ∀ i f, value (fun j => up.eval x (.inl (i,.inr (f,j)))) = scalar (header i) f)
    (mem : ℕ → ℕ) (dest : ℕ)
    (result : ∀ i : Fin (2^b+2^b), mem (dest+i.val) =
      value (fun j => (geometry (source C b up)).eval x (.inl (i,j)))) :
    SectionSpec rect owner header mem dest := by
  let raw := fun i => (source C b up).eval x (.inl i)
  obtain ⟨pk,pv,_⟩ := source_values (b := b) up x owner header keysFit keys payload
  obtain ⟨π,rank,values,positions⟩ := sortedFrame_values raw positionsFit
  have read (p : CellPacketGeometry.Bank b) : mem (dest+(finSumFinEquiv p).val) =
      value (fun j => (sortedFrame b k w).eval raw (p,j)) := by
    rw [result]
    simp only [geometry_word,raw]
  have loc (i : Fin (2^b)) : mem (dest+(2^b+i.val)) = (π.symm i).val :=
    (read (.inr i)).trans (positions i)
  have markerOrder (c : Fin C) : mem (dest+(2^b+(Markers.start rect c).val)) <
      mem (dest+(2^b+(Markers.stop rect c).val)) := by
    rw [loc,loc]
    apply Markers.start_lt_stop rect (fun z => owner (coord z).1) c π
    change Stable.key raw = _ at pk
    simpa only [pk] using rank
  refine ⟨fun i => (loc i).trans_lt (π.symm i).isLt,markerOrder,fun c => ?_⟩
  have same : Stable.key raw (Markers.start rect c) = Stable.key raw (Markers.stop rect c) := by
    change Stable.key raw = _ at pk
    rw [pk]; simp [Markers.key]
  obtain ⟨size,stored⟩ := range_read (Stable.key raw) (Stable.weight raw) mem dest π rank
    (fun i => (read (.inl i)).trans (values i)) loc (Markers.start rect c) (Markers.stop rect c) same
  let range := sectionRange mem dest (Markers.start rect c) (Markers.stop rect c)
  change range.2 = (inside (Stable.key raw) _ _).length at size
  change WordsAt mem range.1 ((inside (Stable.key raw) _ _).map (Stable.weight raw)) at stored
  change Stable.key raw = _ at pk
  change Stable.weight raw = _ at pv
  rw [pk,pv,inside_words rect owner header] at stored
  rw [pk] at size
  have len := congrArg List.length (inside_words rect owner header c)
  simp only [List.length_map] at len
  exact ⟨size.trans len,stored⟩

set_option maxRecDepth 4000 in
/-- The common geometry evaluator writes all stable bottom-bundle header sections and
their true marker addresses, with the usual unique accepted path and tick bound. -/
theorem execute_sections (up : Frame σ (Pins N k w)) (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    (rect : C+6*N+C ≤ 2^b) (keysFit : C < 2^k)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L) (l : GeometryOutput.Layout)
    (base start : ℕ) (src : Fin u → ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) (positionsFit : 2^b ≤ 2^w) :
    let t := compile (geometry (source C b up)) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    up.eval input (.inr ()) = true →
    (∀ i, value (fun j => up.eval input (.inl (i,.inl j))) = (owner i).val) →
    (∀ i f, value (fun j => up.eval input (.inl (i,.inr (f,j)))) = scalar (header i) f) →
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (2^b+2^b) w w ∧
      SectionSpec rect owner header (readings mz) l.dest ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro t input layout physical accepted keys values
  have hv := (source_values (b := b) up input owner header keysFit keys values).2.2
  let g := geometry (source C b up)
  have accept : g.eval input (.inr ()) = true := (geometry_valid ..).trans (hv.trans accepted)
  obtain ⟨es,z,mz,run,ticks,output,unique⟩ :=
    (frame_execute pub mac s m f a L P l base start src g pins x fit space layout physical).2 accept
  refine ⟨es,z,mz,run,ticks,SectionSpec.of_words up input owner header rect keysFit positionsFit keys values
    (readings mz) l.dest (fun i => ?_),unique⟩
  rw [readings,output]
  exact Nat.mod_eq_of_lt (value_lt _)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleDirectoryImage.lean
section

/-! # The marker-free six-word bundle table and the two-word cell ranges -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open BottomReports
open BottomReports.Writer (write write_read write_outside)
open RoutingISA.CellPacket

/-- Six consecutive words per site header in the source order of this cell. -/
def cellWords (g : ℕ → List BundleHeader) (c : ℕ) := (g c).flatMap BundleHeader.words

/-- The true sequence of physical writes up to but excluding cell i. -/
def Layout.image (l : Layout) (g : ℕ → List BundleHeader) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | i+1 =>
    let j := «prefix» g i
    let d := write (l.image g m i) (l.output+6*j) (cellWords g i)
    write d (l.ranges+2*i) [j,«prefix» g (i+1)]

/-- No address outside the two completed output prefixes was changed. -/
theorem Layout.image_outside (l : Layout) (g : ℕ → List BundleHeader) (m : ℕ → ℕ)
    (n j : ℕ) (hr : j < l.ranges ∨ l.ranges+2*n ≤ j)
    (hd : j < l.output ∨ l.output+6*«prefix» g n ≤ j) : l.image g m n j = m j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl : (cellWords g n).length = 6*(g n).length := fields_length _
    simp only [prefix_succ,Nat.mul_add] at hd
    rw [image,write_outside _ _ _ _ (by simp; omega),write_outside _ _ _ _ (by rw [hl]; omega)]
    exact ih (by omega) (by omega)

/-- Address separation for a single word of an entire protected allocation. -/
theorem apart_word {a len b size j : ℕ} (ha : apart a len b size)
    (hb : b ≤ j) (hj : j < b+size) : j < a ∨ a+len ≤ j := by
  rcases ha with h | h <;> omega

/-- Both ranges and every six-word record are contiguous and stable in the actual image. -/
theorem Layout.image_cell (l : Layout) (g : ℕ → List BundleHeader) (m : ℕ → ℕ)
    (total : «prefix» g l.cells = l.bundles)
    (sep : apart l.ranges (2*l.cells) l.output (6*l.bundles)) (n : ℕ) (hn : n ≤ l.cells)
    (c : ℕ) (hc : c < n) :
    WordsAt (l.image g m n) (l.ranges+2*c) [«prefix» g c,«prefix» g (c+1)] ∧
    WordsAt (l.image g m n) (l.output+6*«prefix» g c) (cellWords g c) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have endBound := prefix_mono g hn
    rw [total] at endBound
    have width (i : ℕ) : (cellWords g i).length = 6*(g i).length := fields_length _
    have keepRange (j : ℕ) (hj : j<l.ranges+2*n) (hj' : l.ranges ≤ j) :
        l.image g m (n+1) j = l.image g m n j := by
      rw [image,write_outside _ _ _ _ (.inl hj),write_outside]
      rw [width]
      rcases sep with h | h <;> simp only [prefix_succ] at endBound <;> omega
    have keepData (j : ℕ) (hj : l.output ≤ j) (hj' : j < l.output+6*«prefix» g n) :
        l.image g m (n+1) j = l.image g m n j := by
      rw [image,write_outside _ _ _ _ ?_,write_outside _ _ _ _ (.inl hj')]
      simp only [List.length_cons,List.length_nil]
      rcases sep with h | h <;> simp only [prefix_succ] at endBound <;> omega
    by_cases eqn : c=n
    · subst c
      constructor
      · intro j
        exact write_read _ _ _ j
      · intro j
        rw [image,write_outside]
        · exact write_read _ _ _ j
        · have hj : j.val < 6*(g n).length := j.isLt.trans_eq (width n)
          simp only [List.length_cons,List.length_nil,prefix_succ] at *
          rcases sep with h | h <;> omega
    · have hc' : c < n := by omega
      obtain ⟨hr,hd⟩ := ih (by omega) hc'
      constructor
      · intro j
        have hj : j.val < 2 := j.isLt
        rw [keepRange _ (by omega) (by omega)]
        exact hr j
      · intro j
        have hj : j.val < 6*(g c).length := j.isLt.trans_eq (width c)
        have hb := prefix_mono g (show c+1 ≤ n by omega)
        rw [prefix_succ] at hb
        rw [keepData _ (by omega) (by omega)]
        exact hd j

/-- True sorted interval endpoints, rank bounds, and stable words for each cell. -/
structure Layout.Sections (l : Layout) (g : ℕ → List BundleHeader) (width : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Both marker ranks refer to positions inside the sorted array. -/
  rankBound : ∀ c < l.cells, m (l.rank+c) < width ∧ m (l.stopRank+c) < width
  /-- The open interval contains exactly six scalar words per site in this cell. -/
  extent : ∀ c < l.cells, l.start m c+(cellWords g c).length = l.stop m c
  /-- All scalar words in that interval come from the original assigned sites. -/
  words : ∀ c < l.cells, WordsAt m (l.start m c) (cellWords g c)

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleDirectoryStep.lean
section

/-! # Native execution of one complete cell in the stable bundle directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA RoutingISA.CellPacket
open BottomReports
open BottomReports.Writer (write)
open private controlField from OAI.Computability.BorderVNP.PackedBottomGridBank

/-- All loop controls, current compact ordinals, and the exact accumulated writes. -/
structure Scan (l : Layout) (g : ℕ → List BundleHeader) (m₀ : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  cells : z.reg 31 = l.cells
  payload : z.reg 32 = l.payload
  left : z.reg 33 = l.rank
  right : z.reg 34 = l.stopRank
  ranges : z.reg 35 = l.ranges+2*i
  dest : z.reg 36 = l.output
  six : z.reg 37 = 6
  cell : z.reg 38 = i
  first : z.reg 39 = «prefix» g i
  cursor : z.reg 52 = l.output+6*«prefix» g i
  one : z.reg 63 = 1
  mem : z.mem = l.image g m₀ i

set_option maxRecDepth 4000 in
/-- Setup reads the real published frame and the four pointed-to controls. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (g : ℕ → List BundleHeader) {width : ℕ}
    (loaded : l.loaded (pub 0).val (readings m)) (fit : l.Fits w width) :
    BoundedRun pub mac setup s m setup.slots (Scan l g (readings m) 0) := by
  obtain ⟨hf,hc,hn,hb,hr,ho,hp,hi⟩ := loaded
  have hframe := fit.frameEnd
  have hcontrol := fit.controlEnd
  have hmarkers := fit.markers
  have hbound := fit.rankEnd
  have hw : w ≠ 0 := by rintro rfl; simp at hframe
  let z := NatState.ofWords s m
  have zmem : z.mem = readings m := rfl
  have zero : readings pub 0 = l.frame := hf
  have safe : setup.fixedSafe w (readings pub) z := by
    simp [setup,controlField,readFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOp,addressOpFits,Function.update,zero,zmem,hc,hn,hb,hi,hw]
    omega
  apply (setup.runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change Scan l g (readings m) 0 (setup.fixedEval (readings pub) z)
  constructor <;>
    simp [setup,controlField,readFrame,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      Function.update,zero,zmem,hc,hn,hb,hr,ho,hp,hi,Layout.image,Layout.stopRank,Nat.add_assoc]

/-- Execute the live marker reads, the exact scalar copy, and both ordinal stores. -/
theorem cell_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (g : ℕ → List BundleHeader) (m₀ : ℕ → ℕ)
    {width i : ℕ} (fit : l.Fits w width) (secs : l.Sections g width m₀)
    (total : «prefix» g l.cells = l.bundles) (hi : i < l.cells) (h : Scan l g m₀ i (.ofWords s m)) :
    BoundedRun pub mac cellStep s m (15+5*(cellWords g i).length) (Scan l g m₀ (i+1)) := by
  let lo := l.start m₀ i
  let last := l.stop m₀ i
  let d := l.output+6*«prefix» g i
  let xs := cellWords g i
  let z := NatState.ofWords s m
  have hwidth : xs.length = 6*(g i).length := fields_length _
  have hend : lo+xs.length = last := secs.extent i hi
  have bounds := secs.rankBound i hi
  have hmax := prefix_mono g (show i+1 ≤ l.cells from hi)
  rw [total,prefix_succ] at hmax
  have hmark := fit.markers
  have hrend := fit.rankEnd
  have hpend := fit.payloadEnd
  have hout := fit.outputEnd
  have hrange := fit.rangesEnd
  have rankRead (a : ℕ) (ha : l.rank ≤ a) (hb : a < l.rank+width) : z.mem a = m₀ a := by
    have hr := apart_word fit.rangesRank ha hb
    have hd := apart_word fit.outputRank ha hb
    rw [show z.mem = _ from h.mem]
    exact l.image_outside g m₀ i a (by omega) (by omega)
  have ra : z.mem (l.rank+i) = m₀ (l.rank+i) := rankRead _ (by omega) (by omega)
  have rb : z.mem (l.stopRank+i) = m₀ (l.stopRank+i) := rankRead _ (by unfold Layout.stopRank; omega)
    (by unfold Layout.stopRank; omega)
  have hlast : last < 2^w := by dsimp [last,Layout.stop]; omega
  have hd : d+xs.length < 2^w := by dsimp [d]; omega
  have hleft : z.reg 33 = l.rank := h.left
  have hright : z.reg 34 = l.stopRank := h.right
  have hpay : z.reg 32 = l.payload := h.payload
  have hcell : z.reg 38 = i := h.cell
  have hone : z.reg 63 = 1 := h.one
  have hsafe : openSection.fixedSafe w (readings pub) z := by
    simp [openSection,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,
      addressOpFits,Function.update,hleft,hright,hpay,hcell,hone,ra,rb]
    unfold Layout.stopRank at *; omega
  obtain ⟨a,t,mt,step,ca,he⟩ := openSection.runFixed pub mac s m hsafe
  change NatState.ofWords t mt = openSection.fixedEval (readings pub) z at he
  have tm : readings mt = z.mem := congrArg NatState.mem he
  have regs (j : Reg) (j40 : j ≠ 40) (j41 : j ≠ 41) (j50 : j ≠ 50) (j51 : j ≠ 51) :
      readings t j = z.reg j := by
    exact congrArg Fin.val (step.keepsReg (by simp [openSection,Code.block,Code.keeps,j40,j41,j50,j51]))
  have ts : readings t 50 = lo := by
    change (NatState.ofWords t mt).reg 50 = lo
    simpa [openSection,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,
      lo,Layout.start,hleft,hcell,hpay,hone,ra] using congrFun (congrArg NatState.reg he) 50
  have te : readings t 51 = last := by
    change (NatState.ofWords t mt).reg 51 = last
    simpa [openSection,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,
      last,Layout.stop,hright,hcell,hpay,rb] using congrFun (congrArg NatState.reg he) 51
  have td : readings t 52 = d := (regs 52 (by decide) (by decide) (by decide) (by decide)).trans h.cursor
  have tu : readings t 63 = 1 := (regs 63 (by decide) (by decide) (by decide) (by decide)).trans h.one
  have stored : WordsAt (readings mt) lo xs := by
    intro j
    have ha : l.payload ≤ lo+j.val := by dsimp [lo,Layout.start]; omega
    have hb : lo+j.val < l.payload+width := by have := j.isLt; dsimp [last,Layout.stop] at hend; omega
    have hr := apart_word fit.rangesPayload ha hb
    have hd' := apart_word fit.outputPayload ha hb
    rw [tm,show z.mem = _ from h.mem,l.image_outside _ _ _ _ (by omega) (by omega)]
    exact secs.words i hi j
  have sep : lo+xs.length ≤ d ∨ d+xs.length ≤ lo := by
    have hsep := fit.outputPayload
    dsimp [apart] at hsep
    dsimp [lo,Layout.start,d]
    dsimp [last,lo,Layout.start,Layout.stop] at hend
    omega
  obtain ⟨b,u,mu,copy,cb,_,ud,um⟩ := copy_runs pub mac t mt lo d xs ts (te.trans hend.symm) td tu stored sep hd
  let y := NatState.ofWords u mu
  have ur (r : Reg) (h40 : r ≠ 40) (h41 : r ≠ 41) (h50 : r ≠ 50) (h51 : r ≠ 51)
      (h52 : r ≠ 52) (h53 : r ≠ 53) : y.reg r = z.reg r :=
    (congrArg Fin.val (copy_keeps copy r h50 h52 h53)).trans (regs r h40 h41 h50 h51)
  have u35 : y.reg 35 = l.ranges+2*i := (ur 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ranges
  have u36 : y.reg 36 = l.output := (ur 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.dest
  have u37 : y.reg 37 = 6 := (ur 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.six
  have u38 : y.reg 38 = i := (ur 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.cell
  have u39 : y.reg 39 = «prefix» g i := (ur 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.first
  have u63 : y.reg 63 = 1 := (ur 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.one
  have u52 : y.reg 52 = l.output+6*«prefix» g (i+1) := by
    change (NatState.ofWords u mu).reg 52 = _
    rw [ud,hwidth,prefix_succ,Nat.mul_add]; dsimp [d]; omega
  have mem : y.mem = write (l.image g m₀ i) d xs := um.trans (by rw [tm,show z.mem = _ from h.mem])
  have closeSafe : closeSection.fixedSafe w (readings pub) y := by
    simp [closeSection,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      addressOp,addressOpFits,Function.update,u35,u36,u37,u38,u52,u63]
    omega
  obtain ⟨c,v,mv,close,cc,ve⟩ := closeSection.runFixed pub mac u mu closeSafe
  refine ⟨_,v,mv,step.seq (copy.seq close),?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    change traceCost a ≤ 7 at ca
    change traceCost c ≤ 7 at cc
    change traceCost b ≤ 5*(cellWords g i).length+1 at cb
    omega
  · rw [ve]
    change Scan l g m₀ (i+1) (closeSection.fixedEval (readings pub) y)
    have regKeep (r : Reg) (hr : r.val ≤ 34) : y.reg r = z.reg r :=
      ur r (by rintro rfl; contradiction) (by rintro rfl; contradiction) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction) (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    have regs31 := (regKeep 31 (by decide)).trans h.cells
    have regs32 := (regKeep 32 (by decide)).trans h.payload
    have regs33 := (regKeep 33 (by decide)).trans h.left
    have regs34 := (regKeep 34 (by decide)).trans h.right
    constructor <;>
      simp [closeSection,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
        regs31,regs32,regs33,regs34,u35,u36,u37,u38,u39,u63,u52,Nat.mul_succ,Nat.add_assoc,
        Layout.image,write,mem,d,xs]

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleDirectoryRun.lean
section

/-! # Complete stable six-word bundle publication from the live marker ranks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket
open BottomReports CellPacketGeometry

private theorem loop_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (g : ℕ → List BundleHeader) (m₀ : ℕ → ℕ) {width : ℕ}
    (fit : l.Fits w width) (secs : l.Sections g width m₀) (total : «prefix» g l.cells = l.bundles)
    (i : ℕ) (hi : i ≤ l.cells) (s : RoutingISA.Bank w) (m : Memory w) (h : Scan l g m₀ i (.ofWords s m)) :
    BoundedRun pub mac (.whileLt 38 31 cellStep) s m
      (16*(l.cells-i)+30*(l.bundles-«prefix» g i)+1) (Scan l g m₀ l.cells) := by
  by_cases eqn : i = l.cells
  · subst i
    simp only [total,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    exact ⟨_,s,m,.whileDone (show ¬(s 38).val < (s 31).val by
      change ¬ (NatState.ofWords s m).reg 38 < (NatState.ofWords s m).reg 31
      rw [h.cell,h.cells]; omega),le_rfl,h⟩
  · have lt : i < l.cells := by omega
    obtain ⟨a,t,mt,first,ca,ht⟩ := cell_run pub mac s m l g m₀ fit secs total lt h
    obtain ⟨b,u,mu,tail,cb,hu⟩ := loop_run pub mac l g m₀ fit secs total (i+1) lt t mt ht
    refine ⟨_,u,mu,.whileStep (show (s 38).val < (s 31).val by
      change (NatState.ofWords s m).reg 38 < (NatState.ofWords s m).reg 31
      rwa [h.cell,h.cells]) first tail,?_,hu⟩
    change 1+traceCost (a++b) ≤ _
    rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
    have hmax := prefix_mono g (show i+1 ≤ l.cells from lt)
    rw [total,prefix_succ] at hmax
    rw [prefix_succ] at cb
    have widthWords : (cellWords g i).length = 6*(g i).length := fields_length _
    rw [widthWords] at ca
    omega
termination_by l.cells-i

/-- Running the native producer writes the entire compact table and every cell's
first/past pair in linear time in the actual number of cells and bundles. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : RoutingISA.Bank w) (m : Memory w) (l : Layout) (g : ℕ → List BundleHeader) {width : ℕ}
    (loaded : l.loaded (pub 0).val (readings m)) (fit : l.Fits w width)
    (secs : l.Sections g width (readings m)) (total : «prefix» g l.cells = l.bundles) :
    BoundedRun pub mac program s m (setup.slots+16*l.cells+30*l.bundles+1)
      (fun z => z.mem = l.image g (readings m) l.cells) := by
  have run := (setup_run pub mac s m l g loaded fit).seq (fun t mt ht =>
    loop_run pub mac l g (readings m) fit secs total 0 (Nat.zero_le _) t mt ht)
  exact run.mono (by simp [Nat.add_assoc]) (fun _ h => h.mem)

/-- A marker certificate from the geometry circuit supplies every input to the
compact writer, including strictly ordered marker addresses for empty groups. -/
theorem Layout.sections_of_sort (l : Layout) {b : ℕ} (owner : Fin l.bundles → Fin l.cells)
    (header : Fin l.bundles → BundleHeader) (rect : l.cells+6*l.bundles+l.cells ≤ 2^b)
    (m : ℕ → ℕ) (banks : l.rank = l.payload+2^b)
    (actual : BundleSort.SectionSpec rect owner header m l.payload) :
    l.Sections (groups owner header) (2^b) m := by
  have left (c : Fin l.cells) :
      l.payload+(2^b+(Markers.start rect c).val) = l.rank+c.val := by simp [Markers.start,banks,Nat.add_assoc]
  have right (c : Fin l.cells) :
      l.payload+(2^b+(Markers.stop rect c).val) = l.stopRank+c.val := by
    simp [Layout.stopRank,Markers.stop,banks,Nat.add_assoc]
  have select (c : Fin l.cells) : BundleSort.selected owner header c = cellWords (groups owner header) c.val :=
    selected_fields owner header c
  constructor
  · intro i hi
    let c : Fin l.cells := ⟨i,hi⟩
    exact ⟨left c ▸ actual.rankBound (Markers.start rect c),right c ▸ actual.rankBound (Markers.stop rect c)⟩
  · intro i hi
    let c : Fin l.cells := ⟨i,hi⟩
    have order := actual.markerOrder c
    rw [left,right] at order
    have e := (actual.cell c).1
    simp only [sectionRange,left,right,select] at e
    change l.payload+m (l.rank+c.val)+1+(cellWords (groups owner header) c.val).length =
      l.payload+m (l.stopRank+c.val)
    omega
  · intro i hi
    let c : Fin l.cells := ⟨i,hi⟩
    simpa only [sectionRange,left,select,Layout.start] using (actual.cell c).2

/-- Actual per-cell table with ordinals into the global compact row array, and the
exact original header order inside each cell, for one execution of the native code. -/
theorem publish_sort {w b : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : RoutingISA.Bank w) (m : Memory w) (l : Layout) (owner : Fin l.bundles → Fin l.cells)
    (header : Fin l.bundles → BundleHeader) (rect : l.cells+6*l.bundles+l.cells ≤ 2^b)
    (loaded : l.loaded (pub 0).val (readings m)) (fit : l.Fits w (2^b))
    (banks : l.rank = l.payload+2^b) (sort : BundleSort.SectionSpec rect owner header (readings m) l.payload) :
    let g := groups owner header
    BoundedRun pub mac program s m (setup.slots+16*l.cells+30*l.bundles+1) (fun z =>
      z.mem = l.image g (readings m) l.cells ∧ ∀ c : Fin l.cells,
        WordsAt z.mem (l.ranges+2*c.val) [«prefix» g c.val,«prefix» g (c.val+1)] ∧
        WordsAt z.mem (l.output+6*«prefix» g c.val) (BundleSort.selected owner header c)) := by
  intro g
  have total := prefix_groups owner header
  apply (program_runs pub mac s m l g loaded fit (l.sections_of_sort owner header rect _ banks sort) total).mono le_rfl
  intro z he
  refine ⟨he,fun c => ?_⟩
  rw [he,selected_fields]
  exact l.image_cell g (readings m) total fit.rangesOutput _ le_rfl c.val c.isLt

private theorem header_words_at (m : ℕ → ℕ) (base : ℕ) (hs : List BundleHeader)
    (h : WordsAt m base (hs.flatMap BundleHeader.words)) (i : Fin hs.length) :
    WordsAt m (base+6*i.val) hs[i.val].words := by
  have e : hs.take i.val ++ hs[i.val] :: hs.drop (i.val+1) = hs := by
    rw [←List.drop_eq_getElem_cons i.isLt,List.take_append_drop]
  have he := congrArg (List.flatMap BundleHeader.words) e
  simp only [List.flatMap_append,List.flatMap_cons] at he
  have a : WordsAt m base ((hs.take i.val).flatMap BundleHeader.words ++
      (hs[i.val].words ++ (hs.drop (i.val+1)).flatMap BundleHeader.words)) := he ▸ h
  have result := a.right.left
  rw [fields_length,List.length_take,Nat.min_eq_left i.isLt.le] at result
  exact result

/-- Dereferencing any reached local ordinal recovers the six scalar operands of
its unique original source. The same source equivalence enumerates every retained
bundle across all cells, including when two bundle headers have identical values. -/
theorem Layout.image_header (l : Layout) (owner : Fin l.bundles → Fin l.cells)
    (header : Fin l.bundles → BundleHeader) (m : ℕ → ℕ)
    (sep : apart l.ranges (2*l.cells) l.output (6*l.bundles))
    (c : Fin l.cells) (j : Fin (sourceRows owner c.val).length) :
    let g := groups owner header
    WordsAt (l.image g m l.cells) (l.output+6*(«prefix» g c.val+j.val))
      (header (sourceEquiv owner ⟨c,j⟩)).words := by
  intro g
  have hg := (l.image_cell g m (prefix_groups owner header) sep l.cells le_rfl c.val c.isLt).2
  let i : Fin (g c.val).length := ⟨j.val,by simp [g,groups]⟩
  have row := header_words_at _ _ (g c.val) hg i
  have value : (g c.val)[i.val] = header (sourceEquiv owner ⟨c,j⟩) := groups_get owner header c j
  simpa [value,i,Nat.mul_add,Nat.add_assoc] using row

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryGateBudget.lean
section

/-! # Gate charges of both public sparse word and descriptor sorts

The complete assembler has near-linear cost in the number of live public words,
chunk slots and site records, up to the logarithmic word and sorting widths.
The bounds do not depend on private body lengths, multiplicities or field values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort Packing.Word
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

namespace LiveWords

open private counts scalar prepare emit ownerBit atomBit from OAI.Computability.BorderVNP.CellPacketGeometryArrays

/-- Gate overhead of one batched histogram, including its padding and return sort. -/
def histogramBudget (s C k w : ℕ) :=
  let b := Nat.clog 2 (s+C)
  2^b * ((k+1+w) + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+16*w+33) + b^2*(24*(w+b)+1))

private theorem counts_size {E : Type*} [Fintype E] {s C k w : ℕ} (n : Fin s → ℕ) :
    (counts s C k w E n).size ≤ histogramBudget s C k w := by
  have h := queries_size (layout (Fin s) (Fin C)) (fun j i => (StatementCircuit.Expr.input (.inl (j,i)) : Expr (Input s k w E)))
    (fun j => scalar w (n j)) (fun c => scalar k c.val) 1 le_rfl
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [counts,histogramBudget,Fintype.card_fin,mul_one] using h

/-- The upstream geometry gates run once, both weighted cell counts use sparse
histograms, and all public word and owner pins are emitted with one gate per bit. -/
theorem frame_size {σ E : Type*} [Fintype σ] [Fintype E] {s C k w N M : ℕ}
    (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) :
    (frame up boxes rows data chunk).size ≤ up.size + 2*histogramBudget s C k w +
      N*(k+w) + M*k + Fintype.card E*w + 1 := by
  have hb := counts_size (E := E) (C := C) (k := k) (w := w) boxes
  have hr := counts_size (E := E) (C := C) (k := k) (w := w) rows
  have h (i : Schema.Pins N M k w E) : (emit data chunk i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | ⟨i,j⟩ | ⟨e,j⟩ | u
    · cases h : (data i).1 <;> simp [emit,ownerBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · cases h : (data i).2 <;> simp [emit,atomBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · cases h : chunk i <;> simp [emit,ownerBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · rfl
    · rfl
  have st := Frame.step_size_le (prepare boxes rows C k w E) (emit data chunk) 1 h
  simp only [prepare,Frame.withInput_size,Crossing.parallelFrame_size,Schema.Pins,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one] at st
  simp only [frame,Frame.subst_size]
  exact (Nat.add_le_add_left st _).trans (by omega)

end LiveWords

namespace Schema

open private field keyPin valuePin from OAI.Computability.BorderVNP.CellPacketGeometryArrays

/-- Inserting real markers and padding, expanding owner keys over triples and
retaining the operand bank all cost one gate per emitted input bit. -/
theorem source_size {σ E : Type*} [Fintype σ] [Fintype E] {N M k w : ℕ} (C p d : ℕ)
    (upstream : Frame σ (Pins N M k w E)) :
    (source C p d upstream).size ≤ upstream.size + 2^p*(k+w) + 2^d*k + Fintype.card E*w+1 := by
  have h (i : Columns p d k w E) : (field C N M p d k w E i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | ⟨i,j⟩ | ⟨e,j⟩ | u
    · cases he : Markers.row C N i.val <;> simp [field,keyPin,he,StatementCircuit.Expr.size]
    · cases he : Markers.row C N i.val <;> simp [field,valuePin,he,StatementCircuit.Expr.size]
    · cases he : Markers.row C (coords M).length i.val <;> simp [field,keyPin,he,StatementCircuit.Expr.size]
    · rfl
    · rfl
  have h := Frame.step_size_le upstream (field C N M p d k w E) 1 h
  simp only [Columns,Stable.Input,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    mul_one] at h
  exact h.trans_eq (by omega)

/-- The inclusive span uses a subtraction and an addition. Other descriptor
fields use fewer expression nodes, even for a private box. -/
theorem expression_nodes_le {C N M p : ℕ} {E : Type*} (d : ℕ) (fit : C+N+C ≤ 2^p)
    (dest H : ℕ) (ref : Fin M → Reference N E) (i : Fin (2^d)) :
    (expression C d fit dest H ref i).nodes ≤ 5 := by
  unfold expression
  cases Markers.row C (coords M).length i.val with
  | data z =>
    let r := (coords M)[z.val]
    change ((ref r.1).fields fit dest H r.2).nodes ≤ 5
    rcases r with ⟨t,j⟩
    cases he : ref t <;> fin_cases j <;> norm_num [Reference.fields,publicDescriptor,privateDescriptor,
      addressExpr,extentExpr,WidthExpr.nodes]
  | _ => exact (by decide : 1 ≤ 5)

/-- Full sorter and three-word descriptor arithmetic after the sparse live word
pins. Both Batcher circuits retain the same upstream frame by fanout. -/
theorem joint_budget {σ E : Type*} [Fintype σ] [Fintype E] {C N M k w p d : ℕ}
    (upstream : Frame σ (Pins N M k w E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (ref : Fin M → Reference N E) :
    (joint (source C p d upstream) (expression C d fit dest H ref)).size ≤
      upstream.size + 2^p*(k+w) + 2^d*k + Fintype.card E*w + 1 +
      (sortedFrame p k w).size + (sortedFrame d k w).size + 1 + 5*2^d*(100*(w+1)^2) := by
  have h := joint_size (source C p d upstream) (expression C d fit dest H ref)
  have hs := source_size C p d upstream
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun i _ => expression_nodes_le d fit dest H ref i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  change (∑ i, (expression C d fit dest H ref i).nodes) ≤ 2^d*5 at hn
  rw [Nat.mul_comm (2^d) 5] at hn
  exact h.trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hn))

end Schema
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsState.lean
section

/-! # Register and memory specification for the three sparse input passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Each pass visits its source once, retaining the public order. -/
inductive Pass where
  | cable (side : Bool)
  | data

/-- Instruction sequence for processing one entry of the selected pass. -/
def Pass.step : Pass → Code
  | .cable side => cableStep side
  | .data => dataStep

/-- Register containing the upper bound of the selected traversal. -/
def Pass.boundReg : Pass → Reg
  | .cable _ => 7
  | .data => 9

/-- Number of source entries examined by this pass. -/
def Pass.count (l : Layout) : Pass → ℕ
  | .cable _ => l.host.count
  | .data => l.count

/-- Read a cable row on the selected side or a live data row at the given index. -/
def Pass.row (l : Layout) (m : ℕ → ℕ) : Pass → ℕ → Option Quad
  | .cable side => Diagonal.ExternalSew.Fragments.cable l.host m side
  | .data => l.liveRow m

/-- Stable configuration of the three loops. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7
  | 6 => l.host.cables | 7 => l.host.count | 8 => l.deliveries | 9 => l.count
  | 10 => l.host.relative | 11 => l.host.cells | 12 => l.control | 13 => l.quads
  | 16 => l.supplied | _ => 0

/-- The registers used by the three passes hold their layout-specified initial values. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 13 ∨ j.val = 16 → z.reg j = l.regValue j.val

/-- Each input word used in later iterations retains its original value. -/
def Layout.Frozen (l : Layout) (before m : ℕ → ℕ) : Prop := ∀ a, l.Input a → m a = before a

/-- Exact register and full memory result of emitting an optional quadruple. -/
def StepResult (l : Layout) (m : ℕ → ℕ) (i used : ℕ) (o : Option Quad) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 15 = i+1 ∧ z.reg 14 = used+o.toList.length ∧
    z.mem = Packing.BottomReports.Writer.write m (l.quads+4*used) (o.toList.flatMap Quad.words)

set_option maxHeartbeats 2000000 in
/-- The fixed entry initializes its registers directly from the same memory
whose cable and data words the passes subsequently use. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout)
    (layout : l = Layout.fromFrame (readings pub 0) (readings m)) (fit : l.Fits w (readings m)) :
    BoundedRun pub mac setup r m setup.slots (fun z => l.Ready z ∧ z.reg 14 = 0 ∧ z.mem = readings m) := by
  subst l
  let l := Layout.fromFrame (readings pub 0) (readings m)
  have head : readings pub 0 + 92 < 2^w := fit.head
  have ctl : readings m (readings pub 0+92)+29 < 2^w := fit.control
  have rel : readings m (readings pub 0+87)+2*readings m (readings pub 0+7) < 2^w :=
    (Nat.le_add_right l.supplied l.cells).trans_lt fit.relativeEnd
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z := readFrame_fixedSafe d f _ z w (by omega)
  have hw : w ≠ 0 := by rintro rfl; norm_num at head
  have safe : setup.fixedSafe w (readings pub) (.ofWords r m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,addressOpFits,addressOp,fs,hw]
    omega
  apply (setup.runFixed pub mac r m safe).mono le_rfl
  rintro z rfl
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 13 ∨ j = 16 at hj
    rcases hj with h|rfl
    · interval_cases j <;> simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        readFrame_fixedEval,Layout.regValue,Layout.fromFrame,Cube.HostScatter.Layout.fromFrame,
        NatState.ofWords,addressOp]
    · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval,
        Layout.regValue,Layout.fromFrame,Layout.supplied,Cube.HostScatter.Layout.fromFrame,NatState.ofWords,addressOp]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval,NatState.ofWords]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
