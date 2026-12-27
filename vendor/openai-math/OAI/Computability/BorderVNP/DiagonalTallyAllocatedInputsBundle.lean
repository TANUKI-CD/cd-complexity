-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
import OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
import OAI.Computability.BorderVNP.DiagonalReportOrder
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.CellPacketGeometryMarkers
import OAI.Computability.BorderVNP.PackedBankProfileWidths

-- OAI/Computability/BorderVNP/CellTeamOccurrenceClock.lean
section

/-! # Native report-clock charge from original metadata and checked power slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA CellPacket CellSparse.Packet CellSparse.Packet.Source Cube.TeamRowClock
open scoped Classical

/-- A delivered sidecar pays for decoding its actual header and one-copy positions.
The field width is paid only once per such physical bit. -/
theorem original_decode_le {w description : ℕ} {l : ReportLayout} (bs : List ReportBundle) (q : LocalReportCursor)
    (p : ℕ) (m : ℕ → ℕ) (input : bundleInputs w l description bs q p m) :
    originalFields bs*(l.fieldWidth+1) ≤ 2*(description+1)*bs.length := by
  induction bs generalizing q p m with
  | nil => simp [originalFields]
  | cons b bs ih =>
    have size := input.1.descriptionRoom
    rw [TallySidecar.bits_length] at size
    have width := input.1.marked_le
    have tail := ih _ _ _ input.2
    have head : (1+b.positions.length)*(l.fieldWidth+1) ≤ 2*(description+1) := by
      nlinarith only [size,width,Nat.zero_le (b.positions.length*l.fieldWidth)]
    change (1+b.positions.length+originalFields bs)*(l.fieldWidth+1) ≤ 2*(description+1)*(bs.length+1)
    rw [Nat.add_mul,Nat.mul_succ]
    exact (Nat.add_le_add head tail).trans_eq (Nat.add_comm ..)

/-- This also holds for the complete chronological report input, including every
source's actual intermediate memory after the previous scans. -/
theorem original_team_le {w description : ℕ} {l : ReportLayout} (cs : List (ReportCell l))
    (q : ReportCursor) (p : ℕ) (m : ℕ → ℕ) (input : cellInputs w description cs q p m) :
    teamOriginal cs*(l.fieldWidth+1) ≤ 2*(description+1)*(cs.map (fun c => c.bundles.length)).sum := by
  induction cs generalizing q p m with
  | nil => simp [teamOriginal]
  | cons c cs ih =>
    have head := original_decode_le c.bundles (c.localStart q) _ _ input.1.1.bundles
    have tail := ih _ _ _ input.2
    change (originalFields c.bundles+teamOriginal cs)*(l.fieldWidth+1) ≤ 2*(description+1)*(c.bundles.length+_)
    rw [Nat.add_mul,Nat.mul_add (2*(description+1))]
    exact Nat.add_le_add head tail

/-- The vector length header and every actual count-bit address are public words. -/
theorem count_fields_le_public {Site : Type} (p : Placed Site) :
    p.reports.length+(p.reports.map List.length).sum ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have bound (rs : List (List ℕ)) : rs.length+(rs.map List.length).sum ≤ (fieldList vector rs).length := by
    induction rs with
    | nil => simp [fieldList]
    | cons r rs ih =>
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,vector,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have h := bound p.reports
  simp only [Placed.parts,plan,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,Part.publicBuffer,
    List.length_append,List.length_cons,List.length_nil,List.append_nil]
  omega

/-- The actual compact task order exactly reindexes the assigned global group load. -/
theorem report_sum {C count : ℕ} {α : Type} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (row : Fin C → α) (f : α → ℕ) :
    ((List.ofFn (fun i => row (order i).val)).map f).sum = assignedSum owner team (f ∘ row) := by
  rw [List.map_ofFn,List.sum_ofFn,TypedBatch.assigned_eq_sum,
    Finset.sum_subtype (p:=fun c => owner c=team) _ (fun _ => by simp)]
  exact order.sum_comp (fun c => f (row c.val))

/-- All per-cell count headers and their digits occupy disjoint public words.
This compares the exact owning team's compact cell count to the sorted capacity. -/
theorem count_public_capacity {Site : Type} {C count p : ℕ} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (places : Fin C → Placed Site)
    (number : ∀ c, (places c).reports.length=l.gadgets) (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p) :
    count*(l.gadgets+l.gadgets*l.countWidth) ≤ 2^p := by
  have both (c : Fin C) : l.gadgets+l.gadgets*l.countWidth ≤ ((places c).parts.flatMap Part.publicBuffer).length := by
    have len : ((places c).reports.map List.length).sum = l.gadgets*l.countWidth := by
      rw [List.map_congr_left (g:=fun _ => l.countWidth) (fun x hx => width c x hx)]
      simp [number c]
    have h := count_fields_le_public (places c)
    rwa [number c,len] at h
  let selected := Finset.univ.filter (fun c => owner c=team)
  let cs := List.ofFn (fun i => (order i).val)
  have size : cs.length=count := List.length_ofFn
  have cnt := report_sum owner team order id (fun _ => l.gadgets+l.gadgets*l.countWidth)
  change (cs.map (fun _ => l.gadgets+l.gadgets*l.countWidth)).sum = _ at cnt
  simp [size] at cnt
  rw [TypedBatch.assigned_eq_sum] at pub cnt
  have pay := Finset.sum_le_sum (s:=selected) fun c _ => both c
  exact cnt.trans_le (pay.trans pub)

/-- The ordinary clock for the genuine report-byte guesses and the occurrence
descriptor/bit stores is charged to the sorted public words, the original delivered
source bits and the individually indexed expanded power slots. -/
theorem occurrence_charge {Site A : Type} [Fintype A] {C p count : ℕ}
    (owner : Fin C → ℕ) (team w description X : ℕ) (positive : 1 ≤ description)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (r : Fin C → ReportCell l)
    (recv : A → Fin C) (incoming : A → ℕ) (load : assignedSum (owner ∘ recv) team incoming ≤ X)
    (bundles : BitDelivery (fun j : (c : Fin C) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (places : Fin C → Placed Site)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p)
    (number : ∀ c, (places c).reports.length=l.gadgets) (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (R H B : ℕ) (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) (q : ReportCursor) (base : ℕ) (m : ℕ → ℕ) :
    let cs := List.ofFn (fun i => r (order i).val)
    cellInputs w description cs q base m →
    prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ≤
      54+79*count+105*2^p+516*X+131*(R*(H*B)) := by
  intro cs input
  have size : cs.length=count := List.length_ofFn
  have bound := original_team_le cs q base m input
  have del := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team).trans load
  have eq := report_sum owner team order r (fun c => c.bundles.length)
  change (cs.map (fun c => c.bundles.length)).sum = assignedSum owner team (fun c => (r c).bundles.length) at eq
  rw [←eq] at del
  have one := Nat.le_mul_of_pos_left (cs.map (fun c => c.bundles.length)).sum positive
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at bound
  have orig : teamOriginal cs*(l.fieldWidth+1) ≤ 4*X := by omega
  have use := owned_use_le owner team (fun c => (r c).bundles) original
  have corr := report_sum owner team order r (fun c => weightedCopies c.bundles)
  change teamWeighted cs = _ at corr
  have weighted : teamWeighted cs ≤ R*(H*B) := corr.trans_le use
  have gp := count_public_capacity owner team order l places number width pub
  have e := prepare_sparse_charge cs q
  rw [size] at e
  have paid : (105*l.gadgets+16*(l.gadgets*l.countWidth))*count ≤ 105*(2^p) := by
    apply le_trans _ (Nat.mul_le_mul_left 105 gp)
    calc
      _ ≤ (105*(l.gadgets+l.gadgets*l.countWidth))*count := Nat.mul_le_mul_right count (by omega)
      _ = _ := by ring
  nlinarith only [e,paid,orig,weighted]
end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTeamOperandClock.lean
section

/-! # Exact input size of the true physically emitted tally descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray Cube.TeamRowClock

private theorem bundle_digits (bs : List ReportBundle) (q : ReportCursor) (ext : ℕ) :
    ((bundleOperands bs q ext).map (fun o => o.digits.length)).sum = weightedCopies bs := by
  induction bs generalizing q ext with
  | nil => simp [bundleOperands,weightedCopies]
  | cons b bs ih =>
    simp [bundleOperands,weightedCopies,List.map_ofFn,Function.comp_def,ReportBundle.operand,unaryOperand,ih]

/-- Each actual unary descriptor reads exactly one bit, and each count descriptor
reads its own complete width. This counts the materializer's dereferences. -/
theorem actual_operand_sizes {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cellOperands cs q).length = cs.length*l.gadgets+teamWeighted cs ∧
    ((cellOperands cs q).map (fun o => o.digits.length)).sum = cs.length*(l.gadgets*l.countWidth)+teamWeighted cs := by
  induction cs generalizing q with
  | nil => simp [cellOperands,teamWeighted]
  | cons c cs ih =>
    obtain ⟨rows,digits⟩ := ih (c.after q)
    simp only [cellOperands,List.length_append,ReportCell.operands,List.map_append,List.sum_append,rows,digits,
      List.length_ofFn,bundleOperands_length,bundle_digits,List.map_ofFn,Function.comp_def,Frame.countRow,
      Frame.countDigits,List.length_reverse,ReportCell.countFrame,List.length_cons,teamWeighted,
      List.map_cons,List.sum_cons]
    simp only [List.ofFn_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,Nat.succ_mul]
    unfold teamWeighted at rows digits
    constructor <;> omega

/-- One true physical cube record adds one descriptor and one bit dereference to
the preceding owned-cell data. Relocating its data pointers does not alter these lengths. -/
theorem materialize_charge {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pub powers : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pub)
    (use : teamWeighted cs ≤ powers) :
    let os := cellOperands cs q ++ List.ofFn record
    DiagonalTallyMaterialize.setup.slots+21*os.length+8*(os.map (fun o => o.digits.length)).sum+1 ≤
      DiagonalTallyMaterialize.setup.slots+1+21*pub+29*(powers+vertices) := by
  intro os
  obtain ⟨rows,digits⟩ := actual_operand_sizes cs q
  have one : ((List.ofFn record).map (fun o => o.digits.length)).sum = vertices := by
    simp [List.map_ofFn,Function.comp_def,cube]
  dsimp only [os]
  rw [List.length_append,rows,List.length_ofFn,List.map_append,List.sum_append,digits,one]
  rw [Nat.mul_add] at countFields
  omega

/-- Exact common constants for the ordinary global control and task-row producers.
Both scan the global cell array once. -/
theorem header_task_charge (cells : ℕ) :
    CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
      (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2) ≤ 512*(cells+1) := by
  have a : CellControlRows.setup.slots+1+CellControlRows.finish.slots+TypedTaskBuilder.setup.slots+2 ≤ 512 := by decide
  have b : CellControlRows.body.slots+1+(TypedTaskBuilder.body.slots+1) ≤ 512 := by decide
  have h := Nat.mul_le_mul_left cells b
  rw [Nat.mul_add] at h
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportAllocatedWrites.lean
section

/-! # Persistent report writes in the actual global-cell and post-task allocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

/-- The actual source and output bank assignments and the physical volume ceilings.
The finite global ordinal is shared by the receive bank, counters, width and supplement. -/
structure ReportAllocation (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor) : Prop where
  /-- The receiving banks have one index per physical cell. The later report tables can reserve more rows. -/
  bankCells : banks.cells ≤ pre.bound.cells
  postCells : post.bound.cells=pre.bound.cells
  /-- Public frame, receive banks and earlier source data precede the pre-task scratch. -/
  frameBefore : l.frame+96 ≤ banks.bankStart
  bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start
  /-- Typed call windows fit between the two named partitions. -/
  preBefore : pre.limit ≤ post.start
  /-- Actual pre-task pointers. -/
  headers : l.headers=pre.six
  table : l.bundleTable=pre.bundleTable
  widths : l.tailWidths=pre.tailWidths
  supplement : l.supplement=pre.supplement
  stride : l.supplementStride=pre.bound.supplementStride
  counters : l.counters=pre.counters
  /-- Fixed dimensional controls and actual initial global cursors. -/
  gadgets : l.gadgets=post.bound.gadgets
  countWidth : l.countWidth=post.bound.countWidth
  initial : q=⟨post.packed,post.descriptors,post.refs,0⟩
  /-- One distinct global cell number per genuine owned row. -/
  owned : ∃ ix : Fin cs.length ↪ Fin banks.cells, ∀ i, cs[i].number=(ix i).val
  /-- Receiving-bank base and true original-plus-guessed width of each row. -/
  receiving : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride
  /-- Actual supplemental record words of each owned cell. -/
  supplements : ∀ c∈cs, supplementWords c.bundles ≤ pre.bound.supplementStride
  /-- Total genuine original bundle count, maximum one-copy marks, and expanded weighted copies. -/
  bundleCount : (cs.map fun c => c.bundles.length).sum ≤ post.bound.bundles
  marked : ∀ c∈cs, ∀ b∈c.bundles, b.positions.length ≤ post.bound.marked
  uses : teamWeighted cs ≤ post.bound.uses

/-- Restrict the actual finite global cell order to the team's owned subset. -/
theorem ownedIndex_of_equiv {l : ReportLayout} {cs : List (ReportCell l)} {C : ℕ} {Team : Type*}
    (team : Fin C → Team) (t : Team) (cells : Fin cs.length ≃ {c : Fin C // team c=t})
    (num : ∀ i, cs[i].number=(cells i).val.val) :
    ∃ ix : Fin cs.length ↪ Fin C, ∀ i, cs[i].number=(ix i).val :=
  ⟨cells.toEmbedding.trans (Function.Embedding.subtype _),num⟩

private theorem bundle_packed_le (bs : List ReportBundle) (W : ℕ)
    (h : ∀ b∈bs, b.positions.length ≤ W) : packedWords bs ≤ bs.length*(1+3*W) := by
  induction bs with
  | nil => simp [packedWords]
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have hb := ih tail
    unfold packedWords at hb ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul bs.length]
    omega

theorem teamPacked_le {l : ReportLayout} (cs : List (ReportCell l)) (W : ℕ)
    (h : ∀ c∈cs, ∀ b∈c.bundles, b.positions.length ≤ W) :
    teamPacked cs ≤ (cs.map fun c => c.bundles.length).sum*(1+3*W) := by
  induction cs with
  | nil => simp [teamPacked]
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have hc := bundle_packed_le c.bundles W head
    have ht := ih tail
    unfold teamPacked at ht ⊢
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

theorem ReportAllocation.owned_le (h : ReportAllocation pre post banks l cs q) :
    cs.length ≤ pre.bound.cells := by
  obtain ⟨ix,_⟩ := h.owned
  apply le_trans _ h.bankCells
  simpa using Fintype.card_le_of_injective ix ix.injective

/-- Each actual owned cell has a bank in the physical receive arena. -/
theorem ReportAllocation.bankNumber (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.number < banks.cells := by
  obtain ⟨ix,num⟩ := h.owned
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  exact (num ⟨i,hi⟩) ▸ (ix ⟨i,hi⟩).isLt

theorem ReportAllocation.number_lt (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.number < pre.bound.cells := (h.bankNumber c hc).trans_le h.bankCells

/-- Exact terminal packed, reference and descriptor cursors stay in the three real
reservations, including the separating one-word gaps. -/
theorem ReportAllocation.ends (h : ReportAllocation pre post banks l cs q) :
    let e := cs.foldl (fun a c => c.after a) q
    e.packed<post.refs ∧ e.refs<post.descriptors ∧ e.descriptors<post.fresh := by
  have length : cs.length ≤ post.bound.cells := h.postCells ▸ h.owned_le
  have p := (teamPacked_le cs post.bound.marked h.marked).trans (Nat.mul_le_mul_right _ h.bundleCount)
  have g := Nat.mul_le_mul_right post.bound.gadgets length
  have r := Nat.mul_le_mul_right post.bound.countWidth g
  have u := h.uses
  obtain ⟨ep,er,ed⟩ := cells_fold_fields cs q
  rw [h.gadgets,h.countWidth,← Nat.mul_assoc] at er
  rw [h.gadgets] at ed
  simp only [h.initial] at ep er ed ⊢
  have rp : post.refs=post.packed+post.bound.bundles*(1+3*post.bound.marked)+1 := rfl
  have dr : post.descriptors=post.refs+(post.bound.cells*post.bound.gadgets*post.bound.countWidth+post.bound.uses)+1 := rfl
  have fd : post.fresh=post.descriptors+5*(post.bound.cells*post.bound.gadgets+post.bound.uses+post.bound.vertices)+1 := rfl
  omega

/-- Every indexed destination is below the next global physical bank. -/
theorem ReportAllocation.banksOrdered (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.banksOrdered q.packed := by
  have n := h.number_lt c hc
  have sb := h.supplements c hc
  obtain ⟨base,room⟩ := h.receiving c hc
  have ext := Nat.mul_le_mul_right banks.stride (h.bankNumber c hc)
  have su := Nat.mul_le_mul_right pre.bound.supplementStride n
  rw [Nat.succ_mul] at ext su
  have before := h.bankBefore
  have last : pre.counters+2*pre.bound.cells ≤ pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
      BeforeTasks.merged]
    omega
  have after : post.start ≤ post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have middle := h.preBefore
  simp only [ReportCell.banksOrdered,base,CellBanks.Layout.bank,h.initial,h.widths,h.supplement,h.stride,h.counters]
  change banks.bankStart+c.number*banks.stride+c.supplied+c.tailWidth ≤ pre.start ∧
    pre.start+c.number+1 ≤ pre.start+pre.bound.cells ∧
    pre.supplement+c.number*pre.bound.supplementStride+supplementWords c.bundles ≤
      pre.supplement+pre.bound.cells*pre.bound.supplementStride ∧ pre.counters+2*c.number+2 ≤ post.packed
  omega

private theorem ReportAllocation.separateRows (h : ReportAllocation pre post banks l cs q)
    (c d : ReportCell l) (hc : c∈cs) (hd : d∈cs) (ne : c.number ≠ d.number) : c.banksApart d := by
  obtain ⟨cbase,cr⟩ := h.receiving c hc
  obtain ⟨dbase,dr⟩ := h.receiving d hd
  have csup := h.supplements c hc
  have dsup := h.supplements d hd
  simp only [ReportCell.banksApart,cbase,dbase,CellBanks.Layout.bank,h.stride]
  rcases lt_or_gt_of_ne ne with hn|hn
  all_goals
    have hr := Nat.mul_le_mul_right banks.stride hn
    have hs := Nat.mul_le_mul_right pre.bound.supplementStride hn
    rw [Nat.succ_mul] at hr hs
    omega

/-- Physical stores for every true owned cell start at or above the receiving arena. -/
theorem ReportAllocation.aboveBankStart (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : banks.bankStart ≤ s.address := by
  have bb := h.bankBefore
  have ab := h.preBefore
  have ps : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have preS : pre.start ≤ pre.supplement := Nat.le_add_right ..
  have preC : pre.supplement ≤ pre.counters := Nat.le_add_right ..
  have lower : post.start ≤ post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have r : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
  have d : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
  rcases cellWrites_range cs q s hs with stream|⟨c,hc,cell⟩
  · simp only [cursorRange,ReportWrite.within,h.initial] at stream
    omega
  · have base := (h.receiving c hc).1
    simp only [cellRange,ReportWrite.within,base,CellBanks.Layout.bank,h.widths,BeforeTasks.tailWidths,
      h.supplement,h.counters] at cell
    omega

/-- Every cell store preserves the earlier shared frame. -/
theorem ReportAllocation.afterFrame (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : l.frame+96 ≤ s.address :=
  h.frameBefore.trans (h.aboveBankStart s hs)

/-- The low writes stop before the merged counters. High writes stay inside the
actual packed-to-descriptor stream, even when the reserved maxima are larger. -/
theorem ReportAllocation.write_bank_interval (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    s.address+s.data.length ≤ pre.merged ∨
      s.within post.packed (cs.foldl (fun a c => c.after a) q).descriptors := by
  rcases cellWrites_range cs q s hs with streams|⟨c,hc,cell⟩
  · right
    obtain ⟨ep,er,_⟩ := h.ends
    obtain ⟨_,_,ed⟩ := cells_fold_fields cs q
    have r : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
    have d : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
    simp only [cursorRange,ReportWrite.within,h.initial] at streams ep er ed ⊢
    omega
  · left
    obtain ⟨ext,width,supp,_⟩ := h.banksOrdered c hc
    have n := h.number_lt c hc
    have wc : pre.tailWidths ≤ pre.supplement := Nat.le_add_right ..
    have sc : pre.supplement ≤ pre.counters := Nat.le_add_right ..
    simp only [cellRange,ReportWrite.within,h.widths,h.supplement,h.counters] at cell ext width supp
    change s.address+s.data.length ≤ pre.counters+2*pre.bound.cells
    omega

/-- Cell writes leave untouched the task windows and cube lookup banks. -/
theorem ReportAllocation.outsideMiddle (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : s.address+s.data.length ≤ pre.merged ∨ post.packed ≤ s.address :=
  (h.write_bank_interval s hs).imp_right And.left

/-- Every report store ends before the typed call windows or lies between the
post-task packed base and the true terminal five-word descriptor cursor. -/
theorem ReportAllocation.write_zone (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    s.address+s.data.length ≤ pre.limit ∨
      post.packed ≤ s.address ∧ s.address+s.data.length ≤ (cs.foldl (fun a c => c.after a) q).descriptors := by
  apply (h.write_bank_interval s hs).imp_left
  intro low
  simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]
  omega

/-- All native store blocks, including the final frame-35 count, are pairwise
disjoint in the allocated receiving, pre-task and post-task banks. -/
theorem ReportAllocation.prepareWrites_pairwise (h : ReportAllocation pre post banks l cs q) :
    (prepareWrites cs q).Pairwise ReportWrite.apart := by
  have distinct : cs.Pairwise ReportCell.banksApart := by
    obtain ⟨ix,num⟩ := h.owned
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    apply h.separateRows _ _ (List.getElem_mem ..) (List.getElem_mem ..)
    change cs[(⟨i,hi⟩ : Fin cs.length)].number ≠ cs[(⟨j,hj⟩ : Fin cs.length)].number
    rw [num,num]
    intro eq
    have x := ix.injective (Fin.ext eq)
    exact (Nat.ne_of_lt lt) (congrArg Fin.val x)
  obtain ⟨p,r,_⟩ := h.ends
  rw [prepareWrites,List.pairwise_append]
  refine ⟨cellWrites_pairwise cs q h.banksOrdered distinct ?_,by simp,?_⟩
  · have qr : q.refs=post.refs := h.initial ▸ rfl
    have qd : q.descriptors=post.descriptors := h.initial ▸ rfl
    exact ⟨p.le.trans qr.ge,r.le.trans qd.ge⟩
  · intro s hs t ht
    obtain rfl := List.mem_singleton.mp ht
    right
    have a := h.afterFrame s hs
    simp
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportResident.lean
section

/-! # Every actual prepared cell operand can be consumed by the native materializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

private theorem bundle_residents {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (m : Memory w) (read : ∀ x∈b.writes l q,present m x)
    (flags : ∀ i : Fin b.useCount,(m (q.external+i.val)).val=(b.uses i).toNat) :
    residents m q.descriptors (List.ofFn (b.operand q.toReportCursor q.external)) := by
  let f := b.frame l q.toReportCursor q.external
  have arrays : f.ArraysAt .unary (readings m) :=
    arraysAt_of_present m f .unary (fun x hx => read x (List.mem_append_right _ hx))
  have src : present m ⟨q.packed,fields b.positions⟩ := read _ (List.mem_append_left _ List.mem_cons_self)
  apply residents_ofFn
  intro i
  have ⟨hp,hj⟩ := b.sourceWords q.toReportCursor m src i
  exact f.unary_resident m arrays i.val i.isLt _ _ _ hp hj (flags i)

private theorem uses_residents {w : ℕ} (bs : List ReportBundle) (l : ReportLayout)
    (q : LocalReportCursor) (m : Memory w) (read : ∀ x∈bundleWrites l bs q,present m x)
    (flags : useBitsAt (readings m) q.external bs) :
    residents m q.descriptors (bundleOperands bs q.toReportCursor q.external) := by
  induction bs generalizing q with
  | nil => trivial
  | cons b bs ih =>
    have fst := bundle_residents b l q m (fun x hx => read x (List.mem_append_left _ hx)) flags.1
    have snd := ih (q.advance b) (fun x hx => read x (List.mem_append_right _ hx)) flags.2
    apply residents_append _ _ _ _ fst
    simpa only [List.length_ofFn,LocalReportCursor.advance,ReportCursor.afterBundle] using snd

/-- The actual count and unary arrays are resident together in the later memory, with
the private macro's relative count wires relocated to absolute external addresses. -/
theorem ReportCell.residents {w : ℕ} {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (m : Memory w) (zero : (m l.zeroAddr).val=0) (read : ∀ x∈c.writes q,present m x) :
    DiagonalTallyCellReports.residents m q.descriptors (c.operands q) := by
  let f := c.countFrame q
  have countRead (s : ReportWrite) (hs : s∈operandWrites f .count) : present m s :=
    read s (List.mem_append_left _ (List.mem_append_left _ hs))
  have arrays := arraysAt_of_present m f .count countRead
  have raw : literalBitsAt (readings m) (c.external+c.supplied) c.bits :=
    read ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩ (List.mem_append_right _ (by simp [ReportCell.finalWrites]))
  obtain ⟨digits,uses⟩ := c.readBits _ raw
  have fst := residents_ofFn m q.descriptors (fun g => f.countRow g (c.counts g))
    (fun g => f.count_resident m arrays zero g (c.counts g) (digits g))
  have snd := uses_residents c.bundles l (c.localStart q) m
    (fun x hx => read x (List.mem_append_left _ (List.mem_append_right _ hx))) uses
  apply residents_append _ _ _ _ fst
  simpa only [List.length_ofFn,localStart,ReportCursor.afterCounts,f,countFrame] using snd

private theorem fold_desc (bs : List ReportBundle) (q : ReportCursor) :
    (bs.foldl ReportCursor.afterBundle q).descriptors=q.descriptors+5*weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih =>
    simp [List.foldl_cons,ih,ReportCursor.afterBundle,weightedCopies,Nat.mul_add,Nat.add_assoc]

/-- The next true physical descriptor position is the end of this cell's emitted list. -/
theorem ReportCell.after_descriptors {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).descriptors=q.descriptors+5*(c.operands q).length := by
  simp [after,fold_desc,operands,ReportCursor.afterCounts,bundleOperands_length,countFrame,Nat.mul_add,Nat.add_assoc]

/-- The entire actual owned-cell list has a consecutive sequence of resident descriptors. -/
theorem cellResidents {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (m : Memory w) (zero : (m l.zeroAddr).val=0) (read : ∀ x∈cellWrites cs q,present m x) :
    residents m q.descriptors (cellOperands cs q) := by
  induction cs generalizing q with
  | nil => trivial
  | cons c cs ih =>
    apply residents_append
    · exact c.residents q m zero (fun x hx => read x (List.mem_append_left _ hx))
    · rw [← c.after_descriptors]
      exact ih (c.after q) (fun x hx => read x (List.mem_append_right _ hx))

/-- Direct physical precondition of the compiled materializer after the native report
preparation. Besides the original zero literal it uses only numerical address/word bounds
and separation of the concrete write intervals, rather than hypothesized operand contents. -/
theorem supplied_after_prepare {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (m mt : Memory w) (limit : ℕ)
    (image : readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length)
    (apart : (prepareWrites cs q).Pairwise ReportWrite.apart) (z : (m l.zeroAddr).val=0)
    (zeroRoom : ∀ t∈prepareWrites cs q, l.zeroAddr<t.address ∨ t.address+t.data.length ≤ l.zeroAddr)
    (room : q.descriptors+5*(cellOperands cs q).length ≤ limit)
    (bounds : ∀ o∈cellOperands cs q,o.before limit ∧ o.fits w) :
    supplied mt limit q.descriptors (cellOperands cs q) := by
  rw [prepareWrites_image] at image
  have zero : (mt l.zeroAddr).val=0 := by
    change readings mt l.zeroAddr=0
    rw [image,writes_outside _ _ _ zeroRoom]
    exact z
  apply supplied_of_residents _ _ _ _ (cellResidents cs q mt zero ?_) room bounds
  intro x hx
  unfold present
  rw [image]
  exact writes_readback _ _ apart _ (List.mem_append_left _ hx)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportReadExtent.lean
section

/-! # Locating every word probed by an emitted cell operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

/-- A concrete word in one of the actual successive native write ranges. -/
def writtenWord (ws : List ReportWrite) (a : ℕ) :=
  ∃ w∈ws, w.address ≤ a ∧ a<w.address+w.data.length

private theorem writtenWord_mem {xs ys : List ReportWrite} {a : ℕ} (h : writtenWord xs a)
    (subset : ∀ x∈xs,x∈ys) : writtenWord ys a := by
  obtain ⟨x,hx,lo,hi⟩ := h
  exact ⟨x,subset x hx,lo,hi⟩

/-- Splitting a physical operand stream retains the starting pointer of the second part. -/
theorem reads_append (p a : ℕ) (xs ys : List Operand) :
    operandReads p (xs++ys) a ↔ operandReads p xs a ∨ operandReads (p+5*xs.length) ys a := by
  induction xs generalizing p with
  | nil => simp [operandReads]
  | cons o os ih =>
    simp only [List.cons_append,operandReads,ih,List.length_cons,Nat.mul_succ]
    rw [show p+(5*os.length+5)=p+5+5*os.length by omega]
    simp only [or_assoc]

private theorem reads_ofFn {n : ℕ} (p a : ℕ) (os : Fin n → Operand) (read : operandReads p (List.ofFn os) a) :
    ∃ i, operandReads (p+5*i.val) [os i] a := by
  induction n generalizing p with
  | zero => simp [operandReads] at read
  | succ n ih =>
    rw [List.ofFn_succ,← List.singleton_append,reads_append] at read
    rcases read with head|tail
    · exact ⟨0,by simpa using head⟩
    · obtain ⟨i,hi⟩ := ih (p+5) (fun i => os i.succ) (by simpa using tail)
      exact ⟨i.succ,by simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hi⟩

private theorem descriptor_word (f : DiagonalTallyOperandArray.Frame) (k : Kind) {a : ℕ} (lo : f.descriptors ≤ a)
    (hi : a<f.descriptors+5*f.nrows k) : writtenWord (operandWrites f k) a :=
  ⟨⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩,
    by simp [operandWrites],lo,by simpa using hi⟩

private theorem reference_word (f : DiagonalTallyOperandArray.Frame) (k : Kind) {a : ℕ} (lo : f.refs ≤ a)
    (hi : a<f.refs+f.nrefs k) : writtenWord (operandWrites f k) a :=
  ⟨⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩,
    by simp [operandWrites],lo,by simpa using hi⟩

private theorem count_reads {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (List.ofFn fun g => (c.countFrame q).countRow g (c.counts g)) a) :
    writtenWord (operandWrites (c.countFrame q) .count) a ∨ a=l.zeroAddr ∨
      c.external+c.supplied ≤ a ∧ a<c.external+c.supplied+l.gadgets*l.countWidth := by
  obtain ⟨g,hg⟩ := reads_ofFn _ _ _ read
  have gi := g.isLt
  change g.val<l.gadgets at gi
  have endG := Nat.mul_le_mul_right l.countWidth gi
  rw [Nat.succ_mul] at endG
  simp only [operandReads,Frame.countRow,Frame.countDigits,List.length_reverse,List.length_ofFn,
    List.mem_reverse,List.mem_ofFn,or_false,ReportCell.countFrame] at hg
  rcases hg with d|z|z|r|⟨p,⟨j,rfl⟩,rfl⟩
  · left
    apply descriptor_word _ .count
    · change q.descriptors ≤ a; omega
    · change a<q.descriptors+5*l.gadgets; omega
  · exact .inr (.inl z)
  · exact .inr (.inl z)
  · left
    apply reference_word _ .count
    · change q.refs ≤ a; omega
    · change a<q.refs+l.gadgets*l.countWidth; omega
  · right; right
    have ji := j.isLt
    change c.external+c.supplied ≤ c.external+c.supplied+g.val*l.countWidth+j.val ∧
      c.external+c.supplied+g.val*l.countWidth+j.val<c.external+c.supplied+l.gadgets*l.countWidth
    omega

private theorem unary_reads (l : ReportLayout) (b : ReportBundle) (q : LocalReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (List.ofFn (b.operand q.toReportCursor q.external)) a) :
    writtenWord (b.writes l q) a ∨ q.external ≤ a ∧ a<q.external+b.useCount := by
  obtain ⟨i,h⟩ := reads_ofFn _ _ _ read
  have hi := i.isLt
  have hb : 0<b.header.copies := by
    by_contra! bad
    have z : b.header.copies=0 := by omega
    simp [ReportBundle.useCount,z] at hi
  have j : i.val/b.header.copies<b.positions.length := (Nat.div_lt_iff_lt_mul hb).mpr hi
  simp only [operandReads,ReportBundle.operand,unaryOperand,List.length_cons,List.length_nil,
    List.mem_singleton,exists_eq_left,or_false,Nat.zero_add] at h
  let f := b.frame l q.toReportCursor q.external
  have sub {x : ℕ} (e : writtenWord (operandWrites f .unary) x) : writtenWord (b.writes l q) x :=
    writtenWord_mem e fun _ hx => List.mem_append_right _ hx
  have src {x : ℕ} (lo : q.packed ≤ x) (hi : x<q.packed+1+3*b.positions.length) : writtenWord (b.writes l q) x :=
    ⟨⟨q.packed,fields b.positions⟩,List.mem_append_left _ List.mem_cons_self,lo,by simpa [fields_length,Nat.add_assoc] using hi⟩
  rcases h with d|p|p|r|e
  · left; apply sub; apply descriptor_word f .unary
    · change q.descriptors ≤ a; omega
    · change a<q.descriptors+5*b.useCount; omega
  · left; exact src (by omega) (by omega)
  · left; exact src (by omega) (by omega)
  · left; apply sub; apply reference_word f .unary
    · change q.refs ≤ a; omega
    · change a<q.refs+b.useCount; omega
  · right; change q.external+i.val=a at e; omega

private theorem use_reads (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (bundleOperands bs q.toReportCursor q.external) a) :
    writtenWord (bundleWrites l bs q) a ∨ q.external ≤ a ∧ a<q.external+weightedCopies bs := by
  induction bs generalizing q with
  | nil => exact False.elim read
  | cons b bs ih =>
    rw [bundleOperands,reads_append] at read
    simp only [List.length_ofFn] at read
    have amount : weightedCopies (b::bs)=b.useCount+weightedCopies bs := rfl
    rw [amount]
    rcases read with h|h
    · rcases unary_reads l b q a h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ hx)
      · right; omega
    · rcases ih (q.advance b) h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_right _ hx)
      · change q.external+b.useCount ≤ a ∧ a<q.external+b.useCount+weightedCopies bs at h
        right; omega

/-- Every indirect or descriptor word read for this owned cell was actually written by
its preparation, except the separately installed constant zero. -/
theorem ReportCell.reads_covered {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (c.operands q) a) : writtenWord (c.writes q) a ∨ a=l.zeroAddr := by
  have fromBits (lo : c.external+c.supplied ≤ a) (hi : a<c.external+c.supplied+c.tailWidth) :
      writtenWord (c.writes q) a :=
    ⟨⟨c.external+c.supplied,c.bits.map Bool.toNat⟩,
      List.mem_append_right _ (by simp [finalWrites]),lo,by simpa [c.bits_length] using hi⟩
  rw [operands,reads_append] at read
  rcases read with h|h
  · rcases count_reads c q a h with h|h|h
    · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx))
    · exact .inr h
    · exact .inl (fromBits h.1 (by unfold tailWidth; omega))
  · simp only [List.length_ofFn] at h
    rcases use_reads l c.bundles (c.localStart q) a h with h|h
    · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx))
    · change c.external+c.supplied+l.gadgets*l.countWidth ≤ a ∧
        a<c.external+c.supplied+l.gadgets*l.countWidth+weightedCopies c.bundles at h
      exact .inl (fromBits (by omega) (by simpa [tailWidth,weightedCopies,Nat.add_assoc] using h.2))

/-- Concrete coverage for the entire native input stream, enabling preservation through
the separate typed-task windows and generated cube-ID output interval. -/
theorem cell_reads_covered {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (cellOperands cs q) a) : writtenWord (cellWrites cs q) a ∨ a=l.zeroAddr := by
  induction cs generalizing q with
  | nil => exact False.elim read
  | cons c cs ih =>
    rw [cellOperands,reads_append] at read
    rcases read with h|h
    · rcases c.reads_covered q a h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ hx)
      · exact .inr h
    · rw [← c.after_descriptors] at h
      rcases ih (c.after q) h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_right _ hx)
      · exact .inr h

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportOperandBounds.lean
section

/-! # Arithmetic of every emitted count and shifted-use operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyMaterialize DiagonalTallyRAM DiagonalTallyOperandArray

private theorem bundle_digits_end (bs : List ReportBundle) (q : ReportCursor) (external : ℕ)
    (o : Operand) (mem : o∈bundleOperands bs q external) : o.digitsAddr+o.digits.length ≤ q.refs+weightedCopies bs := by
  induction bs generalizing q external with
  | nil => simp [bundleOperands] at mem
  | cons b bs ih =>
    rw [bundleOperands,List.mem_append] at mem
    change _ ≤ q.refs+(b.useCount+weightedCopies bs)
    rcases mem with first|rest
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp first
      change q.refs+i.val+1 ≤ q.refs+(b.useCount+weightedCopies bs)
      have hi := i.isLt
      omega
    · have later := ih (q.afterBundle b) (external+b.useCount) rest
      change _ ≤ q.refs+b.useCount+weightedCopies bs at later
      omega

/-- This bound includes the empty indirect digit array of a zero-width count. -/
theorem cell_digits_end {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (o : Operand) (mem : o∈cellOperands cs q) :
    o.digitsAddr+o.digits.length ≤ (cs.foldl (fun a c => c.after a) q).refs := by
  induction cs generalizing q with
  | nil => simp [cellOperands] at mem
  | cons c cs ih =>
    rw [cellOperands,List.mem_append] at mem
    dsimp only [List.foldl_cons]
    rcases mem with first|rest
    · obtain ⟨_,next,_⟩ := cell_after_fields c q
      obtain ⟨_,last,_⟩ := cells_fold_fields cs (c.after q)
      rw [ReportCell.operands,List.mem_append] at first
      rcases first with count|use
      · obtain ⟨g,rfl⟩ := List.mem_ofFn.mp count
        have gi := g.isLt
        change g.val<l.gadgets at gi
        have mult := Nat.mul_le_mul_right l.countWidth gi
        rw [Nat.succ_mul] at mult
        simp only [Frame.countRow,Frame.countDigits,List.length_reverse,List.length_ofFn,ReportCell.countFrame]
        omega
      · have h := bundle_digits_end _ _ _ _ use
        change _ ≤ q.refs+l.gadgets*l.countWidth+weightedCopies c.bundles at h
        omega
    · exact ih (c.after q) rest

private theorem read_member {o : Operand} (p : ℕ) (os : List Operand) (mem : o∈os) (a : ℕ)
    (indirect : a=o.offsetAddr ∨ a=o.placeAddr ∨ ∃ r∈o.digits,r.1=a) : operandReads p os a := by
  induction os generalizing p with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|hx
    · rcases indirect with h|h|h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (ih (p+5) hx)))))

/-- The actual reached words and terminal reference cursor suffice for the full physical
address bound, even when an individual reference range is empty. -/
theorem before_of_read_extent {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (limit : ℕ)
    (reads : ∀ a, operandReads q.descriptors (cellOperands cs q) a → a<limit)
    (refEnd : (cs.foldl (fun a c => c.after a) q).refs ≤ limit) :
    ∀ o∈cellOperands cs q,o.before limit := by
  intro o mem
  exact ⟨reads _ (read_member _ _ mem _ (.inl rfl)),reads _ (read_member _ _ mem _ (.inr (.inl rfl))),
    (cell_digits_end cs q o mem).trans refEnd,fun r hr => reads _ (read_member _ _ mem _ (.inr (.inr ⟨r,hr,rfl⟩)))⟩

private theorem bundle_fits (bs : List ReportBundle) (q : ReportCursor) (external w : ℕ)
    (source : ∀ b∈bs,∀ p∈b.positions,p.parameter<2^w ∧ p.place<w) :
    ∀ o∈bundleOperands bs q external,o.fits w := by
  induction bs generalizing q external with
  | nil => simp [bundleOperands]
  | cons b bs ih =>
    intro o mem
    rw [bundleOperands,List.mem_append] at mem
    rcases mem with first|rest
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp first
      have hi := source b List.mem_cons_self (b.source i) (List.getElem_mem ..)
      simp only [ReportBundle.operand,Operand.fits,unaryOperand_pair]
      refine ⟨hi.1,hi.2,?_⟩
      split
      · exact Nat.pow_lt_pow_right (by decide) hi.2
      · positivity
    · exact ih (q.afterBundle b) (external+b.useCount) (fun x hx => source x (.tail _ hx)) o rest

/-- The machine shift width and count width come from the actual one-copy records and
length controls. Each native increment fits even for an arbitrary guessed report stream. -/
theorem cell_fits {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (w : ℕ)
    (wpos : 0<w) (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs,∀ b∈c.bundles,∀ p∈b.positions,p.parameter<2^w ∧ p.place<w) :
    ∀ o∈cellOperands cs q,o.fits w := by
  induction cs generalizing q with
  | nil => simp [cellOperands]
  | cons c cs ih =>
    intro o mem
    rw [cellOperands,List.mem_append] at mem
    rcases mem with first|rest
    · rw [ReportCell.operands,List.mem_append] at first
      rcases first with count|use
      · obtain ⟨g,rfl⟩ := List.mem_ofFn.mp count
        rw [Operand.fits,(c.countFrame q).count_pair g (c.counts g)]
        have gi := g.isLt
        change g.val<l.gadgets at gi
        change l.parameters+g.val<2^w ∧ 0<w ∧ VPVNP.TapeWord.value (List.ofFn (c.counts g))<2^w
        have h := VPVNP.TapeWord.value_lt (List.ofFn (c.counts g))
        rw [List.length_ofFn] at h
        exact ⟨by omega,wpos,h.trans_le (Nat.pow_le_pow_right (by decide) width)⟩
      · exact bundle_fits _ _ _ w (source c List.mem_cons_self) o use
    · exact ih (c.after q) (fun z hz => source z (.tail _ hz)) o rest

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleSortSource.lean
section

/-! # Constructing the scalar header fields from public placement and geometry words

One sparse lookup reads the receive pointer for each original site's actual final cell.
The address of its private description adds that pointer to its relative placement slot.
The work pointer remains the local base of the retained original box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork Crossing RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private formula eval_formula formula_size from OAI.Computability.BorderVNP.PackedBankProfiles

/-- Per-site owner, private relative slot and staging address, per-cell receive pointer, and validity. -/
abbrev Operands (N C k w : ℕ) :=
  (Fin N × (Fin k ⊕ Bool × Fin w)) ⊕ ((Fin C × Fin w) ⊕ Unit)

/-- Public copy and bank sizes used by the private bundle scanner. -/
structure Shape where
  /-- Number of packed copies at this original site. -/
  copies : ℕ
  /-- One-copy internal bank and incoming port dimensions. -/
  fine : ℕ
  /-- Width of the incoming port bank. -/
  incoming : ℕ
  /-- Reserved report lanes per copy. -/
  cap : ℕ

/-- Construct the six fields after resolving the two independent pointer origins. -/
def Shape.header (h : Shape) (slot base : ℕ) : BundleHeader :=
  ⟨slot,h.copies,base,bottomStride (h.fine+h.incoming) h.cap,h.cap,h.fine+h.incoming⟩

variable {σ : Type*} [Fintype σ] {N C k w : ℕ}

private def recv (c : Fin C) (j : Fin w) : Expr (Operands N C k w) := .input (.inr (.inl (c,j)))
private def request (i : Fin N) (j : Fin k) : Expr (Operands N C k w) := .input (.inl (i,.inl j))

private noncomputable def pointers (codes : Fin C ↪ Fin (2^k)) :
    Frame (Operands N C k w) (Fin N × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (Fin N)) codes recv request

private abbrev Prepared (N C k w : ℕ) := Operands N C k w ⊕ (Fin N × Fin w)

private def addPin (i : Fin N) : Fin w ⊕ Fin w → Expr (Prepared N C k w)
  | .inl j => .input (.inr (i,j))
  | .inr j => .input (.inl (.inl (i,.inr (false,j))))

private noncomputable def fixedField (w n : ℕ) : Fin w → Expr (Prepared N C k w) := fixed (Fin.ofNat (2^w) n)

private noncomputable def emit (shape : Fin N → Shape) : Pins N k w → Expr (Prepared N C k w)
  | .inl (i,.inl j) => .input (.inl (.inl (i,.inl j)))
  | .inl (i,.inr (f,j)) =>
    let h := shape i
    match f.val with
    | 0 => plugExpr (addPin i) (formula w Word.Op.add j)
    | 1 => fixedField w h.copies j
    | 2 => .input (.inl (.inl (i,.inr (true,j))))
    | 3 => fixedField w (bottomStride (h.fine+h.incoming) h.cap) j
    | 4 => fixedField w h.cap j
    | _ => fixedField w (h.fine+h.incoming) j
  | .inr _ => .input (.inl (.inr (.inr ())))

/-- Shared sparse pointer lookup followed by the six-word arithmetic and pin map. -/
noncomputable def headerFrame (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape)
    (up : Frame σ (Operands N C k w)) : Frame σ (Pins N k w) :=
  (((pointers codes).withInput.step (emit shape)).subst up)

/-- The final owner pin remains the original live geometry key. -/
theorem headerFrame_key (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w))
    (x : σ → Bool) (i : Fin N) (j : Fin k) :
    (headerFrame codes shape up).eval x (.inl (i,.inl j)) = up.eval x (.inl (i,.inl j)) := by
  simp [headerFrame,emit,StatementCircuit.Expr.eval]

/-- Preserve the validity bit of the original geometry frame. -/
theorem headerFrame_valid (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w))
    (x : σ → Bool) :
    (headerFrame codes shape up).eval x (.inr ()) = up.eval x (.inr (.inr ())) := by
  simp [headerFrame,emit,StatementCircuit.Expr.eval]

private theorem fixedField_value (v : Prepared N C k w → Bool) (n : ℕ) (fit : n < 2^w) :
    value (fun j => (fixedField w n j).eval v) = n :=
  (fixed_value v (Fin.ofNat (2^w) n)).trans (Nat.mod_eq_of_lt fit)

/-- A genuine addressed RAM input determines every header field. No completed header
table or sorted sections enter the source frame. -/
theorem headerFrame_value (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w))
    (x : σ → Bool) (i : Fin N) (owner : Fin C)
    (key : value (fun j => up.eval x (.inl (i,.inl j))) = (codes owner).val)
    (slot base ptr : ℕ)
    (offset : value (fun j => up.eval x (.inl (i,.inr (false,j)))) = slot)
    (staging : value (fun j => up.eval x (.inl (i,.inr (true,j)))) = base)
    (receive : value (fun j => up.eval x (.inr (.inl (owner,j)))) = ptr)
    (room : ptr+slot < 2^w) (copies : (shape i).copies < 2^w)
    (bank : bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w)
    (f : Fin 6) :
    value (fun j => (headerFrame codes shape up).eval x (.inl (i,.inr (f,j)))) =
      scalar ((shape i).header (ptr+slot) base) f := by
  let y := up.eval x
  let z := (pointers codes).withInput.eval y
  have address : wordValue y (request i) = (codes owner).val := key
  have read : value (fun j => (pointers codes).eval y (i,j)) = ptr :=
    (PackedLookup.lookup_value (layout (Fin C) (Fin N)) codes recv request y i owner address).trans receive
  have a : value (fun j => (addPin i (.inl j)).eval z) = ptr := by
    simpa only [addPin,z,StatementCircuit.Expr.eval,Frame.withInput_eval_inr] using read
  have b : value (fun j => (addPin i (.inr j)).eval z) = slot := by
    simpa only [addPin,z,y,StatementCircuit.Expr.eval,Frame.withInput_eval_inl] using offset
  have add : value (fun j => (plugExpr (addPin i) (formula w Word.Op.add j)).eval z) = ptr+slot := by
    simp only [plugExpr_eval]
    let v := fun s => (addPin i s).eval z
    change value (fun j => (formula w Word.Op.add j).eval v) = _
    have av : value (v ∘ Sum.inl) = ptr := a
    have bv : value (v ∘ Sum.inr) = slot := b
    rw [eval_formula _ _ v (by simpa only [Word.Op.apply,av,bv] using room),Word.Op.apply,av,bv]
  have cap : (shape i).cap < 2^w := by unfold bottomStride at bank; omega
  have orig : (shape i).fine+(shape i).incoming < 2^w := by unfold bottomStride at bank; omega
  simp only [headerFrame,Frame.subst_eval,Frame.step_eval]
  change value (fun j => (emit shape (.inl (i,.inr (f,j)))).eval z) = _
  fin_cases f
  · exact add
  · exact fixedField_value z _ copies
  · change value (fun j => z (.inl (.inl (i,.inr (true,j))))) = base
    simpa only [z,y,Frame.withInput_eval_inl] using staging
  · exact fixedField_value z _ bank
  · exact fixedField_value z _ cap
  · exact fixedField_value z _ orig

/-- The word encoder is linear in the number of scalar bits up to the sparse sort and
the fixed-width addition circuit. -/
theorem headerFrame_size (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w)) :
    (headerFrame codes shape up).size ≤ up.size +
      CellPacketGeometry.LiveWords.histogramBudget C N k w + (N*(k+6*w)+1)*(100*(w+1)) := by
  have hs := queries_size (layout (Fin C) (Fin N)) (fun c => fixed (codes c)) (recv (N := N) (w := w)) request
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have hp : (pointers (N:=N) (w:=w) codes).size ≤ CellPacketGeometry.LiveWords.histogramBudget C N k w := by
    simpa only [pointers,PackedLookup.lookup,CellPacketGeometry.LiveWords.histogramBudget,Fintype.card_fin,mul_one]
      using hs
  have bound (q : Pins N k w) : (emit (C:=C) shape q).size ≤ 100*(w+1) := by
    rcases q with ⟨i,j|⟨f,j⟩⟩ | u
    · change 1 ≤ _; omega
    · fin_cases f
      · have he := plugExpr_size (addPin (C:=C) (k:=k) i) (formula w Word.Op.add j) (D:=1) le_rfl
          (fun a => by cases a <;> rfl)
        exact he.trans (by simpa only [mul_one] using formula_size w Word.Op.add j)
      all_goals change 1 ≤ _; omega
    · change 1 ≤ _; omega
  have h := Frame.step_size_le (pointers (N:=N) (w:=w) codes).withInput (emit shape) (100*(w+1)) bound
  simp only [Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,Frame.withInput_size] at h
  rw [headerFrame,Frame.subst_size]
  exact (Nat.add_le_add_left (h.trans (Nat.add_le_add_right hp _)) _).trans_eq (by omega)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundlePlacementPrefix.lean
section

/-! # Computing the private placement prefix from original site owners

The segmented scan uses the same original order and constant metadata width as the
native placement pass. Unused power-of-two padding has zero width at every key.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private prefix_univ from OAI.Computability.BorderVNP.CellPacketGeometryMarkers

variable {N k w : ℕ}

private abbrev Exponent (N : ℕ) := Nat.clog 2 N
private def lane (i : Fin N) : Fin (2^Exponent N) := Fin.castLE (Nat.le_pow_clog (by decide) N) i
private noncomputable def sourceBit (desc : ℕ) (r : Stable.Input (Exponent N) k w) : Expr (Fin N × Fin k) :=
  if h : r.1.val < N then r.2.elim (fun j => .input (⟨r.1.val,h⟩,j))
    (fun j => (fixed (Fin.ofNat (2^w) desc)) j) else .const false

private noncomputable def beforeScan (N k w desc : ℕ) :
    Frame (Fin N × Fin k) (Stable.Input (Exponent N) k w) :=
  (Frame.initial id).step (sourceBit desc)

/-- One shared exclusive same-owner sum per real metadata row. -/
noncomputable def descriptionPrefix (N k w desc : ℕ) : Frame (Fin N × Fin k) (Fin N × Fin w) :=
  ((Stable.frame (Exponent N) k w).subst (beforeScan N k w desc)).select fun ij => (lane ij.1,ij.2)

private theorem bit_eval (desc : ℕ) (x : Fin N × Fin k → Bool) (r : Stable.Input (Exponent N) k w) :
    (beforeScan N k w desc).eval x r = (sourceBit desc r).eval x := by
  simp only [beforeScan,Frame.step_eval,show (Frame.initial (id : Fin N × Fin k → _)).eval x = x
    from funext (Frame.initial_eval id x)]

private theorem live_key (desc : ℕ) (x : Fin N × Fin k → Bool) (i : Fin N) :
    Stable.key ((beforeScan N k w desc).eval x) (lane i) = value (fun j => x (i,j)) := by
  simp [Stable.key,bit_eval,sourceBit,lane,i.isLt,StatementCircuit.Expr.eval]

private theorem weight (desc : ℕ) (hd : desc < 2^w) (x : Fin N × Fin k → Bool) (r : Fin (2^Exponent N)) :
    Stable.weight ((beforeScan N k w desc).eval x) r = if r.val < N then desc else 0 := by
  by_cases hr : r.val < N
  · simpa only [Stable.weight,bit_eval,sourceBit,dite_eq_left hr,ite_eq_left hr,Sum.elim_inr,wordValue]
      using (fixed_value x (Fin.ofNat (2^w) desc)).trans (Nat.mod_eq_of_lt hd)
  · have zero (n : ℕ) : value (fun _ : Fin n => false) = 0 := by induction n <;> simp_all [value]
    simp [Stable.weight,bit_eval,sourceBit,hr,StatementCircuit.Expr.eval,zero]

/-- The restored scalar at row i is exactly the native prefixCounts on the same owners. -/
theorem descriptionPrefix_value (desc : ℕ) (hd : desc < 2^w) (room : 2^Exponent N*desc < 2^w)
    (x : Fin N × Fin k → Bool) (owner : ℕ → ℕ) (correct : ∀ i : Fin N, value (fun j => x (i,j)) = owner i.val)
    (i : Fin N) :
    value (fun j => (descriptionPrefix N k w desc).eval x (i,j)) =
      PrivatePlacement.prefixCounts owner desc i.val (owner i.val) := by
  let y := (beforeScan N k w desc).eval x
  have key (j : Fin N) : Stable.key y (lane j) = owner j.val := (live_key desc x j).trans (correct j)
  have weights (j) : Stable.weight y j = if j.val < N then desc else 0 := weight desc hd x j
  have fits (a : ℕ) : bucket (Stable.key y) (Stable.weight y) a < 2^w := by
    apply lt_of_le_of_lt _ room
    calc
      _ ≤ ∑ _j : Fin (2^Exponent N), desc := by
        unfold bucket
        exact Finset.sum_le_sum fun j _ => by rw [weights]; split_ifs <;> omega
      _ = _ := by simp
  simp only [descriptionPrefix,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y fits (lane i),key i,PrivatePlacement.prefixCounts,
    prefix_univ (show i.val < 2^Exponent N from (lane i).isLt) (fun j => if owner j = owner i.val then desc else 0)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < i.val
  · have hi := h.trans i.isLt
    have kj : Stable.key y j = owner j.val := key ⟨j.val,hi⟩
    simp [lane,Fin.lt_def,h,kj,weights,hi]
  · simp [lane,Fin.lt_def,h]

/-- Gates charged for padding, both Batcher sorts, and one segmented exclusive scan. -/
theorem descriptionPrefix_size (N k w desc : ℕ) : let b := Exponent N
    (descriptionPrefix N k w desc).size ≤ 2^b*(k+w) + 1 + 2^b *
      (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)) := by
  intro b
  have bound (r : Stable.Input b k w) : (sourceBit (N:=N) desc r).size ≤ 1 := by
    rcases r with ⟨r,j|j⟩ <;> unfold sourceBit <;> split <;> rfl
  have h := Frame.step_size_le (Frame.initial (id : Fin N × Fin k → _)) (sourceBit desc) 1 bound
  simp only [Frame.initial_size,zero_add,Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one] at h
  rw [descriptionPrefix,Frame.select_size,Frame.subst_size]
  change (beforeScan N k w desc).size ≤ 2^b*(k+w) at h
  exact (Nat.add_le_add h (Stable.frame_size b k w)).trans_eq (Nat.add_assoc _ _ _).symm

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleGeometryOperands.lean
section

/-! # Public header operands computed before the private placement pass

The receive directory contributes one public base per cell, including its reserved gap.
The cell address circuit supplies the true size of each incoming bank and the retained
site's staging address. A single exclusive scan supplies the displacement of each private
description within its owner. These additions compute the same absolute address later
obtained from the native placement table, even when the history changes the owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellAddressCircuit CellAddressPhysical Crossing ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private formula formula_size eval_formula from OAI.Computability.BorderVNP.PackedBankProfiles

/-- Receive-bank base plus the reserved public report gap for every cell, and validity. -/
abbrev Config (C w : ℕ) := (Fin C × Fin w) ⊕ Unit

variable {J s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private abbrev Work (σ : Type*) (J s m n C w : ℕ) :=
  σ ⊕ (((Fin J × Fin w) ⊕ Config C w) ⊕
    ((CellAddressViews.View s m n C × Fin w) ⊕ (SuppliedOffsets.Result m n C × Fin w)))

private noncomputable def work (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    Frame σ (Work σ J s m n C w) :=
  let scan := (descriptionPrefix J k w desc).subst (Frame.initial (fun q => F.owner (old q.1) q.2))
  (parallelFrame (parallelFrame scan cfg) (parallelFrame (CellAddressViews.frame F) (SuppliedOffsets.frame F))).withInput

private def supplyArg (c : Fin C) : Fin w ⊕ Fin w → Expr (Work σ J s m n C w)
  | .inl j => .input (.inr (.inl (.inr (.inl (c,j)))))
  | .inr j => .input (.inr (.inr (.inr (.inr c,j))))

private def emitGeometry (old : Fin J → Fin s) : Operands J C k w → Expr (Work σ J s m n C w)
  | .inl (i,.inl j) => .input (.inl (F.owner (old i) j))
  | .inl (i,.inr (false,j)) => .input (.inr (.inl (.inl (i,j))))
  | .inl (i,.inr (true,j)) => .input (.inr (.inr (.inl (.inr (.inl (old i)),j))))
  | .inr (.inl (c,j)) => plugExpr (supplyArg c) (formula w Word.Op.add j)
  | .inr (.inr _) => .input (.inr (.inl (.inr (.inr ()))))

/-- Sparse public geometry program for all dynamic operands of the bundle sort. -/
noncomputable def geometryOperands (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    Frame σ (Operands J C k w) := (work F old desc cfg).step (emitGeometry F old)

private theorem retained (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (i : Fin J) (j : Fin w) :
    (geometryOperands F old desc cfg).eval x (.inl (i,.inr (true,j))) =
      (CellAddressViews.frame F).eval x (.inr (.inl (old i)),j) := by
  simp [geometryOperands,emitGeometry,work,StatementCircuit.Expr.eval]

/-- Each row carries its own final owner, without reading the native placement output. -/
theorem geometryOperands_owner (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (i : Fin J) (j : Fin k) :
    (geometryOperands F old desc cfg).eval x (.inl (i,.inl j)) = x (F.owner (old i) j) := by
  simp [geometryOperands,emitGeometry,work,StatementCircuit.Expr.eval]

/-- Validity is inherited from the public geometry configuration. -/
theorem geometryOperands_valid (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) (x : σ → Bool) :
    (geometryOperands F old desc cfg).eval x (.inr (.inr ())) = cfg.eval x (.inr ()) := by
  simp [geometryOperands,emitGeometry,work,StatementCircuit.Expr.eval]

/-- Private metadata displacement is computed by the exact original-row prefix. -/
theorem geometryOperands_prefix (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (owners : ℕ → ℕ) (correct : ∀ i : Fin J, value (x ∘ F.owner (old i)) = owners i.val)
    (hd : desc < 2^w) (room : 2^(Nat.clog 2 J)*desc < 2^w) (i : Fin J) :
    value (fun j => (geometryOperands F old desc cfg).eval x (.inl (i,.inr (false,j)))) =
      RoutingISA.PrivatePlacement.prefixCounts owners desc i.val (owners i.val) := by
  simp only [geometryOperands,Frame.step_eval,emitGeometry,StatementCircuit.Expr.eval,work,Frame.withInput_eval_inr,
    parallelFrame_eval_inl,Frame.subst_eval]
  apply descriptionPrefix_value desc hd room _ owners _ i
  intro u
  simpa only [Frame.initial_eval,Function.comp_def] using correct u

/-- Combine the receive-bank base and reserved gap with the exact computed supplied width. -/
theorem geometryOperands_receive (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (c : Fin C) (base size : ℕ)
    (fixedBase : value (fun j => cfg.eval x (.inl (c,j))) = base)
    (total : value (fun j => (SuppliedOffsets.frame F).eval x (.inr c,j)) = size) (fits : base+size < 2^w) :
    value (fun j => (geometryOperands F old desc cfg).eval x (.inr (.inl (c,j)))) = base+size := by
  let z := (work F old desc cfg).eval x
  let v := fun q => (supplyArg c q).eval z
  have a : value (v ∘ Sum.inl) = base := by
    simpa only [v,z,supplyArg,Function.comp_def,StatementCircuit.Expr.eval,work,Frame.withInput_eval_inr,
      parallelFrame_eval_inl,parallelFrame_eval_inr] using fixedBase
  have b : value (v ∘ Sum.inr) = size := by
    simpa only [v,z,supplyArg,Function.comp_def,StatementCircuit.Expr.eval,work,Frame.withInput_eval_inr,
      parallelFrame_eval_inr] using total
  simp only [geometryOperands,Frame.step_eval,emitGeometry,plugExpr_eval]
  change value (fun j => (formula w Word.Op.add j).eval v) = _
  rw [eval_formula _ _ v (by simpa only [Word.Op.apply,a,b] using fits),Word.Op.apply,a,b]

/-- The implementation charges the current cell address and width frames once each,
one segmented prefix scan, and fixed-width arithmetic at every output lane. -/
theorem geometryOperands_size (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    (geometryOperands F old desc cfg).size ≤
      ((descriptionPrefix J k w desc).size+cfg.size + ((CellAddressViews.frame F).size+(SuppliedOffsets.frame F).size)) +
      (J*(k+2*w)+(C*w+1))*(100*(w+1)) := by
  have h (q : Operands J C k w) : (emitGeometry F old q).size ≤ 100*(w+1) := by
    rcases q with ⟨i,j|⟨u,j⟩⟩ | ⟨c,j⟩ | u
    · change 1 ≤ _; omega
    · cases u <;> change 1 ≤ _ <;> omega
    · have he := plugExpr_size (supplyArg (σ:=σ) (J:=J) (s:=s) (m:=m) (n:=n) c)
          (formula w Word.Op.add j) (D:=1) le_rfl (fun a => by cases a <;> rfl)
      exact he.trans (by simpa only [mul_one] using formula_size w Word.Op.add j)
    · change 1 ≤ _; omega
  simpa only [geometryOperands,work,Frame.withInput_size,parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add,
    Operands,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_unit] using
    Frame.step_size_le (work F old desc cfg) (emitGeometry F old) (100*(w+1)) h

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocatedInputsBundle.lean
section

/-! # Recovering all private bundle inputs through the native chronological writes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports RoutingISA

/-- Addresses containing original scanner input words survive the listed stores. -/
def ReportReadsClear (live : ℕ → Prop) (ss : List ReportWrite) :=
  ∀ a, live a → ∀ t ∈ ss, a < t.address ∨ t.address+t.data.length ≤ a

theorem ReportReadsClear.sublist {live : ℕ → Prop} {ss ts : List ReportWrite}
    (h : ReportReadsClear live ts) (incl : ss ⊆ ts) : ReportReadsClear live ss :=
  fun a ha t ht => h a ha t (incl ht)

theorem ReportReadsClear.read {live : ℕ → Prop} {ss : List ReportWrite}
    (h : ReportReadsClear live ss) (m : ℕ → ℕ) {a : ℕ} (ha : live a) :
    applyWrites m ss a=m a := writes_outside m ss a (h a ha)

/-- The opaque one-copy body and scalar sidecar fit in their delivered interval.
The two translated staging bounds are private-assignment address arithmetic. -/
structure ReportBundle.SiteRoom (b : ReportBundle) (l : ReportLayout) (w description : ℕ) : Prop where
  body : (CellSparse.Packet.Source.boxBody b.factors).length ≤ l.bodyCap
  descriptionRoom : l.fieldWidth+l.bodyCap+(TallySidecar.bits l.fieldWidth b.positions).length ≤ description
  values : TallySidecar.Fits l.fieldWidth b.positions
  marked : b.positions.length ≤ b.header.cap
  padding : b.header.boxBase+(b.header.orig+b.positions.length) < 2^w
  translated : ∀ i < b.positions.length, b.header.boxBase+b.relative i < 2^w

/-- All seven cursors are monotone over any suffix of the actual bundle stream. -/
theorem local_le_fold (bs : List ReportBundle) (q : LocalReportCursor) :
    let t := bs.foldl LocalReportCursor.advance q
    q.packed ≤ t.packed ∧ q.refs ≤ t.refs ∧ q.descriptors ≤ t.descriptors ∧
    q.prior ≤ t.prior ∧ q.external ≤ t.external ∧ q.privateUse ≤ t.privateUse ∧
    q.supplement ≤ t.supplement ∧ q.previousRows ≤ t.previousRows := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih =>
    have h := ih (q.advance b)
    simp only [List.foldl_cons,LocalReportCursor.advance,ReportCursor.afterBundle] at h ⊢
    omega

/-- The actual compact endpoints fit in their length-only allocated partitions. -/
structure BundleScanRoom (w : ℕ) (bs : List ReportBundle) (q : LocalReportCursor) : Prop where
  packed : (bs.foldl LocalReportCursor.advance q).packed < q.refs
  refs : (bs.foldl LocalReportCursor.advance q).refs < q.descriptors
  descriptors : (bs.foldl LocalReportCursor.advance q).descriptors < 2^w
  prior : (bs.foldl LocalReportCursor.advance q).prior < 2^w
  external : (bs.foldl LocalReportCursor.advance q).external < 2^w
  privateUse : (bs.foldl LocalReportCursor.advance q).privateUse < 2^w
  supplement : (bs.foldl LocalReportCursor.advance q).supplement ≤ q.packed
  rows : (bs.foldl LocalReportCursor.advance q).previousRows < 2^w

/-- The original receipt consists of a complete private bit string at its delivered site address. -/
def ReportBundle.delivered (b : ReportBundle) (l : ReportLayout) (description : ℕ) (m : ℕ → ℕ) :=
  ∀ j : Fin description, m (b.header.siteSlot+j.val)=
    (CellSparse.Packet.Source.siteWithTally l.fieldWidth l.bodyCap b.factors
      (TallySidecar.bits l.fieldWidth b.positions) j).toNat

/-- Recover the header and opaque site string at *each* native iteration from the original
grouped table and receipt, including after earlier packed, checker and operand stores. -/
theorem bundleInputs_of_received (w : ℕ) (l : ReportLayout) (description : ℕ)
    (bs : List ReportBundle) (q : LocalReportCursor) (p : ℕ) (original m : ℕ → ℕ)
    (live : ℕ → Prop) (read : ∀ a, live a → m a=original a)
    (clear : ReportReadsClear live (bundleWrites l bs q))
    (headers : CellPacket.WordsAt original p (bs.flatMap fun b => b.header.words))
    (headerLive : ∀ i < 6*bs.length, live (p+i))
    (sites : ∀ b ∈ bs, b.delivered l description original ∧ b.SiteRoom l w description ∧
      b.header.siteSlot+description ≤ q.packed ∧ ∀ j : Fin description, live (b.header.siteSlot+j.val))
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (headerEnd : p+6*bs.length < 2^w) (room : BundleScanRoom w bs q) :
    bundleInputs w l description bs q p m := by
  induction bs generalizing q p m with
  | nil => trivial
  | cons b bs ih =>
    let next := q.advance b
    let t := bs.foldl LocalReportCursor.advance next
    have mono := local_le_fold bs next
    obtain ⟨hp,hr,hd,hn,he,hu,hs,hw⟩ := room
    change t.packed < q.refs at hp
    change t.refs < q.descriptors at hr
    change t.descriptors < 2^w at hd
    change t.prior < 2^w at hn
    change t.external < 2^w at he
    change t.privateUse < 2^w at hu
    change t.supplement ≤ q.packed at hs
    change t.previousRows < 2^w at hw
    change next.packed ≤ t.packed ∧ next.refs ≤ t.refs ∧ next.descriptors ≤ t.descriptors ∧
      next.prior ≤ t.prior ∧ next.external ≤ t.external ∧ next.privateUse ≤ t.privateUse ∧
      next.supplement ≤ t.supplement ∧ next.previousRows ≤ t.previousRows at mono
    dsimp only [next,LocalReportCursor.advance,ReportCursor.afterBundle] at mono
    obtain ⟨arrived,site,raw,literal⟩ := sites b List.mem_cons_self
    simp only [List.flatMap_cons] at headers
    simp only [List.length_cons,Nat.mul_succ] at headerLive headerEnd
    have headLen : b.header.words.length=6 := rfl
    refine ⟨?_,?_⟩
    · refine ⟨?_,?_,site.body,site.descriptionRoom,width,site.values,by omega,by omega,
        .inl raw,?_,?_,by omega⟩
      · intro i
        rw [read _ (headerLive i.val (by have h : i.val<6 := i.isLt; omega))]
        exact headers.left i
      · intro j
        rw [read _ (literal j)]
        exact arrived j
      · refine ⟨site.marked,?_,?_,?_,?_,site.padding,site.translated,.inr ?_⟩
        all_goals simp only [BundleHeader.writer]
        all_goals unfold ReportBundle.useCount at mono
        all_goals omega
      · constructor
        all_goals try simp only [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
          DiagonalTallyOperandArray.Frame.nrefs]
        all_goals unfold ReportBundle.useCount at mono
        all_goals omega
    · have headClear := clear.sublist (ss := b.writes l q) (fun _ h => List.mem_append_left _ h)
      apply ih next (p+6) (b.image l q m)
      · intro a ha
        rw [b.writes_image,headClear.read m ha,read a ha]
      · exact clear.sublist (fun _ h => List.mem_append_right _ h)
      · simpa only [headLen] using headers.right
      · intro i hi
        simpa only [Nat.add_assoc] using headerLive (6+i) (by omega)
      · intro s h
        obtain ⟨del,fit,addr,src⟩ := sites s (List.mem_cons_of_mem _ h)
        exact ⟨del,fit,by dsimp [next,LocalReportCursor.advance,ReportCursor.afterBundle]; omega,src⟩
      · omega
      · refine ⟨?_,?_,hd,hn,he,hu,?_,hw⟩
        · change t.packed < q.refs+b.useCount
          omega
        · change t.refs < q.descriptors+5*b.useCount
          omega
        · change t.supplement ≤ q.packed+1+3*b.positions.length
          omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
