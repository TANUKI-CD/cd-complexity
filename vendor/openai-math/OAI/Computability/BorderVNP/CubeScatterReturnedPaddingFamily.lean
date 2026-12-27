-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
import OAI.Computability.BorderVNP.CubeLabelCommonTeams
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.QuantumFactoring.RawListRange
import OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsSources
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.RoutingISATypedBudget
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteInvalid
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskMatrices
import OAI.Computability.BorderVNP.DiagonalFundedWriterCableIndex
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.CubeScatterReturnedPadding
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/CellTeamLiveDelivery.lean
section

/-! # Physical split live-field and private-source charges on installed delivery words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open VPVNP.BurstRAM Cube.TeamRowClock RoutingISA Cube.LabelIndex

/-- The native compact directory writer gives the real row count and the two
columns used by the subsequent label and group-weight reads. -/
def RowLocations.ofPublish {w : ℕ} (rows : List Row) (dir : Cube.LabelIndex.Layout) (g : Cube.GroupWeights.Layout)
    (cells : g.cells=dir.cells) (m : Memory w) (head : ℕ) (count : dir.deliveryCount=rows.length)
    (clear : head+9 < dir.deliveries) (fits : ∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2^w)
    (ep : Cube.LabelIndex.Endpoints dir (readings (ISA.publish m head dir.deliveries rows))) :
    let mem := readings (ISA.publish m head dir.deliveries rows)
    RowLocations rows (fun c : Fin g.cells => c.val) (Cube.GroupWeights.directoryRecv cells ep)
      (fun j => (deliveryAt dir mem j.val).2) := by
  intro mem
  exact ⟨(finCongr count.symm).toEmbedding,
    fun i => congrArg Prod.fst (CableTriples.deliveryAt_publish m head dir rows clear i (fits i)),
    fun i => congrArg Prod.snd (CableTriples.deliveryAt_publish m head dir rows clear i (fits i))⟩

/-- One original live literal or substituted pin bit, in true processor order. -/
abbrev Layout.LiveSource (d : Layout) := Fin d.teams × Fin d.processors × Fin d.fields × Fin d.literal

/-- Receiver of an original live source bit after the input has been split into
its initial site blocks and those blocks have acquired final host positions. -/
def Layout.liveReceiver (d : Layout) (lp : ℕ → ℕ × ℕ) (x : d.LiveSource) :=
  let pos := x.2.1.val*d.stride+x.2.2.1.val*(d.literal+(d.teams-1)*d.link)+x.2.2.2.val
  (lp (x.1.val*d.sites+pos/d.block)).1

private theorem live_source (d : Layout) (pp lp : ℕ → ℕ × ℕ) (block : 0<d.block) (x : d.LiveSource) :
    ∃ y : d.RowBit pp lp, let r := (d.directory pp lp).get y.1
      r.cell = d.liveReceiver lp x ∧ (r.team,r.processor,r.field,r.offset+y.2.val) =
        (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val) := by
  obtain ⟨row,hr,j,hj,team,proc,field,offset,cell,_⟩ := d.live_delivered pp lp x.1 x.2.1 x.2.2.1 block x.2.2.2
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hr
  subst row
  exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,cell,by simp only [List.get_eq_getElem,team,proc,field,offset]⟩

/-- Port bits assigned to distinct original live input positions inject into
the native seven-word directory's row offsets, including partially filled
boundary pieces. The original `team/processor/field/offset` tuple is recovered
from the actual row, so the same charge cannot be used twice. -/
noncomputable def Layout.liveBitDelivery {P A C : Type*} (d : Layout) (pp lp : ℕ → ℕ × ℕ) (block : 0<d.block)
    (bits : P → ℕ) (cell : P → C) (key : FieldBit bits ↪ d.LiveSource) (encode : C ↪ ℕ) (recv : A → C) (width : A → ℕ)
    (rows : RowLocations (d.directory pp lp) encode recv width)
    (routed : ∀ x, d.liveReceiver lp (key x) = encode (cell x.1)) :
    BitDelivery cell bits recv width := by
  let get (x : FieldBit bits) := (live_source d pp lp block (key x)).choose
  let row (x : FieldBit bits) := (d.directory pp lp).get (get x).1
  let send (x : FieldBit bits) : FieldBit width :=
    ⟨rows.ordinal (get x).1,Fin.cast (rows.span (get x).1).symm (get x).2⟩
  let coords (x : d.LiveSource) := (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val)
  have source (x : FieldBit bits) :
      (row x).cell=d.liveReceiver lp (key x) ∧
      ((row x).team,(row x).processor,(row x).field,(row x).offset+(get x).2.val) = coords (key x) :=
    (live_source d pp lp block (key x)).choose_spec
  refine ⟨⟨send,?_⟩,fun x => encode.injective ((rows.cell _).trans ((source x).1.trans (routed x)))⟩
  intro x y eq
  have index : (get x).1=(get y).1 := rows.ordinal.injective (congrArg Sigma.fst eq)
  have pos : (get x).2.val=(get y).2.val := congrArg (fun z : FieldBit width => z.2.val) eq
  have hx := (source x).2
  rw [show row x=row y from congrArg (d.directory pp lp).get index,pos,(source y).2] at hx
  exact key.injective (Prod.ext (Fin.ext (congrArg Prod.fst hx).symm)
    (Prod.ext (Fin.ext (congrArg (fun z => z.2.1) hx).symm)
      (Prod.ext (Fin.ext (congrArg (fun z => z.2.2.1) hx).symm) (Fin.ext (congrArg (fun z => z.2.2.2) hx).symm))))

/-- Real retained-bundle ordinals in stable final cell order charge their
original source-site rows, even if two adjacent processor literals share them. -/
noncomputable def Layout.bundleBitDelivery {C N : ℕ} {A Bundle : Type} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (cell : Fin N → Fin C) (bundle : Fin N → Bundle) (bs : Fin C → List Bundle)
    (grouped : ∀ c, bs c = (BundleDirectory.sourceRows cell c.val).map bundle)
    (entry : Fin N ↪ Fin d.entries) (placed : ∀ i, (pp (entry i)).1=(cell i).val)
    (recv : A → Fin C) (width : A → ℕ) (rows : RowLocations (d.directory pp lp) Fin.val recv width)
    (tail : 0<d.literal/2) (short : d.description≤d.literal/2) :
    BitDelivery (fun j : (c : Fin C) × Fin (bs c).length => j.1) (fun _ => d.description) recv width := by
  let changeRow (c : Fin C) : Fin (bs c).length ≃ Fin (BundleDirectory.sourceRows cell c.val).length :=
    finCongr ((congrArg List.length (grouped c)).trans (List.length_map ..))
  let ungroup := (Equiv.sigmaCongrRight changeRow).trans (BundleDirectory.sourceEquiv cell)
  apply d.privateBitDelivery pp lp _ (ungroup.toEmbedding.trans entry) ⟨Fin.val,Fin.val_injective⟩ recv width rows _ tail short
  intro j
  change (pp (entry (ungroup j))).1=j.1.val
  rw [placed]
  exact BundleDirectory.mem_sourceRows.mp (List.get_mem (BundleDirectory.sourceRows cell j.1.val) (changeRow j.1 j.2))

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorLoads.lean
section

/-! # Actual per-team width of the native sparse cable and live-delivery stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open RoutingISA SparseExterior Packing.Directory Crossing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.TeamRowClock
open private incidence from OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
open scoped Classical

/-- Bit volume physically copied by the RLE encoder for a single list of nonempty intervals. -/
def activeWidth (ss : List Span) := (ss.map (fun s => s.bits.length)).sum

private def pay (cells : Finset ℕ) (q : Quad) := if q.cell∈cells then q.width else 0

private theorem count_selected (cells : Finset ℕ) (qs : List Quad) (data : ℕ → ℕ → Bool) :
    (∑ c ∈ cells, activeWidth (spans qs data c))=(qs.map (pay cells)).sum := by
  induction qs with
  | nil => simp [spans,activeWidth]
  | cons q qs ih =>
    have item (c : ℕ) : activeWidth (spans (q::qs) data c) =
        (if c=q.cell then q.width else 0)+activeWidth (spans qs data c) := by
      by_cases eq : q.cell=c
      · subst c; simp [spans,activeWidth,Quad.span]
      · simp [spans,activeWidth,Quad.span,eq,Ne.symm eq]
    simp only [item,Finset.sum_add_distrib,ih,List.map_cons,List.sum_cons,pay]
    simp

private def optPay (cells : Finset ℕ) : Option Quad → ℕ
  | none => 0
  | some q => pay cells q

private theorem filter_pay {α : Type*} (cells : Finset ℕ) (xs : List α) (f : α → Option Quad) :
    ((xs.filterMap f).map (pay cells)).sum = (xs.map (fun x => optPay cells (f x))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : f x <;> simp [e,ih,optPay]

private theorem range_pay (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [←ExactQuantumFactoring.ofFn_val_range,List.map_ofFn,List.sum_ofFn]
  rfl

variable {z C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network z P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (l : HostScatter.Layout) (mem : ℕ → ℕ) (rect : CableRows N cell edgeID portID l mem)

include rect in
private theorem cable_charge (cells : Finset ℕ) (side : Bool) :
    (((List.range l.count).filterMap (cable l mem side)).map (pay cells)).sum =
      ∑ e : N.CrossingEdge cell, if (endpointCell N cell side e).val ∈ cells then N.width e.val else 0 := by
  rw [filter_pay,rect.count,range_pay]
  symm
  apply Fintype.sum_of_injective (Packing.CableTriples.wireOrd N cell edgeID) (Packing.CableTriples.wireOrd N cell edgeID).injective
  · intro i outside
    rw [rect.unused side i outside]
    rfl
  · intro e
    change _ = optPay cells (cable l mem side (edgeID e.val).val)
    rw [rect.crossing]
    by_cases pos : 0<N.width e.val
    · simp only [ite_eq_left pos,optPay,pay,actualQuad]
    · simp [Nat.eq_zero_of_not_pos pos,optPay]

private theorem live_charge (cells : Finset ℕ) (rows : List Row) (supplied base : ℕ → ℕ) :
    ((rows.filterMap (live supplied base)).map (pay cells)).sum ≤
      (rows.map (fun r => if r.cell∈cells then r.width else 0)).sum := by
  rw [filter_pay]
  apply List.sum_le_sum
  intro r _
  unfold live
  split <;> simp [optPay,pay]

include rect in
/-- A single real cell receives only its true crossing cable ends and the occupied
intervals among the rows delivered to that cell. -/
theorem cell_active_le (c : Fin C) (supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool) :
    activeWidth (spans (stream l mem supplied rows) data c.val) ≤
      (∑ e : N.CrossingEdge cell, if endpointCell N cell false e=c then N.width e.val else 0)+
      (∑ e : N.CrossingEdge cell, if endpointCell N cell true e=c then N.width e.val else 0)+
      (rows.map (fun r => if r.cell=c.val then r.width else 0)).sum := by
  have sum := count_selected {c.val} (stream l mem supplied rows) data
  simp only [Finset.sum_singleton] at sum
  rw [sum]
  simp only [stream,List.map_append,List.sum_append]
  rw [cable_charge N cell edgeID portID l mem rect {c.val} false,cable_charge N cell edgeID portID l mem rect {c.val} true]
  simp only [Finset.mem_singleton,Fin.val_inj]
  apply Nat.add_le_add_left
  simpa only [Finset.mem_singleton] using live_charge {c.val} rows supplied (fun i => mem (l.cells+2*i+1))

/-- Directly sum the actual three-pass source stream over the assigned host cells.
The private metadata rows need not occupy one interval per original site. -/
theorem active_load {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {dim blocks b K h m' : ℕ} {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {A : Type*} [Fintype A] {recv : A → Fin g.cells} {incoming : A → ℕ}
    {bits : P → ℕ} (N : Network z P bits) (cell : N.Site → Fin g.cells)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (ord : N.CrossingEdge cell ≃ Fin m')
    (l : HostScatter.Layout) (mem supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool)
    (rect : CableRows N cell edgeID portID l mem)
    (installed : RowLocations rows (Fin.val : Fin g.cells → ℕ) recv incoming)
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1)) (X : ℕ)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (cap : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) pair ≤ blocks*(h*b)) :
    let who := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    assignedSum who team.val (fun c => activeWidth (spans (stream l mem supplied rows) data c.val)) ≤
      2*(1000000*X/256)+X := by
  intro who
  let selected := Finset.univ.filter (fun c : Fin g.cells => who c=team.val)
  let numeric := selected.image Fin.val
  have select (c : Fin g.cells) : c.val∈numeric ↔ who c=team.val := by
    change c.val ∈ selected.image Fin.val ↔ _
    constructor
    · intro h; obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
      exact Fin.ext e ▸ (Finset.mem_filter.mp ha).2
    · intro h; exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ c,h⟩,rfl⟩
  rw [TypedBatch.assigned_eq_sum]
  change (∑ c ∈ selected, activeWidth (spans (stream l mem supplied rows) data c.val)) ≤ _
  have imageSum : (∑ c ∈ numeric, activeWidth (spans (stream l mem supplied rows) data c)) =
      ∑ c ∈ selected, activeWidth (spans (stream l mem supplied rows) data c.val) :=
    Finset.sum_image (fun _ _ _ _ e => Fin.ext e)
  rw [←imageSum,count_selected]
  simp only [stream,List.map_append,List.sum_append]
  change ((((List.range l.count).filterMap (cable l mem false)).map (pay numeric)).sum +
    (((List.range l.count).filterMap (cable l mem true)).map (pay numeric)).sum) +
    ((rows.filterMap (live supplied fun c => mem (l.cells+2*c+1))).map (pay numeric)).sum ≤ _
  rw [cable_charge N cell edgeID portID l mem rect numeric false,cable_charge N cell edgeID portID l mem rect numeric true]
  simp_rw [select]
  let owner := fun u : Fin g.groups => assigned (teams.owners+u.val)
  have inc := incidence (blocks*(h*b)) D.1 (cablePair ord (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ ord.symm) owner team.val cap
  have re (side : Bool) : (∑ e : N.CrossingEdge cell, if who (endpointCell N cell side e)=team.val then N.width e.val else 0) =
      ∑ i : Fin m', if who (endpointCell N cell side (ord.symm i))=team.val then N.width (ord.symm i).val else 0 :=
    (ord.symm.sum_comp _).symm
  rw [re false,re true]
  have ⟨del,raw⟩ := assigned_input_bounds schedule image team X pass
  apply Nat.add_le_add (inc.trans (Nat.mul_le_mul_left 2 raw))
  apply (live_charge numeric rows supplied _).trans
  have mapped := assignedSum_subitems installed.ordinal (fun i => recv (installed.ordinal i)) recv who team.val
    (fun i => (rows.get i).width) incoming (fun _ => rfl) (fun i => (installed.span i).ge)
  apply le_trans _ (mapped.trans del)
  conv_lhs => rw [←List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_le_sum
  intro i _
  have cellEq := installed.cell i
  change (recv (installed.ordinal i)).val=(rows.get i).cell at cellEq
  simp only [Function.comp_apply]
  rw [←cellEq]
  simp only [select,le_refl]

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorTeamCost.lean
section

/-! # The native compression time and the bytes passed to the typed initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open RoutingISA SparseExterior Packing.Directory BorderVNP.Cube

/-- Each descriptor emitted in the three native passes represents at least one live bit. -/
theorem stream_positive (l : HostScatter.Layout) (mem supplied : ℕ → ℕ) (rows : List Row)
    (data : ℕ → ℕ → Bool) (c : ℕ) (s : Span) (hs : s ∈ spans (stream l mem supplied rows) data c) :
    0 < s.bits.length := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  have h := (stream_located l mem supplied rows q (List.mem_filter.mp hq).1).1
  simpa only [Quad.span,List.length_ofFn] using h

/-- The number of positive descriptors is bounded by the number of copied bits. -/
theorem span_count (ss : List Span) (pos : ∀ s ∈ ss, 0 < s.bits.length) : ss.length ≤ activeWidth ss := by
  induction ss with
  | nil => simp [activeWidth]
  | cons s ss ih =>
    have head := pos s (by simp)
    have tail := ih (fun x hx => pos x (by simp [hx]))
    simp only [activeWidth,List.map_cons,List.sum_cons,List.length_cons] at tail ⊢
    omega

end Diagonal.ExternalSew.Fragments

namespace RoutingISA.SparseExterior

open Cube.TeamRowClock Diagonal.ExternalSew.Fragments DiagonalTallyCellReports CellPacket
open scoped Classical

/-- The sparse field before the verbatim raw report suffix. -/
def Field.prefix (f : Field) := encode f.width [] 0 f.spans

/-- The report suffix has no framing cost beyond the already emitted end marker. -/
theorem Field.bytes_eq (f : Field) : f.bytes = f.prefix ++ f.tail := by
  have go (pos : ℕ) (ss : List Span) : encode f.width f.tail pos ss = encode f.width [] pos ss ++ f.tail := by
    induction ss generalizing pos with
    | nil => simp [encode]
    | cons s ss ih => simp [encode,ih,List.append_assoc]
  exact go 0 f.spans

private theorem prefix_charge (w : ℕ) (f : Field) (ordered : Ordered f.width 0 f.spans)
    (fit : f.width < 2^w) (pos : ∀ s ∈ f.spans, 0 < s.bits.length) :
    f.prefix.length ≤ (6*(w+1))*(activeWidth f.spans+1) := by
  have h := encode_length (w:=w) [] f.spans ordered fit
  change f.prefix.length ≤ (2*w+4)*(f.spans.length+1)+2*activeWidth f.spans+0 at h
  have pay := Nat.mul_le_mul_left (2*w+4) (Nat.add_le_add_right (span_count f.spans pos) 1)
  nlinarith only [h,pay,Nat.zero_le (w*activeWidth f.spans),Nat.zero_le w]

/-- Sum of the genuine compressed supplied fields, excluding their report suffixes.
Logical lengths of omitted zero runs are only read as word-sized integers. -/
theorem team_prefix {C : ℕ} (owner : Fin C → ℕ) (team w volume : ℕ) (f : Fin C → Field)
    (ordered : ∀ c, owner c=team → Ordered (f c).width 0 (f c).spans) (fit : ∀ c, owner c=team → (f c).width < 2^w)
    (pos : ∀ c, owner c=team → ∀ s ∈ (f c).spans, 0 < s.bits.length)
    (load : assignedSum owner team (fun c => activeWidth (f c).spans) ≤ volume) :
    assignedSum owner team (fun c => (f c).prefix.length) ≤ 6*(w+1)*(volume+C) := by
  let owned := Finset.univ.filter fun c => owner c=team
  have card : owned.card ≤ C := (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (by simp)
  have sum := Finset.sum_le_sum (s:=owned) fun c hc =>
    let h := (Finset.mem_filter.mp hc).2
    prefix_charge w (f c) (ordered c h) (fit c h) (pos c h)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at sum
  rw [TypedBatch.assigned_eq_sum] at load ⊢
  exact sum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add load card))

/-- The actual owned order reindexes all natural-valued physical row charges. -/
theorem owned_sum {C count : ℕ} (owner : Fin C → ℕ) (team : ℕ) (order : Fin count ≃ {c : Fin C // owner c=team})
    (weight : Fin C → ℕ) :
    (∑ i : Fin count, weight (order i).val) = assignedSum owner team weight := by
  have h := report_sum owner team order id weight
  simpa only [id_eq,List.map_ofFn,List.sum_ofFn,Function.comp_def] using h

/-- The raw report suffix contains the actual public count positions and one bit
per source-indexed original use. -/
theorem team_tails {Site : Type} {C count p R H B : ℕ} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (r : Fin C → ReportCell l)
    (places : Fin C → Placed Site) (number : ∀ c, (places c).reports.length=l.gadgets)
    (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap CellSparse.Packet.Source.Part.publicBuffer).length) ≤ 2^p)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) :
    assignedSum owner team (fun c => (r c).tailWidth) ≤ 2^p+R*(H*B) := by
  have uses := owned_use_le owner team (fun c => (r c).bundles) original
  have counts := count_public_capacity owner team order l places number width pub
  rw [←owned_sum owner team order] at uses ⊢
  simp only [ReportCell.tailWidth,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have paid := Nat.mul_le_mul_left count (Nat.le_add_left (l.gadgets*l.countWidth) l.gadgets)
  omega

private theorem row_charge (o : Owned) (w : ℕ) (pos : ∀ s ∈ o.field.spans, 0 < s.bits.length) :
    o.charge w ≤ 200*(w+1)*(activeWidth o.field.spans+1)+7*o.field.tail.length := by
  have rows := Nat.mul_le_mul_left (20+11*w) (Nat.add_le_add_right (span_count o.field.spans pos) 1)
  change 1+readOwned.slots+(4+((20+11*w)*(o.field.spans.length+1)+7*activeWidth o.field.spans+7*o.field.tail.length))+publish.slots ≤ _
  have read : readOwned.slots=30 := by decide
  have out : publish.slots=6 := by decide
  rw [read,out]
  nlinarith only [rows,Nat.zero_le (w*activeWidth o.field.spans),Nat.zero_le w]

/-- The instruction-level budget in `prepare_run`, with charges for the true
owned cell spans, report bits and populated row headers. -/
theorem team_prepare {C count : ℕ} (owner : Fin C → ℕ) (team w volume reports : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (f : Fin C → Field) (os : ℕ → Owned)
    (fields : ∀ i : Fin count, (os i.val).field=f (order i).val)
    (pos : ∀ c, owner c=team → ∀ s ∈ (f c).spans, 0 < s.bits.length)
    (load : assignedSum owner team (fun c => activeWidth (f c).spans) ≤ volume)
    (tail : assignedSum owner team (fun c => (f c).tail.length) ≤ reports) :
    setup.slots+(∑ i ∈ Finset.range count, (os i).charge w)+1 ≤ 40+200*(w+1)*(C+volume)+7*reports := by
  have nrows : count ≤ C :=
    (Fintype.card_fin count ▸ Fintype.card_le_of_injective (fun i => (order i).val)
      (Subtype.val_injective.comp order.injective)).trans_eq (Fintype.card_fin C)
  have hs (i : Fin count) := row_charge (os i.val) w (fields i ▸ pos (order i).val (order i).property)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)
  simp only [fields,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,mul_one] at sum
  rw [←owned_sum owner team order] at load tail
  have both := Nat.mul_le_mul_left (200*(w+1)) (Nat.add_le_add load nrows)
  rw [Nat.add_comm volume C] at both
  have seven := Nat.mul_le_mul_left 7 tail
  rw [← Fin.sum_univ_eq_sum_range]
  have st : setup.slots ≤ 39 := by decide
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorProducedCharge.lean
section

/-! # Native charge for the produced tasks with compressed exterior inputs

The seven-word row producer uses global cell ordinals in the physical owner
table. Its cost can therefore be summed in the same cell order as the
group-schedule geometry and delivery bounds. Each compressed field contributes
its encoded prefix and its actual count and individual-use suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open DiagonalTallyCellReports VPVNP.BurstRAM

private theorem assigned_cell_count {n m : ℕ} (same : n=m) (owner cost : ℕ → ℕ) (team : ℕ) :
    assignedSum (fun c : Fin n => owner c.val) team (fun c => cost c.val) =
      assignedSum (fun c : Fin m => owner c.val) team (fun c => cost c.val) := by
  subst m
  rfl

/-- Bound the native initializer and call-directory charges of the actual
compacted rows using the two geometry sorts, the scheduled deliveries, the
encoded supplied prefixes, and the original per-use power slots. -/
theorem prepared_nativeCharge_le {Site E I A : Type} [Fintype A] {s dim blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (hw : 0 < w) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout) (cells : ℕ → Owned)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cellCount : l.cells=g.cells) (teamId : l.team=team.val)
    (T : LiveWords.Template E I Site s (g.cells+1)) (site : Fin s → Fin (g.cells+1)) (arg : E → ℕ)
    (fields : Fin s → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (T.directory site arg fields))
    (p d : ℕ) (pf : (g.cells+1)+T.atoms.length+(g.cells+1) ≤ 2^p)
    (df : (g.cells+1)+(Schema.coords T.chunkLabels.length).length+(g.cells+1) ≤ 2^d)
    (rl : ReportLayout) (r : Fin g.cells → ReportCell rl) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c : Fin g.cells, (places c.val).reports.length=rl.gadgets)
    (digits : ∀ c : Fin g.cells, ∀ v ∈ (places c.val).reports, v.length=rl.countWidth)
    (tail : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.tail.length=(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1)
      (fun _ => description) recv incoming)
    (f : CellDispatch.Frame) (m mt : Memory w)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells places geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (limit R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    (∀ c : Fin g.cells, l.owner mem c.val=owner c) →
    assignedSum owner team.val (fun c => (cells c.val).field.prefix.length) ≤ limit →
    (∀ c, owner c=team.val → extra c.val=bindingRows (r c).bundles (cursor c)) →
    (∀ c, owner c=team.val → bundleInputs w rl description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    Supplement.Batch.nativeCharge (supplementalRow l mem sl cells places geom extra) f mt (l.before mem l.cells) ≤
      64+11*f.count+100*(l.before mem l.cells)+
        308*(2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+limit+R*(H*B)) := by
  intro owner owners supplied bindings input original
  let compact (c : Fin g.cells) := (cells c.val).placed sl (places c.val)
  have exterior (c : Fin g.cells) (hc : owner c=team.val) : (compact c).external.length =
      (cells c.val).field.prefix.length+(r c).tailWidth := by
    change (cells c.val).field.bytes.length = _
    rw [Field.bytes_eq,List.length_append,tail c hc]
  have shapes := TypedBatch.real_geometry_counts_of_footprint T site arg fields places shape pf df
  have units := TypedBatch.prepared_by_width schedule image team X w description positive pass
    compact p d shapes rl r cursor bundleBase memory rc digits (fun c => (cells c.val).field.prefix.length)
    limit exterior hidden bundles R H B supplied input original
  let cost (c : ℕ) := Supplement.units ((cells c).placed sl (places c)) (extra c) w description
  have paid : assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team (fun c => cost c.val) ≤
      2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+limit+R*(H*B) := by
    rw [assigned_cell_count cellCount (l.owner mem) cost,teamId,show (fun c : Fin g.cells => l.owner mem c.val)=owner
      from funext owners]
    apply le_trans _ units
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    apply Finset.sum_le_sum
    intro c hc
    change Supplement.units (compact c) (extra c.val) w description ≤ _
    rw [bindings c (Finset.mem_filter.mp hc).2]
  have native := produced_nativeCharge_le l mem sl cells places geom extra description f m mt hw stored body
  exact native.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 308 paid) _)

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSparseInput.lean
section

/-! # The prepared finite field evaluator on actual compressed cell arguments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.TypedTaskBuilder
open RoutingISA.CellPacket RoutingISA.CellPacket.Supplement
open scoped Classical

variable {Site : Type} {F : Type*} [Fintype F]

/-- The local scalar packer reads the raw report suffix of the physical sparse
field. The signed validator restores the dense mathematical input by its true
global cell ordinal. -/
noncomputable def sparseInputs (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (fields : ℕ → SparseExterior.Field) (digits : ℕ → ℕ)
    (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool) : Cells.Inputs F :=
  { inputs l raw owned (fun i => (fields (globalCell l raw i)).prefix) digits claims with
    cells := fun c => { TypedBatch.cellInput (owned (l.before raw c)).placed with external := (fields c).values } }

/-- The metadata retained across the sparse pass, including the actual tail
width at the original dense-bank header and the true call owner. -/
def SparseMetaOutside (l : TypedTaskBuilder.Layout) (sl : SparseExterior.Layout) (rows : ℕ → SparseExterior.Owned) : Prop :=
  ∀ j < sl.count,
    (∀ k < 112, (rows j).Outside sl j (l.frame+k)) ∧
    (∀ k < 8, (rows j).Outside sl j (l.control+k)) ∧
    (∀ k < l.cells, (rows j).Outside sl j (l.tails+k) ∧ (rows j).Outside sl j (l.call k))

/-- The real sparse pass publishes the typed row's encoded pointer and length.
The original scalar metadata and the protected patched descriptors suffice,
including when the logical supplied bank contains unoccupied positions. -/
theorem sparsePrepared {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (src : ℕ → Supplement.Batch.Owned Site)
    (sl : SparseExterior.Layout) (os : ℕ → SparseExterior.Owned) (fields : ℕ → SparseExterior.Field)
    (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (ptr : (pub 0).val=l.frame) (frame : l.Fields (readings m)) (width : (m (l.frame+30)).val=w)
    (num : (m (l.frame+90)).val=l.before raw l.cells) (count : sl.count=l.before raw l.cells)
    (tasks : sl.tasks=l.tasks) (post : readings mt=SparseExterior.written sl os (readings m) sl.count)
    (safe : SparseExterior.Protected sl os (fun i => (src i).typed)) (apart : SparseMetaOutside l sl os)
    (room : l.Room raw w) (arena : l.Arenas raw w (fun i => (os i).typed sl (src i).typed))
    (control : l.SourceRange l.control 8) (tails : l.SourceRange l.tails l.cells)
    (header : ∀ i < sl.count, (src i).typed.Stored m sl.tasks i)
    (desc : ∀ i < sl.count, WordsAt (readings m) (src i).typed.cell.descriptorBase (descriptors (src i).typed.cell.chunks))
    (chunks : ∀ i < sl.count, ∀ c ∈ (src i).typed.cell.chunks, c.Stored (readings m))
    (owner : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c)
    (call : ∀ i < sl.count, (src i).callRow=l.call (globalCell l raw i))
    (zero : ∀ i < sl.count, (src i).extra=[])
    (field : ∀ i < sl.count, (os i).field=fields (globalCell l raw i))
    (data : ∀ i < sl.count, (fields (globalCell l raw i)).tail=FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < sl.count, (m (l.tails+globalCell l raw i)).val=(FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < sl.count, 2*digits i*Fintype.card F < nativeClock n)
    (cap : ∀ i < sl.count, (((os i).typed sl (src i).typed).cell.burst w).length ≤ TeamScales.width n (1/2))
    (legal : ∀ i < sl.count, (src i).placed.directory.ProfileWidths ∧
      SparseExterior.clock w (src i).placed.directory (src i).placed.privateWires (os i).field ≤ n^25) :
    let rows := fun i => (os i).supplemental sl (src i)
    Cells.Prepared (sparseInputs l raw rows fields digits claims) pub mt n (.sparse fields) := by
  intro rows
  have keep (a : ℕ) (h : ∀ j < sl.count, (os j).Outside sl j a) : readings mt a=readings m a := by
    rw [post]; exact SparseExterior.written_preserve sl os (readings m) (i:=0) (Nat.zero_le _) _ (fun j _ hj => h j hj)
  have outer (j : ℕ) (hj : j<112) := keep (l.frame+j) (fun i hi => (apart i hi).1 j hj)
  have inner (j : ℕ) (hj : j<8) := keep (l.control+j) (fun i hi => (apart i hi).2.1 j hj)
  have live : l.Fields (readings mt) := by
    constructor
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := frame.outer
      exact ⟨(outer 0 (by decide)).trans a,(outer 7 (by decide)).trans b,(outer 14 (by decide)).trans c,
        (outer 15 (by decide)).trans d,(outer 72 (by decide)).trans e,(outer 87 (by decide)).trans f,
        (outer 89 (by decide)).trans g,(outer 92 (by decide)).trans h⟩
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := frame.header
      exact ⟨(inner 0 (by decide)).trans a,(inner 1 (by decide)).trans b,(inner 2 (by decide)).trans c,
        (inner 3 (by decide)).trans d,(inner 4 (by decide)).trans e,(inner 5 (by decide)).trans f,
        (inner 6 (by decide)).trans g,(inner 7 (by decide)).trans h⟩
  have dispatch : CellDispatch.Frame.ofMemory pub mt=⟨l.team,l.calls,l.cells⟩ := by
    unfold CellDispatch.Frame.ofMemory; rw [ptr]
    congr 1
    · exact live.outer.1
    · exact live.outer.2.2.1
    · exact live.outer.2.2.2.1
  have address (i : ℕ) : (CellDispatch.Frame.ofMemory pub mt).address i=l.call i := by
    rw [dispatch]; simp [CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
  have rank (c : ℕ) (hc : c < (CellDispatch.Frame.ofMemory pub mt).count)
      (hm : (mt ((CellDispatch.Frame.ofMemory pub mt).address c)).val=(CellDispatch.Frame.ofMemory pub mt).team) :
      l.before raw c<sl.count ∧ globalCell l raw (l.before raw c)=c := by
    rw [address,dispatch] at hm
    rw [dispatch] at hc
    have chosen : l.owner raw c=l.team :=
      (owner c hc).symm.trans ((keep _ (fun j hj => ((apart j hj).2.2 c hc).2)).symm.trans hm)
    exact ⟨count ▸ l.before_strict raw hc chosen,global_at l raw hc chosen⟩
  have stored (i : ℕ) (hi : i<sl.count) := SparseExterior.stored_after sl os (fun j => (src j).typed) m mt post safe
    i hi (header i hi) (desc i hi) (chunks i hi)
  have owned (i : ℕ) (hi : i<l.before raw l.cells) : i<sl.count := count ▸ hi
  refine ⟨ptr,live,(outer 30 (by decide)).trans width,(outer 90 (by decide)).trans num,
    room,arena,control,tails,fun _ _ => rfl,?_,?_,?_,?_,fun _ _ => rfl,?_,?_,?_⟩
  · intro i hi
    exact tasks ▸ (stored i (owned i hi)).1
  · intro i hi
    exact (stored i (owned i hi)).2
  · intro i hi
    change (os i).field.bytes=(fields (globalCell l raw i)).prefix++FiniteScalarRounds.stream F (claims i)
    rw [field i (owned i hi),SparseExterior.Field.bytes_eq,data i (owned i hi)]
  · intro i hi
    have bound := (global_spec l raw hi).1
    exact (keep _ (fun j hj => ((apart j hj).2.2 _ bound).1)).trans (tail i (owned i hi))
  · intro i hi; exact scalar i (owned i hi)
  · refine ⟨?_,fun i hi => cap i (owned i hi)⟩
    intro c hc hm
    obtain ⟨hi,e⟩ := rank c hc hm
    let i := l.before raw c
    have index : i < l.before raw l.cells := count ▸ hi
    refine ⟨i,index,(call i hi).trans ((congrArg l.call e).trans (address c).symm),?_⟩
    change (Supplement.task (src i).layout ((os i).placed sl (src i).placed) (src i).geometry (src i).extra).payload =
      CellSparse.Packet.input (src i).placed.directory (src i).placed.privateWires (fields c).bytes
    rw [Supplement.payload_eq,zero i hi,List.append_nil]
    change CellSparse.Packet.input _ _ (os i).field.bytes=_
    rw [field i hi,e]
    rfl
  · intro c hc hm
    obtain ⟨hi,e⟩ := rank c hc hm
    let i := l.before raw c
    have valid := legal i hi
    rw [field i hi,e] at valid
    exact ⟨valid.1,valid.2,rfl⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorSignedScales.lean
section

/-! # The rounded team clock for the physical sparse argument path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamScales VPVNP CellPacketGeometry

/-- Sum the actual prepared-call, sparse exterior and occurrence allowances.
Each coefficient is independent of the stretched batch length and the team. -/
theorem sparse_cell_charge {p d w X R H B global localCount units prefixSize prepared compression reports : ℕ}
    (fit : global ≤ 2^p) (localFit : localCount ≤ global)
    (encoded : prefixSize ≤ 6*(w+1)*(2*(1000000*X/256)+X+global))
    (mass : units ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+prefixSize+R*(H*B))
    (typed : prepared ≤ 64+11*global+100*localCount+308*units)
    (sparse : compression ≤ 40+200*(w+1)*(global+(2*(1000000*X/256)+X))+7*(2^p+R*(H*B)))
    (occurrence : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(H*B))) :
    prepared+compression+reports ≤ 5000*((w+1)*(2^p+2^d))+700000000*((w+1)*X)+500*(R*(H*B)) := by
  let G := (w+1)*(2^p+2^d)
  let L := (w+1)*X
  have pub : 2^p ≤ G := (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega))
  have one : 1 ≤ 2^p := Nat.one_le_two_pow
  have live : X ≤ L := Nat.le_mul_of_pos_left _ (by omega)
  have geo : (w+1)*global ≤ G := Nat.mul_le_mul_left _ (fit.trans (Nat.le_add_right ..))
  have div : 1000000*X/256 ≤ 4000*X := by omega
  have volume : (w+1)*(2*(1000000*X/256)+X) ≤ 8001*L :=
    (Nat.mul_le_mul_left (w+1) (show 2*(1000000*X/256)+X ≤ 8001*X by omega)).trans_eq (by dsimp only [L]; ring)
  rw [Nat.mul_assoc,Nat.mul_add] at encoded
  rw [Nat.mul_assoc 200,Nat.mul_add (w+1),Nat.mul_add 7] at sparse
  rw [Nat.mul_assoc 2,Nat.mul_assoc 18] at mass
  change units ≤ 2*G+18*L+2*X+prefixSize+R*(H*B) at mass
  change prepared+compression+reports ≤ 5000*G+700000000*L+500*(R*(H*B))
  omega

/-- Apply the real geometry and word-size allowances to the actual RLE schedule. -/
theorem sparse_cell_scale (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D) (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ 5000*((w+1)*(2^p+2^d)) + 700000000*((w+1)*exterior ξ r n) + 500*positions) :
    (cost : ℝ) ≤ 5000*A*publicWork a α r n R+(700000000*L+500)*localWork a D α ξ r n R := by
  simpa using cell_scale 5000 700000000 500 p d k u b w a D n r R α ξ A L hL hn hr hξ hD bw ww
    geo words positions origin cost physical

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSparseReportDelivery.lean
section

/-! # Paying for the actual opaque and report-bundle rows in the signed input clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.Layout

/-- The original ordinal and the attained receiver of every opaque box in a real
cell of the published geometry. -/
structure OriginalBoxRows {C : ℕ} (d : Packing.Directory.Layout) (pp : ℕ → ℕ × ℕ)
    (places : Fin C → RoutingISA.CellPacket.Placed (Fin d.entries)) where
  /-- Distinct placed boxes are distinct originally transmitted inputs. -/
  entry : ((c : Fin C) × Fin ((places c).boxes.filterMap Sum.getRight?).length) ↪ Fin d.entries
  /-- The original directory entry was sent to this box's actual cell. -/
  received : ∀ z, (pp (entry z).val).1=z.1.val

end Packing.Directory.Layout

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords Packing.Directory Cube.TeamRowClock RoutingISA
open scoped Classical

variable {a C cap d t : ℕ} {R B U V E A : Type} (dir : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (recv : A → Fin (C+1)) (width : A → ℕ)
    (located : RowLocations (dir.directory pp lp) Fin.val recv width)
    (tail : 0<dir.literal/2) (short : dir.description≤dir.literal/2)
    (S : Schema R B) (L : Schema U V) (entry : Fin dir.entries ↪ Fin a) (known : Fin a → List (List Factor))
    (sh : ∀ i, (S.tags i).length≤cap) (lh : ∀ i, (L.tags i).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (arg : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local_atom "G" => directory S L (originalBoxes entry known) sh lh priv rep arg x y cells off box

set_option maxHeartbeats 900000 in
/-- Each opaque source occurrence on the complete physical cell array uses
its unique transmitted entry. Surjectivity of the real-cell enumeration
ensures that the spare cell cannot introduce an additional opaque source. -/
noncomputable def placedBoxBitDelivery (places : Fin (C+1) → CellPacket.Placed (Fin dir.entries))
    (shape : ∀ c, (places c).boxes=(G).cellBoxes c) (whereSent : ∀ j, (pp j.val).1=(cells (entry j)).val) :
    BitDelivery (fun z : (c : Fin (C+1)) × Fin ((places c).boxes.filterMap Sum.getRight?).length => z.1)
      (fun _ => dir.description) recv width := by
  let occ := (G).deliveryEmbedding (original_once S L entry known sh lh priv rep arg x y cells off box)
  let ordinal (c : Fin (C+1)) : Fin ((places c).boxes.filterMap Sum.getRight?).length ≃
      Fin (((G).cellBoxes c).filterMap Sum.getRight?).length := finCongr (by rw [shape c])
  let convert := Equiv.sigmaCongrRight ordinal
  let original := originalDelivery S L entry known sh lh priv rep arg x y cells off box
  apply dir.privateBitDelivery pp lp _ (convert.toEmbedding.trans occ) Fin.valEmbedding recv width located _ tail short
  intro z
  obtain ⟨j,hj⟩ := originalDelivery_surjective S L entry known sh lh priv rep arg x y cells off box (occ (convert z))
  have same : (⟨j.1.castSucc,j.2⟩ : (c : Fin (C+1)) × Fin (((G).cellBoxes c).filterMap Sum.getRight?).length) =
      convert z := occ.injective hj
  have cell : j.1.val=z.1.val := congrArg (fun q => q.1.val) same
  have answer := originalDelivery_receiver S L entry known sh lh priv rep arg x y cells off box j
  exact (whereSent _).trans ((congrArg (fun u => (cells (entry u)).val) hj.symm).trans ((congrArg Fin.val answer).trans cell))

/-- Recover the precise original transmission ordinal and its attained receiver
for every placed opaque site visited by the real-cell scanner. -/
noncomputable def originalPlacedRows (places : Fin C → CellPacket.Placed (Fin dir.entries))
    (shape : ∀ c, (places c).boxes=(G).cellBoxes c.castSucc)
    (whereSent : ∀ j, (pp j.val).1=(cells (entry j)).val) : dir.OriginalBoxRows pp places := by
  let ordinal (c : Fin C) : Fin ((places c).boxes.filterMap Sum.getRight?).length ≃
      Fin (((G).cellBoxes c.castSucc).filterMap Sum.getRight?).length := finCongr (by rw [shape c])
  let convert := Equiv.sigmaCongrRight ordinal
  let original := originalDelivery S L entry known sh lh priv rep arg x y cells off box
  refine ⟨convert.toEmbedding.trans original,fun z => ?_⟩
  exact (whereSent _).trans (congrArg Fin.val (originalDelivery_receiver S L entry known sh lh priv rep arg x y cells off box (convert z)))

/-- Each hidden box of a real cell occupies the corresponding installed native
private row. The terminal sorter's spare cell has no processor visit. -/
noncomputable def realPlacedBoxBitDelivery (realRecv : A → Fin C)
    (locations : RowLocations (dir.directory pp lp) Fin.val realRecv width)
    (places : Fin C → CellPacket.Placed (Fin dir.entries))
    (shape : ∀ c, (places c).boxes=(G).cellBoxes c.castSucc)
    (whereSent : ∀ j, (pp j.val).1=(cells (entry j)).val) :
    BitDelivery (fun z : (c : Fin C) × Fin ((places c).boxes.filterMap Sum.getRight?).length => z.1)
      (fun _ => dir.description) realRecv width := by
  let r := originalPlacedRows dir pp S L entry known sh lh priv rep arg x y cells off box places shape whereSent
  exact dir.privateBitDelivery pp lp _ r.entry Fin.valEmbedding realRecv width locations r.received tail short

end CellPacketGeometry.History

namespace Packing.Directory

open Cube.TeamRowClock Packing.BundleDirectory

/-- Each guessed report row preserves the source-bundle count of its cell.
Its sampled digits can vary while the actual original-entry and byte map
continue to give the delivery charge. -/
noncomputable def Layout.reportBitDelivery {C N : ℕ} {A : Type} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (home : Fin N → Fin C) (count : Fin C → ℕ)
    (grouped : ∀ c, count c=(sourceRows home c.val).length)
    (entry : Fin N ↪ Fin d.entries) (placed : ∀ j, (pp (entry j)).1=(home j).val)
    (recv : A → Fin C) (width : A → ℕ) (rows : RowLocations (d.directory pp lp) Fin.val recv width)
    (tail : 0<d.literal/2) (short : d.description≤d.literal/2) :
    BitDelivery (fun j : (c : Fin C) × Fin (count c) => j.1) (fun _ => d.description) recv width := by
  let ungroup := (Equiv.sigmaCongrRight fun c => finCongr (grouped c)).trans (sourceEquiv home)
  apply d.privateBitDelivery pp lp _ (ungroup.toEmbedding.trans entry) Fin.valEmbedding recv width rows _ tail short
  intro j
  change (pp (entry (ungroup j))).1=j.1.val
  rw [placed]
  exact mem_sourceRows.mp (List.get_mem (sourceRows home j.1.val) (finCongr (grouped j.1) j.2))

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorMergedSparseScore.lean
section

/-! # Logical merged cell scores on the real compressed argument memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c=u})
  {Orig : Type} (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (src : ℕ → Batch.Owned Orig)
  (sl : SparseExterior.Layout) (os : ℕ → SparseExterior.Owned) (fields : ℕ → SparseExterior.Field)
  (claim : ℕ → Fin (Fintype.card F) → Fin digits → Bool)
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i
local notation3 "X₀" => Reports.sparseInputs l raw (fun i => (os i).supplemental sl (src i)) fields (fun _ => digits) claim
local notation "global" i => TypedTaskBuilder.globalCell l raw (Fin.val i)

/-- The sparse argument writer changes the two external operand fields only.
The original geometry and private extent remain the validator's, while the
new compressed field gives the logical delivered endpoints and raw suffix. -/
theorem sparse_rowInputs (count : l.before raw l.cells=rows.length)
    (geometry : ∀ i : Fin rows.length, (src i.val).placed.directory=Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : ∀ i : Fin rows.length, (src i.val).placed.privateWires=(site₀ i).work)
    (delivered : ∀ i : Fin rows.length, let e := fields (global i)
      SparseExterior.expand e.width [] 0 e.spans=List.ofFn (input₀ i))
    (tail : ∀ i : Fin rows.length, (fields (global i)).tail=FiniteScalarRounds.stream F (claim i.val)) :
    RowInputs V R bank z u digits rows order X₀ (fun i => claim i.val) := by
  have rank (i : Fin rows.length) : l.before raw (global i)=i.val :=
    (TypedTaskBuilder.global_spec l raw (i.isLt.trans_eq count.symm)).2.2
  refine ⟨count,?_,?_,?_,fun _ => rfl,fun _ _ _ => rfl⟩
  · intro i
    change (src (l.before raw (global i))).placed.directory=_
    rw [rank]
    exact geometry i
  · intro i
    change (src (l.before raw (global i))).placed.privateWires=_
    rw [rank]
    exact work i
  · intro i
    let e := fields (global i)
    change SparseExterior.expand e.width e.tail 0 e.spans=_
    rw [SparseExterior.expand_append_tail,delivered i,tail i]

/-- The native signed and scalar host factors on the actual rewritten sparse
memory. The stored owner bytes survive both the descriptor splice and the
subsequent compression pass. -/
theorem sparse_hostFactor {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (published : readings m=l.published raw) (splice : Reports.MetaOutside l (l.before raw l.cells) src)
    (post : readings mt=SparseExterior.written sl os
      (readings (Batch.written m (fun j => (src j).cell) (l.before raw l.cells))) sl.count)
    (safe : Reports.SparseMetaOutside l sl os)
    (ready : Cells.Prepared X₀ pub mt n (.sparse fields))
    (facts : RowInputs V R bank z u digits rows order X₀ (fun i => claim i.val)) :
    (X₀).hostFactor pub mt=∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i.val) := by
  apply hostFactor_rowScore_memory V R bank z u digits rows order X₀ (fun i => claim i.val) facts pub mt
  · unfold CellDispatch.Frame.ofMemory
    rw [ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  · intro c hc
    let patched := Batch.written m (fun j => (src j).cell) (l.before raw l.cells)
    let a := l.call c
    have preserved := SparseExterior.written_preserve sl os (readings patched) (i:=0) (Nat.zero_le sl.count)
      a (fun j _ hj => ((safe j hj).2.2 c hc).2)
    have spliceKept := Batch.preserve m (fun j => (src j).cell) (i:=0) (Nat.zero_le (l.before raw l.cells))
      a (fun j _ hj => ((splice j hj).2.2 c hc).2)
    change readings mt a=l.owner raw c
    exact (congrFun post a).trans (preserved.trans ((congrArg Fin.val spliceKept).trans
      ((congrFun published a).trans (l.published_owner raw ready.room hc))))

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorProgramCharge.lean
section

/-! # The signed cell clock on the native sparse call and report programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses Packing.Directory
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open DiagonalTallyCellReports Diagonal.ExternalSew.Fragments VPVNP.BurstRAM

/-- Identify the native compact task ordinals with the global cells selected by
the actual group-schedule owner words. -/
noncomputable def programOrder {C : ℕ} (l : CellControlRows.Layout) (mem : ℕ → ℕ)
    (owner : Fin C → ℕ) (team : ℕ) (cellCount : l.cells=C) (teamId : l.team=team)
    (owners : ∀ c : Fin C, l.owner mem c.val=owner c) :
    Fin (l.before mem l.cells) ≃ {c : Fin C // owner c=team} :=
  (TypedTaskBuilder.ownedOrder l.toLayout mem).symm.trans ((finCongr cellCount).subtypeEquiv
    (fun c => by change l.owner mem c.val=l.team ↔ owner (Fin.cast cellCount c)=team
                 rw [←owners,teamId]; rfl))

/-- The numeric ordinal used by the exterior encoder and the report scan is the
global cell returned by the seven-word row producer. -/
theorem programOrder_val {C : ℕ} (l : CellControlRows.Layout) (mem : ℕ → ℕ)
    (owner : Fin C → ℕ) (team : ℕ) (cellCount : l.cells=C) (teamId : l.team=team)
    (owners : ∀ c : Fin C, l.owner mem c.val=owner c) (i : Fin (l.before mem l.cells)) :
    ((programOrder l mem owner team cellCount teamId owners i).val).val =
      TypedTaskBuilder.globalCell l.toLayout mem i.val := by
  rw [TypedTaskBuilder.globalCell,dite_eq_left i.isLt]
  rfl

/-- Bound the three native argument passes, the probes of their published bursts,
and report preparation in the true compact cell order. All encoded and expanded
loads are charged to the crossing ends, installed deliveries and original power slots. -/
theorem programCharge_le {Site E I A P : Type} [Fintype A] [Fintype P]
    {s dim blocks b K h z ne np nc : ℕ} {bits : P → ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (hw : 0 < w) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (N : Network z P bits) (host : N.Site → Fin g.cells) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : HostScatter.Layout) (bank supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool)
    (rect : CableRows N host edgeID portID cables bank)
    (installed : RowLocations rows (Fin.val : Fin g.cells → ℕ) recv incoming)
    (cap : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ blocks*(h*b))
    (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout) (cells : ℕ → Owned)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cellCount : l.cells=g.cells) (teamId : l.team=team.val) (rowCount : sl.count=l.before mem l.cells)
    (source : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.spans=spans (stream cables bank supplied rows) data c.val)
    (ordered : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → Ordered (cells c.val).field.width 0 (cells c.val).field.spans)
    (width : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.width<2^w)
    (T : LiveWords.Template E I Site s (g.cells+1)) (site : Fin s → Fin (g.cells+1)) (arg : E → ℕ)
    (fields : Fin s → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (T.directory site arg fields))
    (p d : ℕ) (pf : (g.cells+1)+T.atoms.length+(g.cells+1) ≤ 2^p)
    (df : (g.cells+1)+(Schema.coords T.chunkLabels.length).length+(g.cells+1) ≤ 2^d)
    (rl : ReportLayout) (r : Fin g.cells → ReportCell rl) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c : Fin g.cells, (places c.val).reports.length=rl.gadgets)
    (digits : ∀ c : Fin g.cells, ∀ v ∈ (places c.val).reports, v.length=rl.countWidth)
    (tail : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.tail.length=(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1)
      (fun _ => description) recv incoming)
    (pub : Arg → Word w) (m mt : Memory w) (frameCount : (CellDispatch.Frame.ofMemory pub m).count=g.cells)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells places geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (R H B : ℕ) (q : ReportCursor) (base : ℕ) (reportMem : ℕ → ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    ∀ owners : ∀ c : Fin g.cells, l.owner mem c.val=owner c,
    let order := programOrder l mem owner team.val cellCount teamId owners
    let reportRows := List.ofFn (fun i => r (order i).val)
    let os := fun i => cells (TypedTaskBuilder.globalCell l.toLayout mem i)
    let tasks := fun i => (supplementalRow l mem sl cells places geom extra i).typed
    (∀ c, owner c=team.val → extra c.val=bindingRows (r c).bundles (cursor c)) →
    (∀ c, owner c=team.val → bundleInputs w rl description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    cellInputs w description reportRows q base reportMem →
    Evaluator.ScheduleClock.sparseCallTicks sl os tasks (CellDispatch.Frame.ofMemory pub m) mt (l.before mem l.cells)+
      (prepareSetup.slots+cellTicks reportRows q+(writeFrame 32 60 61 35).slots) ≤
      5000*((w+1)*(2^p+2^d))+700000000*((w+1)*X)+500*(R*(H*B)) := by
  intro owner owners order reportRows os tasks bindings bundleInput original reportInput
  let field (c : Fin g.cells) := (cells c.val).field
  let volume := 2*(1000000*X/256)+X
  let limit := assignedSum owner team.val (fun c => (field c).prefix.length)
  have spansEq (c : Fin g.cells) (hc : owner c=team.val) : (field c).spans = _ := source c hc
  have active : assignedSum owner team.val (fun c => activeWidth (field c).spans) ≤ volume := by
    apply le_trans _ (active_load N host edgeID portID ord cables bank supplied rows data rect installed schedule image team X pass cap)
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    exact Finset.sum_le_sum fun c hc => (congrArg activeWidth (spansEq c (Finset.mem_filter.mp hc).2)).le
  have pos (c : Fin g.cells) (hc : owner c=team.val) (s : Span) (hs : s ∈ (field c).spans) : 0 < s.bits.length :=
    stream_positive cables bank supplied rows data c.val s (spansEq c hc ▸ hs)
  have prefixBound := team_prefix owner team.val w volume field ordered width pos active
  obtain ⟨publicWords,_⟩ := TypedBatch.real_geometry_counts_of_footprint T site arg fields places shape pf df owner team.val
  have tails : assignedSum owner team.val (fun c => (field c).tail.length) ≤ 2^p+R*(H*B) := by
    change assignedSum owner team.val (fun c => (cells c.val).field.tail.length) ≤ _
    apply le_trans _ (team_tails owner team.val order rl r (fun c => places c.val) rc digits publicWords original)
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    exact Finset.sum_le_sum fun c hc => (tail c (Finset.mem_filter.mp hc).2).le
  have rowFields (i : Fin (l.before mem l.cells)) : (os i.val).field=field (order i).val := by
    dsimp only [os,field]
    rw [programOrder_val l mem owner team.val cellCount teamId owners i]
  have compression := team_prepare owner team.val w volume (2^p+R*(H*B)) order field os rowFields pos active tails
  have native := prepared_nativeCharge_le schedule image team X w description hw positive pass l mem sl cells places geom
    extra cellCount teamId T site arg fields shape p d pf df rl r cursor bundleBase memory rc digits tail hidden bundles
    (CellDispatch.Frame.ofMemory pub m) m mt stored body limit R H B owners le_rfl bindings bundleInput original
  rw [frameCount] at native
  have incomingLoad := (assigned_input_bounds schedule image team X pass).1
  have reports := occurrence_charge owner team.val w description X positive order rl r recv incoming incomingLoad bundles
    (fun c => places c.val) publicWords rc digits R H B original q base reportMem reportInput
  have charged := Evaluator.sparse_cell_charge (by omega : g.cells≤2^p)
    ((l.before_le mem l.cells).trans_eq cellCount) prefixBound le_rfl native compression reports
  have actual : tasks = fun i => (os i).typed sl (Supplement.Batch.produced l mem places geom extra i).typed := rfl
  rw [actual,Evaluator.ScheduleClock.sparseCallTicks_eq_nativeCharge sl os (Supplement.Batch.produced l mem places geom extra),
    rowCount]
  exact charged

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSparseReports.lean
section

/-! # Physical operands after every real sparse field-report preparation

The genuine producer, bucket, patch and compression images determine a
word RAM at each field report. A proof on that computed image supplies
all rows and cube operands for the team, uniformly across returning paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open Crossing Packing FiniteDiagonal VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM
open scoped BigOperators Classical

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w}

/-- Word RAM of the computed five-stage result at the chosen report bits. -/
noncomputable def Inputs.imageMemory (a : Inputs pub m) : Memory w := fun i => word w (a.image i)

/-- Each actual final memory equals this word RAM at every address. -/
theorem Inputs.eq_imageMemory (a : Inputs pub m) (out : Memory w) (same : readings out=a.image) :
    out=a.imageMemory := by
  funext i
  apply Fin.ext
  change (out i).val=(word w (a.image i)).val
  have atI := congrFun same i
  change (out i).val=a.image i at atI
  rw [←atI,word_val _ _ (out i).isLt]

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable {D n b h K t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  {l : Reports.Layout} {rows : List Reports.Row} (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c=u})
  (start : Reports.Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w) (fields : l.scalars=Fintype.card F)
  (a : ∀ c : TaskReadback.Matrices F l.digits rows, Inputs pub ((Reports.Start.matrixEquiv start mac s F fields) c).val.2.2)
  (ready : ∀ c, (a c).Ready) (Y : CubePacket.Inputs n b h K t F)
  (length previous ticks : ℕ)

local_atom "Values" => TaskReadback.Matrices F l.digits rows

include ready in
/-- Native reports and all physical private-call operands, from numerical
source conditions on the actual computed compression image. Each report can
have its own sparse description for the same physical driver. -/
theorem preparedReports
    (operands : ∀ c : Values, let final := (a c).imageMemory
      ∃ (X : Cells.Inputs F) (sparse : ℕ → SparseExterior.Field),
        Cells.Prepared X pub final length (.sparse sparse) ∧ CubePacket.Prepared Y pub final ∧ CubePacket.Sources Y X.layout ∧
        Merged.RowInputs V R bank z u l.digits rows order X c ∧
        (∀ i < X.layout.cells, (final (X.layout.call i)).val=X.layout.owner X.publicMem i) ∧
        previous+(Reports.setup.slots+Reports.ticks rows+(a c).cost)+X.validatorCost pub final+X.scalarCost+Y.cost ≤ ticks) :
    ∃ E : Values ≃ Returns prepareSparseTasks pub mac s m, ∀ c, let out := E c
      (∀ i : Fin rows.length, ((Reports.rebit rows (out.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
        FiniteScalarRounds.stream F (c i)) ∧
      ∃ (X : Cells.Inputs F) (sparse : ℕ → SparseExterior.Field),
        Cells.Prepared X pub out.val.2.2 length (.sparse sparse) ∧ CubePacket.Prepared Y pub out.val.2.2 ∧
        CubePacket.Sources Y X.layout ∧ Merged.RowInputs V R bank z u l.digits rows order X c ∧
        CellDispatch.Frame.ofMemory pub out.val.2.2=⟨X.layout.team,X.layout.calls,X.layout.cells⟩ ∧
        (∀ i < X.layout.cells, (out.val.2.2 (X.layout.call i)).val=X.layout.owner X.publicMem i) ∧
        previous+traceCost out.val.1+X.validatorCost pub out.val.2.2+X.scalarCost+Y.cost ≤ ticks := by
  let E := matrixReturns start mac s F fields a ready
  refine ⟨E,fun c => ⟨matrixReturns_bits start mac s F fields a ready c,?_⟩⟩
  obtain ⟨X,desc,ok,cube,sites,host,owners,time⟩ := operands c
  obtain ⟨_,_,_,cost,_,image⟩ := matrixReturns_spec start mac s F fields a ready c
  change traceCost (E c).val.1 ≤ Reports.setup.slots+Reports.ticks rows+(a c).cost at cost
  have memEq : (E c).val.2.2=(a c).imageMemory := (a c).eq_imageMemory _ image
  rw [memEq]
  refine ⟨X,desc,ok,cube,sites,host,?_,owners,by omega⟩
  unfold CellDispatch.Frame.ofMemory
  rw [ok.pointer]
  congr 1
  · exact ok.fields.outer.1
  · exact ok.fields.outer.2.2.1
  · exact ok.fields.outer.2.2.2.1

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSparsePatchedCells.lean
section

/-! # Field-cell preparation on the actual patched and compressed RAM

The original chunk headers and private sections are read before the
supplemental splice. The sparse writer then replaces the exterior operands.
The same returned memory gives the owner, scalar report lengths, packet
descriptors and compressed bits required by the two finite private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA Evaluator CellPacket CellPacket.Supplement

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} (X : Inputs pub m)

/-- Frame, count and scalar tail fields at the actual RAM after the supplemental patch. -/
structure PatchedFields (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (mem : Memory w) : Prop where
  frame : l.Fields (readings mem)
  width : readings mem (l.frame+30)=w
  count : readings mem (l.frame+90)=l.before raw l.cells
  owners : ∀ c < l.cells, readings mem (l.call c)=l.owner raw c
  tails : ∀ c < l.cells, readings mem (l.tails+c)=raw (l.tails+c)

/-- Transport the genuine task publication through the supplemental stores.
The rank and owner words come from the native builder on the exact stable
bucket image. The tail words remain the actual per-global-cell report sizes. -/
theorem Inputs.patched_fields {Site : Type} (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ℕ → Batch.Owned Site) (merge : X.merge=fun i => (src i).cell)
    (width : X.bucketImage (X.tasks.frame+30)=w)
    (control : ∀ k < 8, ¬X.tasks.outputAt (X.tasks.control+k))
    (apart : Reports.MetaOutside X.tasks X.count src) : PatchedFields X.tasks X.bucketImage X.patched := by
  let l := X.tasks
  have built := X.built_words ready mac s
  have keep (a : ℕ) (h : ∀ i < X.count, (src i).cell.Outside a) :
      readings X.patched a=l.published X.bucketImage a := by
    have original := congrArg Fin.val (Batch.preserve X.built X.merge (i:=0) (Nat.zero_le X.count)
      a (fun i _ hi => merge ▸ h i hi))
    exact original.trans (congrFun built a)
  have frame (k : ℕ) (hk : k < 112) (ne : k≠90) :
      readings X.patched (l.frame+k)=X.bucketImage (l.frame+k) :=
    (keep _ (fun i hi => (apart i hi).1 k hk)).trans (l.published_field X.bucketImage ready.taskRoom ne hk)
  have header (k : ℕ) (hk : k < 8) : readings X.patched (l.control+k)=X.bucketImage (l.control+k) :=
    (keep _ (fun i hi => (apart i hi).2.1 k hk)).trans (Batch.task_published_outside l X.bucketImage _ (control k hk))
  have live : l.Fields (readings X.patched) := by
    obtain ⟨a,b,c,d,e,f,g,h⟩ := ready.taskFields.outer
    obtain ⟨i,j,k,p,q,r,t,v⟩ := ready.taskFields.header
    exact ⟨⟨(frame 0 (by decide) (by decide)).trans a,(frame 7 (by decide) (by decide)).trans b,
      (frame 14 (by decide) (by decide)).trans c,(frame 15 (by decide) (by decide)).trans d,
      (frame 72 (by decide) (by decide)).trans e,(frame 87 (by decide) (by decide)).trans f,
      (frame 89 (by decide) (by decide)).trans g,(frame 92 (by decide) (by decide)).trans h⟩,
      ⟨(header 0 (by decide)).trans i,(header 1 (by decide)).trans j,(header 2 (by decide)).trans k,
       (header 3 (by decide)).trans p,(header 4 (by decide)).trans q,(header 5 (by decide)).trans r,
       (header 6 (by decide)).trans t,(header 7 (by decide)).trans v⟩⟩
  refine ⟨live,(frame 30 (by decide) (by decide)).trans width,?_,?_,?_⟩
  · exact (keep _ (fun i hi => (apart i hi).1 90 (by decide))).trans (Function.update_self ..)
  · intro c hc
    exact (keep _ (fun i hi => ((apart i hi).2.2 c hc).2)).trans (l.published_owner X.bucketImage ready.taskRoom hc)
  · intro c hc
    exact (keep _ (fun i hi => ((apart i hi).2.2 c hc).1)).trans
      (Batch.task_published_outside l X.bucketImage _ (ready.taskRoom.input c hc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- Genuine patched task headers, original descriptors and private chunk
sources suffice for both finite calls at the computed compressed memory. -/
theorem Inputs.cells_prepared {Site : Type} {F : Type*} [Fintype F] {n : ℕ}
    (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ℕ → Batch.Owned Site) (fields : ℕ → SparseExterior.Field) (digits : ℕ → ℕ)
    (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (merge : X.merge=fun i => (src i).cell) (width : X.bucketImage (X.tasks.frame+30)=w)
    (controlClear : ∀ k < 8, ¬X.tasks.outputAt (X.tasks.control+k)) (splice : Reports.MetaOutside X.tasks X.count src)
    (count : X.count=X.tasks.before X.bucketImage X.tasks.cells) (total : X.exterior.count=X.count)
    (table : X.exterior.tasks=X.tasks.tasks)
    (original : ∀ i < X.count, ScheduleClock.MergeFields (src i) X.tasks.tasks X.controls i X.built)
    (ranges : ScheduleClock.MergeRanges src X.count X.tasks.tasks X.controls)
    (safe : SparseExterior.Protected X.exterior X.owned (fun i => (src i).typed))
    (apart : Reports.SparseMetaOutside X.tasks X.exterior X.owned)
    (arenas : X.tasks.Arenas X.bucketImage w (fun i => (X.owned i).typed X.exterior (src i).typed))
    (control : X.tasks.SourceRange X.tasks.control 8) (tails : X.tasks.SourceRange X.tasks.tails X.tasks.cells)
    (call : ∀ i < X.count, (src i).callRow=X.tasks.call (TypedTaskBuilder.globalCell X.tasks X.bucketImage i))
    (zero : ∀ i < X.count, (src i).extra=[])
    (field : ∀ i < X.count, (X.owned i).field=fields (TypedTaskBuilder.globalCell X.tasks X.bucketImage i))
    (data : ∀ i < X.count, (X.owned i).field.tail=FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < X.count, X.bucketImage (X.tasks.tails+TypedTaskBuilder.globalCell X.tasks X.bucketImage i)=
      (FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < X.count, 2*digits i*Fintype.card F < CompactMachine.nativeClock n)
    (cap : ∀ i < X.count, (((X.owned i).typed X.exterior (src i).typed).cell.burst w).length≤TeamScales.width n (1/2))
    (legal : ∀ i < X.count, (src i).placed.directory.ProfileWidths ∧
      SparseExterior.clock w (src i).placed.directory (src i).placed.privateWires (X.owned i).field ≤ n^25) :
    let cells := Reports.sparseInputs X.tasks X.bucketImage (fun i => (X.owned i).supplemental X.exterior (src i)) fields digits claims
    Cells.Prepared cells pub X.imageMemory n (.sparse fields) ∧
      ∀ c < X.tasks.cells, readings X.imageMemory (X.tasks.call c)=X.tasks.owner X.bucketImage c := by
  intro cells
  let ret := (return_unique X ready mac s).exists.choose
  have final := (return_facts X ready ret).2.2
  have wordEq := X.eq_imageMemory ret.val.2.2 final
  have post : readings X.imageMemory=X.image := wordEq ▸ final
  have scalars := X.patched_fields ready mac s src merge width controlClear splice
  have source (i : ℕ) (hi : i < X.exterior.count) :
      (src i).typed.Stored X.patched X.exterior.tasks i ∧
      WordsAt (readings X.patched) (src i).typed.cell.descriptorBase (descriptors (src i).typed.cell.chunks) ∧
      ∀ c ∈ (src i).typed.cell.chunks, c.Stored (readings X.patched) := by
    rw [Inputs.patched,merge,table]
    exact ranges.sources X.built original i (total ▸ hi)
  have readyCells := Reports.sparsePrepared pub X.patched X.imageMemory X.tasks X.bucketImage src X.exterior
    X.owned fields digits claims ready.taskFrame scalars.frame scalars.width scalars.count (total.trans count) table post
    safe apart ready.taskRoom arenas control tails (fun i hi => (source i hi).1)
    (fun i hi => (source i hi).2.1) (fun i hi => (source i hi).2.2) scalars.owners
    (total ▸ call) (total ▸ zero) (total ▸ field) (fun i hi => field i (total ▸ hi) ▸ data i (total ▸ hi))
    (fun i hi => (scalars.tails _ (TypedTaskBuilder.global_spec X.tasks X.bucketImage (count ▸ total ▸ hi)).1).trans (tail i (total ▸ hi)))
    (total ▸ scalar) (total ▸ cap) (total ▸ legal)
  refine ⟨readyCells,?_⟩
  intro c hc
  have actual := SparseExterior.written_preserve X.exterior X.owned (readings X.patched) (i:=0)
    (Nat.zero_le X.exterior.count) (X.tasks.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
  exact (congrFun post _).trans (actual.trans (scalars.owners c hc))

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSparseCellWindows.lean
section

/-! # Compressed field-cell operands in the actual signed task windows

The public owner and scratch starts are read from the seven-word task table.
The fixed-stride compressed region lies strictly below that table. The
frame, scalar tail words and global call owner survive all sparse updates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator DiagonalTallyAllocation FiniteEvaluator SparseExterior CellPacket.Supplement
open private output_windows from OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates

variable (a : Layout) (team frame offsets ctl count w : ℕ) (raw : ℕ → ℕ)
variable (os : ℕ → SparseExterior.Owned)
local_atom "l" => a.tasks team frame offsets ctl
local_atom "sl" => batchLayout a frame ctl count

/-- Every scalar and call field needed after exterior encoding is outside
all sparse writes. Both the allocation header and the per-cell scalar tails
are true retained input ranges of the private dispatcher. -/
theorem Layout.field_windows (place : a.SparsePlacement frame ctl)
    (global : ∀ i < count, (os i).global<a.fragments.cells) (width : ∀ i < count, (os i).field.bytes.length≤a.fragments.stride) :
    Reports.SparseMetaOutside l sl os ∧ (l).SourceRange ctl 8 ∧ (l).SourceRange (l).tails (l).cells ∧
      ∀ k < 8, ¬(l).outputAt (ctl+k) := by
  have ord := a.sparse_order place.cells
  have early := place.beforeControl
  have base := place.beforeBank
  have frag : a.fragments.start≤a.fragments.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have below : ctl+8≤a.fragments.external := by omega
  have extent : a.before.tailWidths+a.cube.cells≤a.before.limit := by
    rw [a.before.footprint]
    change a.before.start+a.cube.cells≤a.before.start+16*a.p.report.cells+_+_
    have h := place.cells
    omega
  have old : a.fragments.limit≤a.before.tailWidths := le_rfl
  have limit : a.fragments.external≤a.fragments.limit := by
    dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
  have calls : a.before.limit≤(l).scratch := by
    change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells
    omega
  have tailLo : a.fragments.limit≤a.before.limit := old.trans ((Nat.le_add_right ..).trans extent)
  refine ⟨?_,⟨(below.trans limit).trans (tailLo.trans calls),.inl ((below.trans limit).trans tailLo)⟩,
    ⟨extent.trans calls,.inl extent⟩,?_⟩
  · intro i hi
    have safe {addr : ℕ} (h : inputRegion a count addr) := inputRegion_outside a frame ctl count os global width hi h
    refine ⟨fun k hk => safe (.inl (by change frame+k<a.fragments.external; omega)),
      fun k hk => safe (.inl (by change ctl+k<a.fragments.external; omega)),?_⟩
    intro c hc
    change c<a.cube.cells at hc
    refine ⟨safe (.inr (.inl ⟨?_,?_⟩)),safe (.inr (.inl ⟨?_,?_⟩))⟩
    · change a.fragments.limit≤a.before.tailWidths+c; omega
    · change a.before.tailWidths+c<a.before.limit+3*a.cube.cells; omega
    · change a.fragments.limit≤a.before.limit+3*c; omega
    · change a.before.limit+3*c<a.before.limit+3*a.cube.cells; omega
  · intro k hk
    change ¬((a.before.limit+3*a.cube.cells ≤ ctl+k ∧ _) ∨
      (∃ c < a.cube.cells, ctl+k=a.before.limit+3*c) ∨ ctl+k=frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|h) <;> omega

/-- The observed seven task words determine the allocator's scratch, burst
and dispatch row for the genuine compact rank. -/
private theorem task_starts (t : TypedTaskBuilder.Layout) (mem : ℕ → ℕ) (built : Memory w)
    (room : t.Room mem w) (published : readings built=t.published mem) (i : ℕ) (hi : i<t.before mem t.cells)
    (row : TypedBatch.Task) (stored : row.Stored built t.tasks i) :
    let c := TypedTaskBuilder.globalCell t mem i
    row.callRow=t.call c ∧ row.cell.scratchBase=t.scratch+t.scratchStride*c ∧
      row.cell.burstBase=t.bursts+t.burstStride*c := by
  intro c
  obtain ⟨hc,own,rank⟩ := TypedTaskBuilder.global_spec t mem hi
  change t.before mem c=i at rank
  have get (k : Fin 7) : readings built (t.tasks+7*i+k.val)=(t.row mem c)[k.val]'(by simpa only [TypedTaskBuilder.Layout.row,List.length_cons,List.length_nil] using k.isLt) := by
    have selected := t.image_word mem room hc le_rfl own k
    have fresh := room.outputs.2
    rw [rank] at selected
    rw [published,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : t.tasks+7*i+k.val≠t.frame+90)]
    exact selected
  obtain ⟨_,_,_,_,scratch,burst,call⟩ := stored
  exact ⟨call.symm.trans (get 6),scratch.symm.trans (get 4),burst.symm.trans (get 5)⟩

/-- All allocation fields for the sparse finite private cell call follow from
the real seven-word headers, their source-window endpoints and compressed
payload sizes. The global cells are recovered by compact rank. -/
theorem Layout.compressed_arenas {Site : Type} (src : ℕ → Batch.Owned Site) (built : Memory w)
    (room : (l).Room raw w) (published : readings built=(l).published raw)
    (card : count=(l).before raw (l).cells) (stored : ∀ i < count, (src i).typed.Stored built (l).tasks i)
    (global : ∀ i < count, (os i).global<a.fragments.cells)
    (width : ∀ i < count, (os i).field.bytes.length≤a.fragments.stride)
    (descriptors : ∀ i < count, (src i).typed.cell.descriptorBase+3*(src i).typed.cell.chunks.length≤a.before.limit)
    (chunks : ∀ i < count, ∀ c ∈ (src i).typed.cell.chunks, c.endSource≤a.before.limit)
    (sizes : ∀ i < count, ((os i).typed sl (src i).typed).cell.payload.length≤a.p.scratchStride ∧
      (((os i).typed sl (src i).typed).cell.burst w).length≤a.p.burstStride) :
    (l).Arenas raw w (fun i => (os i).typed sl (src i).typed) ∧
      ∀ i < count, (src i).callRow=(l).call (TypedTaskBuilder.globalCell l raw i) := by
  have starts (i : ℕ) (hi : i<count) := task_starts w l raw built room published i (card ▸ hi) (src i).typed (stored i hi)
  have below : a.fragments.counts≤a.before.limit := by
    rw [a.before.footprint]
    have before : a.before.start=a.fragments.limit := rfl
    have after : a.fragments.counts≤a.fragments.limit := by dsimp only [FragmentArena.Layout.limit]; omega
    omega
  have source (base size : ℕ) (small : base+size≤a.before.limit) : (l).SourceRange base size :=
    ⟨small.trans (by change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega),.inl small⟩
  constructor
  · constructor
    · change a.before.limit+3*a.cube.cells≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega
    · exact le_rfl
    · exact le_rfl
    · exact fun i hi => starts i (card ▸ hi)
    · exact fun i hi => source _ _ (descriptors i (card ▸ hi))
    · intro i hi
      exact source _ _ ((output_windows a frame ctl count os global width i (card ▸ hi)).2.1.trans below)
    · intro i hi c hc
      have e := chunks i (card ▸ hi) c hc
      exact ⟨e.trans (by change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega),.inl e⟩
    · exact fun i hi => sizes i (card ▸ hi)
  · exact fun i hi => (starts i hi).1

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterReturnedPaddingFamily.lean
section

/-! # Common native padding widths and the observed physical endpoint banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open BorderVNP.Crossing NativeIntervals HostAddress VPVNP.MotifBase

variable {dim m : ℕ} {P : Type*} {bits : P → ℕ} {N : Network dim P bits} {cell : N.Site → Fin ar.cells}
variable {il : NativeIntervals.Layout} {before dir : Fin (R+1) → ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin (R+1) → Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
variable {hz : ar.header.d^(ar.n+1)=il.alphabet}
local notation "pad" u => Padding.Layout.fromFrame (readings (F.pub u) 0) (readings (F.output u))

/-- The endpoint banks of the recovered assignment have the two bases actually
read by the padding programs. The per-team true width tables also agree with
the original interval scan at any designated team, including empty bins. -/
theorem ObservedOwned.padding_family {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    {raw : Symbols ar.header.d → List Bool} (receipt : ObservedOwned ar decl group F owners raw q)
    (rows : ∀ u, PhysicalRows N cell il (before u) ord (row u) Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
    (images : ∀ u, il.Image (before u) il.count (dir u))
    (localWords : ∀ u, Padding.Returned ar decl.1 group u (readings (F.pub u) 0) w (readings (F.output u)) (fun k => dir u (il.widths+k)))
    (representative : Fin (R+1)) :
    EndBanks decl.1 group (fun u => (pad u).packets) (fun u => (pad u).singles) (fun u => readings (F.output u))
      (fun z => lookup q.2 (.inl z)) (demands q.2) ar.K ar.s ∧
    ∀ u, Padding.TailHeader decl.1 group Fin.valEmbedding u (pad u) (readings (F.output u))
      (fun k => dir representative (il.widths+k)) ar.header.blocks ar.b ar.h ar.K ar.s := by
  have axis : chosen ar.b ar.s q.1 = decl.1 := congrArg Prod.fst receipt.observed.1
  have packet : (fun u => (pad u).packets) = fun _ => ar.header.packetBase := funext fun u => by rw [(localWords u).layout]; rfl
  have single : (fun u => (pad u).singles) = fun _ => ar.singleBank := funext fun u => by rw [(localWords u).layout]; rfl
  refine ⟨?_,?_⟩
  · rw [packet,single,←axis,←receipt.allocation]
    exact receipt.recovered.endBanks
  · intro u
    have localTail := (localWords u).tail
    refine { localTail with widths := ?_ }
    intro k hk
    apply (localTail.widths k hk).trans
    apply (rows u).same_widths (rows representative) (images u) (images representative)
    change k < (pad u).labels*(pad u).labels at hk
    simpa only [←hz,pow_two,localTail.alphabet.1] using hk

end TeamContraction

end BorderVNP
end Computability
end OAI

end
