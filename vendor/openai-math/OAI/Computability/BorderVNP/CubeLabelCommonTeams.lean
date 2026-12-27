-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.CubeLabelISAEdgeRows
import OAI.Computability.BorderVNP.GeometryAdvicePrepare

-- OAI/Computability/BorderVNP/CubeDirectedIntervalNative.lean
section

/-! # From the native label chooser to the physical directed cable intervals

The input is the original RAM frame and the two sparse geometry arrays. The label pass
preserves these arrays. Its output labels and the preserved geometry jointly describe
the rows needed by the directed interval scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing MeanChoice RoutingISA VPVNP.BurstRAM

private theorem cable_unchanged {t : LabelIndex.Layout} {before after : ℕ → ℕ} {lab : ℕ}
    (keep : ∀ a < lab, after a = before a) (low : t.cables + t.cableCount * 3 ≤ lab)
    {i : ℕ} (hi : i < t.cableCount) :
    LabelIndex.cableAt t after i = LabelIndex.cableAt t before i := by
  dsimp only [LabelIndex.cableAt]
  rw [keep _ (by omega), keep _ (by omega), keep _ (by omega)]

private theorem delivery_unchanged {t : LabelIndex.Layout} {before after : ℕ → ℕ} {lab : ℕ}
    (keep : ∀ a < lab, after a = before a) (low : t.deliveries + t.deliveryCount * 7 ≤ lab)
    {i : ℕ} (hi : i < t.deliveryCount) :
    LabelIndex.deliveryAt t after i = LabelIndex.deliveryAt t before i := by
  dsimp only [LabelIndex.deliveryAt]
  rw [keep _ (by omega), keep _ (by omega)]

private theorem traffic_unchanged (t : LabelIndex.Layout) (before after : ℕ → ℕ)
    (ep : LabelIndex.Endpoints t before) (ep' : LabelIndex.Endpoints t after)
    (hc : ∀ i : Fin t.cableCount, LabelIndex.cableAt t after i = LabelIndex.cableAt t before i)
    (hd : ∀ i : Fin t.deliveryCount, LabelIndex.deliveryAt t after i = LabelIndex.deliveryAt t before i) :
    LabelIndex.fromTables t after ep' = LabelIndex.fromTables t before ep := by
  funext r
  cases r with
  | inl i =>
    dsimp only [LabelIndex.fromTables, LabelIndex.Cable.traffic]
    congr 1
    · exact Fin.ext (congrArg LabelIndex.Cable.src (hc i))
    · exact Fin.ext (congrArg LabelIndex.Cable.dst (hc i))
    · exact congrArg LabelIndex.liveWidth (hc i)
  | inr i =>
    dsimp only [LabelIndex.fromTables]
    congr 1
    · exact Fin.ext (congrArg Prod.fst (hd i))
    · exact congrArg Prod.snd (hd i)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A]

/-- Execute the actual label program. Its output codes describe the physical intervals on
the post-run memory, where the sparse cable and delivery columns retain their input values. -/
theorem native_chooser_rows (N : Network D P bits) (cell : N.Site → C) (recv : A → C)
    (dataWidth : A → ℕ) {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (n d : ℕ) (hd : 0 < d) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let t := LabelIndex.layout base before
    let lab := before (base+48)
    let l := chooserLayout t base lab (before (base+57)) (before (base+58))
    ∀ (ep : LabelIndex.Endpoints t before) (cells : C ≃ Fin t.cells)
      (edges : N.CrossingEdge cell ↪ Fin t.cableCount) (data : A ↪ Fin t.deliveryCount)
      (hz : d^(n+1) = t.labels),
      RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t before ep)
        cells (edges.sumMap data) →
      LabelIndex.Allocated t → t.cables+t.cableCount*3 ≤ lab → t.deliveries+t.deliveryCount*7 ≤ lab →
      lab+t.cells ≤ t.heads → base+56 < t.heads → t.dataMean+t.labels ≤ 2^w →
      LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w →
      ∃ tr out mt, Runs pub macros LabelIndex.directoryProgram s m tr out mt ∧
        traceCost tr ≤ LabelIndex.directoryTicks t (d^(n+1)-1) before ∧
        (∀ a < lab, mt a = m a) ∧
        (∀ c : Fin t.cells, (mt (lab+c.val)).val = (tableCodes t before ep (d^(n+1)-1) c).val) ∧
        ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
          (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
          (∀ e, row (ord e) = edges e) ∧ PhysicalRows N cell l (readings mt) ord row
            (cells.toEmbedding.trans Fin.valEmbedding)
            (meanPackedLabel N cell recv dataWidth ((List.finRange t.cells).map cells.symm) n d hd)
            (productCode n d t.labels hz) := by
  intro before base t lab l ep cells edges data hz place al cab dat sep frame addresses cap
  let z := d^(n+1)-1
  have positive := pow_pos hd (n+1)
  have alphabet : t.labels = z+1 := by dsimp [z]; omega
  obtain ⟨tr,out,mt,run,cost,_,codes,off⟩ :=
    LabelIndex.native_table_codes pub macros z s m ep al alphabet sep frame addresses cap
  have keep (a : ℕ) (ha : a < lab) : readings mt a = before a := congrArg Fin.val (off a ha)
  have hc {i : ℕ} (hi : i < t.cableCount) := cable_unchanged keep cab hi
  have hd' {i : ℕ} (hi : i < t.deliveryCount) := delivery_unchanged keep dat hi
  have post : LabelIndex.Endpoints t (readings mt) :=
    ⟨fun i hi => hc hi ▸ ep.cables i hi, fun i hi => hd' hi ▸ ep.deliveries i hi⟩
  have same := traffic_unchanged t before (readings mt) ep post
    (fun i => hc i.isLt) (fun i => hd' i.isLt)
  have placed : RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t (readings mt) post)
      cells (edges.sumMap data) := same ▸ place
  have codes' (c : C) : readings mt (lab+(cells c).val) =
      (tableCodes t (readings mt) post z (cells c)).val := by
    unfold tableCodes
    rw [same]
    exact codes (cells c)
  exact ⟨tr,out,mt,run,cost,off,codes,physicalRows_of_chooser N cell recv dataWidth t
    (readings mt) post cells edges data hd hz placed base lab (before (base+57)) (before (base+58)) codes'⟩


/-- Address and width bounds for the interval pass follow from the incoming cable endpoints,
the assigned label range, and the public ordering of the scratch intervals. -/
theorem chooser_interval_fits (t : LabelIndex.Layout) (before after : ℕ → ℕ)
    (base lab widths ordinals w : ℕ) (ep : LabelIndex.Endpoints t before)
    (keep : ∀ a < lab, after a = before a)
    (codes : ∀ i : Fin t.cells, after (lab+i.val) < t.labels) (positive : 0 < t.labels)
    (cab : t.cables + t.cableCount*3 ≤ lab) (frame : base+58 < lab)
    (lo : lab+t.cells ≤ widths) (sep : widths+t.labels^2 ≤ ordinals)
    (space : ordinals+t.cableCount ≤ 2^w)
    (cap : LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w) :
    (chooserLayout t base lab widths ordinals).Fits w after := by
  let l := chooserLayout t base lab widths ordinals
  have sq := (LabelIndex.wordCaps t before ep w cap).1
  have cols (i : ℕ) (hi : i < t.cableCount) :
      l.src after i = (LabelIndex.cableAt t before i).src ∧
      l.dst after i = (LabelIndex.cableAt t before i).dst ∧
      l.width after i = (LabelIndex.cableAt t before i).width := by
    have c := cable_unchanged keep cab hi
    simpa only [l,chooserLayout,Layout.src,Layout.dst,Layout.width,LabelIndex.cableAt,Nat.mul_comm 3]
      using And.intro (congrArg LabelIndex.Cable.src c)
        (And.intro (congrArg LabelIndex.Cable.dst c) (congrArg LabelIndex.Cable.width c))
  have names (i : ℕ) (hi : i < t.cableCount) :
      l.src after i < t.cells ∧ l.dst after i < t.cells := by
    rw [(cols i hi).1, (cols i hi).2.1]
    exact ep.cables i hi
  change l.Fits w after
  refine ⟨?_,?_,?_,?_,?_,?_,space,?_,?_,?_⟩
  · change base+58 < 2^w; omega
  · change t.cableCount < 2^w; omega
  · change t.labels^2 < 2^w; omega
  · change t.cables+3*t.cableCount ≤ 2^w; omega
  · intro i hi c hc
    change lab+c < 2^w ∧ after (lab+c) < t.labels
    have hn := names i hi
    have hc' : c < t.cells := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hc; omega
    exact ⟨by omega,codes ⟨c,hc'⟩⟩
  · change widths+t.labels^2 ≤ 2^w; omega
  · intro k hk i hi
    change k < t.labels^2 at hk
    change widths+k ≠ ordinals+i; omega
  · intro i hi a ha
    change i < t.cableCount at hi
    have hn := names i hi
    change a ∈ [t.cables+3*i,t.cables+3*i+1,t.cables+3*i+2,lab+l.src after i,lab+l.dst after i] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    change ¬(widths ≤ a ∧ a < widths+t.labels^2) ∧ ¬(ordinals ≤ a ∧ a < ordinals+t.cableCount)
    omega
  · intro i hi k
    have scaled := (LabelIndex.wordCaps t before ep w cap).2.1
    have cableWidth := (Nat.le_mul_of_pos_right _ (pow_pos positive 2)).trans_lt scaled
    let f (j : ℕ) := if l.src after j ≠ l.dst after j ∧ l.key after j = k then l.width after j else 0
    have le := LabelIndex.sumWidth_le (f := f) (g := LabelIndex.Cable.width ∘ LabelIndex.cableAt t before)
      hi (fun j hj => by dsimp [f]; split <;> simp [(cols j hj).2.2])
    apply lt_of_le_of_lt _ (le.trans_lt cableWidth)
    rw [LabelIndex.sumWidth_eq_fin,Fin.sum_univ_eq_sum_range]
    rfl


/-- Execute the chooser and the interval scan consecutively on the original RAM input.
Every final directed width and every positive-width cable's start is the corresponding
physical load or prefix. The final memory still supplies the physical endpoint and
product-label columns, so the same numbering can be used by the host's scatter pass. -/
theorem native_chooser_intervals (N : Network D P bits) (cell : N.Site → C) (recv : A → C)
    (dataWidth : A → ℕ) {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (n d : ℕ) (hd : 0 < d) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let t := LabelIndex.layout base before
    let lab := before (base+48)
    let l := chooserLayout t base lab (before (base+57)) (before (base+58))
    ∀ (ep : LabelIndex.Endpoints t before) (cells : C ≃ Fin t.cells)
      (edges : N.CrossingEdge cell ↪ Fin t.cableCount) (data : A ↪ Fin t.deliveryCount)
      (hz : d^(n+1) = t.labels),
      RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t before ep)
        cells (edges.sumMap data) →
      LabelIndex.Allocated t → t.cables+t.cableCount*3 ≤ lab → t.deliveries+t.deliveryCount*7 ≤ lab →
      lab+t.cells ≤ t.heads → base+58 < lab → t.dataMean+t.labels ≤ 2^w →
      LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w →
      lab+t.cells ≤ l.widths → l.widths+t.labels^2 ≤ l.ordinals → l.ordinals+t.cableCount ≤ 2^w →
      let label := meanPackedLabel N cell recv dataWidth ((List.finRange t.cells).map cells.symm) n d hd
      let enc := productCode n d t.labels hz
      ∃ tr out mf, Runs pub macros (.seq LabelIndex.directoryProgram prepare) s m tr out mf ∧
        traceCost tr ≤ LabelIndex.directoryTicks t (d^(n+1)-1) before +
          (setup.slots + (4*t.labels^2+2) + (2+t.cableCount*(cableStep.slots+1))) ∧
        (∀ a < lab, readings mf a = before a) ∧
        ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
          (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
          (∀ e, row (ord e) = edges e) ∧ PhysicalRows N cell l (readings mf) ord row
            (cells.toEmbedding.trans Fin.valEmbedding) label enc ∧
          (∀ u, readings mf (l.widths+pairCode enc u) =
            load (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) u) ∧
          ∀ e, 0 < crossWidth N cell e → readings mf (l.ordinals+(edges e).val) =
            intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label)
              (crossWidth N cell ∘ ord.symm) (ord e) := by
  intro before base t lab l ep cells edges data hz place al cab dat labels frame addresses cap lo sep space label enc
  have frame' : base+56 < t.heads := by omega
  obtain ⟨tr,out,mt,run,cost,off,codes,ord,row,aligned,physical⟩ :=
    native_chooser_rows N cell recv dataWidth pub macros n d hd s m ep cells edges data hz
      place al cab dat labels frame' addresses cap
  have keep (a : ℕ) (ha : a < lab) : readings mt a = before a := congrArg Fin.val (off a ha)
  have positive : 0 < t.labels := hz ▸ pow_pos hd (n+1)
  have bounds (i : Fin t.cells) : readings mt (lab+i.val) < t.labels := by
    change (mt (lab+i.val)).val < t.labels
    rw [codes i]
    exact (tableCodes t before ep (d^(n+1)-1) i).isLt.trans_le (by omega)
  have fit := chooser_interval_fits t before (readings mt) base lab l.widths l.ordinals w
    ep keep bounds positive cab frame lo sep space cap
  have field (j : ℕ) (hj : j ≤ 58) := keep (base+j) (by omega)
  have fields : l.Fields (readings mt) :=
    ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),field 56 (by decide),
      field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨fs,u,mf,run',cost',_,img⟩ := run_prepare pub macros l out mt fit rfl fields
  have image : l.Image (readings mt) l.count (readings mf) := img
  have retain (a : ℕ) (ha : a < lab+t.cells) : readings mf a = readings mt a :=
    image.outside _ (by omega) (by omega)
  have cols (i : Fin l.count) : l.src (readings mf) i = l.src (readings mt) i ∧
      l.dst (readings mf) i = l.dst (readings mt) i ∧ l.width (readings mf) i = l.width (readings mt) i := by
    have hi : i.val < t.cableCount := i.isLt
    exact ⟨retain _ (show t.cables+3*i.val < lab+t.cells by omega),
      retain _ (show t.cables+3*i.val+1 < lab+t.cells by omega),
      retain _ (show t.cables+3*i.val+2 < lab+t.cells by omega)⟩
  have finalRows : PhysicalRows N cell l (readings mf) ord row (cells.toEmbedding.trans Fin.valEmbedding)
      label enc := by
    constructor
    · intro i
      rw [(cols (row i)).1,(cols (row i)).2.1,(cols (row i)).2.2]
      exact physical.cable i
    · intro c
      exact (retain _ (Nat.add_lt_add_left (cells c).isLt lab)).trans (physical.labels c)
    · intro i hi
      rw [(cols i).1,(cols i).2.1,(cols i).2.2]
      exact physical.holes i hi
  refine ⟨tr++fs,u,mf,run.seq run', (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost cost'),
    fun a ha => (retain a (by omega)).trans (keep a ha),ord,row,aligned,finalRows,
    physical.image_load image,?_⟩
  intro e he
  have width : 0 < crossWidth N cell (ord.symm (ord e)) := by rwa [ord.symm_apply_apply]
  rw [← aligned e]
  exact physical.image_intervalStart image (ord e) width

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowLabelPrefix.lean
section

/-! # Memory below the public label and interval tables

The label chooser reads the sparse rows of the incoming frame. The interval
pass then uses the chosen labels and updates the two higher scratch arrays.
Their joint tick bound and untouched prefix apply without choosing a physical
enumeration of the sparse rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube VPVNP.BurstRAM

/-- Bounds on the input frame, compressed endpoints and allocated scratch for
the public label and directed-interval passes. -/
structure LabelPrefixFits (base w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- All sparse endpoint names lie in the public cell range. -/
  endpoints : LabelIndex.Endpoints (LabelIndex.layout base before) before
  /-- The chooser tables occupy their required disjoint spans. -/
  allocated : LabelIndex.Allocated (LabelIndex.layout base before)
  /-- There is at least one possible label. -/
  positive : 0 < (LabelIndex.layout base before).labels
  /-- Compressed cables are below the chooser's output. -/
  cables : let t := LabelIndex.layout base before
    t.cables+t.cableCount*3 ≤ before (base+48)
  /-- All frame fields read by either pass precede the chooser's output. -/
  frame : base+58 < before (base+48)
  /-- The output label vector precedes the chooser's incidence heads. -/
  heads : let t := LabelIndex.layout base before
    before (base+48)+t.cells ≤ t.heads
  /-- The last chooser subtotal fits shared memory. -/
  means : let t := LabelIndex.layout base before
    t.dataMean+t.labels ≤ 2^w
  /-- All chooser arithmetic on the incoming row widths fits a word. -/
  envelope : let t := LabelIndex.layout base before
    LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w
  /-- The directed width table is above the chooser's output. -/
  widths : before (base+48)+(LabelIndex.layout base before).cells ≤ before (base+57)
  /-- Every ordered-pair width precedes the cable prefix array. -/
  ordinals : before (base+57)+(LabelIndex.layout base before).labels^2 ≤ before (base+58)
  /-- Every cable prefix fits shared memory. -/
  space : before (base+58)+(LabelIndex.layout base before).cableCount ≤ 2^w

/-- Combined tick bound on the original sparse frame. -/
def labelPrefixCost (base : ℕ) (before : ℕ → ℕ) : ℕ :=
  let t := LabelIndex.layout base before
  LabelIndex.directoryTicks t (t.labels-1) before +
    (NativeIntervals.setup.slots + (4*t.labels^2+2) + (2+t.cableCount*(NativeIntervals.cableStep.slots+1)))

/-- Run both public passes on the incoming frame. Every memory word below the
actual label pointer has its original reading in the returned state. -/
theorem labelPrefix_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fit : LabelPrefixFits (pub 0).val w (readings m)) :
    BoundedRun pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m
      (labelPrefixCost (pub 0).val (readings m))
      (fun st => ∀ a < readings m ((pub 0).val+48), st.mem a = readings m a) := by
  let base := (pub 0).val
  let before := readings m
  let t := LabelIndex.layout base before
  let lab := before (base+48)
  let l := NativeIntervals.chooserLayout t base lab (before (base+57)) (before (base+58))
  have positive : 0 < t.labels := fit.positive
  have frame : base+58 < lab := fit.frame
  have heads : lab+t.cells ≤ t.heads := fit.heads
  have hz : t.labels = (t.labels-1)+1 := by omega
  obtain ⟨tr,u,mid,run,clock,_,codes,off⟩ := LabelIndex.native_table_codes pub mac (t.labels-1) s m
    fit.endpoints fit.allocated hz heads (show base+56 < t.heads by omega) fit.means fit.envelope
  have keep (a : ℕ) (ha : a < lab) : readings mid a = before a := congrArg Fin.val (off a ha)
  have bound (i : Fin t.cells) : readings mid (lab+i.val) < t.labels := by
    change (mid (lab+i.val)).val < t.labels
    rw [codes i]
    exact (Physical.tableCodes t before fit.endpoints (t.labels-1) i).isLt.trans_le (by omega)
  have room := NativeIntervals.chooser_interval_fits t before (readings mid) base lab l.widths l.ordinals w
    fit.endpoints keep bound positive fit.cables frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (base+j) (by omega)
  have fields : l.Fields (readings mid) :=
    ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),field 56 (by decide),
      field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨fs,v,last,run',clock',_,img⟩ := NativeIntervals.run_prepare pub mac l u mid room rfl fields
  have finalImage : l.Image (readings mid) l.count (readings last) := img
  refine ⟨_,v,last,run.seq run',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add clock clock'),?_⟩
  intro a ha
  have h : a < lab := ha
  have widths : lab+t.cells ≤ l.widths := fit.widths
  have ordinals : l.widths+t.labels^2 ≤ l.ordinals := fit.ordinals
  exact (finalImage.outside a (by omega) (by omega)).trans (keep a h)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupDirectoryWords.lean
section

/-! # Physical group-weight inputs returned by the native cube directory

The directory computes both the winning label code and the sum of the widths
of the seven-word delivery rows for each packed cell. The group histogram
reads these two arrays at the public addresses in fields 48 and 51.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA RoutingISA.LabelTrial VPVNP.BurstRAM

/-- The two per-cell word arrays returned by the public label routine. -/
structure DirectoryWords (dir : LabelIndex.Layout) (before : ℕ → ℕ) (ep : LabelIndex.Endpoints dir before)
    (z labelBase : ℕ) (after : ℕ → ℕ) : Prop where
  /-- The winner of the actual sparse public scan. -/
  labels : ∀ c : Fin dir.cells, after (labelBase+c.val) = (tableCodes dir before ep z c).val
  /-- Incoming width from every actual seven-word delivery row. -/
  demands : ∀ c : Fin dir.cells, after (dir.data+c.val) = ∑ j : Fin dir.deliveryCount,
    if (LabelIndex.deliveryAt dir before j.val).1 = c.val then (LabelIndex.deliveryAt dir before j.val).2 else 0

/-- Subsequent header or schedule preparation preserves both arrays whenever its
writes avoid their addresses. -/
theorem DirectoryWords.congr {dir : LabelIndex.Layout} {before after next : ℕ → ℕ}
    {ep : LabelIndex.Endpoints dir before} {z labelBase : ℕ}
    (words : DirectoryWords dir before ep z labelBase after)
    (labels : ∀ c : Fin dir.cells, next (labelBase+c.val) = after (labelBase+c.val))
    (demands : ∀ c : Fin dir.cells, next (dir.data+c.val) = after (dir.data+c.val)) :
    DirectoryWords dir before ep z labelBase next :=
  ⟨fun c => (labels c).trans (words.labels c),fun c => (demands c).trans (words.demands c)⟩

/-- One physical execution computes all labels and incoming sums together.
The certificate counts the real initializer, scans, and winner commits. -/
theorem native_directory_words {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let dir := LabelIndex.layout base before
    let labelBase := before (base+48)
    ∀ (ep : LabelIndex.Endpoints dir before), LabelIndex.Allocated dir → dir.labels = z+1 →
      labelBase+dir.cells ≤ dir.heads → base+56 < dir.heads → dir.dataMean+dir.labels ≤ 2^w →
      LabelIndex.wordEnvelope dir.labels (LabelIndex.inputWidth dir before) < 2^w →
      BoundedRun pub macros LabelIndex.directoryProgram s m (LabelIndex.directoryTicks dir z before)
        (fun state => DirectoryWords dir before ep z labelBase state.mem) := by
  intro before base dir labelBase ep allocated labels separate frame addresses envelope
  have fit := LabelIndex.Fits.of_envelope dir before ep w (labels ▸ Nat.zero_lt_succ _) addresses envelope
  have chooser := LabelIndex.fitted_tables dir before ep allocated labelBase z w labels separate addresses envelope
  have ah := allocated.heads
  have an := allocated.nodes
  have ad := allocated.data
  have ac := allocated.cableMean
  obtain ⟨tr,t,mt,run,cost,_,mem,_⟩ :=
    LabelIndex.directoryProgram_run pub macros z s m frame (by omega) allocated ep fit chooser
  let initial := LabelIndex.image dir before
  let p := dir.trialFrame labelBase
  change readings mt = p.prefix z (LabelIndex.directoryRows dir before) initial.mem dir.cells at mem
  have view := LabelIndex.image_view dir before allocated ep
  have last := stage_cache dir before ep allocated initial view labelBase z labels separate dir.cells le_rfl
  refine ⟨tr,t,mt,run,cost,?_,?_⟩
  · intro c
    change readings mt (labelBase+c.val) = _
    rw [mem,← stage_tables dir before ep z]
    exact last.labels c c.isLt
  · intro c
    change readings mt (dir.data+c.val) = _
    rw [mem]
    exact (last.inputs _ (by omega) (by have := c.isLt; omega)).trans
      ((view.data _ c.isLt).trans (LabelIndex.sumWidth_eq_fin _ _))

variable {l : Layout} {dir : LabelIndex.Layout} {before mem : ℕ → ℕ}
variable {ep : LabelIndex.Endpoints dir before} {n blocks b K h : ℕ}

/-- Product label decoded from the public chooser, using the numbering in the
group-weight layout. -/
def directoryLabel (cells : l.cells = dir.cells) (hd : 0 < l.groups)
    (ep : LabelIndex.Endpoints dir before) (n : ℕ) (c : Fin l.cells) :=
  decodeProduct n l.groups hd (tableCodes dir before ep (l.groups^(n+1)-1) (finCongr cells c))

/-- Destination group cell ordinal of a genuine seven-word row. -/
def directoryRecv (cells : l.cells = dir.cells) (ep : LabelIndex.Endpoints dir before) (j : Fin dir.deliveryCount) :
    Fin l.cells := ⟨(LabelIndex.deliveryAt dir before j.val).1,cells ▸ ep.deliveries _ j.isLt⟩

/-- Combine the actual returned directory words with the claimed row array,
its selector header, and the packet dimensions. This constructs all the
physical inputs to the native weight computation. -/
theorem DirectoryWords.toPhysicalImage (D : LengthDeclaration n l.groups)
    (hd : 0 < l.groups) (cells : l.cells = dir.cells) (demandBase : l.demands = dir.data)
    (words : DirectoryWords dir before ep (l.groups^(n+1)-1) l.labels mem)
    (axes : l.axes = n+1) (axis : l.axis = D.1.val)
    (rows : CubeLengths.StoredRows mem l.rows D.2)
    (selectors : l.selectors = 2*blocks*(l.groups.choose 2)^n *
      VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h)
    (alphabet : l.alphabet = l.groups^(n+1)) (blockCount : l.blocks = blocks) (blockWidth : l.blockWidth = h*b) :
    PhysicalImage l mem blocks b K h D (directoryLabel cells hd ep n) (directoryRecv cells ep)
      (fun j => (LabelIndex.deliveryAt dir before j.val).2) := by
  refine ⟨axes,axis,rows,selectors,alphabet,blockCount,blockWidth,?_,?_⟩
  · intro c
    have eq := words.labels (finCongr cells c)
    simpa only [directoryLabel,decodeProduct,Equiv.trans_apply,Equiv.apply_symm_apply,finCongr_apply_coe] using eq
  · intro c
    rw [demandBase]
    have eq := words.demands (finCongr cells c)
    simp only [finCongr_apply_coe] at eq
    rw [eq]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hit : (LabelIndex.deliveryAt dir before j.val).1 = c.val
    · have ok : directoryRecv cells ep j = c := Fin.ext hit
      simp [hit,ok]
    · have no : directoryRecv cells ep j ≠ c := fun e => hit (congrArg Fin.val e)
      simp [hit,no]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedLabelWords.lean
section

/-! # Winning labels and incoming demands in the actual two-stage native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical

/-- Recover both per-cell tables from the actual label/interval return. Its
second pass writes the directed-pair widths and cable ordinals above both
of these earlier arrays. -/
theorem labelDirectoryWords_of_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es out final}
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m es out final)
    (fit : LabelPrefixFits (pub 0).val w (readings m)) :
    let before := readings m
    let base := (pub 0).val
    let dir := LabelIndex.layout base before
    let lab := before (base+48)
    dir.data+dir.cells ≤ before (base+57) →
      GroupWeights.DirectoryWords dir before fit.endpoints (dir.labels-1) lab (readings final) := by
  intro before base dir lab demandsLow
  obtain ⟨u,mid,fs,gs,_,chooser,intervals⟩ := Runs.seq_iff.mp run
  let l := NativeIntervals.chooserLayout dir base lab (before (base+57)) (before (base+58))
  have positive : 0 < dir.labels := fit.positive
  have frame : base+58 < lab := fit.frame
  have heads : lab+dir.cells ≤ dir.heads := fit.heads
  have hz : dir.labels = (dir.labels-1)+1 := by omega
  have tables := GroupWeights.native_directory_words pub mac (dir.labels-1) s m fit.endpoints fit.allocated hz
    heads (by omega : base+56 < dir.heads) fit.means fit.envelope
  have words := ((tables.asTest LabelIndex.directoryProgram_deterministic).sound chooser).2
  obtain ⟨log,t,mt,computed,_,_,_,below⟩ := LabelIndex.native_table_codes pub mac (dir.labels-1) s m
    fit.endpoints fit.allocated hz heads (by omega : base+56 < dir.heads) fit.means fit.envelope
  obtain ⟨_,_,eq⟩ := chooser.unique_of_deterministic LabelIndex.directoryProgram_deterministic computed
  have keep (x : ℕ) (hx : x < lab) : readings mid x = before x := by
    rw [eq]
    exact congrArg Fin.val (below x hx)
  have bound (j : Fin dir.cells) : readings mid (lab+j.val) < dir.labels := by
    have h := words.labels j
    change readings mid (lab+j.val) = _ at h
    rw [h]
    exact (tableCodes dir before fit.endpoints (dir.labels-1) j).isLt.trans_le (by omega)
  have room := NativeIntervals.chooser_interval_fits dir before (readings mid) base lab l.widths l.ordinals w
    fit.endpoints keep bound positive fit.cables frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (base+j) (by omega)
  have fields : l.Fields (readings mid) := ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),
    field 56 (by decide),field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨trace,z,last,actual,_,_,image⟩ := NativeIntervals.run_prepare pub mac l u mid room rfl fields
  obtain ⟨_,_,res⟩ := intervals.unique_of_deterministic (by decide) actual
  rw [res]
  have result : l.Image (readings mid) l.count (readings last) := image
  have ord : l.widths+dir.labels^2 ≤ l.ordinals := fit.ordinals
  have labelsLow : lab+dir.cells ≤ l.widths := fit.widths
  change dir.data+dir.cells ≤ l.widths at demandsLow
  apply words.congr
  · intro c
    have hc : c.val < dir.cells := c.isLt
    exact result.outside (lab+c.val) (by omega) (by omega)
  · intro c
    have hc : c.val < dir.cells := c.isLt
    exact result.outside (dir.data+c.val) (by omega) (by omega)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupDirectoryBalances.lean
section

/-! # Balanced incoming loads on the native seven-word delivery array

Sparse row placement may introduce holes and move zero-width entries to dummy
destinations. After decoding the chosen label words, every actual delivery
still contributes its exact width to the same bin as the original network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex Finset

variable {l : GroupWeights.Layout} {dir : LabelIndex.Layout} {before : ℕ → ℕ} {ep : Endpoints dir before}
variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {A : Type*} [Fintype A]

/-- The grouped directory's incoming-label bound follows from the physical
packed network and the actual sparse cable and delivery row placement. -/
theorem directory_data_balanced (N : Network D P bits) (cell : N.Site → Cell)
    (recv : A → Cell) (w : A → ℕ) (cellNum : Cell ≃ Fin dir.cells)
    {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount} {dataOrd : A ↪ Fin dir.deliveryCount}
    (placement : RowPlacement (networkRows N cell recv w) (fromTables dir before ep)
      cellNum (edgeOrd.sumMap dataOrd)) (cells : l.cells = dir.cells)
    (n : ℕ) (hd : 0 < l.groups) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (l.groups^(n+1))) (u : Label (n+1) l.groups) :
    let widths := fun j : Fin dir.deliveryCount => (deliveryAt dir before j.val).2
    Balancing.load (Balancing.datum (fun j : Balancing.Bits widths => directoryRecv cells ep j.1) u)
      (directoryLabel cells hd ep n) ≤ 4*W/((l.groups^(n+1) : ℕ) : ℝ) := by
  intro widths
  let label := fun c : Cell => decodeProduct n l.groups hd
    (tableCodes dir before ep (l.groups^(n+1)-1) (cellNum c))
  have trueBound := (tableCodes_balanced N cell recv w dir before ep cellNum placement n l.groups hd budget).2 u
  have shift : (∑ a, if label (recv a) = u then (w a : ℝ) else 0) =
      ∑ j, if directoryLabel cells hd ep n (directoryRecv cells ep j) = u then (widths j : ℝ) else 0 := by
    apply Fintype.sum_of_injective dataOrd dataOrd.injective
    · intro j miss
      have unused := placement.unused (.inr j) (by
        rintro ⟨e|a,eq⟩
        · contradiction
        · exact miss ⟨a,Sum.inr.inj eq⟩)
      change widths j = 0 at unused
      simp [unused]
    · intro a
      have atRow := placement.live (.inr a)
      change rowEquivalent (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (widths (dataOrd a)))
        (.delivery (cellNum (recv a)) (w a)) at atRow
      rcases atRow with eq | ⟨zrow,zorig⟩
      · obtain ⟨cellEq,widthEq⟩ := Traffic.delivery.inj eq
        have he : finCongr cells (directoryRecv cells ep (dataOrd a)) = cellNum (recv a) :=
          Fin.ext (congrArg Fin.val cellEq)
        simp only [directoryLabel,he,widthEq,label]
      · change widths (dataOrd a) = 0 at zrow
        change w a = 0 at zorig
        simp [zrow,zorig]
  rw [datum_load_eq_widths (directoryLabel cells hd ep n) (directoryRecv cells ep) widths u,← shift]
  rw [← datum_load_eq_widths label recv w u]
  exact trueBound

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelCommonTeams.lean
section

/-! # The same physical label and demand at all teams

The native chooser and interval pass read each team's own local RAM. Equal original
traffic and public cell numbering give the same chosen label and incoming width in
every returned memory, even with relocated sparse rows and different dummy endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open VPVNP.BurstRAM RoutingISA RoutingISA.LocalRow Crossing Physical MeanChoice LabelIndex Finset
open scoped BigOperators Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell] {A : Type*} [Fintype A]
variable (N : Network D P bits) (cell : N.Site → Cell) (recv : A → Cell) (width : A → ℕ)

/-- Read back the mathematical label and total incoming original delivery width from
one actual pair of output arrays. Empty inserted rows and zero-width originals contribute zero. -/
theorem DirectoryWords.network {dir : LabelIndex.Layout} {before after : ℕ → ℕ} {ep : Endpoints dir before}
    {z lab : ℕ} (out : DirectoryWords dir before ep z lab after) (cells : Cell ≃ Fin dir.cells)
    {edges : N.CrossingEdge cell ↪ Fin dir.cableCount} {data : A ↪ Fin dir.deliveryCount}
    (place : RowPlacement (networkRows N cell recv width) (fromTables dir before ep) cells (edges.sumMap data))
    (c : Cell) :
    after (lab+(cells c).val) = (meanPackedCodes N cell recv width ((List.finRange dir.cells).map cells.symm) z c).val ∧
    after (dir.data+(cells c).val) = ∑ j, if recv j=c then width j else 0 := by
  refine ⟨?_,?_⟩
  · rw [out.labels,tableCodes_eq_meanPackedCodes N cell recv width dir before ep cells place]
    simp
  · rw [out.demands]
    symm
    apply Fintype.sum_of_injective data data.injective
    · intro j miss
      have unused := place.unused (.inr j) (by
        rintro ⟨e|a,eq⟩
        · contradiction
        · exact miss ⟨a,Sum.inr.inj eq⟩)
      change (deliveryAt dir before j.val).2 = 0 at unused
      simp [unused]
    · intro a
      have row := place.live (.inr a)
      change rowEquivalent (.delivery ⟨(deliveryAt dir before (data a).val).1,_⟩ (deliveryAt dir before (data a).val).2)
        (.delivery (cells (recv a)) (width a)) at row
      rcases row with eq | ⟨left,right⟩
      · obtain ⟨loc,sz⟩ := Traffic.delivery.inj eq
        have key := congrArg Fin.val loc
        change (deliveryAt dir before (data a).val).1 = (cells (recv a)).val at key
        have same : (cells (recv a)).val=(cells c).val ↔ recv a=c := ⟨fun h => cells.injective (Fin.ext h),fun h => h ▸ rfl⟩
        simp only [key,sz,same]
      · change (deliveryAt dir before (data a).val).2 = 0 at left
        change width a = 0 at right
        simp [left,right]

/-- Identical results of the actual two-stage assembly on arbitrary teams that share
one original packed network, delivery placement and ascending public cell order. -/
theorem common_selected_words {T : Type*} {w : ℕ} (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (bank : T → Bank w) (mem selected : T → Memory w) (events : T → List (TeamRAM.Event w)) (post : T → Bank w)
    (run : ∀ t, Runs (pub t) (mac t) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (bank t) (mem t) (events t) (post t) (selected t))
    (fit : ∀ t, LabelPrefixFits (pub t 0).val w (readings (mem t))) (z : ℕ) (order : List Cell) :
    let dir := fun t => LabelIndex.layout (pub t 0).val (readings (mem t))
    let lab := fun t => readings (mem t) ((pub t 0).val+48)
    ∀ (cells : ∀ t, Cell ≃ Fin (dir t).cells) (edges : ∀ t, N.CrossingEdge cell ↪ Fin (dir t).cableCount)
      (data : ∀ t, A ↪ Fin (dir t).deliveryCount),
      (∀ t, RowPlacement (networkRows N cell recv width) (fromTables (dir t) (readings (mem t)) (fit t).endpoints)
        (cells t) ((edges t).sumMap (data t))) →
      (∀ t, (List.finRange (dir t).cells).map (cells t).symm = order) →
      (∀ t, (dir t).labels-1 = z) → (∀ t, (dir t).data+(dir t).cells ≤ readings (mem t) ((pub t 0).val+57)) →
      ∀ t u c, readings (selected t) (lab t+(cells t c).val) = readings (selected u) (lab u+(cells u c).val) ∧
        readings (selected t) ((dir t).data+(cells t c).val) = readings (selected u) ((dir u).data+(cells u c).val) := by
  intro dir lab cells edges data placement ascending symbols room t u c
  have one (i : T) := (labelDirectoryWords_of_run (pub i) (mac i) (bank i) (mem i) (run i) (fit i) (room i)).network
    N cell recv width (cells i) (placement i) c
  have get (i : T) : readings (selected i) (lab i+(cells i c).val) = (meanPackedCodes N cell recv width order z c).val ∧
      readings (selected i) ((dir i).data+(cells i c).val) = ∑ j, if recv j=c then width j else 0 := by
    have h := one i
    change readings (selected i) (lab i+(cells i c).val) =
      (meanPackedCodes N cell recv width ((List.finRange (dir i).cells).map (cells i).symm) ((dir i).labels-1) c).val ∧ _ at h
    rwa [ascending,symbols] at h
  exact ⟨(get t).1.trans (get u).1.symm,(get t).2.trans (get u).2.symm⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end
