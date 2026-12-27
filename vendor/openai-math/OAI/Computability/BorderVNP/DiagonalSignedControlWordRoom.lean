-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.FragmentRows
import OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
import OAI.Computability.BorderVNP.CubeISALocalRowCleared
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
import OAI.Computability.BorderVNP.CubeRouteScheduledGuard
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber
import Mathlib.Order.Preorder.Finite
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.DiagonalTallyControlWordRoom

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/CubeHostScatterPhysicalEnds.lean
section

/-! # Reading the physical crossing bits copied into the host cell banks

The interval scan records the within-bin ordinal of each positive crossing.
The two endpoint cells and the true product labels determine the pair-directory
row. Substituting these actual reads into the host scatter recovers each
corresponding original demand or singleton bit in the supplied cell bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical NativeIntervals HostAddress Crossing Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM

variable {D m n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {il : NativeIntervals.Layout}
variable {before dir mem : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin il.count}
variable {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1)=il.alphabet}

/-- Scalar table shape and resident words as read at the start of the host copy.
The two endpoint columns and the width come from the chooser's processed cable
directory. The ordinal comes from the subsequent native interval scan. -/
structure ResidentRows (l : Layout) (il : NativeIntervals.Layout) (before dir mem : ℕ → ℕ)
    (n d blocks b h K s : ℕ) : Prop where
  count : l.count = il.count
  alphabet : l.alphabet = il.alphabet
  endpoints : ∀ (r : Fin il.count), l.cell mem r.val false = il.src before r.val ∧
    l.cell mem r.val true = il.dst before r.val ∧ l.width mem r.val = il.width before r.val
  labels : ∀ (r : Fin il.count) (side : Bool),
    mem (l.labels+l.cell mem r.val side)=before (il.labels+l.cell mem r.val side)
  ordinals : ∀ (r : Fin il.count), mem (l.ordinals+r.val)=dir (il.ordinals+r.val)
  triples : Padding.TripleWords n d blocks l.pairs mem
  bankShape : l.blocks=blocks ∧ l.bc=h*b ∧ l.bankWidth=bankWidth n b h K s ∧ l.selectorWidth=selectorWidth n K h

private theorem ResidentRows.key {l : Layout} (data : ResidentRows l il before dir mem n d blocks b h K s)
    (r : Fin il.count) : l.key mem r.val=il.key before r.val := by
  rw [Layout.key,NativeIntervals.Layout.key,data.labels r false,data.labels r true,
    (data.endpoints r).1,(data.endpoints r).2.1,data.alphabet]

variable {l : Layout}
variable (data : ResidentRows l il before dir mem n d blocks b h K s)
variable (rows : PhysicalRows N cell il before ord row cells label (productCode n d il.alphabet hz))
variable (img : il.Image before il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ blocks*(h*b))

include rows data in
/-- A positive physical crossing has its genuine endpoints and width in the host's
current RAM, including when other sparse rows denote zero-width cables. -/
theorem ResidentRows.crossing (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let k := (row (ord e)).val
    l.cell mem k false = cells (crossSrc N cell e) ∧ l.cell mem k true = cells (crossDst N cell e) ∧
      l.width mem k = N.width e.val := by
  intro k
  obtain cols | empty := rows.cable (ord e)
  · rw [ord.symm_apply_apply] at cols
    exact ⟨(data.endpoints _).1.trans cols.1,(data.endpoints _).2.1.trans cols.2.1,(data.endpoints _).2.2.trans cols.2.2⟩
  · have bad := empty.2
    rw [ord.symm_apply_apply] at bad
    change N.width e.val = 0 at bad
    exact ((Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)) bad).elim

include rows data img in
/-- The true native source pointer of a crossing bit equals the original padded
host slot's endpoint address, for either side and either kind of pair. -/
theorem ResidentRows.source_eq (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) (side : Bool) :
    let q := packedSlotEmbedding N cell ord label blocks (h*b) cap ⟨e,j⟩
    l.source mem (row (ord e)).val side j.val =
      address d (n+1) blocks (h*b) l.packets (bankWidth n b h K s) (selectorWidth n K h)
        l.singles (code q.1.1) (code q.1.2) q.2.val side := by
  intro q
  let r := row (ord e)
  have spec := rows.packedSlot img blocks (h*b) cap e j
  change il.key before r.val = pairCode _ q.1 ∧ q.2.val = dir (il.ordinals+r.val)+j.val at spec
  have key : l.key mem r.val=code q.1.1*d^(n+1)+code q.1.2 := by
    rw [data.key r,spec.1]
    change code q.1.1 * il.alphabet + code q.1.2 = _
    rw [← hz]
  have off : mem (l.ordinals+r.val)+j.val=q.2.val := by rw [data.ordinals r,spec.2]
  obtain ⟨kind,first,vertex⟩ := data.triples q.1.1 q.1.2
  obtain ⟨blocksEq,bc,width,sel⟩ := data.bankShape
  change l.source mem r.val side j.val = _
  rw [Layout.source,key,kind,first,vertex,off,blocksEq,bc,width,sel]
  unfold address
  by_cases full : ∀ i < n+1, PairDirectory.digit d (code q.1.1) i ≠ PairDirectory.digit d (code q.1.2) i
  · have yes := (PairDirectory.kind_one_iff ..).mpr full
    simp only [yes,one_ne_zero,ite_false,ite_true,Nat.add_assoc]
  · have no : PairDirectory.kind d (code q.1.1) (code q.1.2) (n+1)=0 := by
      have binary (k : ℕ) : PairDirectory.kind d (code q.1.1) (code q.1.2) k ≤ 1 := by
        induction k with
        | zero => exact le_rfl
        | succ k ih => unfold PairDirectory.kind; split <;> omega
      have neq := mt (PairDirectory.kind_one_iff ..).mp full
      have le := binary (n+1)
      omega
    simp only [no,zero_ne_one,ite_false,ite_true]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeHostScatterScheduledRows.lean
section

/-! # The scheduled team clock on the actual sparse host cable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical NativeIntervals HostAddress Crossing Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D m n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {il : NativeIntervals.Layout} {l : Layout}
    {before dir mem : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin il.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {code : Label (n+1) d ↪ Fin il.alphabet}
    (data : ResidentRows l il before dir mem n d blocks b h K s)
    (rows : PhysicalRows N cell il before ord row cells label code)

set_option maxHeartbeats 650000

/-- The resident scatter directory has exactly the physical per-bin loads,
including sparse holes and zero-width records. Its owner fetch on a live
endpoint is the scheduled owner of the original endpoint label. -/
noncomputable def ResidentRows.scheduledCables (hd : 0<d) (axis : Fin (n+1)) (owner : Fin d → ℕ)
    (cellOwner : ∀ c, mem (l.cells+2*cells c)=owner (label c axis))
    (cap : ∀ p, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) p ≤ blocks*(h*b)) :
    l.ScheduledCables mem (blocks*(h*b)) axis owner := by
  let kept (i : Fin m) : Fin l.count := Fin.cast data.count.symm (row i)
  have injective : Function.Injective kept := fun i j h => row.injective (Fin.ext (congrArg (fun x : Fin l.count => x.val) h))
  let names := cablePair ord (crossSrc N cell) (crossDst N cell) label
  let blank : Label (n+1) d := fun _ => ⟨0,hd⟩
  let names' := Function.extend kept names (fun _ => (blank,blank))
  have placed (i : Fin m) : names' (kept i) = names i := injective.extend_apply ..
  have width (i : Fin m) : l.liveWidth mem (kept i) = crossWidth N cell (ord.symm i) := by
    obtain ⟨left,right,bits⟩ := data.endpoints (row i)
    change (if l.cell mem (row i).val false = l.cell mem (row i).val true then 0 else l.width mem (row i).val) = _
    rw [left,right,bits]
    rcases rows.cable i with ⟨a,b,span⟩ | ⟨same|none,zero⟩
    · have diff : cells (crossSrc N cell (ord.symm i)) ≠ cells (crossDst N cell (ord.symm i)) :=
        fun eq => (ord.symm i).property (cells.injective eq)
      rw [a,b,ite_eq_right diff,span]
    · rw [ite_eq_left same,zero]
    · simp [none,zero]
  have hole (j : Fin l.count) (miss : j ∉ Set.range kept) : l.liveWidth mem j = 0 := by
    let r := Fin.cast data.count j
    have absent : r ∉ Set.range row := by
      rintro ⟨i,hi⟩
      exact miss ⟨i,Fin.ext (congrArg (fun z : Fin il.count => z.val) hi)⟩
    obtain ⟨a,b,span⟩ := data.endpoints r
    change (if l.cell mem j.val false = l.cell mem j.val true then 0 else l.width mem j.val) = 0
    change l.cell mem j.val false = _ at a
    change l.cell mem j.val true = _ at b
    change l.width mem j.val = _ at span
    rw [a,b,span]
    rcases rows.holes r absent with eq | zero
    · simp [eq]
    · simp [zero]
  refine ⟨names',fun p => ?_,?_⟩
  · apply le_trans _ (cap p)
    apply le_of_eq
    apply (Fintype.sum_of_injective kept injective _ _ ?_ ?_).symm
    · intro j miss
      simp [binWidth,hole j miss]
    · intro i
      simp [binWidth,placed,width,names]
  · intro j positive split
    have live : l.liveWidth mem j ≠ 0 := by simpa [Layout.liveWidth,split] using positive
    obtain ⟨i,rfl⟩ : j ∈ Set.range kept := by
      by_contra miss
      exact live (hole j miss)
    have hw : 0 < N.width (ord.symm i).val := Nat.pos_of_ne_zero (fun hz => live ((width i).trans hz))
    have cols := (rows.cable i).resolve_right fun empty => hw.ne' empty.2
    have resident := data.endpoints (row i)
    have ends := And.intro (resident.1.trans cols.1) (resident.2.1.trans cols.2.1)
    rw [placed i]
    exact ⟨(congrArg (fun k => mem (l.cells+2*k)) ends.1).trans (cellOwner _),
      (congrArg (fun k => mem (l.cells+2*k)) ends.2).trans (cellOwner _)⟩

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeHostSource.lean
section

/-! # Packed ordinal and source addresses of an owned host-scatter row

A positive-width cable with distinct endpoints has a unique location among the
physical crossings, even when the cable table has holes. Its last occupied slot
bounds the entire copied interval. Every individual source lies in the packet
or singleton allocation below the first vertex triple.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical Physical.Owned NativeIntervals Tally
open HostAddress RoutingISA VPVNP.MotifBase
open private key_lt from OAI.Computability.BorderVNP.CubeLabelNative

variable (a : CubeArena.Layout)
variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {l : HostScatter.Layout}
variable {il : NativeIntervals.Layout} {before dir mem : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {cells : Cell ↪ ℕ} {label : Cell → Label (a.n+1) a.header.d}
variable {hz : a.header.d^(a.n+1) = il.alphabet}
variable (data : HostScatter.ResidentRows l il before dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il before ord row cells label (productCode a.n a.header.d il.alphabet hz))
variable (img : il.Image before il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows in
private theorem owned_crossing {i : ℕ} (hi : i < l.count) {side : Bool} (own : l.Owned mem i side) :
    ∃ e : N.CrossingEdge cell, (row (ord e)).val = i ∧ l.width mem i = N.width e.val := by
  let r : Fin il.count := ⟨i,data.count ▸ hi⟩
  obtain ⟨src,dst,width⟩ := data.endpoints r
  have active : ¬ (il.src before r = il.dst before r ∨ il.width before r = 0) :=
    fun h => h.elim (fun same => own.2.1 (src.trans (same.trans dst.symm)))
      (fun zero => own.1 (width.trans zero))
  have present : r ∈ Set.range row := by
    by_contra missing
    exact active (rows.holes r missing)
  obtain ⟨k,hk⟩ := present
  have columns := rows.cable k
  rw [hk] at columns
  refine ⟨ord.symm k,?_,width.trans ((columns.resolve_right (fun empty => active empty.1)).2.2)⟩
  rw [ord.apply_symm_apply, hk]

include data rows img cap in
/-- The last bit of each positive-width owned crossing is in its padded label-pair interval. -/
theorem host_ordinal (i : ℕ) (hi : i < l.count) (side : Bool) (own : l.Owned mem i side) :
    mem (l.ordinals+i)+l.width mem i ≤ l.blocks*l.bc := by
  obtain ⟨e,atRow,width⟩ := owned_crossing a data rows hi own
  have live : N.width e.val ≠ 0 := width ▸ own.1
  let last : Fin (N.width e.val) := ⟨N.width e.val-1,by omega⟩
  let slot := packedSlotEmbedding N cell ord label a.header.blocks (a.h*a.b) cap ⟨e,last⟩
  have off : slot.2.val = dir (il.ordinals+(row (ord e)).val)+last.val :=
    (rows.packedSlot img _ _ cap e last).2
  have word := data.ordinals (row (ord e))
  rw [atRow] at off word
  have lim := slot.2.isLt
  change slot.2.val < a.header.blocks*(a.h*a.b) at lim
  rw [data.bankShape.1,data.bankShape.2.1,width,word]
  dsimp only [last] at off
  omega

/-- Each packed endpoint address is strictly below the vertex-triple directory. -/
theorem host_address_lt (u v : Label (a.n+1) a.header.d)
    (j : Fin (a.header.blocks*(a.h*a.b))) (side : Bool) :
    address a.header.d (a.n+1) a.header.blocks (a.h*a.b) a.header.packetBase
      (bankWidth a.n a.b a.h a.K a.s) (selectorWidth a.n a.K a.h)
      a.singleBank (code u) (code v) j.val side < a.vertexBase := by
  rw [address_eq_split]
  cases splitSlot a.n a.header.d a.header.blocks (a.h*a.b) ((u,v),j) with
  | inr single =>
    have lim := Nat.mul_le_mul_right (a.header.blocks*(a.h*a.b))
      (key_lt single.1.val.1 single.1.val.2)
    rw [Nat.succ_mul] at lim
    have within := single.2.isLt
    simp only [CubeArena.Layout.vertexBase,CubeArena.Layout.alphabet,pow_two]
    omega
  | inl z =>
    obtain ⟨p,x,k⟩ := z
    have lim := Nat.mul_le_mul_right (bankWidth a.n a.b a.h a.K a.s) (LocalRow.index_lt p)
    rw [Nat.succ_mul] at lim
    have slot := (demandOffset_range (K := a.K) (x,side) k).2
    have within : demandOffset a.n a.b a.h a.K (x,side) k < bankWidth a.n a.b a.h a.K a.s := by
      unfold bankWidth
      omega
    have past : a.packetEnd ≤ a.vertexBase := by
      have gap := a.separated
      omega
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop at past
    simp only
    omega

include data rows img cap in
/-- Every source bit of the native host copy lies strictly below the first vertex triple. -/
theorem host_source (packet : l.packets = a.header.packetBase) (single : l.singles = a.singleBank)
    (i : ℕ) (hi : i < l.count) (side : Bool) (own : l.Owned mem i side)
    (j : ℕ) (hj : j < l.width mem i) : l.source mem i side j < a.vertexBase := by
  obtain ⟨e,atRow,width⟩ := owned_crossing a data rows hi own
  let bit : Fin (N.width e.val) := ⟨j,width ▸ hj⟩
  have src := data.source_eq rows img cap e bit side
  dsimp only at src
  rw [atRow,packet,single] at src
  exact src.trans_lt (host_address_lt a _ _ _ side)

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeHostReady.lean
section

/-! # Executable host-copy bounds from the authenticated physical tables

The original sparse circuit headers, genuine directed-interval image and
published cell directory together justify the host pass. This proves the
word width and nonaliasing properties used by the native instruction
sequence on the post-ownership word memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical NativeIntervals HostAddress
open RoutingISA Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs VPVNP.MotifBase

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)
local_atom "H" => HostScatter.Layout.fromFrame frame mem

variable {D v n d k w geometryBits J A origin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin v) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
variable (F : Fields v a.cables n a.cells d k geometryBits σ) {x : σ → Bool} {old : Fin J → Fin v} {ports : Fin A → Fin n}
variable {il : NativeIntervals.Layout} {previous dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin a.cells → Label (a.n+1) a.header.d} {hz : a.header.d^(a.n+1)=il.alphabet}
variable (data : HostScatter.ResidentRows (HostScatter.Layout.fromFrame frame mem) il previous dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode a.n a.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows in
omit [Fintype P] in
private theorem label_fit (i : ℕ) (hi : i < (H).count) (side : Bool) (hc : (H).cell mem i side < a.cells) :
    mem ((H).labels+(H).cell mem i side) < a.alphabet := by
  let j : Fin il.count := ⟨i,data.count ▸ hi⟩
  let c : Fin a.cells := ⟨(H).cell mem i side,hc⟩
  have lookup : previous (il.labels+(H).cell mem i side)=(productCode a.n a.header.d il.alphabet hz (label c)).val :=
    rows.labels c
  exact ((data.labels j side).trans lookup).trans_lt ((productCode a.n a.header.d il.alphabet hz (label c)).isLt.trans_eq hz.symm)

omit [Fintype P] in
/-- The canonical padding or internal row of the geometry producer has both
cell words zero. Thus even the unexecuted metadata read addresses in the
host's immutable input predicate stay in the directory when there is a cell. -/
theorem host_zero_cells {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J mem) (image : Image F old ports x origin geometry)
    (readGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → mem z=geometry z)
    (i : ℕ) (hi : i < (H).count) (zero : (H).width mem i=0) : ∀ side, (H).cell mem i side=0 := by
  let j : Fin a.cables := ⟨i,header.edges ▸ hi⟩
  have col (u : Fin 3) : mem ((H).cables+3*i+u.val) = CableTriples.get (CableTriples.row F x j) u := by
    have base : (H).cables=origin := header.cables
    have hi := j.isLt
    have hu := u.isLt
    change i < a.cables at hi
    rw [base,Nat.mul_comm 3 i,readGeo _ (by omega) (by omega)]
    exact image.cable j u
  have width : (CableTriples.row F x j).width=0 := (col 2).symm.trans zero
  have blank : CableTriples.row F x j=⟨0,0,0⟩ := by
    simp only [CableTriples.row] at width ⊢
    split
    · rfl
    · rename_i h
      rw [ite_eq_right h] at width
      exact (h (.inr width)).elim
  intro side
  cases side with
  | false => exact (col 0).trans (congrArg (fun c => CableTriples.get c 0) blank)
  | true => exact (col 1).trans (congrArg (fun c => CableTriples.get c 1) blank)

include data rows interval cap in
/-- The actual copied cable slots supply both divisor and source bounds.
The retained scalar cable columns justify all receiving intervals, and the
native cell directory gives the start address of every one of them. -/
theorem host_fits_of_publication (rep : Represents N cell aux siteID edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J mem) (image : Image F old ports x origin geometry)
    (readGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → mem z=geometry z)
    (before : origin+5*a.cables ≤ a.header.header) (words : HostWords a frame mem)
    (packet : (H).packets=a.header.packetBase) (single : (H).singles=a.singleBank)
    (radix : 0<a.header.d) (width : 0<a.h*a.b) (room : a.stop < 2^w)
    {controls teams : ℕ} (axis : Fin (a.n+1)) {initial scheduled written : ℕ → ℕ}
    (directory : CubeArena.DirectoryImage a frame controls axis teams initial scheduled written)
    (keepBank : ∀ c<a.cells, mem (a.hostDirectory+c*2+1) = written (a.hostDirectory+c*2+1)) :
    (H).Fits w mem := by
  have ends := host_ends_positive a frame mem N cell aux siteID edgeID portID F rep codes fieldRoom supplyRoom header image readGeo
  have allCells (pos : 0<a.cells) (i : ℕ) (hi : i < (H).count) (side : Bool) : (H).cell mem i side<a.cells := by
    by_cases nz : (H).width mem i=0
    · rw [host_zero_cells a frame mem F header image readGeo i hi nz side]; exact pos
    · exact (ends i hi side nz).1
  have bank (c : ℕ) (hc : c < a.cells) : mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride := by
    rw [Nat.mul_comm 2 c,keepBank c hc]
    exact (directory.hostRows c hc).2
  exact host_fits_of_arena a frame mem header before words radix width room (label_fit a frame mem N cell data rows)
    allCells (fun i hi side nz => (ends i hi side nz).1) bank (fun i hi side own => (ends i hi side own.1).2)
    (fun i hi side own => by simpa only [words.blocks,words.width] using host_ordinal a data rows interval cap i hi side own)
    (host_source a data rows interval cap packet single)

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeHostScatterPreparedColumns.lean
section

/-! # Recovering the host's source columns from the native interval and pair-directory images -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA RoutingISA.Evaluator RoutingISA.CubeArena RoutingISA.LocalRow VPVNP.BurstRAM Physical Physical.Owned Tally
open private array_word from OAI.Computability.BorderVNP.CubeRouteScheduledGuard

variable {ar : CubeArena.Layout} {il : NativeIntervals.Layout} {w frame controls R broadcast : ℕ}
variable {axis : Fin (ar.n+1)} {before dir orig after mem : ℕ → ℕ}

/-- Geometry of the genuine processed cable and chooser arrays. Every cable row is
stored below the secondary header, and its labels and ordinal belong to the public arena. -/
structure CableColumns (ar : CubeArena.Layout) (frame : ℕ) (il : NativeIntervals.Layout) (before : ℕ → ℕ) : Prop where
  labels : il.labels = ar.publicBase
  ordinals : il.ordinals = ar.ordinalBase
  cables : frame+112 ≤ il.cables ∧ il.cables+3*il.count ≤ ar.header.header
  count : il.count ≤ ar.cables
  endpoints : ∀ i < il.count, il.src before i < ar.cells ∧ il.dst before i < ar.cells

/-- Actual pre-transmission directory construction and the returned interval image
supply all host columns, including unused rows and diagonal or antipodal label pairs.
Only memory words outside the evaluator's mutating arrays are transported. -/
theorem residentRows_of_columns (l : Layout) (space : CableColumns ar frame il before)
    (fit : NativeIntervals.Layout.Fits il w before) (interval : il.Image before il.count dir)
    (low : ∀ x < ar.publicBase, dir x = orig x)
    (entry : NativeEntry ar frame controls axis R (powerHeaderImage ar broadcast dir) orig after)
    (primary : frame+112 ≤ ar.header.header)
    (transfer : ∀ x, x < ar.records → (x < ar.header.header+13 ∨ ar.publicBase ≤ x) →
      x ≠ frame+13 → x ≠ frame+46 → mem x = after x)
    (shape : l.count = il.count ∧ l.alphabet = il.alphabet ∧ l.cables = il.cables ∧ l.labels = il.labels ∧
      l.ordinals = il.ordinals ∧ l.pairs = ar.pairDirectory)
    (banks : l.blocks = ar.header.blocks ∧ l.bc = ar.h*ar.b ∧ l.bankWidth = bankWidth ar.n ar.b ar.h ar.K ar.s ∧
      l.selectorWidth = selectorWidth ar.n ar.K ar.h) :
    ResidentRows l il before dir mem ar.n ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s := by
  obtain ⟨num,alpha,cables,labels,ordinals,pairs⟩ := shape
  obtain ⟨scheduled,result,written⟩ := entry.image
  obtain ⟨hdr,labHi,group,owners,pairEnd,hostEnd,_,_⟩ := ar.writer_order
  have groupLow : ar.publicBase ≤ ar.groupWeights := (Nat.le_add_right ..).trans labHi
  have power : ar.powerBase ≤ ar.groupWeights := (Nat.le_add_right ..).trans ar.group_order.2.2.2.2.2.2.2.1
  have above (x : ℕ) (lo : ar.publicBase ≤ x) (hi : x < ar.records) : mem x = after x :=
    transfer x hi (.inr lo) (by omega) (by omega)
  have selected (x : ℕ) (lo : ar.publicBase ≤ x) (hi : x < ar.powerBase) : mem x = dir x :=
    (above x lo (by omega)).trans ((scheduled_before ar result written.pairRows ⟨rfl,rfl,rfl,rfl,rfl⟩ (by omega)).trans
      (array_word ar dir broadcast lo hi))
  have cable (r : Fin il.count) (off : ℕ) (lim : off < 3)
      (word : il.cables+3*r.val+off ∈ [il.cables+3*r.val,il.cables+3*r.val+1,il.cables+3*r.val+2,
        il.labels+il.src before r.val,il.labels+il.dst before r.val]) :
      mem (il.cables+3*r.val+off) = before (il.cables+3*r.val+off) := by
    have bounds := space.cables
    have valid := r.isLt
    have preserve := fit.input r.val valid _ word
    exact (transfer _ (by omega) (.inl (by omega)) (by omega) (by omega)).trans
      ((entry.low _ (by omega)).trans ((low _ (by omega)).symm.trans (interval.outside _ preserve.1 preserve.2)))
  have endpoints (r : Fin il.count) : l.cell mem r.val false = il.src before r.val ∧
      l.cell mem r.val true = il.dst before r.val ∧ l.width mem r.val = il.width before r.val := by
    simp only [Layout.cell,Layout.width,NativeIntervals.Layout.src,NativeIntervals.Layout.dst,NativeIntervals.Layout.width,
      cables,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
    exact ⟨cable r 0 (by decide) (by simp),cable r 1 (by decide) (by simp),cable r 2 (by decide) (by simp)⟩
  have labelHi := (arena_label_arrays ar).2.1
  have ordinalLo := ar.group_order.2.2.2.2.2.1
  have ordinalEnd : ar.ordinalBase+ar.cables = ar.powerBase := rfl
  refine ⟨num,alpha,endpoints,?_,?_,?_,banks⟩
  · intro r side
    rw [labels]
    have valid := space.endpoints r.val r.isLt
    have cell : l.cell mem r.val side < ar.cells := by cases side <;> first
      | exact (endpoints r).1 ▸ valid.1
      | exact (endpoints r).2.1 ▸ valid.2
    have atLabel : il.labels+l.cell mem r.val side ∈
        [il.cables+3*r.val,il.cables+3*r.val+1,il.cables+3*r.val+2,il.labels+il.src before r.val,il.labels+il.dst before r.val] := by
      cases side
      · simp [(endpoints r).1]
      · simp [(endpoints r).2.1]
    have preserve := fit.input r.val r.isLt _ atLabel
    exact (selected _ (space.labels ▸ Nat.le_add_right ..) (by rw [space.labels]; omega)).trans (interval.outside _ preserve.1 preserve.2)
  · intro r
    rw [ordinals]
    have bound := r.isLt.trans_le space.count
    exact selected _ (space.ordinals ▸ ordinalLo.trans (Nat.le_add_right ..)) (by rw [space.ordinals]; omega)
  · have result := Padding.tripleWords_of_image (n := ar.n) written.pairRows rfl
    intro u v
    let x := ar.pairDirectory+3*(HostAddress.code u*ar.header.d^(ar.n+1)+HostAddress.code v)
    have pos : ar.publicBase ≤ x := by dsimp only [x]; omega
    have upper : x+2 < ar.records := by
      have key := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
      change HostAddress.code v+ar.header.d^(ar.n+1)*HostAddress.code u < ar.header.d^(ar.n+1)*ar.header.d^(ar.n+1) at key
      have small : HostAddress.code u*ar.header.d^(ar.n+1)+HostAddress.code v < ar.alphabet^2 := by
        simpa only [CubeArena.Layout.alphabet,pow_two,Nat.add_comm,Nat.mul_comm] using key
      dsimp only [x]; omega
    rw [pairs]
    exact ⟨(above x pos (by omega)).trans (result u v).1,(above _ (by omega) (by omega)).trans (result u v).2.1,
      (above _ (by omega) upper).trans (result u v).2.2⟩

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeHostScatterChooserReceipt.lean
section

/-! # The real physical cable numbering at a returning label and interval computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Crossing Physical MeanChoice RoutingISA LocalRow NativeIntervals VPVNP.BurstRAM

variable {D w : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A] {ar : CubeArena.Layout}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r z : Bank w} {m dir : Memory w} {events : List (TeamRAM.Event w)}

/-- The actual label and interval return supplies the intermediate RAM, interval
image, native cable endpoint bounds and physical edge order needed by the host. -/
theorem chooser_columns (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (dataWidth : A → ℕ)
    (fit : LabelPrefixFits (pub 0).val w (readings m))
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m events z dir) :
    let orig := readings m
    let frame := (pub 0).val
    let t := LabelIndex.layout frame orig
    let il := chooserLayout t frame (orig (frame+48)) (orig (frame+57)) (orig (frame+58))
    ∀ (cells : C ≃ Fin t.cells) (edges : N.CrossingEdge cell ↪ Fin t.cableCount) (data : A ↪ Fin t.deliveryCount)
      (positive : 0 < ar.header.d) (alphabet : ar.header.d^(ar.n+1) = t.labels),
      MeanChoice.RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t orig fit.endpoints)
        cells (edges.sumMap data) →
      t.deliveries+t.deliveryCount*7 ≤ il.labels → frame+112 ≤ t.cables →
      t.cables+3*t.cableCount ≤ ar.header.header → t.cells=ar.cells → t.cableCount ≤ ar.cables →
      il.labels=ar.publicBase → il.ordinals=ar.ordinalBase →
      ∃ before : Memory w, il.Image (readings before) il.count (readings dir) ∧ il.Fits w (readings before) ∧
        il.Fields (readings before) ∧ CableColumns ar frame il (readings before) ∧
        (∀ x < ar.publicBase, readings dir x = orig x) ∧
        ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell))) (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin il.count),
          (∀ e, row (ord e) = edges e) ∧ NativeIntervals.PhysicalRows N cell il (readings before) ord row
            (cells.toEmbedding.trans Fin.valEmbedding) (meanPackedLabel N cell recv dataWidth ((List.finRange t.cells).map cells.symm) ar.n ar.header.d positive)
            (productCode ar.n ar.header.d il.alphabet alphabet) := by
  intro orig frame t il cells edges data positive alphabet placed dataEnd above below nCells cableBound lab ordinal
  obtain ⟨_,mid,before,_,_,chooser,interval⟩ := CellDispatch.seq_split run
  have chooserTrace := native_chooser_rows N cell recv dataWidth pub mac ar.n ar.header.d positive r m fit.endpoints cells
    edges data alphabet placed fit.allocated fit.cables dataEnd fit.heads (by have lo := fit.frame; have hi := fit.heads; omega) fit.means fit.envelope
  obtain ⟨_,u,m',canon,_,off,codes,ord,row,aligned,physical⟩ := chooserTrace
  obtain ⟨_,rfl,rfl⟩ := chooser.unique_of_deterministic (by decide) canon
  have keep (a : ℕ) (ha : a < il.labels) : readings before a = orig a := congrArg Fin.val (off a ha)
  have bound (i : Fin t.cells) : readings before (il.labels+i.val) < t.labels := by
    have pos := pow_pos positive (ar.n+1)
    have shape : ar.header.d^(ar.n+1)-1+1 = t.labels := by omega
    exact (codes i).trans_lt ((Physical.tableCodes t orig fit.endpoints (ar.header.d^(ar.n+1)-1) i).isLt.trans_le shape.le)
  have room := chooser_interval_fits t orig (readings before) frame il.labels il.widths il.ordinals w
    fit.endpoints keep bound fit.positive fit.cables fit.frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (frame+j) (by have lo := fit.frame; change frame+58 < il.labels at lo; omega)
  have fields : il.Fields (readings before) := ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),field 56 (by decide),
    field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨_,_,_,actual,_,_,img⟩ := run_prepare pub mac il mid before room rfl fields
  obtain ⟨_,_,rfl⟩ := interval.unique_of_deterministic (by decide) actual
  refine ⟨before,img,room,fields,⟨lab,ordinal,⟨above,below⟩,cableBound,?_⟩,?_,ord,row,aligned,physical⟩
  · intro i hi
    have old := fit.endpoints.cables i hi
    have cab := fit.cables
    change t.cables+t.cableCount*3 ≤ il.labels at cab
    have hs : il.src (readings before) i = (LabelIndex.cableAt t orig i).src := by
      change readings before (t.cables+3*i) = orig (t.cables+i*3)
      rw [Nat.mul_comm i 3,keep _ (by change i < t.cableCount at hi; omega)]
    have hd : il.dst (readings before) i = (LabelIndex.cableAt t orig i).dst := by
      change readings before (t.cables+3*i+1) = orig (t.cables+i*3+1)
      rw [Nat.mul_comm i 3,keep _ (by change i < t.cableCount at hi; omega)]
    exact ⟨hs ▸ nCells ▸ old.1,hd ▸ nCells ▸ old.2⟩
  · intro x hx
    have wi : il.labels+t.cells ≤ il.widths := fit.widths
    have oi : il.widths+t.labels^2 ≤ il.ordinals := fit.ordinals
    have lo : x < il.labels := lab ▸ hx
    exact (img.outside x (by omega) (by omega)).trans (keep x lo)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterOwnedHostColumns.lean
section

/-! # Source rows at the physical host program after a genuine distributed return -/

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

/-- The complete returned team image retains the input of the actual data descriptor
compiler at every immutable low geometry or public table word below the records. -/
theorem SharedWriters.owned_data_input_static (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output = ar.records)
    (source : src u = readings W.sharedInput)
    (x : ℕ) (before : x < ar.records) (extent : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
    (emitter : x ≠ readings (H u).pub 0+13) (directory : x ≠ readings (H u).pub 0+46) :
    readings (F.output u) x = readings W.dataInput x := by
  have no13 : x ≠ g.frame+13 := (handoff.frame u) ▸ emitter
  have no46 : x ≠ readings (F.pub u) 0+46 := (handoff.pub u) ▸ directory
  have returned := writer.owned_output_static symbols handoff receipt u x before extent no13 no46
  have same : W.sharedInput x = W.dataInput x := by
    rw [W.dataImage ready,DataWriter.publish,Function.update_of_ne (show x ≠ ((H u).pub 0).val+13 from emitter),
      Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (records ▸ before))]
  exact returned.trans ((congrFun source x).trans (congrArg Fin.val same))

/-- At an actual owned return, the host reads exactly the true cells, widths, chosen
product labels, within-bin ordinal and packet triples from the physical geometry.
The table indices and all five dynamic host sizes refer to that team's returned RAM. -/
theorem SharedWriters.owned_host_columns (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output = ar.records)
    (source : src u = readings W.sharedInput)
    (il : NativeIntervals.Layout) (before dir : ℕ → ℕ)
    (interval : il.Image before il.count dir) (fit : il.Fits w before)
    (fields : il.Fields before) (atFrame : il.frame = readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il before) (widths : il.widths = ar.widthBase)
    (low : ∀ x < ar.publicBase, dir x = readings initial x)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (pair : readings initial (il.frame+91) = ar.pairDirectory)
    (packetWidth : readings initial (il.frame+93) = Tally.bankWidth ar.n ar.b ar.h ar.K ar.s)
    (selWidth : readings initial (il.frame+94) = Tally.selectorWidth ar.n ar.K ar.h) :
    HostScatter.ResidentRows (HostScatter.Layout.fromFrame (readings (F.pub u) 0) (readings (F.output u)))
      il before dir (readings (F.output u)) ar.n ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s := by
  let out := readings (F.output u)
  let host := HostScatter.Layout.fromFrame il.frame out
  have base : readings (F.pub u) 0 = il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have gFrame : g.frame = il.frame := (handoff.frame u).trans atFrame.symm
  have primary : il.frame+112 ≤ ar.header.header := atFrame ▸ (handoff.room u).primary
  have same (x : ℕ) (hx : x < ar.records) (extents : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
      (emitter : x ≠ il.frame+13) (directory : x ≠ il.frame+46) : out x = readings W.dataInput x := by
    exact writer.owned_data_input_static symbols handoff receipt u W ready records source x hx extents
      (atFrame ▸ emitter) (atFrame ▸ directory)
  have htop := ar.writer_order.1
  have original (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) :
      out (il.frame+j) = readings initial (il.frame+j) := by
    have lo := (Nat.add_lt_add_left hj _).trans_le primary
    exact (same _ (lo.trans_le (secondary_le_records ar)) (.inl (by omega)) (Nat.add_left_cancel.mt h13)
      (Nat.add_left_cancel.mt h46)).trans (entry.low _ lo)
  have beforeFrame (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) : out (il.frame+j) = before (il.frame+j) := by
    have lo : il.frame+j < ar.publicBase := by omega
    have wi := ar.group_order.2.2.2.2.1
    have oi := ar.group_order.2.2.2.2.2.1
    have unchanged := interval.outside (il.frame+j) (by rw [widths]; omega) (by rw [space.ordinals]; omega)
    exact (original j hj h13 h46).trans ((low _ lo).symm.trans unchanged)
  have ptrs := handoff.source u
  have keep (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) :
      out (il.frame+j) = src u (il.frame+j) :=
    writer.owned_output_static symbols handoff receipt u _ ((Nat.add_lt_add_left hj _).trans_le
      (primary.trans (secondary_le_records ar))) (.inl (by omega)) (gFrame ▸ Nat.add_left_cancel.mt h13)
      (base ▸ Nat.add_left_cancel.mt h46)
  have hd : out (il.frame+63) = ar.header.header := (keep 63 (by decide) (by decide) (by decide)).trans (atFrame ▸ ptrs.setup.header)
  have payload : out (il.frame+61) = ar.h*ar.b := (keep 61 (by decide) (by decide) (by decide)).trans (atFrame ▸ ptrs.setup.bc)
  have hostHeader : out (ar.header.header+7) = ar.header.blocks := by
    obtain ⟨_,_,_,_,pairEnd,hostEnd,_,_⟩ := ar.writer_order
    have group := ar.group_order
    apply (writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
      (by rw [gFrame]; omega) (by rw [base]; omega)).trans
    exact ptrs.setup.blocks
  rw [base]
  apply HostScatter.residentRows_of_columns host space fit interval low entry primary same
  · obtain ⟨c,num,lab,alpha,_,ordinal⟩ := fields
    exact ⟨(beforeFrame 7 (by decide) (by decide) (by decide)).trans num,
      (beforeFrame 56 (by decide) (by decide) (by decide)).trans alpha,
      (beforeFrame 6 (by decide) (by decide) (by decide)).trans c,
      (beforeFrame 48 (by decide) (by decide) (by decide)).trans lab,
      (beforeFrame 58 (by decide) (by decide) (by decide)).trans ordinal,
      (original 91 (by decide) (by decide) (by decide)).trans pair⟩
  · exact ⟨by change out (out (il.frame+63)+7) = _; rw [hd,hostHeader],payload,
      (original 93 (by decide) (by decide) (by decide)).trans packetWidth,
      (original 94 (by decide) (by decide) (by decide)).trans selWidth⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeHostRetention.lean
section

/-! # Original geometry and true cell banks at the returned host memory

The data writer appends its real records and publishes their count. The
shared routing, deck installation and arbitrary owned-group return preserve
the earlier geometry and the true directory columns. This transports whole
profile bank regions as well as each scalar word that the host scatter needs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open RoutingISA Packing VPVNP.BurstRAM

/-- Returned physical words on the two public regions of the host pass. -/
structure HostRetention (a : CubeArena.Layout) (frame : ℕ) (initial written returned : ℕ → ℕ) : Prop where
  primary : frame+112 ≤ a.header.header
  lower : ∀ x < a.header.header, x≠frame+13 → x≠frame+46 → returned x=initial x
  tables : ∀ x, a.publicBase ≤ x → x<a.records → returned x=written x

variable {a : CubeArena.Layout} {frame : ℕ} {initial written returned : ℕ → ℕ}
variable (h : HostRetention a frame initial written returned)
include h

/-- The same retention starts at the genuine native directory output when
the immutable lower region is read there. Thus the bundle headers may use
the actual receiving bank written by the directory program. -/
theorem HostRetention.from_written (low : ∀ x<a.header.header, written x=initial x) :
    HostRetention a frame written written returned :=
  ⟨h.primary,fun x hx ne13 ne46 => (h.lower x hx ne13 ne46).trans (low x hx).symm,h.tables⟩

/-- The ten public frame fields of the signed post-ownership suffix. -/
theorem HostRetention.open_frame : ∀ j ∈ ([0,1,7,15,65,66,67,72,87,92] : List ℕ),
    returned (frame+j)=initial (frame+j) := by
  intro j hj
  have base := h.primary
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  apply h.lower <;> omega

/-- Every profile or packed cable word above the complete boot frame and below
the secondary header survives all the native programs. -/
theorem HostRetention.geometry {start : ℕ} (low : frame+112 ≤ start) : ∀ x, start ≤ x → x<a.header.header → returned x=initial x :=
  fun x hx high => h.lower x high (by omega) (by omega)

/-- Every routing-header pointer used at the host pass is still the real geometry pointer. -/
theorem HostRetention.header {origin J : ℕ} (hdr : RoutingOutputs.Header frame origin a.cables a.cells J initial) :
    RoutingOutputs.Header frame origin a.cables a.cells J returned := by
  have keep (j : ℕ) (hj : j<112) (n13 : j≠13) (n46 : j≠46) : returned (frame+j)=initial (frame+j) :=
    h.lower _ ((Nat.add_lt_add_left hj frame).trans_le h.primary) (by omega) (by omega)
  exact ⟨(keep 6 (by decide) (by decide) (by decide)).trans hdr.cables,
    (keep 7 (by decide) (by decide) (by decide)).trans hdr.edges,
    (keep 11 (by decide) (by decide) (by decide)).trans hdr.cells,
    (keep 64 (by decide) (by decide) (by decide)).trans hdr.privatePairs,
    (keep 65 (by decide) (by decide) (by decide)).trans hdr.livePairs,
    (keep 87 (by decide) (by decide) (by decide)).trans hdr.ends⟩

/-- All second words of the native two-word cell directory are still available. -/
theorem HostRetention.banks : ∀ c<a.cells, returned (a.hostDirectory+c*2+1)=written (a.hostDirectory+c*2+1) := by
  intro c hc
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := a.writer_order
  apply h.tables <;> omega

end FiniteEvaluator.CubeAllocation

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

/-- Read the earlier geometry and actual native directory image through the
observed transmission and arbitrary return of the owned program. -/
theorem SharedWriters.owned_host_retention (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ)
    (entry : NativeEntry ar (readings (H u).pub 0) controls decl.1 R profile (readings initial) (readings W.dataInput)) :
    CubeAllocation.HostRetention ar (readings (F.pub u) 0) (readings initial) (readings W.dataInput) (readings (F.output u)) := by
  let frame := readings (H u).pub 0
  have base : readings (F.pub u) 0=frame := congrFun (congrArg readings (handoff.pub u)) 0
  have primary := (handoff.room u).primary
  change frame+112 ≤ ar.header.header at primary
  have keep := writer.owned_data_input_static symbols handoff receipt u W ready records source
  rw [base]
  obtain ⟨header,labels,weights,owners,pair,host,_,_⟩ := ar.writer_order
  refine ⟨primary,fun x lo ne13 ne46 => (keep x (by omega) (.inl (by omega)) ne13 ne46).trans (entry.low x lo),?_⟩
  intro x low high
  exact keep x high (.inr low) (by omega) (by omega)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterOwnedPaddingWidths.lean
section

/-! # Actual occupied-width pointer and full square array after the owned return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.Evaluator RoutingISA.CubeArena RoutingISA.LocalRow
open private array_word from OAI.Computability.BorderVNP.CubeRouteScheduledGuard

/-- The original interval directory supplies both the width-array pointer and
all its occupied bin widths in the later returned host memory. -/
theorem owned_widths {ar : CubeArena.Layout} {il : NativeIntervals.Layout} {frame controls R broadcast : ℕ}
    {axis : Fin (ar.n+1)} {before dir initial written mem : ℕ → ℕ}
    (keep : FiniteEvaluator.CubeAllocation.HostRetention ar frame initial written mem)
    (entry : NativeEntry ar frame controls axis R (powerHeaderImage ar broadcast dir) initial written)
    (atFrame : il.frame=frame) (fields : il.Fields before) (image : il.Image before il.count dir)
    (low : ∀ x < ar.publicBase, dir x=initial x) (width : il.widths=ar.widthBase) (ord : il.ordinals=ar.ordinalBase) :
    mem (frame+57)=ar.widthBase ∧ ∀ k < ar.alphabet^2, mem (ar.widthBase+k)=dir (il.widths+k) := by
  have primary := keep.primary
  have header := ar.writer_order.1
  obtain ⟨_,_,_,_,widthLo,ordinalLo,_,powHi,groupHi,teamHi,pairHi,hostHi,recordHi⟩ := ar.group_order
  have widthEnd : ar.widthBase+ar.alphabet^2=ar.ordinalBase := rfl
  have ordEnd : ar.ordinalBase+ar.cables=ar.powerBase := rfl
  obtain ⟨scheduled,res,im⟩ := entry.image
  constructor
  · have ptr := fields.2.2.2.2.1
    rw [atFrame,width] at ptr
    have preserved := image.outside (frame+57) (by rw [width]; omega) (by rw [ord]; omega)
    exact (keep.lower _ (by omega) (by omega) (by omega)).trans ((low _ (by omega)).symm.trans (preserved.trans ptr))
  · intro k hk
    have lo : ar.publicBase ≤ ar.widthBase+k := by omega
    have hi : ar.widthBase+k < ar.powerBase := by omega
    rw [width]
    exact (keep.tables _ lo (by omega)).trans ((scheduled_before ar res im.pairRows
      ⟨rfl,rfl,rfl,rfl,rfl⟩ (by omega)).trans (array_word ar dir broadcast lo hi))

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeHostScatterPhysicalReadback.lean
section

/-! # Genuine crossing words after the four native control producers

The endpoint owner's scatter starts from its recovered physical banks.
The subsequent compact directory and control-row writes preserve this
absolute destination inside the cell's supplied block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical NativeIntervals HostAddress Crossing Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM FiniteEvaluator.OpenSuffix

variable {D m n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ} {Cell Team : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {il : NativeIntervals.Layout}
variable {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin il.count}
variable {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1)=il.alphabet}
variable {i : Fin (n+1)} {team : Fin d → Team} {number : Team ↪ ℕ}
variable {w : ℕ} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
variable {before dir : Team → ℕ → ℕ} {initial : Team → Memory w}
variable {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ blocks*(h*b))

/-- Host layout decoded from each original team's public frame and returned ownership memory. -/
abbrev hostLayout (pub : Team → Arg → Word w) (mem : Team → Memory w) (t : Team) :=
  Layout.fromFrame (pub t 0).val (readings (mem t))

/-- The sparse row is visited at the exact owner of the chosen endpoint. Its
word after the host copy is the routed assignment's physical endpoint bit. -/
theorem crossing_after_host (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) (side : Bool)
    (data : ∀ t, ResidentRows (hostLayout pub initial t) il (before t) (dir t) (readings (initial t)) n d blocks b h K s)
    (rows : ∀ t, PhysicalRows N cell il (before t) ord row cells label (productCode n d il.alphabet hz))
    (img : ∀ t, il.Image (before t) il.count (dir t))
    (teamID : ∀ t, (hostLayout pub initial t).team = number t)
    (cellOwner : ∀ t c, readings (initial t) ((hostLayout pub initial t).cells+2*cells c) = number (team (label c i)))
    (separate : ∀ t, (hostLayout pub initial t).SeparateDestinations (readings (initial t)))
    (banks : EndBanks i team (fun t => (hostLayout pub initial t).packets) (fun t => (hostLayout pub initial t).singles)
      (fun t => readings (initial t)) single ends K s) :
    let q := packedSlotEmbedding N cell ord label blocks (h*b) cap ⟨e,j⟩
    let t := endOwner i team side q.1
    let l := hostLayout pub initial t
    let mem := readings (initial t)
    l.prefix mem l.count (l.dest mem (row (ord e)).val side+j.val)=(readEnd single ends side q).toNat := by
  intro q t l mem
  let k := row (ord e)
  have col := (data t).crossing (rows t) e j
  change l.cell mem k.val false = cells (crossSrc N cell e) ∧ l.cell mem k.val true = cells (crossDst N cell e) ∧
    l.width mem k.val = N.width e.val at col
  have labelEq := (packedSlot_address N cell ord label blocks (h*b) cap e j).1
  have own : l.Owned mem k.val side := by
    refine ⟨fun eq => (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)) (col.2.2.symm.trans eq),?_,?_⟩
    · intro eq
      exact e.property (cells.injective (col.1.symm.trans (eq.trans col.2.1)))
    · change mem (l.cells+2*l.cell mem k.val side) = l.team
      rw [teamID t]
      cases side with
      | false =>
        rw [col.1]
        exact (cellOwner t _).trans (congrArg number (congrArg (fun p => endOwner i team false p) labelEq).symm)
      | true =>
        rw [col.2.1]
        exact (cellOwner t _).trans (congrArg number (congrArg (fun p => endOwner i team true p) labelEq).symm)
  have inRange : k.val < l.count := (data t).count.symm ▸ k.isLt
  have within : j.val < l.width mem k.val := by rw [col.2.2]; exact j.isLt
  rw [l.prefix_owned_bit (separate t) inRange le_rfl own within]
  rw [(data t).source_eq (rows t) (img t) cap e j side]
  exact banks.read q.1.1 q.1.2 q.2 side

/-- The actual successful control run preserves each word copied into the supplied
block wherever the two directory outputs and both per-owned-cell tables are disjoint. -/
theorem read_host_after_controls {p : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r z : Bank w}
    {mem mz : Memory w} {es : List (TeamRAM.Event w)} (H : Inputs)
    (ready : Ready H (p 0).val (readings mem) w) (run : Runs p mac code r mem es z mz)
    (addr : ℕ) (ranges : addr < H.bundles.ranges ∨ H.bundles.ranges+2*H.bundles.cells ≤ addr)
    (bundle : addr < H.bundles.output ∨ H.bundles.output+6*Packing.BundleDirectory.«prefix» H.groups H.bundles.cells ≤ addr)
    (ctrl : ¬ H.control.outputs addr) : readings mz addr = hostImage (p 0).val (readings mem) addr := by
  have im := ((FiniteEvaluator.OpenSuffix.run H ready).sound run).2
  change readings mz = H.image (p 0).val (readings mem) at im
  rw [im,Inputs.image,CellControlRows.Layout.published,Function.update_of_ne (fun eq => ctrl (.inr (.inr eq))),
    CellControlRows.image_outside H.control _ le_rfl ctrl,Inputs.bundleImage,H.bundles.image_outside _ _ _ _ ranges bundle]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentHostWords.lean
section

/-! # End-bank reads at the canonical supplied addresses of each native host owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM
open private ordinal_val from OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber

variable {D C m n M dim d blocks b h K s W : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (il : NativeIntervals.Layout)
    (ord : N.CrossingEdge cell ≃ Fin M) (row : Fin M ↪o Fin il.count)
    (label : Fin C → Label (dim+1) d) (axis : Fin (dim+1)) (group : Fin d → Team) (num : Team ↪ ℕ)
    (pub : Team → Arg → Word W) (initial : Team → Memory W) (origin stride : ℕ)

/-- The native chooser, bin scan, cell owner and actual host cable rows used
by the source readback. There are no assumptions on the values at the written
crossing-word destinations. -/
structure HostTables (before scan : Team → ℕ → ℕ) (hz : d^(dim+1)=il.alphabet) : Prop where
  resident : ∀ t, ResidentRows (hostLayout pub initial t) il (before t) (scan t) (readings (initial t)) dim d blocks b h K s
  physical : ∀ t, PhysicalRows N cell il (before t) ord row Fin.valEmbedding label (productCode dim d il.alphabet hz)
  image : ∀ t, il.Image (before t) il.count (scan t)
  teamID : ∀ t, (hostLayout pub initial t).team = num t
  cellOwner : ∀ t c, readings (initial t) ((hostLayout pub initial t).cells+2*c.val) = num (group (label c axis))
  cables : ∀ t, CableRows N cell edgeID portID (hostLayout pub initial t) (readings (initial t))
  rowID : ∀ e, (row (ord e)).val = (edgeID e.val).val
  bases : ∀ t (c : Fin C), readings (initial t) ((hostLayout pub initial t).cells+2*c.val+1) = origin+c.val*stride
  room : ∀ c, suppliedSize N cell c ≤ stride

variable {before scan : Team → ℕ → ℕ} {hz : d^(dim+1)=il.alphabet}
    (tab : HostTables (blocks := blocks) (b := b) (h := h) (K := K) (s := s)
      N cell edgeID portID il ord row label axis group num pub initial origin stride before scan hz)
    {single : SingleSlot dim d blocks (h*b) → Bool} {ends : Packet dim d blocks → Ends dim → Fin (h*b) → Bool}
    (banks : EndBanks axis group (fun t => (hostLayout pub initial t).packets) (fun t => (hostLayout pub initial t).singles)
      (fun t => readings (initial t)) single ends K s)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ blocks*(h*b))

/-- The per-cell natural-word memory after the native owner has scattered its
packet and singleton bits, before writing the compact bundle and control rows. -/
def hostWords (c : Fin C) : ℕ → ℕ :=
  let t := group (label c axis)
  let l := hostLayout pub initial t
  l.prefix (readings (initial t)) l.count

include tab banks in
/-- The actual owner's host image contains the selected `readEnd` of the physical
packet assignment at the correct directed supplied-word address. -/
theorem host_crossing_word (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let c := endpointCell N cell side e
    let slot := packedSlotEmbedding N cell ord label blocks (h*b) cap ⟨e,j⟩
    hostWords label axis group pub initial c (origin+c.val*stride+endpointRow N cell edgeID portID side e+j.val) =
      (readEnd single ends side slot).toNat := by
  intro c slot
  let t := group (label c axis)
  have owners : endOwner axis group side slot.1 = t := by
    have pair := (packedSlot_address N cell ord label blocks (h*b) cap e j).1
    change slot.1 = _ at pair
    unfold endOwner
    rw [pair]
    cases side <;> rfl
  let l := hostLayout pub initial t
  let u : Boundary N cell c := ⟨e,by cases side; exact Or.inl rfl; exact Or.inr rfl⟩
  have h := crossing_after_host (pub := pub) (initial := initial) (number := num) (cells := Fin.valEmbedding)
    cap e j side tab.resident tab.physical tab.image tab.teamID tab.cellOwner
    (fun t => separate_destinations (tab.cables t) origin stride (tab.bases t) tab.room) banks
  dsimp only at h
  change (hostLayout pub initial (endOwner axis group side slot.1)).prefix
    (readings (initial (endOwner axis group side slot.1))) (hostLayout pub initial (endOwner axis group side slot.1)).count
    ((hostLayout pub initial (endOwner axis group side slot.1)).dest (readings (initial (endOwner axis group side slot.1)))
      (row (ord e)).val side+j.val) = _ at h
  rw [owners] at h
  have dest := chosen_dest_lane (tab.cables t) ord row tab.rowID c u side rfl j
  rw [tab.bases t c] at dest
  have idx := ordinal_val N cell edgeID portID c (.inl u) j
  change (suppliedOrdinal N cell c edgeID portID (.inl u) j).val =
    endpointRow N cell edgeID portID side e+j.val at idx
  rw [idx,←Nat.add_assoc] at dest
  change l.prefix (readings (initial t)) l.count (l.dest (readings (initial t)) (row (ord e)).val side+j.val) = _ at h
  change l.prefix (readings (initial t)) l.count _ = _
  rw [←dest]
  exact h

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOwnedWriterCellWord.lean
section

/-! # The descriptor writer and the later owned interpreter read the same host cell word -/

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

open Crossing Packing.RoutingOutputs BorderVNP.Cube.NativeIntervals Cube.HostScatter
open Diagonal.ExternalSew.Fragments
open scoped Classical

/-- Every bank owner read while emitting the seven-word directory is the corresponding
number at the later owned return. The sender and receiver use their actual frame
arguments, including the physical pointer in word 72. -/
theorem SharedWriters.data_owner_after_owned (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {width : ℕ} {r s : Bank w} {m last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros r m es s last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (pointer : (hostLayout F.pub F.output u).cells=ar.hostDirectory) (c : Fin ar.cells) :
    readings W.dataInput ((DataWriter.layout (readings (H u).pub) (readings W.dataInput)).owners+2*c.val)=
      readings (F.output u) ((hostLayout F.pub F.output u).cells+2*c.val) := by
  let frame := readings (H u).pub 0
  have hframe : readings (F.pub u) 0=frame := congrFun (congrArg readings (handoff.pub u)) 0
  have low := (handoff.room u).primary
  change frame+112≤ar.header.header at low
  obtain ⟨hw,labels,weights,ownersBefore,pairs,banks,_,_⟩ := ar.writer_order
  have keep := writer.owned_data_input_static symbols handoff receipt u W ready records source
  have at72 := keep (frame+72) (by omega) (.inl (by omega)) (by change frame+72≠frame+13; omega)
    (by change frame+72≠frame+46; omega)
  have host : readings (F.output u) (frame+72)=ar.hostDirectory := by
    rw [← hframe]; exact pointer
  have origin : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).owners=ar.hostDirectory :=
    at72.symm.trans host
  rw [origin,pointer]
  have bound := c.isLt
  exact (keep _ (by omega) (.inr (by omega)) (by change _≠frame+13; omega)
    (by change _≠frame+46; omega)).symm

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentCommonRows.lean
section

/-! # The common physical rank of a crossing edge in every native team's scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

/-- Every increasing enumeration of the same physical addresses gives the
same dense rank to each occupied edge, including the empty rectangle. -/
theorem ordered_rows_unique {E : Type*} {M K : ℕ} (o p : E ≃ Fin M) (r s : Fin M ↪o Fin K)
    (atEdge : ∀ e, r (o e) = s (p e)) : o = p ∧ r = s := by
  let f := o.symm.trans p
  have atRank (i : Fin M) : r i = s (f i) := by simpa [f] using atEdge (o.symm i)
  have mono : StrictMono f := fun i j h => s.lt_iff_lt.mp ((atRank i).symm ▸ (atRank j).symm ▸ r.strictMono h)
  have same := mono.eq_id
  constructor
  · apply Equiv.ext
    intro e
    have hit := congrFun same (o e)
    simpa [f] using hit.symm
  · apply RelEmbedding.ext
    intro i
    simpa only [congrFun same i, id_eq] using atRank i

/-- Use one chosen increasing physical numbering in all team-specific native
host readbacks, preserving every team's individual intermediate memory. -/
theorem common_ordered_rows {E Team : Type*} [Fintype E] {K : ℕ} (addr : E ↪ Fin K)
    (check : Team → (E ≃ Fin (Fintype.card E)) → (Fin (Fintype.card E) ↪o Fin K) → Prop)
    (found : ∀ t, ∃ o r, (∀ e, r (o e) = addr e) ∧ check t o r) :
    ∃ o r, (∀ e, r (o e) = addr e) ∧ ∀ t, check t o r := by
  obtain ⟨o,r,hr⟩ := exists_ordered_rows addr
  refine ⟨o,r,hr,?_⟩
  intro t
  obtain ⟨p,s,hs,checked⟩ := found t
  obtain ⟨rfl,rfl⟩ := ordered_rows_unique o p r s fun e => (hr e).trans (hs e).symm
  exact checked

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentWidthAgreement.lean
section

/-! # The same native pair-width column at every original team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Crossing Physical
open private pairCode_eq from OAI.Computability.BorderVNP.DiagonalTallyCountChecked

/-- Each numeric word of the full native width rectangle is the address
of a true pair of product labels, including the zero-width bins. -/
theorem product_pair_exists {dim d z k : ℕ} (hz : d^(dim+1)=z) (hk : k<z^2) :
    ∃ u, pairCode (productCode dim d z hz) u = k := by
  let key : Fin (z*z) := ⟨k,by rwa [←pow_two]⟩
  let p : Fin z × Fin z := finProdFinEquiv.symm key
  let code : Label (dim+1) d ≃ Fin z := finFunctionFinEquiv.trans (finCongr hz)
  refine ⟨(code.symm p.1, code.symm p.2),?_⟩
  rw [pairCode_eq]
  change (finProdFinEquiv (code (code.symm p.1),code (code.symm p.2))).val = k
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply key)

/-- Two native scans with the same physical edge ranks and labels agree
throughout the complete numeric width array, even when their intermediate
memories and sparse row directories differ. -/
theorem PhysicalRows.same_widths {D M dim d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {l : Layout} {ord : N.CrossingEdge cell ≃ Fin M}
    {r s : Fin M ↪o Fin l.count} {ca cb : Cell ↪ ℕ} {label : Cell → Label (dim+1) d}
    {hz : d^(dim+1)=l.alphabet} {before before' after after' : ℕ → ℕ}
    (a : PhysicalRows N cell l before ord r ca label (productCode dim d l.alphabet hz))
    (b : PhysicalRows N cell l before' ord s cb label (productCode dim d l.alphabet hz))
    (im : l.Image before l.count after) (im' : l.Image before' l.count after')
    (k : ℕ) (hk : k<l.alphabet^2) : after (l.widths+k) = after' (l.widths+k) := by
  obtain ⟨u,rfl⟩ := product_pair_exists hz hk
  exact (a.image_load im u).trans (b.image_load im' u).symm

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOwnedOpen.lean
section

/-! # Opening inputs on a genuine returned host memory

The host reads the initial geometry and the two physical directory columns
through the observed native history. These true words and the actual padded
source embedding suffice for the fixed host program and its concrete output
intervals. Together with the earlier geometry's marked bundle certificate
and signed controls this gives the full four-stage opening precondition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical NativeIntervals HostAddress
open RoutingISA RoutingISA.Evaluator Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs VPVNP.MotifBase

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ) (w : ℕ)
local_atom "H" => HostScatter.Layout.fromFrame frame mem

/-- Verified numerical state of the host program and the genuine receiving-cell bounds. -/
structure HostReady : Prop where
  fits : (H).Fits w mem
  pointer : mem (frame+72)=a.hostDirectory
  banks : ∀ c<a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride
  ends : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
    (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride

variable {D v n d k geometryBits J A origin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin v) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
variable (F : Fields v a.cables n a.cells d k geometryBits σ) {x : σ → Bool} {old : Fin J → Fin v} {ports : Fin A → Fin n}
variable {il : NativeIntervals.Layout} {previous dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin a.cells → Label (a.n+1) a.header.d} {hz : a.header.d^(a.n+1)=il.alphabet}
variable (data : HostScatter.ResidentRows (HostScatter.Layout.fromFrame frame mem) il previous dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode a.n a.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows interval cap in
/-- On the genuine distributed return, the geometry certificate is used at the
preceding profile's memory. The host-bank words are obtained from the observed
cell writer, and the real routing table's source and ordinal bounds come from
the packed slot embedding of the original crossing edge. -/
theorem host_ready_of_retention {initial written : ℕ → ℕ} (keep : HostRetention a frame initial written mem)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J initial) (image : Image F old ports x origin geometry)
    (previousGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → initial z=geometry z)
    (start : frame+112 ≤ origin) (before : origin+5*a.cables ≤ a.header.header)
    (words : HostWords a frame mem) (packet : (H).packets=a.header.packetBase) (single : (H).singles=a.singleBank)
    (radix : 0<a.header.d) (width : 0<a.h*a.b) (room : a.stop < 2^w)
    {controls teams : ℕ} (axis : Fin (a.n+1)) {profile : ℕ → ℕ}
    (entry : NativeEntry a frame controls axis teams profile initial written) : HostReady a frame mem w := by
  obtain ⟨scheduled,_,directory⟩ := entry.image
  have readGeo (z : ℕ) (lo : origin ≤ z) (hi : z < origin+5*a.cables) : mem z=geometry z :=
    (keep.geometry start z lo (hi.trans_le before)).trans (previousGeo z lo hi)
  have hdr := keep.header header
  have ends := host_ends_geometry a frame mem N cell aux siteID edgeID portID F rep codes fieldRoom supplyRoom hdr image readGeo
  have fit := host_fits_of_publication a frame mem N cell aux siteID edgeID portID F data rows interval cap rep codes
    fieldRoom supplyRoom hdr image readGeo before words packet single radix width room axis directory keep.banks
  exact ⟨fit,words.cells,fun c hc => by rw [Nat.mul_comm 2 c,keep.banks c hc]; exact (directory.hostRows c hc).2,ends⟩

end FiniteEvaluator.CubeAllocation

namespace RoutingISA.SignedTaskArena

open Packing BottomReports BorderVNP.Cube FiniteEvaluator

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
local_atom "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- The host's actual readback and the signed profile's input fields yield the
two complete preconditions for both directions of the physical opening suffix. -/
theorem Layout.owned_open_ready {initial written mem : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention t.cube frame initial written mem)
    (host : CubeAllocation.HostReady t.cube frame mem w)
    (fields : t.OpenFields team frame offsets control live ports bundles initial)
    (controls : ∀ i : Fin 37, initial (control+i.val)=t.controls i.val)
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec room.markers owner header initial t.p.bundlePayload)
    (first : frame+112 ≤ control) (payload : control ≤ t.p.bundlePayload)
    (padding : Padding.HeaderFits w frame mem) (padFit : (Padding.Layout.fromFrame frame mem).Fits w mem) :
    OpenSuffix.Ready (H) frame mem w ∧ OpenSuffix.Placement (H) t.cube t.before frame mem := by
  have dest := CubeAllocation.host_dest t.cube frame mem host.pointer host.banks host.ends
  exact ⟨t.ready_of_resident owner header fields controls room bank sort keep.open_frame (keep.geometry first)
    payload padding padFit host.fits (fun i hi side own => (dest i hi side own).1),
    host.pointer,host.banks,host.ends,rfl,rfl,rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedControlWordRoom.lean
section

/-! # Word bounds for all controls of the installed signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.SignedTaskArena

open DiagonalTallyAllocation

/-- The two starts and the two strides printed by the typed task builder fit
in the area below the post-task buffers whenever a receiving cell exists. -/
private theorem taskWindowBounds (t : Layout) (cells : 0 < t.cube.cells) :
    let a := t.tasks 0 0 0 0
    a.scratch ≤ t.after.start ∧ a.bursts ≤ t.after.start ∧
      a.scratchStride ≤ t.after.start ∧ a.burstStride ≤ t.after.start := by
  have scratch := Nat.le_mul_of_pos_right t.p.scratchStride cells
  have burst := Nat.le_mul_of_pos_right t.p.burstStride cells
  dsimp only [Layout.tasks,TypedTaskBuilder.Layout.windows,Layout.after,TypedTaskBuilder.Layout.windowsEnd]
  omega

/-- The physical end of the residue reader covers even unused post-task buffers. -/
private theorem postRoom (t : Layout) (w u v k : ℕ) : t.after.localBase ≤ t.endAddress w u v k := by
  dsimp only [Layout.endAddress,Layout.entry,DiagonalResidueRAM.gateBase,Layout.valuation,Layout.tallyBits]
  omega

/-- The cell bank and its actual per-cell stride both lie below the reserved
report and typed-task regions. -/
private theorem bankBounds (t : Layout) (cells : 0 < t.cube.cells) :
    t.cube.cellBank ≤ t.before.start ∧ t.cube.cellStride ≤ t.before.start := by
  have stop : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have hi := stop.trans t.constants_le_before
  change t.cube.cellBank+t.cube.cells*t.cube.cellStride ≤ t.before.start at hi
  have h := Nat.le_mul_of_pos_left t.cube.cellStride cells
  omega

/-- All 37 published control words fit the physical machine word. Addresses of
the task, report and fragment banks, and the strides they reserve, are bounded
by the installed reader endpoint. Only the external sort and scanner scalars
require their own width bounds. -/
theorem Layout.controls_word_of_scalars (t : Layout) {w u v k : ℕ}
    (endFits : t.endAddress w u v k < 2^w) (cells : 0 < t.cube.cells)
    (reportCells : 0 < t.p.report.cells) (count : t.p.report.countWidth ≤ w)
    (sorted : t.p.sorted < 2^w) (padded : t.p.padded < 2^w) (stops : t.p.stops < 2^w)
    (payload : t.p.bundlePayload < 2^w) (inverse : t.p.bundleInverse < 2^w)
    (gap : t.p.privateGap < 2^w) (site : t.p.siteWidth < 2^w) (body : t.p.bodyCap < 2^w)
    (i : Fin 37) : t.controls i.val < 2^w := by
  have pre := (t.before_limit_le_endAddress w u v k).trans_lt endFits
  have post := (postRoom t w u v k).trans_lt endFits
  have preStart : t.before.start < 2^w := by
    rw [t.before.footprint] at pre
    omega
  have postStart : t.after.start < 2^w := by
    rw [AfterTasks.localBase,t.after.footprint] at post
    omega
  obtain ⟨scratch,bursts,scratchStride,burstStride⟩ := taskWindowBounds t cells
  obtain ⟨bank,stride⟩ := bankBounds t cells
  unfold Layout.controls
  apply t.fragments.controls_fit _ preStart cells _ i.val i.isLt
  apply t.after.controls_fit reportCells count site body post
  apply t.before.controls_fit t.after rfl reportCells pre post
  intro j _
  split
  all_goals first
    | assumption
    | exact scratch.trans_lt postStart
    | exact bursts.trans_lt postStart
    | exact scratchStride.trans_lt postStart
    | exact burstStride.trans_lt postStart
    | exact bank.trans_lt preStart
    | exact stride.trans_lt preStart
    | exact Nat.two_pow_pos w

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
