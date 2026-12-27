-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeScatterPaddingBanksOutside
import OAI.Computability.BorderVNP.CubeTeamRowCoverage
import OAI.Computability.BorderVNP.RoutingISATableProof
import OAI.Computability.BorderVNP.CubeTeamRawDeclaration
import OAI.Computability.BorderVNP.CubeISALocalRowCleared
import OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout
import OAI.Computability.BorderVNP.CubeScatterSharedStreams
import OAI.Computability.BorderVNP.CubeISAPacketTally

-- OAI/Computability/BorderVNP/CubeScatterPaddingBanksSide.lean
section

/-! # Actual strict-side return words below the vertex-directory append cursor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages
open VPVNP.BurstRAM Tally
open private singleAddr_range from OAI.Computability.BorderVNP.CubeScatterPaddingBanksOutside

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- Primary and secondary addresses supplied to the actual strict-side return. -/
def Data.side (power header out : ℕ) : SideData n d blocks b h :=
  ⟨power,header,A.singleBase,out,A.value⟩

private theorem packet_end_le (p : Packet n d blocks) : A.packetAddr p + bankWidth n b h K s ≤
    A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s := by
  let pair := p.1.1 A.axis
  let t := (packetRowEquiv A.axis pair).symm ⟨p,rfl⟩
  have he : (packetRowEquiv A.axis pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have idx := trialPacketIndex_lt A.axis pair t.val
  rw [trialPacketIndex_eq A.axis pair t,he] at idx
  have cap := Nat.mul_le_mul_right (bankWidth n b h K s) idx
  rw [Nat.succ_mul] at cap
  change A.packetBase+packetIndex p*bankWidth n b h K s+bankWidth n b h K s ≤ _
  omega

/-- A disjoint whole-bank allocation gives the separation used by all folded row proofs. -/
theorem Data.separate_of_allocated (cap : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase) :
    A.Separate := fun p => Or.inl ((packet_end_le A p).trans cap)

/-- All physical input words lie below the genuine append cursor. -/
theorem Data.bankWord_lt {out : ℕ}
    (pack : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase)
    (singles : A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ out) (a : ℕ) (word : A.BankWord a) : a < out := by
  rcases word with ⟨q,rfl⟩ | ⟨p,j,rfl⟩
  · exact (singleAddr_range A q).2.trans_le singles
  · exact (Nat.add_lt_add_left j.isLt _).trans_le ((packet_end_le A p).trans
      (pack.trans ((Nat.le_add_right _ _).trans singles)))

/-- The memory of an actual native strict-side return agrees on every reserved bank
word with its genuine packet and two consecutive singleton scatter updates. -/
theorem Data.strictSide_words {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}
    (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power header out) pub src r m)
    (result : SideResult (A.packet pair high sel cross) (A.side power header out) src r m t mt) :
    ∀ a, A.BankWord a → mt a = A.strictMem pair high sel cross m a := by
  intro a ha
  have below := A.bankWord_lt ready.packetsBeforeSingletons ready.singletonsBeforeDirectory a ha
  have keep := (OwnedVertex.rowImage_frame (blocks := blocks) A.axis pair high A.packetBase
    (bankWidth n b h K s) (selectorWidth n K h) out (readings (A.strictMem pair high sel cross m))
    (packetTrials n d blocks)).2 a below
  exact Fin.ext ((congrFun result.image a).trans keep)

/-- The real positive strict-row trace gives the reserved words, including when a
single team will execute the opposing side later in the ordered scan. -/
theorem Data.strictSide_run_words (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power header out) pub src r m) :
    let D := A.packet pair high sel cross
    let S := A.side power header out
    Owned.TraceRun pub mac (strictSide n b h K s) r m (Owned.rowChoices packetTrialValid D.choices) (sideCost D S)
      (fun t mt => SideResult D S src r m t mt ∧ ∀ a, A.BankWord a → mt a = A.strictMem pair high sel cross m a) := by
  intro D S
  apply (strictSide_run D S pub mac src r m ready).mono le_rfl
  intro t mt result
  exact ⟨result,A.strictSide_words pair high sel cross power header out ready result⟩

/-- The diagonal program's returned memory is exactly the one-family scatter image,
with the original selector cursor and the true updated crossing cursor. -/
theorem Data.diagonalSide_run_words (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (src : Set ℕ) (r : Bank w) (m : Memory w) (g : Fin d) (sel cross power header : ℕ)
    (entry : Entry A.axis g g r) (rs : r 36 = DiagonalResidueRAM.word w sel)
    (rc : r 37 = DiagonalResidueRAM.word w cross)
    (loaded : (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout).Loaded n (readings pub) (readings m))
    (fit : (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout).Fits w n (readings pub 0))
    (prepared : (A.single g g sel cross).PreparedRow src m)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (base : readings m ((pub 0).val+88) = A.singleBase)
    (room : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.singleBase) :
    let D := A.single g g sel cross
    Owned.TraceRun pub mac (diagonalSide n) r m (Owned.rowChoices D.selected D.localBits) (singleStageCost D)
      (fun t mt => Keeps r t ∧ t 36 = DiagonalResidueRAM.word w sel ∧
        t 37 = DiagonalResidueRAM.word w (D.before m (singlePairTrials n d)).1 ∧ mt = A.rowMem g g sel cross m) := by
  intro D
  let layout : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,header,A.packetBase⟩
  have run := singleStage_run pub mac layout D src r m entry rs rc loaded fit prepared frameZ frameBank
    zAt base room.frameFit room.keys room.allocation
  simpa only [Data.rowMem,dite_eq_right (lt_irrefl g),diagonalSide,singleStageCost,layout,D,Data.single] using run

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRowAllocation.lean
section

/-! # Address bounds shared by all owned views of the native team loop

The primary and secondary headers precede the packet array. The power
table and ordered shared buffers may also follow the whole vertex directory.
Every store to a packet or singleton is separated from those actual sources.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally
open Padding.Banks
open OAI.Computability.BorderVNP.Cube.Padding.Banks (packet_end_le)

variable {w n d blocks b h K s : ℕ} (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout)

/-- The primary/secondary headers, alphabet powers, and actual ordered endpoint views. -/
def source (power n : ℕ) : Set ℕ :=
  (Set.Ico (l.header+13+l.d*l.d*(n+1)) (l.header+13+2*(l.d*l.d*(n+1))+(n+1)) ∪
    Set.Ico l.ownerBase (l.ownerBase+l.d)) ∪ (
  Set.Ico l.frame (l.frame+112) ∪ Set.Ico l.header (l.header+13) ∪
    Set.Ico power (power+n+1) ∪ Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)))

/-- Common header and address arithmetic used for either directed role of a symbol pair. -/
def rowLayout (power : ℕ) : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,l.header,A.packetBase⟩

/-- Allocation of the true physical data and all immutable inputs. Each
condition refers to one complete contiguous range, independent of any row. -/
structure Allocation (power vertexBase stop w : ℕ) : Prop where
  /-- Numeric conditions for reading the frame and iterating the local packet counters. -/
  packets : PacketRoom (rowLayout A l power) w n b h K s l.frame
  /-- The product-label key and whole singleton reservation fit in one word. -/
  singles : SingleRoom w n d (blocks*(h*b)) l.frame A.singleBase
  /-- The singleton array follows every packet rectangle. -/
  orderPackets : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase
  /-- Vertex records follow every ordered singleton. -/
  orderSingles : A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ vertexBase
  /-- The directory sentinel is an actual machine word. -/
  endFit : stop < 2^w
  /-- The whole primary frame precedes the packet reservation. -/
  frame : l.frame+112 ≤ A.packetBase
  /-- All secondary header words precede the packet reservation. -/
  header : l.header+13 ≤ A.packetBase
  /-- Both dense declaration tables and all public totals precede the packet bank. -/
  declaration : l.header+13+2*(l.d*l.d*(n+1))+(n+1) ≤ A.packetBase
  /-- The greedy group owner array lies outside all scatter and directory writes. -/
  owners : l.ownerBase+l.d ≤ A.packetBase ∨ stop ≤ l.ownerBase
  /-- The powers lie outside the complete scatter and directory interval. -/
  powers : power+n+1 ≤ A.packetBase ∨ stop ≤ power
  /-- All ordered endpoint views lie outside the complete scatter and directory interval. -/
  views : l.viewBase+l.stride*(l.d*l.d) ≤ A.packetBase ∨ stop ≤ l.viewBase

variable {A l} {power vertexBase stop : ℕ}

/-- The setup code reads the actual header words and powers from this source. -/
theorem frame_protected : Protected (rowLayout A l power) n l.frame (source l power n) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro j hj
    have upper : j < 112 := by simp at hj; omega
    exact Or.inr (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left upper _⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (by decide : 7 < 13) _⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (by decide : 8 < 13) _⟩)))
  · intro j hj
    exact Or.inr (Or.inl (Or.inr ⟨Nat.le_add_right ..,by change power+j < power+n+1; omega⟩))

/-- Every primary frame word is in the preserved source. -/
theorem primary {j : ℕ} (hj : j < 112) : l.frame+j ∈ source l power n :=
  Or.inr (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))

/-- Each source address lies entirely before the packet array or beyond
the global vertex-directory sentinel, independently of the current side. -/
theorem Allocation.outside (a : Allocation A l power vertexBase stop w) {j : ℕ}
    (hj : j ∈ source l power n) : j < A.packetBase ∨ stop ≤ j := by
  rcases hj with (decl | owner) | (((frame | header) | powers) | views)
  · exact Or.inl (decl.2.trans_le a.declaration)
  · exact a.owners.elim (fun low => Or.inl (owner.2.trans_le low)) (fun hi => Or.inr (hi.trans owner.1))
  · exact Or.inl (frame.2.trans_le a.frame)
  · exact Or.inl (header.2.trans_le a.header)
  · exact a.powers.elim (fun low => Or.inl (powers.2.trans_le low)) (fun hi => Or.inr (hi.trans powers.1))
  · exact a.views.elim (fun low => Or.inl (views.2.trans_le low)) (fun hi => Or.inr (hi.trans views.1))

/-- Every physical packet write in every selected row is in its actual
allocated rectangle, outside all immutable sources. -/
theorem Allocation.packetDest (a : Allocation A l power vertexBase stop w) (space : vertexBase ≤ stop)
    (p : Packet n d blocks) {j : ℕ} (hj : j < bankWidth n b h K s) :
    A.packetAddr p+j ∉ source l power n ∧ A.packetAddr p+j < 2^w := by
  have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
  have hi := (Nat.add_lt_add_left hj (A.packetAddr p)).trans_le ((packet_end_le A p).trans a.orderPackets)
  have lim := (Nat.le_add_right _ _).trans (a.orderSingles.trans space)
  exact ⟨fun inside => (a.outside inside).elim (by omega) (by omega),(hi.trans_le lim).trans a.endFit⟩

/-- Every ordered label pair has a represented destination interval disjoint
from the immutable inputs, including pairs outside the selected direction. -/
theorem Allocation.singleDest (a : Allocation A l power vertexBase stop w) (space : vertexBase ≤ stop)
    (u v : Label (n+1) d) {j : ℕ} (hj : j < blocks*(h*b)) :
    let addr := singleBase A.singleBase (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
    addr ∉ source l power n ∧ addr < 2^w := by
  intro addr
  let k := (finFunctionFinEquiv u).val*d^(n+1)+(finFunctionFinEquiv v).val
  have hk : k < d^(n+1)*d^(n+1) := by
    have hi := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
    change (finFunctionFinEquiv v).val+d^(n+1)*(finFunctionFinEquiv u).val < _ at hi
    simpa only [k,Nat.mul_comm,Nat.add_comm] using hi
  have step := Nat.mul_le_mul_right (blocks*(h*b)) hk
  rw [Nat.succ_mul] at step
  change A.singleBase+k*(blocks*(h*b))+j ∉ _ ∧ A.singleBase+k*(blocks*(h*b))+j < _
  have room := a.orderSingles.trans space
  have lower := (Nat.le_add_right ..).trans a.orderPackets
  exact ⟨fun inside => (a.outside inside).elim (by omega) (by omega),by have := a.endFit; omega⟩

/-- Shared input words remain resident when the source is enlarged to include
the header and power-table fields of the current team. -/
theorem resident_views {m : Memory w} {ptr : ℕ} {xs : List Bool}
    (read : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m ptr xs) :
    Resident (source l power n) m ptr xs :=
  ⟨read.bits,fun j hj => ⟨Or.inr (Or.inr (read.addresses j hj).1),(read.addresses j hj).2⟩⟩

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedPreparedView.lean
section

/-! # Deriving a native side's inputs from the actual outer row preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally DiagonalResidueRAM
open Padding.Banks

variable {w n d blocks b h K s : ℕ}

/-- Linear index of the directed view, with the owner's local group first. -/
def key (v : Fin d × Fin d) : ℕ := (finProdFinEquiv v).val

/-- The side of a strict row selected by the outer native cursor. -/
def oriented (p : Symbols d) (high : Bool) : Fin d × Fin d :=
  if high then p.val.swap else p.val

/-- Division and remainder recover both actual endpoint symbols of the native key. -/
theorem key_digits (v : Fin d × Fin d) : key v/d = v.1.val ∧ key v%d = v.2.val :=
  ⟨congrArg (fun p : Fin d × Fin d => p.1.val) (finProdFinEquiv.symm_apply_apply v),
    congrArg (fun p : Fin d × Fin d => p.2.val) (finProdFinEquiv.symm_apply_apply v)⟩

/-- Initial scalar frame image after the header, power table and declared coordinate
have been installed. The delivered row streams enter separately from the returned receiver. -/
structure Seed (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout) (power : ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- Actual primary frame base. -/
  frame : readings pub 0 = l.frame
  /-- Number of public symbols. -/
  alphabet : l.d = d
  /-- Decoded grouping coordinate. -/
  axis : l.axis = A.axis.val
  /-- Exact installed selector prefix for a strict pair. -/
  selectorCount : l.selectors = 2*blocks*(d.choose 2)^n*VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  /-- True primary, secondary and power-table inputs. -/
  loaded : (rowLayout A l power).Loaded n (readings pub) (readings m)
  /-- The number of product-label codes in the real frame. -/
  labels : readings m (l.frame+56) = d^(n+1)
  /-- Absolute singleton bank pointer in the real frame. -/
  singles : readings m (l.frame+88) = A.singleBase

variable {A : Data n d blocks b h K s} {l : TeamRowPrepare.Layout} {power vertexBase stop : ℕ}
variable {pub : Arg → Word w} {original m : Memory w}

private theorem pointer {v : Word w} {k : ℕ} (eqn : v.val = k) : v = word w k :=
  Fin.ext (eqn.trans (word_val _ _ (eqn ▸ v.isLt)).symm)

/-- Transfer every loaded scalar and power across previous physical row updates. -/
theorem Seed.transfer (seed : Seed A l power pub original) (same : ∀ j ∈ source l power n, m j = original j) :
    Seed A l power pub m := by
  have fr : (pub 0).val = l.frame := seed.frame
  have hprotected : Protected (rowLayout A l power) n (pub 0).val (source l power n) := fr ▸ frame_protected
  exact ⟨seed.frame,seed.alphabet,seed.axis,seed.selectorCount,hprotected.loaded seed.loaded same,
    (congrArg Fin.val (same _ (primary (by decide)))).trans seed.labels,
    (congrArg Fin.val (same _ (primary (by decide)))).trans seed.singles⟩

/-- The native quotient, remainder, sorted symbols and owner bit are exactly the
strict row's expected calling convention, on both incident views. -/
theorem strict_entry (seed : Seed A l power pub original) (p : Symbols d) (high : Bool) (r : Bank w)
    (prepared : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m)) :
    Entry A.axis p.val.1 p.val.2 r ∧ readings r 3 = (if high then p.val.2 else p.val.1).val := by
  have left : key (oriented p high)/l.d = (oriented p high).1.val := by rw [seed.alphabet]; exact (key_digits _).1
  have right : key (oriented p high)%l.d = (oriented p high).2.val := by rw [seed.alphabet]; exact (key_digits _).2
  have lt : p.val.1.val < p.val.2.val := p.property
  refine ⟨⟨prepared.zero,prepared.one,prepared.axis.trans seed.axis,?_,?_⟩,?_⟩
  · apply prepared.smaller.trans
    rw [left,right]
    cases high <;> simp [oriented,Nat.min_eq_left lt.le,Nat.min_eq_right lt.le]
  · apply prepared.larger.trans
    rw [left,right]
    cases high <;> simp [oriented,Nat.max_eq_right lt.le,Nat.max_eq_left lt.le]
  · apply prepared.localGroup.trans
    rw [left]
    cases high <;> rfl

/-- For this actual directed view the crossing cursor follows its true selector prefix. -/
theorem strict_crossing (seed : Seed A l power pub original) (p : Symbols d) (high : Bool) :
    let q := key (oriented p high)
    l.crossing q = l.view q+(commonSelectors A.select A.axis p).length := by
  intro q
  have left : key (oriented p high)/l.d = (oriented p high).1.val := by rw [seed.alphabet]; exact (key_digits _).1
  have right : key (oriented p high)%l.d = (oriented p high).2.val := by rw [seed.alphabet]; exact (key_digits _).2
  have lt : p.val.1.val < p.val.2.val := p.property
  have ne : q/l.d ≠ q%l.d := by
    change key (oriented p high)/l.d ≠ key (oriented p high)%l.d
    rw [left,right]
    cases high <;> simpa [oriented] using (by first | exact lt.ne | exact lt.ne')
  rw [TeamRowPrepare.Layout.crossing,ite_eq_right ne,commonSelectors_length,strict_rowSelectorBits,seed.selectorCount]

/-- The true routed words from either directed endpoint and the actual outer
prepare return suffice for the full native strict-side execution. -/
theorem strict_ready (seed : Seed A l power pub original) (space : Allocation A l power vertexBase stop w)
    (p : Symbols d) (high : Bool) (r : Bank w) (out : ℕ) (output : readings r 7 = out)
    (before : vertexBase ≤ out) (room : out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ stop)
    (same : ∀ j ∈ source l power n, m j = original j)
    (prepared : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m))
    (sels : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original
      (l.view (key (oriented p high))) (commonSelectors A.select A.axis p))
    (crosses : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original
      (l.view (key (oriented p high))+(commonSelectors A.select A.axis p).length)
      (commonCrossings b A.axis p A.select A.supply (fun z => A.value z.1.val z.2))) :
    let q := key (oriented p high)
    SideReady (A.packet p high (l.view q) (l.crossing q)) (A.side power l.header out)
      pub (source l power n) r m := by
  intro q
  have current := seed.transfer same
  have lim := before.trans ((Nat.le_add_right _ _).trans room)
  obtain ⟨entry,group⟩ := strict_entry seed p high r prepared
  have hframe : (pub 0).val = l.frame := seed.frame
  refine ⟨entry,group,pointer prepared.selectorCursor,pointer prepared.crossingCursor,output,rfl,current.loaded,
    hframe ▸ space.packets,hframe ▸ space.singles,hframe ▸ frame_protected,hframe ▸ primary (by decide),hframe ▸ primary (by decide),
    hframe ▸ current.labels,hframe ▸ current.singles,(resident_views sels).congr same,?_,
    fun u _ j hj => space.packetDest lim u hj,fun u v j hj => space.singleDest lim u v hj,
    space.orderPackets,space.orderSingles.trans before,room.trans_lt space.endFit⟩
  change Resident (source l power n) m (l.crossing q) _
  rw [strict_crossing seed p high]
  exact (resident_views crosses).congr same

/-- All protected words remain usable after this strict side, whether they
precede the physical packet bank or follow the global directory. -/
theorem strict_source (space : Allocation A l power vertexBase stop w) (p : Symbols d) (high : Bool)
    {r t : Bank w} {mt : Memory w} (sel cross out : ℕ) (before : vertexBase ≤ out)
    (room : out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ stop)
    (post : SideResult (A.packet p high sel cross) (A.side power l.header out) (source l power n) r m t mt) :
    ∀ j ∈ source l power n, mt j = m j := by
  intro j hj
  rcases space.outside hj with low | high
  · have hpack := (Nat.le_add_right ..).trans space.orderPackets
    have hsing := (Nat.le_add_right ..).trans space.orderSingles
    exact post.source j hj (low.trans_le (hpack.trans (hsing.trans before)))
  · exact post.above j hj (room.trans high)

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedPreparedDiagonal.lean
section

/-! # Inputs of the actual diagonal team view

A diagonal role takes no shared bits. Every selected singleton value is a
private choice, stored in the real ordered label-pair rectangle. The outer
machine already supplied both identical symbols and both absolute cursors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally DiagonalResidueRAM
open Padding.Banks

variable {w n d blocks b h K s : ℕ} {A : Data n d blocks b h K s}
variable {l : TeamRowPrepare.Layout} {power vertexBase stop : ℕ} {pub : Arg → Word w} {original m : Memory w}

/-- Complete diagonal calling convention and prepared destinations from the actual outer prepare return. -/
structure DiagonalReady (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout) (power : ℕ)
    (g : Fin d) (pub : Arg → Word w) (r : Bank w) (m : Memory w) : Prop where
  /-- The grouping axis and both ordered endpoint registers. -/
  entry : Entry A.axis g g r
  /-- Actual cursor at the start of the diagonal's empty selector prefix. -/
  selector : r 36 = word w (l.view (key (g,g)))
  /-- Actual cursor at the start of the diagonal's empty crossing stream. -/
  crossing : r 37 = word w (l.crossing (key (g,g)))
  /-- Current header and alphabet powers. -/
  loaded : (rowLayout A l power).Loaded n (readings pub) (readings m)
  /-- Machine-word bounds of the common setup. -/
  fit : (rowLayout A l power).Fits w n (readings pub 0)
  /-- The genuine destination words and empty source prefix for every selected singleton. -/
  prepared : (A.single g g (l.view (key (g,g))) (l.crossing (key (g,g)))).PreparedRow (source l power n) m
  /-- Protected actual singleton frame operands. -/
  fields : (pub 0).val+56 ∈ source l power n ∧ (pub 0).val+88 ∈ source l power n
  /-- Product-label range read from the native frame. -/
  labels : readings m ((pub 0).val+56) = d^(n+1)
  /-- Absolute singleton destination base read from the native frame. -/
  bank : readings m ((pub 0).val+88) = A.singleBase
  /-- Fit of both the endpoint keys and their physical address intervals. -/
  room : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.singleBase

/-- A diagonal role is prepared by the same concrete header and allocation as a strict
role. No incoming payload or table of per-row preparation certificates is necessary. -/
theorem diagonal_ready (seed : Seed A l power pub original) (space : Allocation A l power vertexBase stop w)
    (g : Fin d) (r : Bank w) (room : vertexBase ≤ stop) (same : ∀ j ∈ source l power n, m j = original j)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m)) :
    DiagonalReady A l power g pub r m := by
  have current := seed.transfer same
  have fr : (pub 0).val = l.frame := seed.frame
  let q := key (g,g)
  let D := A.single g g (l.view q) (l.crossing q)
  have left : q/l.d = g.val := by rw [seed.alphabet]; exact (key_digits (g,g)).1
  have right : q%l.d = g.val := by rw [seed.alphabet]; exact (key_digits (g,g)).2
  have ready : D.PreparedRow (source l power n) m := by
    apply D.preparedRow_of_streams
    · change Resident (source l power n) m D.crossing (if g=g then [] else _)
      simp only [ite_true]
      exact Resident.nil ..
    · intro t _ j hj
      exact space.singleDest room (D.pair t).1 (D.pair t).2 hj
  have rs : (r 36).val = l.view q := prep.selectorCursor
  have rc : (r 37).val = l.crossing q := prep.crossingCursor
  refine ⟨⟨prep.zero,prep.one,prep.axis.trans seed.axis,?_,?_⟩,
    Fin.ext (rs.trans (word_val _ _ (rs ▸ (r 36).isLt)).symm),
    Fin.ext (rc.trans (word_val _ _ (rc ▸ (r 37).isLt)).symm),current.loaded,
    seed.frame ▸ space.packets.layout,ready,⟨fr ▸ primary (by decide),fr ▸ primary (by decide)⟩,
    fr ▸ current.labels,fr ▸ current.singles,fr ▸ space.singles⟩
  · apply prep.smaller.trans
    change min (q/l.d) (q%l.d) = _
    simp only [left,right,min_self]
  · apply prep.larger.trans
    change max (q/l.d) (q%l.d) = _
    simp only [left,right,max_self]

/-- The actual native diagonal role writes exactly its owned singleton words and retains all
protected frame, declared-row, owner and routed-view words for the next iteration. -/
theorem diagonal_scatter (g : Fin d) (r : Bank w) (mac : TeamOpcode.Macros w 8)
    (ready : DiagonalReady A l power g pub r m) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    Owned.TraceRun pub mac (diagonalSide n) r m (Owned.rowChoices D.selected D.localBits) (singleStageCost D)
      (fun t mt => Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w (D.before m (singlePairTrials n d)).1 ∧
        mt = (D.before m (singlePairTrials n d)).2 ∧ ∀ j ∈ source l power n, mt j = m j) := by
  intro q D
  have run := singleStage_run pub mac (rowLayout A l power) D (source l power n) r m ready.entry
    ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation
  apply run.mono le_rfl
  rintro t mt ⟨keep,rs,rc,hm⟩
  exact ⟨keep,rs,rc,hm,fun j hj => (congrFun hm j).trans (D.before_source m ready.prepared _ j hj)⟩

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingBanksPast.lean
section

/-! # Direct chronological bank invariant on the actual returned native memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical HostAddress TeamRows RoutingISA VPVNP.BurstRAM

variable {n blocks b h K s w : ℕ} {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)

/-- Every owned local view strictly before the native cursor is resident in this memory. -/
def Data.Past (owner : Fin l.d → ℕ) (q : ℕ) (m : Memory w) : Prop :=
  ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID →
    (finProdFinEquiv (x.row A.axis)).val < q → A.Holds m x

/-- Empty prefix, for any input memory. -/
theorem Data.past_zero (owner : Fin l.d → ℕ) (m : Memory w) : A.Past (l := l) owner 0 m :=
  fun _ _ h0 => (Nat.not_lt_zero _ h0).elim

/-- The actual returned memory of an owned row extends the invariant. Only the
bank-word readback of the just-executed role is used. Its scratch contents are arbitrary. -/
theorem Data.Past.step {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ}
    {m mt : Memory w} (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val m)
    (sel cross : ℕ) (sep : A.Separate) (hw : 0 < w)
    (words : ∀ a, A.BankWord a → mt a = A.rowMem (pairAt l.d q).1 (pairAt l.d q).2 sel cross m a) :
    A.Past (l := l) owner (q.val+1) mt := by
  intro x owned passed
  apply A.holds_of_words words
  by_cases eq : (finProdFinEquiv (x.row A.axis)).val = q.val
  · have atRow : pairAt l.d q = x.row A.axis := by
      change finProdFinEquiv.symm q = _
      rw [← Fin.ext eq,Equiv.symm_apply_apply]
    rw [atRow]
    exact A.row_hits sep hw sel cross m x
  · exact A.row_keeps sep hw _ _ sel cross m x (old x owned (by omega))

/-- A foreign row cannot be the designated row of any owned view; its actual skip
therefore advances the cursor without a memory change. -/
theorem Data.Past.skip {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {m : Memory w}
    (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val m) (foreign : owner (pairAt l.d q).1 ≠ l.teamID) :
    A.Past (l := l) owner (q.val+1) m := by
  intro x owned passed
  apply old x owned
  by_contra! h
  have eq : finProdFinEquiv (x.row A.axis) = q := Fin.ext (by omega)
  have atRow : pairAt l.d q = x.row A.axis := by change finProdFinEquiv.symm q = _; rw [← eq,Equiv.symm_apply_apply]
  exact foreign (atRow ▸ owned)

/-- At the final cursor, the actual memories carrying this invariant have all physical
endpoint words in the padding verifier's address convention. -/
theorem Data.endBanks_of_past {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (mem : Team → Memory w) (hw : 0 < w)
    (past : ∀ t, (A.atTeam pack singles t).Past (l := {l with teamID := number t})
      (number ∘ group) (l.d*l.d) (mem t)) :
    EndBanks A.axis group pack singles (fun t => readings (mem t)) (fun q => A.value q.1.val q.2) A.demand K s := by
  apply A.endBanks_of_views hw
  intro t x hit
  exact past t x (congrArg number hit) (finProdFinEquiv (x.row A.axis)).isLt

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterArenaWordBounds.lean
section

/-! # Word bounds for the row scan from the two allocated data bank sizes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open RoutingISA RoutingISA.OwnedStages Physical.Owned Tally

/-- Fitting the ends of the allocated packet and singleton banks also fits
the intermediate public key, digit and trial counters. The independent finite
cube selector/vertex alphabet and the power directory are bounded separately. -/
theorem bankRooms (row : OwnedRowSetup.Layout) (w n b h K s frame singleBase endAddr : ℕ)
    (alphabet : 0 < row.d) (bits : 0 < row.blocks*row.bc) (width : 0 < bankWidth n b h K s)
    (frameEnd : frame+112 ≤ row.bank) (headEnd : row.header+13 ≤ row.bank)
    (powerEnd : row.power+n+1 ≤ endAddr)
    (packetEnd : row.bank+(row.d*row.d)^(n+1)*2*row.blocks*bankWidth n b h K s ≤ singleBase)
    (singleEnd : singleBase+row.d^(n+1)*row.d^(n+1)*(row.blocks*row.bc) ≤ endAddr)
    (endFit : endAddr < 2^w) (finiteCube : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) :
    PacketRoom row w n b h K s frame ∧ SingleRoom w n row.d (row.blocks*row.bc) frame singleBase := by
  let Z := row.d^(n+1)
  have Zpos : 0 < Z := pow_pos alphabet _
  have blockPos : 0 < row.blocks := Nat.pos_of_mul_pos_right bits
  have grow : row.d^n ≤ Z := by
    dsimp only [Z]; rw [pow_succ]; exact Nat.le_mul_of_pos_right _ alphabet
  have digit : row.d ≤ Z := by
    dsimp only [Z]; rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos alphabet _)
  have key : Z*Z ≤ Z*Z*(row.blocks*row.bc) := Nat.le_mul_of_pos_right _ bits
  have len : row.blocks*row.bc ≤ Z*Z*(row.blocks*row.bc) := Nat.le_mul_of_pos_left _ (Nat.mul_pos Zpos Zpos)
  have keyFit : Z*Z < 2^w := key.trans_lt ((Nat.le_add_left _ singleBase).trans_lt (singleEnd.trans_lt endFit))
  have squares : row.d*row.d < 2^w := (Nat.mul_le_mul digit digit).trans_lt keyFit
  have endpoints : row.d^n*row.d^n < 2^w := (Nat.mul_le_mul grow grow).trans_lt keyFit
  have squarePos : 0 < row.d*row.d := Nat.mul_pos alphabet alphabet
  have packetCount : (row.d*row.d)^n*2*row.blocks ≤ (row.d*row.d)^(n+1)*2*row.blocks :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ squarePos))
  have cap := (Nat.le_add_left _ row.bank).trans packetEnd
  have trialBound := (packetCount.trans (Nat.le_mul_of_pos_right _ width)).trans cap
  have widthBound := (Nat.le_mul_of_pos_left (bankWidth n b h K s)
    (Nat.mul_pos (Nat.mul_pos (pow_pos squarePos _) (by decide)) blockPos)).trans cap
  have singleFit := singleEnd.trans_lt endFit
  have baseFit : singleBase < 2^w := (Nat.le_add_right _ _).trans_lt singleFit
  have bankFit : row.bank < 2^w := ((Nat.le_add_right _ _).trans packetEnd).trans_lt baseFit
  refine ⟨⟨⟨by omega,by omega,by omega,squares,endpoints,?_⟩,trialBound.trans_lt baseFit,finiteCube,
    widthBound.trans_lt baseFit,width,packetEnd.trans baseFit.le⟩,⟨by omega,keyFit.le,singleFit⟩⟩
  exact len.trans_lt ((Nat.le_add_left _ singleBase).trans_lt singleFit)

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedDiagonalRole.lean
section

/-! # The complete native diagonal role on an authentic declaration

A repeated-symbol row draws its singleton bits from this team's private
tape. Its subsequent unsigned verifier reconstructs every coordinate of the
declared row. The protected inputs, scattered banks and all outer cursors
survive the two stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Crossing Physical Physical.Owned Scatter Padding.Banks Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM
open OAI.Computability.BorderVNP.Cube.Padding.Banks (packet_end_le)

variable {w n d blocks b h K s : ℕ} (A : Data n d blocks b h K s)

/-- The actual packets are below the tally descriptor and every real singleton
word is above it when the singleton bank starts after the descriptor and digits. -/
theorem checker_bank_protected (power header actual claimed frame : ℕ)
    (space : LocalRow.Space (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout)
      w n b h K s frame actual claimed)
    (afterScratch : LocalRow.head (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout)
      n b h K s+8+h ≤ A.singleBase) (x : ℕ) (hx : A.BankWord x) :
    LocalRow.Protected n h actual (LocalRow.head
      (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout) n b h K s) x := by
  let l : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,header,A.packetBase⟩
  have lower : actual+(n+1) ≤ A.packetBase :=
    space.beforeClaim.trans ((Nat.le_add_right _ _).trans space.beforeBank)
  have bank : A.packetBase ≤ LocalRow.head l n b h K s := LocalRow.bank_le_head l n b h K s
  rcases hx with ⟨q,rfl⟩|⟨p,j,rfl⟩
  · have start : A.singleBase ≤ A.singleAddr q := by unfold Data.singleAddr; omega
    exact ⟨.inr (lower.trans (bank.trans ((Nat.le_add_right ..).trans
      ((Nat.le_add_right ..).trans (afterScratch.trans start))))),.inr (afterScratch.trans start)⟩
  · have start : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
    have stop : A.packetAddr p+j.val < LocalRow.head l n b h K s := by
      rw [LocalRow.head_eq]
      exact (Nat.add_lt_add_left j.isLt _).trans_le (packet_end_le A p)
    exact ⟨.inr (lower.trans (start.trans (Nat.le_add_right ..))),.inl stop⟩

/-- The two native diagonal stages consume the exact local singleton tape,
write the authentic row into H[0], restore the caller's vertex and iteration
cursors, and agree with the true scatter on every physical bank address. -/
theorem diagonalRole_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (g : Fin d) (sel cross power header actual claimed : ℕ)
    (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) :
    let l : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,header,A.packetBase⟩
    let D := A.single g g sel cross
    let desc := LocalRow.head l n b h K s
    let row := Sym2.mk g g
    let vals := subtotals itemRow (crossCount b s A.select) A.axis row
    let scattered := A.rowMem g g sel cross m
    Entry A.axis g g r → r 36 = DiagonalResidueRAM.word w sel → r 37 = DiagonalResidueRAM.word w cross →
    l.Loaded n (readings pub) (readings m) → OwnedStages.Protected l n (pub 0).val src →
    (pub 0).val+56 ∈ src → (pub 0).val+88 ∈ src →
    readings m ((pub 0).val+56) = d^(n+1) → readings m ((pub 0).val+88) = A.singleBase →
    SingleRoom w n d (blocks*(h*b)) (pub 0).val A.singleBase →
    (∀ (t : Fin (singlePairTrials n d)), D.selected t → ∀ j < blocks*(h*b),
      D.address t+j ∉ src ∧ D.address t+j < 2^w) →
    CheckImage l src n actual claimed rows m → passesLengths b s A.select (A.axis,rows) →
    LocalRow.Space l w n b h K s (readings pub 0) actual claimed →
    d^(n+1) ≤ 2^w → declarationCap n d blocks b h s < 2^w →
    desc+8+h ≤ A.singleBase → (∀ x ∈ src, LocalRow.Protected n h actual desc x) →
    TraceRun pub mac (diagonalRole n b h K s) r m (rowChoices D.selected D.localBits)
      (singleStageCost D + LocalRow.diagonalTicks n b h K s blocks A.axis g)
      (fun t mt => LocalRow.Return h actual desc (readings r) (readings scattered) vals (.ofWords t mt) ∧
        (∀ j : Fin (n+1), readings mt (actual+j.val) = rows row j) ∧
        (∀ x, A.BankWord x → mt x = scattered x) ∧ ∀ x ∈ src, mt x = m x) := by
  intro l D desc row vals scattered entry rs rc loaded protect fz fb zAt bankAt room dest image pass space labelFit capFit
    bankAfter sourceSafe
  have empty : D.crossingWords = [] := by simp only [D,Data.single,SingleRowData.crossingWords,ite_true]
  have prepared := D.preparedRow_of_streams src m (empty ▸ Resident.nil src m D.crossing) dest
  have eqMem : scattered = (D.before m (singlePairTrials n d)).2 := by
    simp only [scattered,Data.rowMem,dite_eq_right (lt_irrefl g),D]
  have keepSrc : ∀ x ∈ src, scattered x = m x := eqMem ▸ D.before_source m prepared _
  have im := image.transfer keepSrc
  have frame := protect.loaded loaded keepSrc
  have truth (j : Fin (n+1)) : vals j = rows row j := (pass.1 row j).symm
  have first := A.diagonalSide_run_words pub mac src r m g sel cross power header entry rs rc loaded space.frameFit
    prepared fz fb zAt bankAt room
  have next (u : Bank w) (mu : Memory w) (held : Keeps r u) (muEq : mu = scattered) :
      TraceRun pub mac (LocalRow.diagonalChecked n b h K s) u mu [] (LocalRow.diagonalTicks n b h K s blocks A.axis g)
        (fun t mt => LocalRow.Return h actual desc (readings r) (readings scattered) vals (.ofWords t mt) ∧
          (∀ j : Fin (n+1), readings mt (actual+j.val) = rows row j) ∧
          (∀ x, A.BankWord x → mt x = scattered x) ∧ ∀ x ∈ src, mt x = m x) := by
    subst mu
    have en := entry.keep held
    have ck := LocalRow.diagonalChecked_run pub mac u scattered l A.axis g b h K s actual claimed A.select rows
      frame im.actualAt im.claimedAt im.table space rfl labelFit capFit en.zero en.one en.axis en.left en.right
    apply (traceRun_unsigned (ck.complete truth) (LocalRow.diagonalChecked_unsigned n b h K s)).mono le_rfl
    intro t mt ret
    refine ⟨⟨ret.vertex.trans (congrArg Fin.val (held 7 (by decide))),
      ret.cursor.trans (congrArg Fin.val (held 22 (by decide))),
      ret.bound.trans (congrArg Fin.val (held 23 (by decide))),ret.row,ret.outside⟩,
      fun j => (ret.row j).trans (truth j),fun x hx => Fin.ext (ret.outside x ?_),fun x hx => ?_⟩
    · exact checker_bank_protected A power header actual claimed _ space bankAfter x hx
    · exact (Fin.ext (ret.outside x (sourceSafe x hx))).trans (keepSrc x hx)
  simpa only [diagonalRole,List.append_nil] using first.seq (fun u mu ret => next u mu ret.1 ret.2.2.2)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeTripleFold.lean
section

/-! # Complete chronological owned-vertex triple column

The prefix ends at precisely the physical cursor used by the native owned-group
program. A strict role appends its dense selected records, a diagonal role
preserves the existing column, and a foreign row performs no writes. Publication
of the resulting count preserves every completed record.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA
open DiagonalTallyPacketEmit (Visit)
open scoped Classical

variable {w n d blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- Emitted vertices from the first `q` positions of the native square-table loop. -/
noncomputable def visited (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → ℕ) (team q : ℕ) :=
  ((List.finRange (d*d)).take q).flatMap (CubeVisits.teamRow axis blocks owner team)

private theorem prefix_step (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → ℕ) (team : ℕ) (q : Fin (d*d)) :
    visited axis blocks owner team (q.val+1) = visited axis blocks owner team q.val ++ CubeVisits.teamRow axis blocks owner team q := by
  unfold visited
  rw [List.take_succ_eq_append_getElem (by simpa only [List.length_finRange] using q.isLt)]
  simp only [List.flatMap_append,List.getElem_finRange,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

private theorem length_row (axis : Fin (n+1)) (blocks : ℕ) (i j : Fin d) :
    (CubeVisits.orderedRow axis blocks i j).length = if i=j then 0 else strictVertices n d blocks := by
  rcases lt_trichotomy i j with lo | rfl | hi
  · simp only [CubeVisits.orderedRow,dite_eq_left lo,ite_eq_right lo.ne,CubeVisits.row,List.length_ofFn]; rfl
  · simp only [CubeVisits.orderedRow,dite_eq_right (lt_irrefl i),List.length_nil,ite_true]
  · simp only [CubeVisits.orderedRow,dite_eq_right hi.not_gt,dite_eq_left hi,ite_eq_right hi.ne',CubeVisits.row,List.length_ofFn]; rfl

/-- The physical counter's prefix size is the actual number of entries in the
semantically ordered team directory, including both roles of a co-located pair. -/
theorem prefix_length (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin l.d → ℕ) (q : ℕ) (bound : q ≤ l.d*l.d) :
    (visited axis blocks owner l.teamID q).length = vertexPrefix l (wordOwner owner) n blocks q := by
  induction q with
  | zero => simp [visited,vertexPrefix]
  | succ q ih =>
    let k : Fin (l.d*l.d) := ⟨q,bound⟩
    let p := pairAt l.d k
    rw [prefix_step axis blocks owner l.teamID k,List.length_append,ih (by omega)]
    have hx : wordOwner owner (q/l.d) = owner p.1 := by
      have lo : q/l.d < l.d := p.1.isLt
      simp only [wordOwner,lo,dite_true]; rfl
    have eq : q/l.d = q%l.d ↔ p.1=p.2 := by
      change p.1.val = p.2.val ↔ p.1 = p.2
      exact Fin.val_inj
    simp only [vertexPrefix,Finset.sum_range_succ,hx]
    change _ + (if owner p.1=l.teamID then CubeVisits.orderedRow axis blocks p.1 p.2 else []).length = _
    by_cases o : owner p.1=l.teamID <;> by_cases same : p.1=p.2 <;>
      simp [o,same,length_row,eq] <;> simp [CubeVisits.orderedRow]

variable (A : Data n l.d blocks b h K s)

local notation "reading" => visit A.packetBase (bankWidth n b h K s) A.select A.demand A.supply

/-- The physical triplets for all already visited owned vertices are resident
at the actual consecutive addresses of the team's output column. -/
def Past (owner : Fin l.d → ℕ) (base q : ℕ) (mem : Memory w) : Prop :=
  Stored (readings mem) base ((visited A.axis blocks owner l.teamID q).map reading)

theorem past_zero (owner : Fin l.d → ℕ) (base : ℕ) (mem : Memory w) : Past (l := l) A owner base 0 mem := by
  intro i
  exact Fin.elim0 (by simpa only [visited,List.take_zero,List.flatMap_nil,List.map_nil,List.length_nil] using i)

variable {A} {owner : Fin l.d → ℕ} {base : ℕ} {m mt : Memory w}

/-- The excluded foreign row contributes no slots. -/
theorem Past.skip (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (miss : owner (pairAt l.d q).1 ≠ l.teamID) : Past (l := l) A owner base (q.val+1) m := by
  simpa only [Past,prefix_step,CubeVisits.teamRow,ite_eq_right miss,List.append_nil] using old

/-- An owned native role appends the physical column for its ordered row. -/
theorem Past.extend (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a)
    (appended : Stored (readings mt) (base+3*vertexPrefix l (wordOwner owner) n blocks q.val)
      ((CubeVisits.teamRow A.axis blocks owner l.teamID q).map reading)) : Past (l := l) A owner base (q.val+1) mt := by
  have count := prefix_length A.axis blocks owner q.val q.isLt.le
  unfold Past at old ⊢
  rw [prefix_step,List.map_append]
  apply Stored.append
  · apply old.preserve
    intro a lo hi
    simp only [List.length_map,count] at hi
    exact congrArg Fin.val (keep a lo hi)
  · simpa only [List.length_map,count] using appended

/-- A strict directed role appends the actual selected packet/vertex ranks
certified by `strict_stored`. -/
theorem Past.strict (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (pair : Symbols l.d) (high : Bool) (atRole : pairAt l.d q = if high then pair.val.swap else pair.val)
    (own : owner (pairAt l.d q).1 = l.teamID)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a)
    (appended : Stored (readings mt) (base+3*vertexPrefix l (wordOwner owner) n blocks q.val)
      ((CubeVisits.row A.axis pair high blocks).map reading)) : Past (l := l) A owner base (q.val+1) mt := by
  apply old.extend q keep
  rw [CubeVisits.teamRow,ite_eq_left own,atRole]
  have lt := pair.property
  cases high
  · simpa only [Bool.false_eq_true,ite_false,CubeVisits.orderedRow,dite_eq_left lt] using appended
  · simpa only [ite_true,Prod.fst_swap,Prod.snd_swap,CubeVisits.orderedRow,dite_eq_right lt.not_gt,dite_eq_left lt] using appended

/-- A diagonal role keeps the already emitted records and appends no vertices. -/
theorem Past.diagonal (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (same : (pairAt l.d q).1 = (pairAt l.d q).2)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a) :
    Past (l := l) A owner base (q.val+1) mt := by
  apply old.extend q keep
  intro i
  have empty : CubeVisits.teamRow A.axis blocks owner l.teamID q=[] := by
    dsimp only [CubeVisits.teamRow]
    split
    · simp only [CubeVisits.orderedRow,same,dite_eq_right (lt_irrefl _)]
    · rfl
  exact Fin.elim0 (by simpa only [empty,List.map_nil,List.length_nil] using i)

variable (A)

/-- After the true directory publication, frame word 46 is the length of the
owned semantic visit list, frame word 78 is its physical base, and every
published row has the exact three native words expected by the lookup. -/
theorem published (owner : Fin l.d → ℕ) (base : ℕ) (pre : Memory w) (r : Bank w)
    (past : Past (l := l) A owner base (l.d*l.d) pre)
    (ptr : readings pre (l.frame+78) = base) (frameBefore : l.frame+46 < base)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)) :
    let xs := CubeVisits.teamList A.axis blocks owner l.teamID
    let mt := publishVertexCount pre l.frame (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))
    readings mt (l.frame+46)=xs.length ∧ readings mt (l.frame+78)=base ∧
      ∀ i : Fin xs.length, (reading (xs.get i)).tripleAt (readings mt) (base+3*i.val) := by
  intro xs mt
  have full : visited A.axis blocks owner l.teamID (l.d*l.d)=xs := by
    simp only [visited,List.take_of_length_le (show (List.finRange (l.d*l.d)).length ≤ l.d*l.d by simp),xs,CubeVisits.teamList]
  have count := prefix_length A.axis blocks owner (l.d*l.d) le_rfl
  rw [full] at count
  have size : readings r 7 < 2^w := (r 7).isLt
  have fit : vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) < 2^w := by omega
  refine ⟨(publishVertexCount_here _ _ _ fit).trans count.symm,
    (congrArg Fin.val (publishVertexCount_other _ _ _ _ (by omega))).trans ptr,?_⟩
  unfold Past at past
  rw [full] at past
  have final := past.preserve (y := readings mt) (fun a lo _ =>
    congrArg Fin.val (publishVertexCount_other _ _ _ _ (by omega)))
  intro i
  simpa only [List.getElem_map,List.get_eq_getElem] using final ⟨i.val,by simpa only [List.length_map] using i.isLt⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterCommonDecoder.lean
section

/-! # The complete shared lists of one advertised declaration

The selector prefix is decoded before the dependent crossing suffix. A passing
declaration fixes the grouping coordinate and the advertised lengths in all
rows. Each accepted collection of shared words corresponds to exactly one
complete selector tuple and one assignment to every shared cut bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks b h K s : ℕ}

/-- Payload of a valid declaration before any group-private bits are read. -/
abbrev DeclaredShared (blocks b h K s : ℕ) (D : LengthDeclaration n d) :=
  (u : {u : Packet n d blocks → Selector n K h // passesLengths b s u D}) ×
    ((sym : Symbols d) → RowCrossBit b s u.val D.1 sym → Bool)

/-- Actual shared words in native execution order, one selector prefix and one cut suffix per strict row. -/
def sharedWords (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) : List Bool :=
  commonSelectors a.1.val D.1 sym ++ (rowCrossKeys b s a.1.val D.1 sym).map (a.2 sym)

/-- Format checks on the complete raw lists followed by the physical row and coordinate tests on decoded selectors. -/
structure AcceptsShared (blocks b h K s : ℕ) (D : LengthDeclaration n d) (raw : Symbols d → List Bool) : Prop where
  /-- The raw width is exactly that of the shared transmission row. -/
  lengths : ∀ sym, (raw sym).length = rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2) +
    D.2 (Sym2.mk sym.val.1 sym.val.2) D.1
  /-- Each of the native selector reads returns a valid in-range ordinal. -/
  selectors : ∀ sym, (decodeSelectors n K h (packetVisits blocks D.1 sym).length
    ((raw sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)))).isSome
  /-- Once the selector prefixes fix the summands, their true widths and first minimum are checked. -/
  declaration : ∀ select : Packet n d blocks → Selector n K h,
    (∀ sym : Symbols d, (raw sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      commonSelectors select D.1 sym) → passesLengths b s select D

private theorem sharedPrefix (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) :
    (sharedWords D a sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      commonSelectors a.1.val D.1 sym := by
  rw [sharedWords,← commonSelectors_length a.1.val D.1 sym,List.take_append_length]

private theorem sharedSuffix (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) :
    (sharedWords D a sym).drop (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      (rowCrossKeys b s a.1.val D.1 sym).map (a.2 sym) := by
  rw [sharedWords,← commonSelectors_length a.1.val D.1 sym,List.drop_append_length]

/-- Encoding a physical shared payload passes all actual shared-list and declaration tests. -/
theorem sharedWords_accept (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) :
    AcceptsShared blocks b h K s D (sharedWords D a) := by
  constructor
  · intro sym
    simp only [sharedWords,List.length_append,List.length_map,commonSelectors_length,rowCrossKeys_length,a.1.property.1]
  · intro sym
    rw [sharedPrefix,commonSelectors_decode]
    rfl
  · intro select prefixes
    have eq := commonSelectors_injective D.1 (fun sym => (prefixes sym).symm.trans (sharedPrefix D a sym))
    exact eq ▸ a.1.property

/-- Each accepted set of routed raw lists has one physical shared payload, with
its full selector tuple and its exact active cut-lane values. -/
theorem sharedWords_iff (D : LengthDeclaration n d) (raw : Symbols d → List Bool) :
    AcceptsShared blocks b h K s D raw ↔ ∃! a : DeclaredShared blocks b h K s D, sharedWords D a = raw := by
  constructor
  · intro accepted
    let width (sym : Symbols d) := rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)
    let prefixBits (sym : Symbols d) := (raw sym).take (width sym)
    obtain ⟨select,sel,unique⟩ := (validPrefixes_iff_existsUnique (blocks := blocks) (K := K) (h := h)
      D.1 prefixBits).mp accepted.selectors
    have passing := accepted.declaration select sel
    have slen (sym : Symbols d) :
        ((raw sym).drop (width sym)).length = subtotals itemRow (crossCount b s select) D.1
          (Sym2.mk sym.val.1 sym.val.2) D.1 := by
      rw [List.length_drop,accepted.lengths,← passing.1]
      exact Nat.add_sub_cancel_left ..
    let payload (sym : Symbols d) := (rowCrossEquiv b s select D.1 sym).symm
      ⟨(raw sym).drop (width sym),slen sym⟩
    let a : DeclaredShared blocks b h K s D := ⟨⟨select,passing⟩,payload⟩
    have emits : sharedWords D a = raw := by
      funext sym
      have suffix := congrArg Subtype.val ((rowCrossEquiv b s select D.1 sym).apply_symm_apply
        ⟨(raw sym).drop (width sym),slen sym⟩)
      change commonSelectors select D.1 sym ++ (rowCrossKeys b s select D.1 sym).map (payload sym) = _
      change (rowCrossKeys b s select D.1 sym).map (payload sym) = (raw sym).drop (width sym) at suffix
      rw [← sel sym,suffix]
      exact List.take_append_drop ..
    refine ⟨a,emits,?_⟩
    rintro ⟨⟨select',passing'⟩,pay'⟩ he
    let a' : DeclaredShared blocks b h K s D := ⟨⟨select',passing'⟩,pay'⟩
    have hsel := unique select' (fun sym => by
      change (raw sym).take (width sym) = _
      rw [← congrFun he sym]
      exact sharedPrefix D a' sym)
    subst select'
    have eq : pay' = payload := by
      funext sym
      apply (rowCrossEquiv b s select D.1 sym).injective
      apply Subtype.ext
      have hh := congrArg (List.drop (width sym)) (congrFun (he.trans emits.symm) sym)
      exact (sharedSuffix D _ sym).symm.trans (hh.trans (sharedSuffix D a sym))
    subst pay'
    rfl
  · rintro ⟨a,he,_⟩
    exact he ▸ sharedWords_accept D a

/-- Bijection used to replace the sum over passing physical shared words with the sum over the mathematical payloads. -/
noncomputable def declaredSharedEquiv (blocks b h K s : ℕ) (D : LengthDeclaration n d) :
    DeclaredShared blocks b h K s D ≃ {raw : Symbols d → List Bool // AcceptsShared blocks b h K s D raw} := by
  refine Equiv.ofBijective (fun a => ⟨sharedWords D a,sharedWords_accept D a⟩) ⟨?_,?_⟩
  · intro a a' he
    have ha := (sharedWords_iff D (sharedWords D a)).mp (sharedWords_accept D a)
    exact ha.unique rfl (congrArg Subtype.val he).symm
  · intro raw
    obtain ⟨a,he,_⟩ := (sharedWords_iff D raw.val).mp raw.property
    exact ⟨a,Subtype.ext he⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRawStrictTail.lean
section

/-! # Selector-bank and source retention to the end of an arbitrary strict-side return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Physical Cube.Physical.Owned Cube.Scatter Cube.Tally VPVNP.BurstRAM Owned OwnedVertex

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- Geometric and word-size data for the singleton scatters and vertex output. The routed
crossing stream has no value or length precondition here. -/
structure RawTailRoom (pub : Arg → Word w) (src : Set ℕ) : Prop where
  /-- Stable packet stride. -/
  stride : D.stride = bankWidth n b h K s
  /-- Ordinary scalar and packet-loop word room. -/
  fit : PacketRoom (layout D A.power A.header) w n b h K s (pub 0).val
  /-- Word room for each actual singleton family. -/
  single : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.bank
  /-- The physically addressed frame and power words are protected. -/
  frame : Protected (layout D A.power A.header) n (pub 0).val src
  /-- Both singleton lookup fields are protected. -/
  fields : (pub 0).val+56 ∈ src ∧ (pub 0).val+88 ∈ src
  /-- Singleton stores do not alias the protected source words. -/
  dest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
    singleBase A.bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j ∉ src
  /-- Packet slots precede all singleton writes. -/
  beforeSingle : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank
  /-- Packet slots precede all vertex writes. -/
  beforeVertices : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out
  /-- Directory end fits a word. -/
  directory : A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w
  /-- Vertex-directory writes miss the designated source words. -/
  separated : ∀ x ∈ src, x < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x

/-- Arbitrary actual singleton and vertex returns retain the previously decoded selector
slots. Their input source words may have any values, and the crossing cursor may be anywhere. -/
theorem rawTail_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (src : Set ℕ)
    {r : Bank w} {m : Memory w} {es u mu fs t mt}
    (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (output : readings r 7 = A.out) (loaded : (layout D A.power A.header).Loaded n (readings pub) (readings m))
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (bankAt : readings m ((pub 0).val+88) = A.bank)
    (room : RawTailRoom D A pub src)
    (stored : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair →
      SelectorRead.Stored (readings m) (OwnedVertex.bankAt D.base D.stride p) (D.select p))
    (doubleRun : Runs pub mac (doubleStage n) r m es u mu)
    (vertexRun : Runs pub mac (vertexStage n b h K s) u mu fs t mt) :
    (∀ j, Control j → j ≠ 7 → t j = r j) ∧ t 36 = r 36 ∧
      readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ∧ (∀ x ∈ src, mt x = m x) ∧
      ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair →
        SelectorRead.Stored (readings mt) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  let L := layout D A.power A.header
  let keepSet := src ∪ {x : ℕ | x < A.bank}
  let one := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank 0 0 A.value
  let two := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank 0 0 A.value
  have frame : Protected L n (pub 0).val keepSet := ⟨fun j hj => .inl (room.frame.fields j hj),
    ⟨.inl room.frame.secondary.1,.inl room.frame.secondary.2⟩,fun j hj => .inl (room.frame.powers j hj)⟩
  have sep (X : SingleRowData n d (blocks*(h*b))) (bank : X.bank = A.bank) (k : Fin (singlePairTrials n d))
      (x : ℕ) (hx : x ∈ keepSet) : x < X.address k ∨ X.address k+blocks*(h*b) ≤ x := by
    rcases hx with hs|low
    · by_contra! wrong
      have off : x-X.address k < blocks*(h*b) := by omega
      have ban := room.dest (X.pair k).1 (X.pair k).2 (x-X.address k) off
      rw [← bank] at ban
      change X.address k + (x-X.address k) ∉ src at ban
      rw [show X.address k+(x-X.address k) = x by omega] at ban
      exact ban hs
    · change x < A.bank at low
      exact .inl (low.trans_le (by simp [SingleRowData.address,singleBase,bank]))
  obtain ⟨controls,sel,retained⟩ := doubleStage_raw_frame L one two keepSet entry rfl rfl rfl rfl loaded
    room.fit.layout frame (.inl room.fields.1) (.inl room.fields.2) zAt bankAt room.single
    (fun k _ => sep one rfl k) (fun k _ => sep two rfl k) doubleRun
  have old (x : ℕ) (hx : x ∈ src) := retained x (.inl hx)
  have below (p : Packet n d blocks) (j : Fin (selectorWidth n K h)) :
      OwnedVertex.bankAt D.base D.stride p+j.val < D.base+(d*d)^(n+1)*2*blocks*D.stride := by
    have bound := (LocalRow.packetWord_between (l := L) (b := b) (s := s) p j).2
    rw [LocalRow.head_eq] at bound
    simpa only [L,layout,OwnedVertex.bankAt,room.stride] using bound
  have prefixRetained (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) :
      SelectorRead.Stored (readings mu) (OwnedVertex.bankAt D.base D.stride p) (D.select p) :=
    fun j => (congrArg Fin.val (retained _ (.inr ((below p j).trans_le room.beforeSingle)))).trans (stored p row j)
  have forward := vertexStage_run L D pub mac u mu A.out (entry.keep controls)
    ((congrArg Fin.val (controls 3 (by decide))).trans group) (room.frame.loaded loaded old) room.fit rfl room.stride
    ((congrArg Fin.val (controls 7 (by decide))).trans output) room.beforeVertices room.directory prefixRetained
  obtain ⟨_,_,_,native,_,_,rest,s36,_,cursor,image⟩ := forward
  obtain ⟨_,rfl,rfl⟩ := native.unique_of_deterministic (vertexStage_deterministic ..) vertexRun
  let N := packetTrials n d blocks
  have low := (rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out (readings mu) N).2
  have high := rowImage_above (blocks := blocks) D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out (readings mu) N
  dsimp only at high
  rw [rowImage_cursor,selectedPrefix_end] at high
  refine ⟨fun j hj h7 => (rest j hj h7).trans (controls j hj),s36.trans sel,cursor,?_,?_⟩
  · intro x hx
    have same := (room.separated x hx).elim (low x) (high x)
    exact (Fin.ext ((congrFun image x).trans same)).trans (old x hx)
  · intro p row j
    exact ((congrFun image _).trans (low _ ((below p j).trans_le room.beforeVertices))).trans (prefixRetained p row j)

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRawSideSpace.lean
section

/-! # Physical source and destination geometry of an unvalidated strict row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch RoutingISA.OwnedStages RoutingISA.OwnedVertex
open Physical Physical.Owned Tally Scatter VPVNP.BurstRAM DiagonalResidueRAM

/-- All source and destination geometry needed by a returning strict side. These
bounds do not constrain the advertised cut counts or the actual crossing-stream values. -/
structure RawSideSpace {w n d : ℕ} (blocks b h K s : ℕ) (v : CheckAddresses)
    (single out : ℕ) (i : Fin (n+1)) (pair : Symbols d) (pub : Arg → Word w) (src : Set ℕ) : Prop where
  /-- Physical frame and mixed-radix packet bounds. -/
  packet : PacketRoom (v.layout d blocks b h) w n b h K s (pub 0).val
  /-- Ordered singleton-family allocation. -/
  singleton : SingleRoom w n d (blocks*(h*b)) (pub 0).val single
  /-- Input metadata survives writes to the row banks. -/
  frame : Protected (v.layout d blocks b h) n (pub 0).val src
  /-- The actual singleton key count and bank pointer are source words. -/
  fields : (pub 0).val+56 ∈ src ∧ (pub 0).val+88 ∈ src
  /-- Every selected packet rectangle misses all protected inputs. -/
  packetSource : ∀ p : Packet n d blocks, p.1.1 i = pair → ∀ x ∈ src,
    x < bankAt v.bank (bankWidth n b h K s) p ∨ bankAt v.bank (bankWidth n b h K s) p+bankWidth n b h K s ≤ x
  /-- Every singleton destination lies outside the protected source words. -/
  singleSource : ∀ u z : Label (n+1) d, ∀ j < blocks*(h*b),
    singleBase single (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv z).val+j ∉ src
  /-- All singleton destinations start after the packet bank. -/
  beforeSingle : v.bank+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ single
  /-- The vertex directory starts after the packet bank. -/
  beforeVertex : v.bank+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ out
  /-- The terminal directory cursor fits the machine word. -/
  directory : out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w
  /-- The vertex directory is separated from all protected source words. -/
  source : ∀ x ∈ src, x < out ∨ out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x
  /-- Scratch for the following row checker is physically allocated. -/
  checker : LocalRow.Space (v.layout d blocks b h) w n b h K s (readings pub 0) v.actual v.claimed

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterRawPrefixChunks.lean
section

/-! # Reconstructing the physical selector prefix from the native trial reads

A valid packet trial consumes one fixed-width chunk at the compact rank of
that trial. An invalid trial consumes zero bits. These chunks reconstruct
the entire received selector stream and its decoding, also for width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned RoutingISA.OwnedVertex Tally VPVNP.BurstRAM

variable {n d blocks w : ℕ}

/-- Bits read from the received list at a fixed start and width. -/
def rawChunk (raw : List Bool) (off width : ℕ) : List Bool := (raw.drop off).take width

/-- A completely represented chunk has the native read width. -/
theorem rawChunk_length (raw : List Bool) (off width : ℕ) (fits : off+width ≤ raw.length) :
    (rawChunk raw off width).length = width := by
  simp only [rawChunk,List.length_take,List.length_drop]
  omega

/-- The chunk is present at the physical shared-row base plus its exact offset. -/
theorem Resident.chunk {src : Set ℕ} {m : Memory w} {base : ℕ} {raw : List Bool}
    (res : Resident src m base raw) (off width : ℕ) (bound : off ≤ raw.length) :
    Resident src m (base+off) (rawChunk raw off width) := by
  let preBits := raw.take off
  let suffix := raw.drop off
  let endWords := suffix.drop width
  have split : preBits ++ rawChunk raw off width ++ endWords = raw := by
    simp only [preBits,rawChunk,endWords,suffix,List.append_assoc,List.take_append_drop]
  have slice := Resident.slice preBits (rawChunk raw off width) endWords (split ▸ res)
  simpa only [preBits,List.length_take,Nat.min_eq_left bound] using slice

/-- The exact compact selector interval of one native packet trial. -/
def selectorChunk (K h : ℕ) (raw : List Bool) (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) : List Bool :=
  rawChunk raw (selectedPrefix (blocks := blocks) i pair t.val * selectorWidth n K h) (selectorWidth n K h)

/-- Every valid trial's selector interval is in range in the received fixed-width row. -/
theorem selectorChunk_fits (K h : ℕ) (raw : List Bool) (i : Fin (n+1)) (pair : Symbols d)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (t : Fin (packetTrials n d blocks)) (ht : packetTrialValid t) :
    selectedPrefix (blocks := blocks) i pair t.val * selectorWidth n K h + selectorWidth n K h ≤ raw.length := by
  rw [len,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (selectedPrefix_capacity i pair t ht)

/-- The compact counter advances exactly on valid native trials. -/
theorem selectedPrefix_next (i : Fin (n+1)) (pair : Symbols d) (t : Fin (packetTrials n d blocks)) :
    selectedPrefix (blocks := blocks) i pair (t.val+1) = selectedPrefix (blocks := blocks) i pair t.val +
      (if packetTrialValid t then 1 else 0) := by
  unfold selectedPrefix
  rw [Finset.sum_range_succ]
  by_cases good : packetTrialValid t <;> simp [packetAtNat,packetTrial,t.isLt,good]

/-- The actual common prefix of a row is fixed by the chunks consumed at all
valid native trials. The accumulator skips invalid trials in their native order. -/
theorem raw_eq_commonSelectors_of_chunks {K h : ℕ} (u : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t),
      selectorChunk K h raw i pair t = selectorStream (u (packetRowEquiv i pair ⟨t,ok⟩).val)) :
    raw = commonSelectors u i pair := by
  let emit (t : Fin (packetTrials n d blocks)) := (packetTrial i pair t).toList.flatMap (selectorStream ∘ u)
  let off (k : ℕ) := selectedPrefix (blocks := blocks) i pair k * selectorWidth n K h
  have pre (k : ℕ) (hk : k ≤ packetTrials n d blocks) : raw.take (off k) = trialPrefix emit k := by
    induction k with
    | zero => simp [off,selectedPrefix,trialPrefix]
    | succ k ih =>
      let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
      rw [show k+1 = t.val+1 from rfl,trialPrefix_step emit t]
      by_cases ok : packetTrialValid t
      · have inc : off (t.val+1) = off t.val + selectorWidth n K h := by
          simp only [off,selectedPrefix_next,ite_eq_left ok,Nat.add_mul,Nat.one_mul]
        rw [inc,List.take_add,ih (by omega)]
        change trialPrefix emit t.val ++ selectorChunk K h raw i pair t = trialPrefix emit t.val ++ emit t
        rw [chunks t ok]
        simp only [emit,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,Function.comp_apply]
      · have skip : off (t.val+1) = off t.val := by simp only [off,selectedPrefix_next,ite_eq_right ok,Nat.add_zero]
        rw [skip,ih (by omega)]
        change trialPrefix emit t.val = trialPrefix emit t.val ++ emit t
        simp only [emit,packetTrial,dite_eq_right ok,Option.toList_none,List.flatMap_nil,List.append_nil]
  have all := pre _ le_rfl
  rw [show off (packetTrials n d blocks) = raw.length from (congrArg (· * selectorWidth n K h)
    (selectedPrefix_end i pair)).trans len.symm,List.take_length,trialPrefix_full] at all
  simpa only [commonSelectors,packetVisits,List.filterMap_eq_flatMap_toList,List.flatMap_assoc,emit] using all

/-- Per-trial physical witnesses, including any observed packet-bank property,
glue to a single selector function on this row. Extending it to packets in
other rows uses the same valid trial ordinal, even when there are no selectors. -/
theorem exists_selectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (P : Packet n d blocks → Selector n K h → Prop)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t), ∃ x : Selector n K h,
      selectorChunk K h raw i pair t = selectorStream x ∧ P (packetRowEquiv i pair ⟨t,ok⟩).val x) :
    ∃ u : Packet n d blocks → Selector n K h, raw = commonSelectors u i pair ∧
      ∀ p : {p : Packet n d blocks // p.1.1 i = pair}, P p.val (u p.val) := by
  classical
  choose x hit holds using chunks
  let rank (p : Packet n d blocks) := (packetRowEquiv i (p.1.1 i)).symm ⟨p,rfl⟩
  let u (p : Packet n d blocks) := x (rank p).val (rank p).property
  have here (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
      u (packetRowEquiv i pair t).val = x t.val t.property := by
    have back : rank (packetRowEquiv i pair t).val = t := (packetRowEquiv i pair).symm_apply_apply t
    exact congrArg (fun z => x z.val z.property) back
  refine ⟨u,raw_eq_commonSelectors_of_chunks u i pair raw len (fun t ok => (hit t ok).trans
    (congrArg selectorStream (here ⟨t,ok⟩)).symm),?_⟩
  intro p
  obtain ⟨t,rfl⟩ := (packetRowEquiv i pair).surjective p
  rw [here]
  exact holds t.val t.property

/-- Accepted per-trial chunks make the literal row decoder succeed on the whole incoming prefix. -/
theorem decodeSelectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)), packetTrialValid t → ∃ x : Selector n K h,
      selectorChunk K h raw i pair t = selectorStream x) :
    (decodeSelectors n K h (packetVisits blocks i pair).length raw).isSome := by
  obtain ⟨u,rfl,_⟩ := exists_selectors_of_chunks i pair raw len (fun _ _ => True)
    (fun t ok => (chunks t ok).imp (fun _ eq => ⟨eq,trivial⟩))
  rw [commonSelectors_decode]
  rfl


/-- The native trial checks over all strict rows determine exactly one global
selector tuple, including when the declared alphabet has no strict pairs. -/
theorem unique_selectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (raw : Symbols d → List Bool)
    (len : ∀ pair, (raw pair).length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ pair (t : Fin (packetTrials n d blocks)), packetTrialValid t → ∃ x : Selector n K h,
      selectorChunk K h (raw pair) i pair t = selectorStream x) :
    ∃! u : Packet n d blocks → Selector n K h, ∀ pair, raw pair = commonSelectors u i pair :=
  (validPrefixes_iff_existsUnique i raw).mp (fun pair => decodeSelectors_of_chunks i pair (raw pair)
    (len pair) (chunks pair))

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterRawCopy.lean
section

/-! # Copying and validating arbitrary received selector digits

The native selector-copy program needs the delivered binary words and the
two disjoint address ranges. Whether they encode an available selector is
decided only by the subsequent reader's actual rank guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Raw copied selector digits, before any selector tuple has been decoded. -/
def rawImage (bs : List Bool) (base : ℕ) (m : Memory w) := image (bs.map Position.selector) base m

private theorem selectorFields (bs : List Bool) :
    (bs.map Position.selector).filterMap Position.selectorBit = bs ∧
    (bs.map Position.selector).filterMap Position.crossBit = [] := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons bit bs ih => simp only [List.map_cons,List.filterMap_cons,Position.selectorBit,Position.crossBit,ih.1,ih.2,and_self]

/-- Copy any delivered selector word to its reserved prefix. The following
reader may still reject it as an out-of-range selector. -/
theorem rawCopy_run (src : Set ℕ) (c : Cursor) (bs : List Bool) (len : bs.length = selectorWidth n K h)
    (r : Bank w) (m : Memory w) (sel : r 36 = word w c.selector) (cross : r 37 = word w c.crossing)
    (base : r 24 = word w c.dest) (input : Resident src m c.selector bs)
    (dest : ∀ j < bs.length, c.dest+j ∉ src ∧ c.dest+j < 2^w) :
    ∃ t es, Runs pub mac (copySelectors n K h) r m es t (rawImage bs c.dest m) ∧
      (Cursor.mk (c.selector+bs.length) c.crossing (c.dest+bs.length)).loaded t ∧
      ∀ j : Reg, j ∉ ([36,37,38,59,60] : List Reg) → t j = r j := by
  let ps := bs.map Position.selector
  obtain ⟨ls,cs⟩ := selectorFields bs
  have ready : Prepared src ps c m := prepared_of_streams src ps c m (ls ▸ input.bits)
    (cs ▸ (Resident.nil src m c.crossing).bits) (ls ▸ input.addresses)
    (cs ▸ (Resident.nil src m c.crossing).addresses) (fun j hj => dest j (by simpa only [ps,List.length_map] using hj))
  let pre := effect false r m startPacket
  have head := effect_runs pub mac false r m startPacket (by decide)
  have hc : c.loaded pre.bank := by
    simp (config := {decide := true}) [pre,startPacket,Code.block,effect,Cursor.loaded,Function.update,sel,cross,base]
    rfl
  let ds := ps.map Position.digit
  let tail := result ds pre.bank m
  have loop := program_run pub mac ds pre.bank m
  have modes : ds.map Digit.mode = List.replicate (selectorWidth n K h) .selector := by
    simp [ds,ps,List.map_map,Function.comp_def,Position.digit,Digit.mode,len,List.map_const']
  rw [modes] at loop
  obtain ⟨loaded,mem,keep⟩ := result_image src ps c pre.bank m hc ready
  have cur : advance ps c = ⟨c.selector+bs.length,c.crossing,c.dest+bs.length⟩ := by
    rw [advance_counts,ls,cs,List.length_nil,Nat.add_zero,List.length_map]
  have hmem : tail.mem = rawImage bs c.dest m := mem
  have execution : Runs pub mac (copySelectors n K h) r m (pre.trace++tail.trace) tail.bank tail.mem := head.seq loop
  exact ⟨tail.bank,pre.trace++tail.trace,hmem ▸ execution,cur ▸ loaded,fun j hj => by
    simp at hj
    exact (keep j (by simp [hj])).trans (by simp [pre,startPacket,Code.block,effect,Function.update,hj])⟩

/-- Every word at the copy destination equals the corresponding original raw bit. -/
theorem rawImage_bits (bs : List Bool) (base : ℕ) (m : Memory w) : BitsAt (rawImage bs base m) base bs := by
  intro j
  apply image_at (bs.map Position.selector) base m ⟨j.val,by simp⟩
  simp [Position.value]

/-- Successful decoding of a copied raw word recovers an actual physical selector whose
canonical source spelling is exactly the original list. -/
theorem rawImage_selector {bs : List Bool} {m : Memory w} {base : ℕ} (len : bs.length = selectorWidth n K h)
    (one : 1 < 2^w) (valid : SelectorRead.Valid (readings (rawImage bs base m)) base (selectorWidth n K h)
      (Fintype.card (Selector n K h))) :
    ∃ u : Selector n K h, bs = selectorStream u ∧ SelectorRead.Stored (readings (rawImage bs base m)) base u := by
  obtain ⟨u,stored,_⟩ := (SelectorRead.valid_iff_existsUnique ..).mp valid
  refine ⟨u,List.ext_getElem (len.trans (selectorStream_length u).symm) ?_,stored⟩
  intro j hj hj'
  let k : Fin (selectorWidth n K h) := ⟨j,len ▸ hj⟩
  have raw := congrArg Fin.val (rawImage_bits bs base m ⟨j,hj⟩)
  change (rawImage bs base m (base+j)).val = (word w bs[j].toNat).val at raw
  rw [word_val _ _ (bs[j].toNat_le.trans_lt one)] at raw
  have eqn := raw.symm.trans (stored k)
  have bit : (selectorStream u)[j] = VPVNP.RAMSerialization.wordBits _
      ⟨(selectorOrder n K h u).val,(selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ k := by
    simp [selectorStream,k]
  rw [bit]
  exact (by decide : ∀ a b : Bool, a.toNat = b.toNat → a = b) _ _ eqn

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end
