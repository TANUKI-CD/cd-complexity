-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.CubeISALengthScan
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun

-- OAI/Computability/BorderVNP/DiagonalTallyPacketRecipe.lean
section

/-! # Fixed per-selector and per-vertex packet address recipes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open VPVNP.BurstRAM VPVNP.RAMSerialization VPVNP.MotifBase
open DiagonalResidueRAM DiagonalTallyGather

/-- One source for a lookup digit, given before the packet placement is known. -/
inductive Reference
  | literal (b : Bool)
  | packet (offset : ℕ)
  deriving DecidableEq

/-- A literal uses one of the two shared constant words. A packet offset is relative to
the actual packet bank selected by the current team's ownership record. -/
def Reference.address (base zeroAddr oneAddr : ℕ) : Reference → ℕ
  | .literal false => zeroAddr
  | .literal true => oneAddr
  | .packet k => base+k

/-- Compact native encoding in one public word. -/
def Reference.code : Reference → ℕ
  | .literal b => b.toNat
  | .packet k => k+2

variable {n b h K s D w : ℕ}

/-- The fixed numeric argument length of every lookup for this identity. -/
noncomputable def argumentWidth (n b h K s : ℕ) : ℕ :=
  selectorWidth n K h+Nat.clog 2 (Fintype.card (Vertex (n+1)))+maximumWidth n b h K s

/-- Static relative addresses, padding and vertex digits for one finite lookup template. -/
noncomputable def recipe (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) : List Reference :=
  (List.ofFn fun j : Fin (selectorWidth n K h) => Reference.packet j.val).reverse ++
  (prefixDigits (vertexOrder _) v).map Reference.literal ++
  List.replicate (maximumWidth n b h K s-rowWidth u v b s) (.literal false) ++
  (List.ofFn fun k => Reference.packet (rowOffset u v ((bitOrder u v b s).symm k))).reverse

theorem recipe_length (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    (recipe u v b s).length = argumentWidth n b h K s := by
  have h := rowWidth_le u v b s
  simp [recipe,argumentWidth,prefixDigits]; omega

/-- Field values actually resident at the indicated physical packet base. Every
selector word has the finite radix encoding, and the reads of all supply endpoints
agree because they use the shared address for the edge. -/
structure BankAt (m : Memory w) (base : ℕ) (u : Selector n K h)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : Prop where
  /-- The common packet selector in the fixed prefix. -/
  selector : ∀ j : Fin (selectorWidth n K h), (m (base+j.val)).val =
    ((VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat
  /-- Both demand endpoint banks. -/
  demand : ∀ e j, (m (base+demandOffset n b h K e j)).val = (x e j).toNat
  /-- One supply word per directed edge. -/
  supply : ∀ e j, (m (base+supplyOffset n b h K s e j.val)).val = (z e j).toNat

/-- Local condition on the words a single owned cube vertex can actually read. Remote
ends and nonincident supply cables may occupy no initialized words on this team. -/
structure VertexAt (m : Memory w) (base : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : Prop where
  /-- The common selector is available at the owner. -/
  selector : ∀ j : Fin (selectorWidth n K h), (m (base+j.val)).val =
    ((VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat
  /-- The attached demand ends are local to the vertex. -/
  demand : ∀ e : Ends n, (if e.2 then stop e.1 else start e.1) = v → ∀ j,
    (m (base+demandOffset n b h K e j)).val = (x e j).toNat
  /-- Incident supply bits come either from the same group or the shared cut. -/
  supply : ∀ e : Edge (n+1), e.1=v ∨ head e=v → ∀ j,
    (m (base+supplyOffset n b h K s e j.val)).val = (z e j).toNat

/-- A complete physical packet bank induces every one of its local views. -/
theorem BankAt.atVertex {m : Memory w} {base : ℕ} {u : Selector n K h}
    {x : Ends n → Fin (h*b) → Bool} {z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool}
    (h : BankAt m base u x z) (v : Vertex (n+1)) : VertexAt m base u v x z :=
  ⟨h.selector,fun e _ => h.demand e,fun e _ => h.supply e⟩

/-- Concrete arguments to the table at a vertex of this physical packet. -/
def packetEntry (D b s : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    TableEntry n b h K s := ⟨u,v,packetRow D b s u v (fun i => z i.val) (fun i => x i.val)⟩

/-- Native reference words read exactly the bits of the actual packet table position. -/
theorem recipe_reads_at (m : Memory w) (base zeroAddr oneAddr : ℕ) (u : Selector n K h)
    (v : Vertex (n+1)) (x : Ends n → Fin (h*b) → Bool)
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (hb : VertexAt m base u v x z) (hzero : (m zeroAddr).val = 0) (hone : (m oneAddr).val = 1) :
    ((recipe u v b s).map fun r => (m (r.address base zeroAddr oneAddr)).val) =
      (lookupDigits (selectorOrder n K h) (vertexOrder _) (packetEntry D b s u v x z)).map Bool.toNat := by
  have lit (b : Bool) : (m ((Reference.literal b).address base zeroAddr oneAddr)).val = b.toNat := by
    cases b <;> assumption
  have selectorEq :
      (List.ofFn fun j : Fin (selectorWidth n K h) => (m (base+j.val)).val) =
        List.ofFn (fun j : Fin (selectorWidth n K h) => ((VPVNP.RAMSerialization.wordBits _
          ⟨(selectorOrder n K h u).val,(selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat) :=
    congrArg List.ofFn (funext hb.selector)
  have rowEq (k : RowBit u v b s) :
      (m (base+rowOffset u v k)).val = (rowBits u v b s (packetEntry D b s u v x z).2.2 k).toNat := by
    change _ = (rowBits u v b s (packetRow D b s u v (fun i => z i.val) (fun i => x i.val)) k).toNat
    rw [packetRow_bits (D := D) (s := s) (b := b) u v (fun i => z i.val) (fun i => x i.val) k]
    cases k with
    | inl j =>
      cases j with
      | inl j => exact hb.demand (j.1.val,false) j.1.property j.2
      | inr j => exact hb.demand (j.1.val,true) j.1.property j.2
    | inr j =>
      cases j with
      | inl j => exact hb.supply _ (.inl j.1.property) j.2
      | inr j => exact hb.supply _ (.inr j.1.property) j.2
  have atPacket (i : ℕ) : (Reference.packet i).address base zeroAddr oneAddr = base+i := rfl
  simp only [recipe,lookupDigits,packetEntry,List.map_append,List.map_reverse,List.map_ofFn,
    Function.comp_def,atPacket,List.map_replicate,lit,prefixDigits,
    VPVNP.BurstRAM.wordBits,physicalDigits,selectorEq]
  simp only [rowEq,packetEntry]
  rfl

/-- A complete bank also realizes every vertex's recipe. -/
theorem recipe_reads (m : Memory w) (base zeroAddr oneAddr : ℕ) (u : Selector n K h)
    (v : Vertex (n+1)) (x : Ends n → Fin (h*b) → Bool)
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (hb : BankAt m base u x z) (hzero : (m zeroAddr).val = 0) (hone : (m oneAddr).val = 1) :
    ((recipe u v b s).map fun r => (m (r.address base zeroAddr oneAddr)).val) =
      (lookupDigits (selectorOrder n K h) (vertexOrder _) (packetEntry D b s u v x z)).map Bool.toNat :=
  recipe_reads_at m base zeroAddr oneAddr u v x z (hb.atVertex v) hzero hone

/-- Fixed size of the row-ID directory: no lookup index exceeds this many slots. -/
theorem lookupIndex_lt (e : TableEntry n b h K s) :
    lookupIndex (selectorOrder n K h) (vertexOrder _) e < 2^argumentWidth n b h K s := by
  rw [← lookupDigits_index]
  let bs := lookupDigits (selectorOrder n K h) (vertexOrder _) e
  have hv := VPVNP.TapeWord.value_lt bs.reverse
  have hr := readDigits_reverse bs.reverse
  simp only [List.reverse_reverse,List.length_reverse] at hv hr
  have len : bs.length = argumentWidth n b h K s := by
    have h := rowWidth_le e.1 e.2.1 b s
    simp [bs,lookupDigits,prefixDigits,physicalDigits,argumentWidth,selectorWidth]; omega
  rw [← hr,len] at hv
  exact hv

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyPacketLookupLoop.lean
section

/-! # Exact native execution over the selected packet vertices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacket

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open private refs_congr from OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun

variable {w : ℕ}

/-- Bounds for the packet descriptor, every referenced bit, and the selected ID table word. -/
def supplied (m : Memory w) (table limit : ℕ) : ℕ → List Request → Prop
  | _, [] => True
  | p, r::rs => p+2 ≤ limit ∧ r.start+r.digits.length ≤ limit ∧
    (∀ d ∈ r.digits, d.1 < limit) ∧ table+r.index < limit ∧ r.resident m p ∧
    supplied m table limit (p+2) rs

private theorem supplied_congr (m m' : Memory w) (table limit p : ℕ) (rs : List Request)
    (he : ∀ i < limit, m' i = m i) (h : supplied m table limit p rs) : supplied m' table limit p rs := by
  induction rs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨hp,hd,href,ht,⟨a,b,c⟩,tail⟩ := h
    exact ⟨hp,hd,href,ht,⟨(congrArg Fin.val (he p (by omega))).trans a,
      (congrArg Fin.val (he _ (by omega))).trans b,refs_congr m m' _ _ _ he c hd href⟩,
      ih _ tail⟩

/-- Successive selected ID words in the actual output array. -/
def selectedWords (m : Memory w) : ℕ → List (Word w) → Memory w
  | _, [] => m
  | d, x::xs => selectedWords (Function.update m d x) (d+1) xs

theorem selectedWords_before (m : Memory w) (d a : ℕ) (xs : List (Word w)) (ha : a<d) :
    selectedWords m d xs a = m a := by
  induction xs generalizing m d with
  | nil => rfl
  | cons x xs ih =>
    rw [selectedWords,ih _ _ (by omega),Function.update_of_ne ha.ne]

/-- Exact one-word output per owned vertex. -/
theorem selectedWords_at (m : Memory w) (d : ℕ) (xs : List (Word w))
    (i : ℕ) (hi : i<xs.length) : selectedWords m d xs (d+i) = xs[i] := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [selectedWords,selectedWords_before _ (d+1) d _ (by omega)]
    | succ i =>
      rw [selectedWords,show d+(i+1) = (d+1)+i by omega,ih _ _ _ (by simpa using hi)]
      rfl

private theorem loop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (rs : List Request) (p stop dst table limit : ℕ) (hs : ready s p stop dst table)
    (hr : supplied m table limit p rs) (hsep : limit ≤ dst) (hend : p+2*rs.length = stop)
    (hroom : dst+rs.length < 2^w) :
    ∃ es t, Runs pub mac loop s m es t (selectedWords m dst (rs.map fun r => m (table+r.index))) ∧
      traceCost es ≤ 11*rs.length+8*(rs.map fun r => r.digits.length).sum+1 ∧
      ready t stop stop (dst+rs.length) table := by
  induction rs generalizing s m p dst with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hend
    refine ⟨_,s,.whileDone (by change ¬(s 40).val < (s 41).val; rw [hs.1,hs.2.1,hend]; omega),?_,?_⟩
    · simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
    · simpa [hend] using hs
  | cons r rs ih =>
    obtain ⟨_,_,_,hTable,resident,tail⟩ := hr
    have hstop : stop < 2^w := hs.2.1 ▸ (s 41).isLt
    simp only [List.length_cons,Nat.mul_succ] at hend hroom
    obtain ⟨a,t,ra,ha,ht⟩ := body_runs pub mac s m r p stop dst table hs resident (by omega)
      (by omega) (by omega)
    let mt := Function.update m dst (m (table+r.index))
    have preserve (i : ℕ) (hi : i<limit) : mt i = m i := Function.update_of_ne (by omega) ..
    have hr' := supplied_congr m mt table limit (p+2) rs preserve tail
    obtain ⟨b,z,rb,hb,hz⟩ := ih t mt (p+2) (dst+1) ht hr' (by omega) (by omega) (by omega)
    have stable : (rs.map fun q => mt (table+q.index)) = rs.map fun q => m (table+q.index) := by
      apply List.map_congr_left
      intro q hq
      have loc (rs : List Request) (ptr : ℕ) (hr : supplied m table limit ptr rs)
          (hq : q ∈ rs) : table+q.index < limit := by
        induction rs generalizing ptr with
        | nil => simp at hq
        | cons z zs ih =>
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hr.2.2.2.1
          · exact ih _ hr.2.2.2.2.2 hm
      exact preserve _ (loc rs (p+2) tail hq)
    rw [stable] at rb
    refine ⟨_,z,.whileStep (by change (s 40).val < (s 41).val; rw [hs.1,hs.2.1]; omega) ra rb,?_,?_⟩
    · change 1+traceCost (a++b) ≤ _
      rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add]
      omega
    · simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hz

/-- The four directory words accessed by the fixed packet table routine. -/
def frameAt (pub : Arg → Word w) (m : Memory w) (p dst table n : ℕ) : Prop :=
  (m ((pub 0).val+45)).val = p ∧ (m ((pub 0).val+46)).val = n ∧
    (m ((pub 0).val+47)).val = table ∧ (m ((pub 0).val+71)).val = dst

/-- Run the compiled table on the actual list of owned packet vertices, producing
exactly the IDs retrieved from the finite table. The loop's digits come only from the
referenced selector, vertex, shared demand and supply banks and the two literal words. -/
theorem packetLookup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rs : List Request) (p dst table limit : ℕ)
    (hf : frameAt pub m p dst table rs.length) (hs : supplied m table limit p rs)
    (hsep : limit ≤ dst) (hdir : (pub 0).val+71 < 2^w)
    (hptr : p+2*rs.length < 2^w) (hout : dst+rs.length < 2^w) :
    ∃ es t, Runs pub mac packetLookup s m es t (selectedWords m dst (rs.map fun r => m (table+r.index))) ∧
      traceCost es ≤ setup.slots+11*rs.length+8*(rs.map fun r => r.digits.length).sum+1 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨hp,hn,hTab,hd⟩ := hf
  have hw : w ≠ 0 := by rintro rfl; simp at hdir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [setup,readFrame,Code.block,Code.evalNat,Code.safeReadOnly,readings,Function.update,addressOp,
      addressOpFits,hp,hn,hw]; omega
  obtain ⟨a,t,ra,ha,ht⟩ := Code.runReadOnly setup pub mac m s safe
  have loaded : ready t p (p+2*rs.length) dst table := by
    change readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧ readings t 63 = _
    rw [ht]
    simp [setup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,hp,hd,hTab,hn,two_mul]
  obtain ⟨b,z,rb,hb,_⟩ := loop_runs pub mac t m rs p _ dst table limit loaded hs hsep rfl hout
  have run := ra.seq rb
  refine ⟨_,_,run,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary packetLookup = true by decide) run⟩
  rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega

end DiagonalTallyPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyPacketEmit.lean
section

/-!
# Emitting physical packet lookup operands from the owned triples

The ownership scan emits triples (packet base, selector number, vertex number). The first
native loop writes a begin/end pair for each row. The second resolves each digit's
fixed recipe into a literal word address or a relative packet address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

/-- The frame fields for the generated operand vectors. -/
structure Frame where
  /-- The number of owned packet vertices. -/
  count : ℕ
  /-- First input triple. -/
  triples : ℕ
  /-- Start of fixed relative recipes indexed by selector, vertex and digit. -/
  recipes : ℕ
  /-- First generated absolute bit reference. -/
  refs : ℕ
  /-- First generated row descriptor. -/
  descriptors : ℕ
  /-- Word holding literal zero. -/
  zeroAddr : ℕ
  /-- Word holding literal one. -/
  oneAddr : ℕ
  /-- Digits in every fixed lookup argument. -/
  width : ℕ
  /-- Cardinality of the cube vertex alphabet. -/
  vertices : ℕ

/-- Initial values of the native frame fields. -/
def Frame.resident (f : Frame) (pub : Arg → ℕ) (m : ℕ → ℕ) : Prop :=
  let a := pub 0
  m (a+46) = f.count ∧ m (a+78) = f.triples ∧ m (a+79) = f.recipes ∧
    m (a+80) = f.refs ∧ m (a+45) = f.descriptors ∧ m (a+81) = f.zeroAddr ∧
    m (a+82) = f.oneAddr ∧ m (a+83) = f.width ∧ m (a+84) = f.vertices

/-- Shared row-major recipe location for the selected cube vertex and digit. -/
def Frame.recipeAddr (f : Frame) (m : ℕ → ℕ) (i j : ℕ) : ℕ :=
  f.recipes+(m (f.triples+3*i+1)*f.vertices+m (f.triples+3*i+2))*f.width+j

/-- Address represented by one code from the fixed finite recipe table. -/
def Frame.resolve (f : Frame) (base code : ℕ) : ℕ :=
  if code=0 then f.zeroAddr else if code=1 then f.oneAddr else base+(code-2)

/-- Result of the absolute-address computation for one flattened reference. -/
def Frame.refValue (f : Frame) (m : ℕ → ℕ) (k : ℕ) : ℕ :=
  f.resolve (m (f.triples+3*(k/f.width))) (m (f.recipeAddr m (k/f.width) (k%f.width)))

/-- Word of the flattened begin/end descriptor array. -/
def Frame.descValue (f : Frame) (k : ℕ) : ℕ := f.refs+(k/2+k%2)*f.width

/-- A prefix of an output array as an actual memory update. -/
def written (dst : ℕ) (output : ℕ → ℕ) (m : ℕ → ℕ) (n a : ℕ) : ℕ :=
  if dst ≤ a ∧ a-dst<n then output (a-dst) else m a

theorem written_at (dst : ℕ) (output m : ℕ → ℕ) {n i : ℕ} (hi : i<n) :
    written dst output m n (dst+i) = output i := by simp [written,hi]

theorem written_before (dst : ℕ) (output m : ℕ → ℕ) {n i : ℕ} (hi : i<dst) :
    written dst output m n i = m i := by simp [written,Nat.not_le_of_lt hi]

/-- The next word write extends the physical prefix by one. -/
theorem written_step (dst : ℕ) (out m : ℕ → ℕ) (i : ℕ) :
    Function.update (written dst out m i) (dst+i) (out i) = written dst out m (i+1) := by
  funext a
  by_cases he : a=dst+i
  · subst a; simp [written]
  · rw [Function.update_of_ne he]
    unfold written; split_ifs <;> first | rfl | omega

/-- Read the native directory and prepare both flattened loop bounds. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,
  readFrame 4 62 63 46,readFrame 5 62 63 78,readFrame 6 62 63 79,readFrame 7 62 63 80,
  readFrame 8 62 63 45,readFrame 9 62 63 81,readFrame 10 62 63 82,readFrame 11 62 63 83,
  readFrame 12 62 63 84,.binary .add 13 4 4,.binary .mul 14 4 11,.copy 15 0]

/-- One half of a row descriptor: use the row number and side to compute its begin or end. -/
def descStep : Code := .block [
  .binary .div 16 15 2,.binary .mod 17 15 2,.binary .add 16 16 17,.binary .mul 16 16 11,
  .binary .add 16 7 16,.binary .add 17 8 15,.store 17 16,.binary .add 15 15 1]

/-- Use the flattened reference index to locate its triple and selected recipe slot. -/
def selectRef : Code := .block [
  .binary .div 16 15 11,.binary .mod 17 15 11,.binary .mul 16 3 16,.binary .add 16 5 16,
  .load 18 16,.binary .add 16 16 1,.load 19 16,.binary .add 16 16 1,.load 20 16,
  .binary .mul 19 19 12,.binary .add 19 19 20,.binary .mul 19 19 11,
  .binary .add 19 6 19,.binary .add 19 19 17,.load 21 19]

/-- Relocate a literal or relative packet address according to the static recipe. -/
def resolveRef : Code := .ifEq 21 0 (.copy 22 9) (.ifEq 21 1 (.copy 22 10)
  (.seq (.binary .sub 22 21 2) (.binary .add 22 18 22)))

/-- Store the computed absolute address and advance the flattened reference cursor. -/
def storeRef : Code := .block [.binary .add 23 7 15,.store 23 22,.binary .add 15 15 1]

/-- Compute and write the next actual packet argument source. -/
def refStep : Code := .seq selectRef (.seq resolveRef storeRef)

/-- Produce all reference operands from the triples, before reading the selected IDs. -/
def emitReferences : Code := .block [setup,.whileLt 15 13 descStep,.copy 15 0,.whileLt 15 14 refStep]

/-- The immutable source tables precede both outputs, and all reached addresses fit
the actual word space. The directory's fixed recipe contents can be shared among all teams. -/
structure Frame.Fits (f : Frame) (m : ℕ → ℕ) (w frame : ℕ) : Prop where
  /-- Full runtime frame is below the fresh arrays. -/
  frameBefore : frame+85 ≤ f.descriptors
  /-- The triple stream is below the generated descriptors. -/
  triplesBefore : f.triples+3*f.count ≤ f.descriptors
  /-- Every needed fixed recipe entry is below the generated descriptors. -/
  recipesBefore : ∀ i < f.count, ∀ j < f.width, f.recipeAddr m i j < f.descriptors
  /-- The two distinct output arrays are in increasing order. -/
  outputs : f.descriptors+2*f.count ≤ f.refs
  /-- The final output sentinel fits. -/
  room : f.refs+f.count*f.width < 2^w
  /-- Packet-relative physical bit addresses fit, including those from delivered triples. -/
  digit : ∀ k < f.count*f.width, f.refValue m k < 2^w
  /-- Every selected slice number fits, including when the cube table has no lookup digits. -/
  slice : ∀ i < f.count, m (f.triples+3*i+1)*f.vertices+m (f.triples+3*i+2) < 2^w

/-- Loop registers shared by the two consecutive table writers. -/
structure State (f : Frame) (i : ℕ) (z : NatState) : Prop where
  zeroEq : z.reg 0 = 0
  oneEq : z.reg 1 = 1
  twoEq : z.reg 2 = 2
  threeEq : z.reg 3 = 3
  count : z.reg 4 = f.count
  triples : z.reg 5 = f.triples
  recipes : z.reg 6 = f.recipes
  refs : z.reg 7 = f.refs
  descriptors : z.reg 8 = f.descriptors
  zeroAddr : z.reg 9 = f.zeroAddr
  oneAddr : z.reg 10 = f.oneAddr
  width : z.reg 11 = f.width
  vertices : z.reg 12 = f.vertices
  numDesc : z.reg 13 = 2*f.count
  numRefs : z.reg 14 = f.count*f.width
  cursor : z.reg 15 = i

/-- Equality of the protected frame registers suffices to retain the whole loop state. -/
theorem State.preserve {f : Frame} {i j : ℕ} {z z' : NatState} (hs : State f i z)
    (h : ∀ r : Reg, r.val < 15 → z'.reg r = z.reg r) (hj : z'.reg 15 = j) : State f j z' := by
  constructor
  all_goals first | exact hj | rw [h _ (by decide)]; first
    | exact hs.zeroEq | exact hs.oneEq | exact hs.twoEq | exact hs.threeEq | exact hs.count
    | exact hs.triples | exact hs.recipes | exact hs.refs | exact hs.descriptors
    | exact hs.zeroAddr | exact hs.oneAddr | exact hs.width | exact hs.vertices
    | exact hs.numDesc | exact hs.numRefs

/-- One descriptor step reaches the exact new prefix. -/
theorem descStep_runs {w : ℕ} (f : Frame) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (orig : ℕ → ℕ) (i : ℕ) (hi : i<2*f.count)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (mem : readings m = written f.descriptors f.descValue orig i) :
    BoundedRun pub mac descStep s m descStep.slots (fun z => State f (i+1) z ∧
      z.mem = written f.descriptors f.descValue orig (i+1)) := by
  let z := NatState.ofWords s m
  change State f i z at state
  have initial := state
  obtain ⟨_,h1,h2,_,_,_,_,h7,h8,_,_,h11,_,_,_,h15⟩ := state
  have divBound : i/2+i%2 ≤ f.count := by omega
  have hd := Nat.mul_le_mul_right f.width divBound
  have hw := fit.room
  have hout := fit.outputs
  have safe : descStep.fixedSafe w (readings pub) z := by
    simp [descStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,h1,h2,h7,h8,h11,h15]; omega
  apply (descStep.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change State f (i+1) (descStep.fixedEval (readings pub) z) ∧
    (descStep.fixedEval (readings pub) z).mem = _
  constructor
  · apply State.preserve (i := i) (z := z) (by assumption)
    · exact Code.fixedEval_protected _ _ _ (show descStep.protects 15 = true by decide)
    · simp [descStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h15,h1]
  · change z.mem = written f.descriptors f.descValue orig i at mem
    simp [descStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h2,h7,h8,h11,h15]
    rw [mem]
    exact written_step _ _ _ _

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyPacketEmitRef.lean
section

/-! # Native computation of each packet-relative address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ}

private theorem read_preserves_state (c : Code) (pub : Arg → Word w) (m : Memory w)
    (s t : Bank w) (f : Frame) (i : ℕ) (state : State f i (.ofWords s m))
    (hc : c.protects 16 = true) (he : readings t = c.evalNat (readings pub) (readings m) (readings s)) :
    State f i (.ofWords t m) := by
  have hr (r : Reg) (h : r.val<16) : readings t r = readings s r := by
    rw [he,c.evalNat_protected _ _ _ hc r h]
  apply state.preserve (fun r h => hr r (by omega))
  exact (hr 15 (by decide)).trans state.cursor

private theorem select_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (orig : ℕ → ℕ) (i : ℕ) (hi : i<f.count*f.width)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (unchanged : ∀ a < f.descriptors, readings m a = orig a) :
    ∃ es t, Runs pub mac selectRef s m es t m ∧ traceCost es ≤ selectRef.slots ∧
      State f i (.ofWords t m) ∧ readings t 18 = orig (f.triples+3*(i/f.width)) ∧
      readings t 21 = orig (f.recipeAddr orig (i/f.width) (i%f.width)) := by
  have initial := state
  obtain ⟨_,h1,_,h3,_,h5,h6,_,_,_,_,h11,h12,_,_,h15⟩ := state
  change readings s 1 = _ at h1
  change readings s 3 = _ at h3
  change readings s 5 = _ at h5
  change readings s 6 = _ at h6
  change readings s 11 = _ at h11
  change readings s 12 = _ at h12
  change readings s 15 = _ at h15
  have hw : 0<f.width := by by_contra! h; rw [show f.width=0 by omega,Nat.mul_zero] at hi; omega
  have hrow : i/f.width<f.count := (Nat.div_lt_iff_lt_mul hw).mpr hi
  have hdigit := Nat.mod_lt i hw
  have htr := fit.triplesBefore
  have hdir := fit.outputs
  have hroom := fit.room
  have hBase := unchanged (f.triples+3*(i/f.width)) (by omega)
  have hSel := unchanged (f.triples+3*(i/f.width)+1) (by omega)
  have hVert := unchanged (f.triples+3*(i/f.width)+2) (by omega)
  have hRecipe := fit.recipesBefore (i/f.width) hrow (i%f.width) hdigit
  have hCode := unchanged _ hRecipe
  have hSlice := fit.slice (i/f.width) hrow
  unfold Frame.recipeAddr at hRecipe hCode
  have safe : selectRef.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [selectRef,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOp,addressOpFits,
      h1,h3,h5,h6,h11,h12,h15,hSel,hVert,hw]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly selectRef pub mac m s safe
  refine ⟨es,t,r,hc,read_preserves_state selectRef pub m s t f i initial (by decide) ht,?_⟩
  rw [ht]
  simp [selectRef,Code.block,Code.evalNat,Function.update,addressOp,h1,h3,h5,h6,h11,h12,h15,
    hBase,hSel,hVert,hCode,Frame.recipeAddr]

private theorem resolve_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (i base code : ℕ) (state : State f i (.ofWords s m))
    (h18 : readings s 18 = base) (h21 : readings s 21 = code)
    (hfit : f.resolve base code < 2^w) :
    ∃ es t, Runs pub mac resolveRef s m es t m ∧ traceCost es ≤ resolveRef.slots ∧
      State f i (.ofWords t m) ∧ readings t 22 = f.resolve base code := by
  have h0 : readings s 0 = 0 := state.zeroEq
  have h1 : readings s 1 = 1 := state.oneEq
  have h2 : readings s 2 = 2 := state.twoEq
  have h9 : readings s 9 = f.zeroAddr := state.zeroAddr
  have h10 : readings s 10 = f.oneAddr := state.oneAddr
  have spec : resolveRef.safeReadOnly w (readings pub) (readings m) (readings s) ∧
      resolveRef.evalNat (readings pub) (readings m) (readings s) 22 = f.resolve base code := by
    by_cases hz : code=0 <;> by_cases ho : code=1 <;>
      simp_all [resolveRef,Code.safeReadOnly,Code.evalNat,Frame.resolve,Function.update,addressOpFits,addressOp]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly resolveRef pub mac m s spec.1
  exact ⟨es,t,r,hc,read_preserves_state resolveRef pub m s t f i state (by decide) ht,
    (congrFun ht 22).trans spec.2⟩

/-- Fetch and relocate the current digit's reference, and write that word into the
generated vector. The earlier prefix and each protected register survive. -/
theorem refStep_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (orig previous : ℕ → ℕ) (i : ℕ) (hi : i<f.count*f.width)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (unchanged : ∀ a < f.descriptors, readings m a = orig a)
    (mem : readings m = written f.refs (f.refValue orig) previous i) :
    BoundedRun pub mac refStep s m refStep.slots (fun z => State f (i+1) z ∧
      z.mem = written f.refs (f.refValue orig) previous (i+1)) := by
  obtain ⟨a,t,ra,ha,ht,t18,t21⟩ := select_runs pub mac s m f orig i hi fit state unchanged
  obtain ⟨b,u,rb,hb,hu,u22⟩ := resolve_runs pub mac t m f i _ _ ht t18 t21 (fit.digit i hi)
  change readings u 22 = f.refValue orig i at u22
  let z := NatState.ofWords u m
  change State f i z at hu
  have h1 := hu.oneEq
  have h7 := hu.refs
  have h15 := hu.cursor
  change z.reg 22 = _ at u22
  have room := fit.room
  have safe : storeRef.fixedSafe w (readings pub) z := by
    simp [storeRef,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOp,addressOpFits,h7,h15,h1]; omega
  obtain ⟨c,y,my,rc,hc,eq⟩ := storeRef.runFixed pub mac u m safe
  refine ⟨_,y,my,ra.seq (rb.seq rc),?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ selectRef.slots+(resolveRef.slots+storeRef.slots)
    omega
  · rw [eq]
    change State f (i+1) (storeRef.fixedEval (readings pub) z) ∧
      (storeRef.fixedEval (readings pub) z).mem = _
    constructor
    · apply hu.preserve (Code.fixedEval_protected _ _ _ (show storeRef.protects 15 = true by decide))
      simp [storeRef,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h15,h1]
    · change z.mem = written f.refs (f.refValue orig) previous i at mem
      simp [storeRef,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h7,h15,u22]
      rw [mem,written_step]

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyPacketEmitRun.lean
section

/-! # Returning native execution for all owned packet argument references -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ}

/-- Memory after the complete descriptor and reference arrays have been written. -/
def Frame.image (f : Frame) (orig : ℕ → ℕ) : ℕ → ℕ :=
  written f.refs (f.refValue orig) (written f.descriptors f.descValue orig (2*f.count)) (f.count*f.width)

/-- Physical addresses preceding both output arrays retain their original values. -/
theorem Frame.image_before (f : Frame) (m : ℕ → ℕ) (hd : f.descriptors ≤ f.refs) (a : ℕ)
    (h : a < f.descriptors) : f.image m a = m a := by
  rw [Frame.image,written_before _ _ _ (h.trans_le hd),written_before _ _ _ h]

/-- An entire generated digit-address vector is in the bank starting at slot 80. -/
theorem Frame.image_ref (f : Frame) (m : ℕ → ℕ) (i : ℕ) (hi : i < f.count*f.width) :
    f.image m (f.refs+i) = f.refValue m i := written_at _ _ _ hi

/-- The end pointers and start pointers for all vertices are in the descriptor bank. -/
theorem Frame.image_descriptor (f : Frame) (m : ℕ → ℕ) (h : f.descriptors+2*f.count ≤ f.refs)
    (i : ℕ) (hi : i<2*f.count) : f.image m (f.descriptors+i) = f.descValue i := by
  rw [Frame.image,written_before _ _ _ (by omega),written_at _ _ _ hi]

set_option maxRecDepth 4000 in
private theorem setup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (hr : f.resident (readings pub) (readings m))
    (fit : f.Fits (readings m) w (pub 0).val) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ State f 0 (.ofWords t m) := by
  obtain ⟨count,triples,recipes,refs,desc,zeroAddr,oneAddr,width,vertices⟩ := hr
  have dir : readings pub 0+84 < 2^w := by
    change (pub 0).val+84 < _
    have := fit.frameBefore; have := fit.outputs; have := fit.room; omega
  have space := fit.room
  have hd := fit.outputs
  have hw : w ≠ 0 := by rintro rfl; simp at dir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,count,width,hw]; omega
  obtain ⟨es,t,r,hc,ht⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,hc,?_⟩
  constructor
  all_goals
    change readings t _ = _
    rw [ht]
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,Function.update,addressOp,
      count,triples,recipes,refs,desc,zeroAddr,oneAddr,width,vertices,two_mul]

/-- The actual finite native table resolves every owned triple and static recipe.
No dynamic bit-address vector is assumed on entry. -/
theorem emitReferences_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (hr : f.resident (readings pub) (readings m))
    (fit : f.Fits (readings m) w (pub 0).val) :
    ∃ es t m', Runs pub mac emitReferences s m es t m' ∧
      traceCost es ≤ setup.slots+(2*f.count)*(descStep.slots+1)+1+1+
        (f.count*f.width)*(refStep.slots+1)+1 ∧
      readings m' = f.image (readings m) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  let orig := readings m
  obtain ⟨a,t,ra,ha,ht⟩ := setup_runs pub mac s m f hr fit
  let I (i : ℕ) (z : NatState) := State f i z ∧ z.mem = written f.descriptors f.descValue orig i
  have hI : I 0 (.ofWords t m) := ⟨ht,by funext k; simp [written,orig,NatState.ofWords]⟩
  obtain ⟨b,u,mu,rb,hb,hu⟩ := run_counted_loop pub mac 15 13 descStep (2*f.count) descStep.slots I
    (fun _ _ h => ⟨h.1.cursor,h.1.numDesc⟩)
    (fun i hi su mu h => descStep_runs f pub mac su mu orig i hi fit h.1 h.2) 0 (by omega) t m hI
  let previous := written f.descriptors f.descValue orig (2*f.count)
  have mPrev : readings mu = previous := hu.2
  have hc : (Code.copy 15 0).safeReadOnly w (readings pub) (readings mu) (readings u) := trivial
  obtain ⟨c,y,rc,hc',cy⟩ := (Code.copy 15 0).runReadOnly pub mac mu u hc
  have hReset : State f 0 (.ofWords y mu) := by
    apply hu.1.preserve
    · intro j hj
      change readings y j = readings u j
      rw [cy]
      exact (Code.copy 15 0).evalNat_protected _ _ _ (by decide) j hj
    · change readings y 15 = 0
      rw [cy]; simp only [Code.evalNat,Function.update_self]; exact hu.1.zeroEq
  let J (i : ℕ) (z : NatState) := State f i z ∧ z.mem = written f.refs (f.refValue orig) previous i
  have hJ : J 0 (.ofWords y mu) := ⟨hReset,by funext k; simp [written,NatState.ofWords,mPrev]⟩
  have step (i : ℕ) (hi : i<f.count*f.width) (sy : Bank w) (my : Memory w)
      (h : J i (.ofWords sy my)) :
      BoundedRun pub mac refStep sy my refStep.slots (J (i+1)) := by
    apply refStep_runs pub mac sy my f orig previous i hi fit h.1 _ h.2
    intro k hk
    change (NatState.ofWords sy my).mem k = orig k
    rw [h.2,written_before _ _ _ (by have := fit.outputs; omega)]
    exact written_before _ _ _ hk
  obtain ⟨d,z,mz,rd,hd,hz⟩ := run_counted_loop pub mac 15 14 refStep (f.count*f.width) refStep.slots J
    (fun _ _ h => ⟨h.1.cursor,h.1.numRefs⟩) step 0 (by omega) y mu hJ
  have run : Runs pub mac emitReferences s m (a++(b++(c++d))) z mz := ra.seq (rb.seq (rc.seq rd))
  refine ⟨_,z,mz,run,?_,hz.2,DiagonalTallyRAM.ordinary_run (by decide) run⟩
  unfold traceCost
  simp only [VPVNP.RAMBuckets.cost_append]
  change traceCost a+(traceCost b+(traceCost c+traceCost d)) ≤ _
  simp only [Nat.sub_zero] at hb hd
  change traceCost c ≤ 1 at hc'
  omega

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyPacketEvidence.lean
section

/-! # Interpreting the emitted references at an owned cube vertex -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA Cube Cube.Tally VPVNP.MotifBase DiagonalTallyGather
open DiagonalTallyMaterialize (digitRefsAt)

variable {n b h K s D w : ℕ}

/-- The selected packet term and the physical assignment at one owned vertex.
Only attached ends and incident edges are required by the native execution. -/
structure Visit (n b h K s : ℕ) where
  /-- Runtime address of this packet’s bit bank. -/
  base : ℕ
  /-- Selected cube summand supplied to all incident groups. -/
  selector : Selector n K h
  /-- Cube vertex owned by the current processor group. -/
  vertex : Vertex (n+1)
  /-- Demand-end words of the assigned packet. -/
  ends : Ends n → Fin (h*b) → Bool
  /-- One shared assignment for each directed supply edge. -/
  supply : (e : Edge (n+1)) → Fin (payload (onEdge s) selector.2 e) → Bool

/-- The row of the genuine cube table for this visit. -/
def Visit.entry (v : Visit n b h K s) (D : ℕ) : TableEntry n b h K s :=
  packetEntry D b s v.selector v.vertex v.ends v.supply

/-- The reference vector with its physical addresses and the bits reached in the source bank. -/
noncomputable def Visit.request (v : Visit n b h K s) (f : Frame) (m : ℕ → ℕ) (i : ℕ) :
    DiagonalTallyPacket.Request :=
  ⟨f.refs+i*f.width,(recipe v.selector v.vertex b s).map fun r =>
    let a := r.address v.base f.zeroAddr f.oneAddr
    (a,decide (m a = 1))⟩

/-- The three runtime words written by the physical packet ownership scan. -/
def Visit.tripleAt (v : Visit n b h K s) (m : ℕ → ℕ) (p : ℕ) : Prop :=
  m p=v.base ∧ m (p+1)=(selectorOrder n K h v.selector).val ∧
    m (p+2)=(vertexOrder (n+1) v.vertex).val

/-- A single fixed relative recipe table shared by all packet instances and input lengths. -/
def Frame.recipeAt (f : Frame) (m : ℕ → ℕ) (n b h K s : ℕ) : Prop :=
  f.width = argumentWidth n b h K s ∧ f.vertices = Fintype.card (Vertex (n+1)) ∧
    ∀ (u : Selector n K h) (v : Vertex (n+1)) (j : ℕ) (hj : j<(recipe u v b s).length),
      m (f.recipes+((selectorOrder n K h u).val*f.vertices+(vertexOrder _ v).val)*f.width+j) =
        ((recipe u v b s)[j]).code

private theorem resolve_code (f : Frame) (base : ℕ) (r : Reference) :
    f.resolve base r.code = r.address base f.zeroAddr f.oneAddr := by
  cases r with
  | literal b => cases b <;> rfl
  | packet k =>
    simp [Frame.resolve,Reference.code,Reference.address,show k+2≠1 by omega]

/-- The generated pointer is the relocation of the fixed recipe for this selector and vertex. -/
theorem Visit.generatedRef (v : Visit n b h K s) (f : Frame) (m : ℕ → ℕ) (i : ℕ)
    (hFrame : f.recipeAt m n b h K s) (ht : v.tripleAt m (f.triples+3*i)) {j : ℕ} (hj : j<f.width) :
    f.refValue m (i*f.width+j) = ((recipe v.selector v.vertex b s)[j]'(by rw [recipe_length,← hFrame.1]; exact hj)).address
      v.base f.zeroAddr f.oneAddr := by
  have hw : 0<f.width := Nat.zero_lt_of_lt hj
  have hd : (i*f.width+j)/f.width = i := by
    simp [Nat.mul_comm i f.width,Nat.mul_add_div hw,Nat.div_eq_of_lt hj]
  have hm : (i*f.width+j)%f.width = j := by simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
  obtain ⟨hb,hs,hv⟩ := ht
  simp only [Frame.refValue,Frame.recipeAddr,hd,hm,hb,hs,hv]
  rw [hFrame.2.2 _ _ _ (by rw [recipe_length,← hFrame.1]; exact hj),resolve_code]

private theorem data_as_bits (xs : List ℕ) (ys : List Bool) (he : xs=ys.map Bool.toNat) :
    xs.map (fun a => decide (a=1)) = ys ∧ ∀ a ∈ xs, a=(decide (a=1)).toNat := by
  subst xs
  constructor
  · simp only [List.map_map]
    convert List.map_id ys
    funext b
    cases b <;> rfl
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl

/-- Every generated request has exactly the physical selected-ID lookup index. -/
theorem Visit.request_index (v : Visit n b h K s) (f : Frame) (m : Memory w) (i : ℕ)
    (hb : VertexAt m v.base v.selector v.vertex v.ends v.supply)
    (hzero : (m f.zeroAddr).val=0) (hone : (m f.oneAddr).val=1) (D : ℕ) :
    (v.request f (readings m) i).index = lookupIndex (selectorOrder n K h) (vertexOrder _) (v.entry D) := by
  have he := recipe_reads_at (D := D) m v.base f.zeroAddr f.oneAddr v.selector v.vertex v.ends v.supply hb hzero hone
  have h := (data_as_bits _ _ he).1
  simp only [List.map_map,Function.comp_def] at h
  rw [DiagonalTallyPacket.Request.index,Visit.request]
  simp only [List.map_map,Function.comp_def,readings]
  exact (congrArg (readDigits 0) h).trans (lookupDigits_index _ _ _)

private theorem refsAt_of_index (m : Memory w) (p : ℕ) (xs : List (ℕ × Bool))
    (h : ∀ j, (hj : j<xs.length) → (m (p+j)).val=xs[j].1 ∧ (m xs[j].1).val=xs[j].2.toNat) :
    digitRefsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    have head := h 0 (by simp)
    refine ⟨by simpa using head.1,by simpa using head.2,ih (p+1) ?_⟩
    intro j hj
    have hx := h j.succ (by simpa using hj)
    rw [List.getElem_cons_succ] at hx
    simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hx

/-- The concrete descriptor and digit vector written by the finite emitter satisfy the
full input predicate of the native lookup loop, with actual local vertex bits. -/
theorem Visit.resident_after_emit (v : Visit n b h K s) (f : Frame) (m m' : Memory w) (i : ℕ)
    (hi : i<f.count) (hFrame : f.recipeAt (readings m) n b h K s)
    (ht : v.tripleAt (readings m) (f.triples+3*i))
    (hb : VertexAt m v.base v.selector v.vertex v.ends v.supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (hbelow : ∀ r ∈ recipe v.selector v.vertex b s, r.address v.base f.zeroAddr f.oneAddr<f.descriptors)
    (hSep : f.descriptors+2*f.count ≤ f.refs) (he : readings m'=f.image (readings m)) :
    (v.request f (readings m) i).resident m' (f.descriptors+2*i) := by
  have len : (v.request f (readings m) i).digits.length = f.width := by
    simp [Visit.request,recipe_length,← hFrame.1]
  have hstart : readings m' (f.descriptors+2*i) = f.refs+i*f.width := by
    rw [he,f.image_descriptor _ hSep (2*i) (by omega)]
    simp [Frame.descValue]
  have hstop : readings m' (f.descriptors+2*i+1) = f.refs+i*f.width+f.width := by
    rw [he, Nat.add_assoc,f.image_descriptor _ hSep (2*i+1) (by omega)]
    simp [Frame.descValue,Nat.mul_add_div (by decide : 0<2),Nat.add_mul,Nat.add_assoc]
  refine ⟨hstart,?_,refsAt_of_index m' _ _ ?_⟩
  · rw [len]; exact hstop
  intro j hj
  rw [len] at hj
  have hlen : j<(recipe v.selector v.vertex b s).length := by rw [recipe_length,← hFrame.1]; exact hj
  let r := (recipe v.selector v.vertex b s)[j]
  have rmem : r ∈ recipe v.selector v.vertex b s := List.getElem_mem hlen
  let addr := r.address v.base f.zeroAddr f.oneAddr
  have hidx : i*f.width+j < f.count*f.width := by
    have h := Nat.mul_le_mul_right f.width hi
    rw [Nat.succ_mul] at h; omega
  have first : readings m' (f.refs+i*f.width+j) = addr := by
    rw [he,Nat.add_assoc,f.image_ref _ _ hidx,v.generatedRef f _ i hFrame ht hj]
  have current : readings m' addr = readings m addr := by
    rw [he,f.image_before _ (by omega) _ (hbelow r rmem)]
  have eq := recipe_reads_at (D := 0) m v.base f.zeroAddr f.oneAddr v.selector v.vertex v.ends v.supply hb hz ho
  have hv := (data_as_bits _ _ eq).2 (readings m addr) (List.mem_map.mpr ⟨r,rmem,rfl⟩)
  simp only [Visit.request,List.getElem_map]
  exact ⟨first,current.trans hv⟩

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyOperandArray.lean
section

/-! # Native array stores for the count and use operand directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

/-- Store the computed value at the next physical array index and advance. -/
def save : Code := .block [.binary .add 54 42 40,.store 54 50,.binary .add 40 40 43]

/-- Each expression reads the physical row index in register 40 and returns register 50. -/
def array (expr : Code) : Code := .whileLt 40 41 (.seq expr save)

private structure State (orig : Reg → ℕ) (mem : ℕ → ℕ) (output : ℕ → ℕ)
    (dst len i : ℕ) (z : NatState) : Prop where
  low : ∀ j : Reg, j.val<40 → z.reg j=orig j
  cursor : z.reg 40=i
  bound : z.reg 41=len
  dest : z.reg 42=dst
  unit : z.reg 43=1
  image : z.mem=written dst output mem i

/-- Every initialized array entry is written by an actual native store. The original
state is otherwise unrestricted, including old contents of the destination interval. -/
theorem array_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (expr : Code) (output : ℕ → ℕ) (dst len : ℕ)
    (hp : expr.protects 44=true) (h0 : (s 40).val=0) (hn : (s 41).val=len)
    (hd : (s 42).val=dst) (hu : (s 43).val=1) (hroom : dst+len<2^w)
    (value : ∀ (i : ℕ), i<len → ∀ z : NatState,
      (∀ j : Reg, j.val<40 → z.reg j=(s j).val) → z.reg 40=i → z.reg 43=1 →
      expr.safeReadOnly w (readings pub) z.mem z.reg ∧
        expr.evalNat (readings pub) z.mem z.reg 50=output i) :
    ∃ es t mt, Runs pub mac (array expr) s m es t mt ∧
      traceCost es ≤ len*(expr.slots+save.slots+1)+1 ∧
      readings mt=written dst output (readings m) len ∧
      (∀ j : Reg, j.val<40 → t j=s j) := by
  let P := State (readings s) (readings m) output dst len
  have step (i : ℕ) (hi : i<len) (u : Bank w) (mu : Memory w) (hs : P i (.ofWords u mu)) :
      BoundedRun pub mac (.seq expr save) u mu (expr.slots+save.slots) (P (i+1)) := by
    let z := NatState.ofWords u mu
    change P i z at hs
    obtain ⟨lo,ci,bn,de,un,mi⟩ := hs
    obtain ⟨safe,val⟩ := value i hi z lo ci un
    obtain ⟨a,u₁,r₁,c₁,e₁⟩ := expr.runReadOnly pub mac mu u safe
    let z₁ := NatState.ofWords u₁ mu
    have stable (j : Reg) (hj : j.val<44) : z₁.reg j=z.reg j :=
      (congrFun e₁ j).trans (expr.evalNat_protected _ _ _ hp _ hj)
    have ci₁ := (stable 40 (by decide)).trans ci
    have bn₁ := (stable 41 (by decide)).trans bn
    have de₁ := (stable 42 (by decide)).trans de
    have un₁ := (stable 43 (by decide)).trans un
    have val₁ : z₁.reg 50=output i := (congrFun e₁ 50).trans val
    have safe₁ : save.fixedSafe w (readings pub) z₁ := by
      simp [save,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        Function.update,addressOpFits,ci₁,de₁,un₁]; omega
    obtain ⟨b,y,my,r₂,c₂,e₂⟩ := save.runFixed pub mac u₁ mu safe₁
    refine ⟨_,y,my,r₁.seq r₂,?_,?_⟩
    · rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega
    · rw [e₂]
      change P (i+1) (save.fixedEval (readings pub) z₁)
      constructor
      case low =>
        intro j hj
        have h40 : j≠40 := by rintro rfl; exact (by decide : ¬ (40 : Reg).val<40) hj
        have h54 : j≠54 := by rintro rfl; exact (by decide : ¬ (54 : Reg).val<40) hj
        simpa [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,h40,h54] using
          (stable j (by omega)).trans (lo j hj)
      case image =>
        have mem₁ : z₁.mem=written dst output (readings m) i := mi
        simp [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,ci₁,de₁,val₁,
          mem₁,written_step]
      all_goals simp [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,ci₁,bn₁,de₁,un₁]
  have init : P 0 (.ofWords s m) := ⟨fun _ _ => rfl,h0,hn,hd,hu,by funext j; simp [written,NatState.ofWords]⟩
  obtain ⟨es,t,mt,r,hcost,endState⟩ := run_counted_loop pub mac 40 41 (.seq expr save)
    len (expr.slots+save.slots) P (fun _ _ h => ⟨h.cursor,h.bound⟩) step 0 (by omega) s m init
  exact ⟨es,t,mt,r,by simpa using hcost,endState.image,fun j hj => Fin.ext (endState.low j hj)⟩

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyOperandExpressions.lean
section

/-! # Native descriptor and bit-reference expressions for compact cell reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA

/-- A fixed gadget-count field or all copies of the marked unary rows in one bottom bundle. -/
inductive Kind | count | unary deriving DecidableEq

/-- Registers kept live while a count block or one decoded bundle is being emitted. -/
structure Frame where
  /-- Number of parameter coordinates. -/
  parameters : ℕ
  /-- Number of fixed gadget coordinates. -/
  gadgets : ℕ
  /-- Number of bits per gadget count. -/
  width : ℕ
  /-- Address of a zero word in ordinary memory. -/
  zeroAddr : ℕ
  /-- Start of the packed sidecar including its count. -/
  side : ℕ
  /-- Number of marked positions in that original site. -/
  marked : ℕ
  /-- Number of copies in the current bundle. -/
  copies : ℕ
  /-- Absolute first report-bit address for this stage. -/
  external : ℕ
  /-- First output descriptor word. -/
  descriptors : ℕ
  /-- First output reference word. -/
  refs : ℕ
  /-- Previously emitted operand count. -/
  prior : ℕ

/-- Values of the stable caller registers. -/
structure Frame.Loaded (f : Frame) (r : Reg → ℕ) : Prop where
  /-- Parameter-coordinate offset. -/
  parameters : r 9=f.parameters
  /-- Fixed gadget count. -/
  gadgets : r 10=f.gadgets
  /-- Bit width of each gadget count. -/
  width : r 11=f.width
  /-- Physical zero-word address. -/
  zeroAddr : r 12=f.zeroAddr
  /-- Decoded metadata base. -/
  side : r 20=f.side
  /-- Current bundle multiplicity. -/
  copies : r 21=f.copies
  /-- Current absolute report cursor. -/
  external : r 22=f.external
  /-- Current five-word descriptor cursor. -/
  descriptors : r 30=f.descriptors
  /-- Current reference cursor. -/
  refs : r 31=f.refs
  /-- Number of previously appended operands. -/
  prior : r 32=f.prior

/-- Each selected unary copy has one reference; each count has a full bit field. -/
def Frame.nrefs (f : Frame) : Kind → ℕ
  | .count => f.gadgets*f.width
  | .unary => f.marked*f.copies

/-- Number of five-word descriptors actually appended. -/
def Frame.nrows (f : Frame) : Kind → ℕ
  | .count => f.gadgets
  | .unary => f.marked*f.copies

/-- Sufficient physical word headroom for this block's dynamic cursors and indirect addresses. -/
structure Frame.Fits (f : Frame) (k : Kind) (w : ℕ) : Prop where
  /-- The small immediate five fits. -/
  small : 5<2^w
  /-- Last decoded triple and its end sentinel fit. -/
  sideEnd : f.side+1+3*f.marked<2^w
  /-- The entire external report interval fits. -/
  externalEnd : f.external+f.nrefs k<2^w
  /-- The reference array fits. -/
  refsEnd : f.refs+f.nrefs k<2^w
  /-- The descriptor array fits. -/
  descEnd : f.descriptors+5*f.nrows k<2^w
  /-- All gadget coordinates fit. -/
  coordinateEnd : f.parameters+f.gadgets<2^w
  /-- The final operand count fits. -/
  countEnd : f.prior+f.nrows k<2^w

/-- Word at the given index of the bit-reference vector. Count bits are physically
little-endian and are enumerated most-significant first by the gather operation. -/
def Frame.refValue (f : Frame) (k : Kind) (i : ℕ) : ℕ :=
  match k with
  | .unary => f.external+i
  | .count => f.external+(i-i%f.width+(f.width-1-i%f.width))

/-- The five ordinary descriptor fields at the given flattened index. -/
def Frame.field (f : Frame) (k : Kind) (i : ℕ) : ℕ :=
  let g := i/5
  let j := i%5
  match k with
  | .unary =>
    let p := f.side+3*(g/f.copies)+1
    if j=0 then 0 else if j=1 then p else if j=2 then f.refs+g
    else if j=3 then f.refs+g+1 else p+1
  | .count =>
    let a := f.refs+g*f.width
    if j=0 then f.parameters+g else if j=1 then f.zeroAddr else if j=2 then a
    else if j=3 then a+f.width else f.zeroAddr

/-- Compile one bit-reference expression, using the actual physical index and live cursors. -/
def refExpr : Kind → Code
  | .unary => .binary .add 50 22 40
  | .count => .block [.binary .mod 44 40 11,.binary .sub 45 40 44,.binary .sub 46 11 43,
      .binary .sub 46 46 44,.binary .add 45 45 46,.binary .add 50 22 45]

/-- Decode the flattened field index once, then read the relevant static or dynamic operands. -/
def fieldExpr (k : Kind) : Code :=
  let index := Code.block [.constant 46 5,.binary .div 44 40 46,.binary .mod 45 40 46,
    .constant 47 0,.constant 48 2,.constant 49 3]
  let assign (a b c d e : Code) := Code.ifEq 45 47 a
    (.ifEq 45 43 b (.ifEq 45 48 c (.ifEq 45 49 d e)))
  .seq index (match k with
  | .unary => .block [.binary .div 51 44 21,.binary .mul 51 49 51,.binary .add 51 20 51,
      .binary .add 51 51 43,.binary .add 52 31 44,
      assign (.copy 50 47) (.copy 50 51) (.copy 50 52) (.binary .add 50 52 43) (.binary .add 50 51 43)]
  | .count => .block [.binary .mul 51 44 11,.binary .add 52 31 51,
      assign (.binary .add 50 9 44) (.copy 50 12) (.copy 50 52) (.binary .add 50 52 11) (.copy 50 12)])

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyOperandExprProof.lean
section

/-! # Arithmetic correctness and word bounds for compact tally descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open RoutingISA

variable (f : Frame) (k : Kind) {w : ℕ} (fit : f.Fits k w)
include fit

/-- Every expression for a reference uses a positive divisor exactly when it is executed. -/
theorem refExpr_correct (pub : Arg → ℕ) (z : NatState) (i : ℕ) (h : i<f.nrefs k)
    (load : f.Loaded z.reg) (idx : z.reg 40=i) (unit : z.reg 43=1) :
    (refExpr k).safeReadOnly w pub z.mem z.reg ∧
      (refExpr k).evalNat pub z.mem z.reg 50=f.refValue k i := by
  have hend := fit.externalEnd
  obtain ⟨_,_,width,_,_,_,ext,_,_,_⟩ := load
  cases k with
  | unary =>
    simp [refExpr,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Frame.refValue,ext,idx]
    omega
  | count =>
    change i<f.gadgets*f.width at h
    change f.external+f.gadgets*f.width<2^w at hend
    have hp : 0<f.width := by
      by_contra! hz
      have e : f.width=0 := by omega
      simp [e] at h
    have modlt := Nat.mod_lt i hp
    have modle := Nat.mod_le i f.width
    have divlt := (Nat.div_lt_iff_lt_mul hp).mpr h
    have prod := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt divlt)
    rw [Nat.succ_mul] at prod
    have split := Nat.div_add_mod' i f.width
    simp [refExpr,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      idx,unit,width,ext,Frame.refValue]
    omega

/-- The physical row contains exactly the five fields expected by the operand
materializer, including the last cursor, on all marked copies and all gadgets. -/
theorem fieldExpr_correct (pub : Arg → ℕ) (z : NatState) (i : ℕ) (h : i<5*f.nrows k)
    (load : f.Loaded z.reg) (idx : z.reg 40=i) (unit : z.reg 43=1) :
    (fieldExpr k).safeReadOnly w pub z.mem z.reg ∧
      (fieldExpr k).evalNat pub z.mem z.reg 50=f.field k i := by
  obtain ⟨par,_,width,zeroAddr,side,copies,_,_,refs,_⟩ := load
  have hsmall := fit.small
  have sBound := fit.sideEnd
  have rBound := fit.refsEnd
  have cBound := fit.coordinateEnd
  have row : i/5<f.nrows k := by omega
  cases k with
  | unary =>
    change i/5<f.marked*f.copies at row
    change f.refs+f.marked*f.copies<2^w at rBound
    have hp : 0<f.copies := by
      by_contra! hz
      have e : f.copies=0 := by omega
      simp [e] at row
    have source : i/5/f.copies<f.marked := (Nat.div_lt_iff_lt_mul hp).mpr row
    by_cases c0 : i%5=0 <;> by_cases c1 : i%5=1 <;> by_cases c2 : i%5=2 <;> by_cases c3 : i%5=3 <;>
      simp [fieldExpr,Frame.field,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
        idx,unit,copies,side,refs,c0,c1,c2,c3] <;> omega
  | count =>
    change i/5<f.gadgets at row
    change f.refs+f.gadgets*f.width<2^w at rBound
    have prod := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt row)
    rw [Nat.succ_mul] at prod
    by_cases c0 : i%5=0 <;> by_cases c1 : i%5=1 <;> by_cases c2 : i%5=2 <;> by_cases c3 : i%5=3 <;>
      simp [fieldExpr,Frame.field,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
        idx,unit,width,zeroAddr,par,refs,c0,c1,c2,c3] <;> omega

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyOperandWriter.lean
section

/-! # Writing native operand and reference arrays for each compact report block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

/-- Read the actual marked count for a unary bundle or the two fixed count dimensions,
and install the first of the two array loops. -/
def start (k : Kind) : Code := .seq (match k with
  | .count => .block [.copy 14 10,.binary .mul 13 10 11]
  | .unary => .block [.load 14 20,.binary .mul 14 14 21,.copy 13 14])
  (.block [.constant 40 0,.copy 41 13,.copy 42 31,.constant 43 1])

/-- Each row occupies five words in the operand array. -/
def next : Code := .block [.constant 40 0,.constant 46 5,.binary .mul 41 46 14,.copy 42 30,.constant 43 1]

/-- Advance the four cursors for the following cell or bundle. -/
def finish : Code := .block [.constant 46 5,.binary .mul 46 46 14,.binary .add 30 30 46,
  .binary .add 31 31 13,.binary .add 32 32 14,.binary .add 22 22 13]

/-- The two arrays are generated through scalar stores at the owner's current cursors. -/
def writer (k : Kind) : Code := .block [start k,array (refExpr k),next,array (fieldExpr k),finish]

/-- Physical state after the reference words followed by all five-word descriptors. -/
def Frame.image (f : Frame) (k : Kind) (m : ℕ → ℕ) : ℕ → ℕ :=
  written f.descriptors (f.field k) (written f.refs (f.refValue k) m (f.nrefs k)) (5*f.nrows k)

/-- Only a unary block consumes the dynamically decoded mark count. -/
def Frame.countAt (f : Frame) (k : Kind) (m : ℕ → ℕ) : Prop :=
  match k with | .count => True | .unary => m f.side=f.marked

/-- Native upper bound, including every expression and all loop guard ticks. -/
def Frame.cost (f : Frame) (k : Kind) : ℕ := (start k).slots+
  (f.nrefs k*((refExpr k).slots+save.slots+1)+1)+next.slots+
  (5*f.nrows k*((fieldExpr k).slots+save.slots+1)+1)+finish.slots

private theorem loaded_congr (f : Frame) (r t : Reg → ℕ) (h : f.Loaded r)
    (eq : ∀ j : Reg, j.val<40 → j≠13 → j≠14 → t j=r j) : f.Loaded t := by
  obtain ⟨a,b,c,d,e,g,i,l,n,p⟩ := h
  constructor <;> first | exact (eq _ (by decide) (by decide) (by decide)).trans a
                        | exact (eq _ (by decide) (by decide) (by decide)).trans b
                        | exact (eq _ (by decide) (by decide) (by decide)).trans c
                        | exact (eq _ (by decide) (by decide) (by decide)).trans d
                        | exact (eq _ (by decide) (by decide) (by decide)).trans e
                        | exact (eq _ (by decide) (by decide) (by decide)).trans g
                        | exact (eq _ (by decide) (by decide) (by decide)).trans i
                        | exact (eq _ (by decide) (by decide) (by decide)).trans l
                        | exact (eq _ (by decide) (by decide) (by decide)).trans n
                        | exact (eq _ (by decide) (by decide) (by decide)).trans p

private def ready (r : Reg → ℕ) (dst len : ℕ) : Prop := r 40=0 ∧ r 41=len ∧ r 42=dst ∧ r 43=1

private theorem start_ok (f : Frame) (k : Kind) (w : ℕ) (fit : f.Fits k w)
    (pub : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (h : f.Loaded r) (header : f.countAt k m) :
    (start k).safeReadOnly w pub m r ∧
      let t := (start k).evalNat pub m r
      ready t f.refs (f.nrefs k) ∧ t 13=f.nrefs k ∧ t 14=f.nrows k := by
  obtain ⟨_,g,width,_,side,b,_,_,refs,_⟩ := h
  have small := fit.small
  have hw : w≠0 := by rintro rfl; simp at small
  have re := fit.refsEnd
  cases k <;> simp_all [start,ready,Frame.nrefs,Frame.nrows,Frame.countAt,Code.block,Code.safeReadOnly,
    Code.evalNat,Function.update,addressOpFits,addressOp] <;> omega

/-- Both count and unary loops operate on the actual dynamic marked count and write
the exact numerical pointer tables subsequently consumed by materialization. -/
theorem writer_runs {w : ℕ} (f : Frame) (k : Kind) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h : f.Loaded (readings s)) (fit : f.Fits k w)
    (header : f.countAt k (readings m)) :
    ∃ es t mt, Runs pub mac (writer k) s m es t mt ∧ traceCost es ≤ f.cost k ∧
      readings mt=f.image k (readings m) ∧
      (t 22).val=f.external+f.nrefs k ∧ (t 30).val=f.descriptors+5*f.nrows k ∧
      (t 31).val=f.refs+f.nrefs k ∧ (t 32).val=f.prior+f.nrows k := by
  obtain ⟨safe,st⟩ := start_ok f k w fit (readings pub) (readings m) (readings s) h header
  obtain ⟨a,t₁,r₁,c₁,e₁⟩ := (start k).runReadOnly pub mac m s safe
  rw [← e₁] at st
  obtain ⟨⟨i₁,n₁,d₁,u₁⟩,x₁,y₁⟩ := st
  have l₁ := loaded_congr f _ _ h (fun j hj hn ho => congrArg Fin.val (r₁.keepsReg (by
    have keep : ∀ mode : Kind, ∀ q : Reg, q.val<40 → q≠13 → q≠14 → (start mode).keeps q=true := by intro mode; cases mode <;> decide
    exact keep k j hj hn ho)))
  obtain ⟨b,t₂,m₂,r₂,c₂,e₂,low₂⟩ := array_runs pub mac t₁ m (refExpr k) (f.refValue k)
    f.refs (f.nrefs k) (by cases k <;> decide) i₁ n₁ d₁ u₁ fit.refsEnd (fun i hi z lo idx unit =>
      refExpr_correct f k fit _ z i hi (loaded_congr f _ _ l₁ fun j hj _ _ => lo j hj) idx unit)
  have l₂ := loaded_congr f _ _ l₁ (fun j hj _ _ => congrArg Fin.val (low₂ j hj))
  have x₂ := (congrArg Fin.val (low₂ 13 (by decide))).trans x₁
  have y₂ := (congrArg Fin.val (low₂ 14 (by decide))).trans y₁
  have hsmall := fit.small
  have hw : w≠0 := by rintro rfl; simp at hsmall
  have dr := fit.descEnd
  have safe₃ : next.safeReadOnly w (readings pub) (readings m₂) (readings t₂) := by
    simp [next,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,readings,hw,y₂]
    omega
  obtain ⟨c,t₃,r₃,c₃,e₃⟩ := next.runReadOnly pub mac m₂ t₂ safe₃
  have d₂ := l₂.descriptors
  have st₃ : ready (readings t₃) f.descriptors (5*f.nrows k) := by
    rw [e₃]
    simp [next,ready,Code.block,Code.evalNat,Function.update,addressOp,d₂,y₂,readings] at *
  have l₃ := loaded_congr f _ _ l₂ (fun j hj _ _ => congrArg Fin.val (r₃.keepsReg (by
    have keep : ∀ q : Reg, q.val<40 → next.keeps q=true := by decide
    exact keep j hj)))
  obtain ⟨i₃,n₃,d₃,u₃⟩ := st₃
  obtain ⟨e,t₄,m₄,r₄,c₄,e₄,low₄⟩ := array_runs pub mac t₃ m₂ (fieldExpr k) (f.field k)
    f.descriptors (5*f.nrows k) (by cases k <;> decide) i₃ n₃ d₃ u₃ fit.descEnd (fun i hi z lo idx unit =>
      fieldExpr_correct f k fit _ z i hi (loaded_congr f _ _ l₃ fun j hj _ _ => lo j hj) idx unit)
  have l₄ := loaded_congr f _ _ l₃ (fun j hj _ _ => congrArg Fin.val (low₄ j hj))
  have x₄ : (t₄ 13).val=f.nrefs k := (congrArg Fin.val ((low₄ 13 (by decide)).trans
    (r₃.keepsReg (by decide)))).trans x₂
  have y₄ : (t₄ 14).val=f.nrows k := (congrArg Fin.val ((low₄ 14 (by decide)).trans
    (r₃.keepsReg (by decide)))).trans y₂
  obtain ⟨_,_,_,_,_,_,ext₄,desc₄,refs₄,prior₄⟩ := l₄
  change (t₄ 22).val=f.external at ext₄
  change (t₄ 30).val=f.descriptors at desc₄
  change (t₄ 31).val=f.refs at refs₄
  change (t₄ 32).val=f.prior at prior₄
  have safe₅ : finish.safeReadOnly w (readings pub) (readings m₄) (readings t₄) := by
    have ext := fit.externalEnd
    have ref := fit.refsEnd
    have count := fit.countEnd
    simp [finish,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,x₄,y₄,ext₄,desc₄,refs₄,prior₄]
    omega
  obtain ⟨g,t,r₅,c₅,e₅⟩ := finish.runReadOnly pub mac m₄ t₄ safe₅
  refine ⟨_,t,m₄,r₁.seq (r₂.seq (r₃.seq (r₄.seq r₅))),?_,?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+(traceCost c+(traceCost e+traceCost g))) ≤ _
    unfold Frame.cost
    omega
  · rw [e₄,e₂,Frame.image]
  · change readings t 22=_ ∧ readings t 30=_ ∧ readings t 31=_ ∧ readings t 32=_
    rw [e₅]
    simp [finish,Code.block,Code.evalNat,Function.update,addressOp,readings,x₄,y₄,ext₄,desc₄,refs₄,prior₄]

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyOperandRead.lean
section

/-! # Reading physically relocated cell report operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM VPVNP.TapeWord RoutingISA DiagonalTallyPacketEmit
open DiagonalTallyMaterialize DiagonalTallyGather
open OAI.Computability.BorderVNP.DiagonalTallyPacketEmit (refsAt_of_index)

/-- Every output field and physical bit reference of one completed writer block. -/
structure Frame.ArraysAt (f : Frame) (k : Kind) (m : ℕ → ℕ) : Prop where
  /-- The five consecutive fields for each native operand. -/
  descriptor : ∀ i < 5*f.nrows k, m (f.descriptors+i)=f.field k i
  /-- The absolute addresses read later by the gather operation. -/
  reference : ∀ i < f.nrefs k, m (f.refs+i)=f.refValue k i

/-- On disjoint reference and descriptor intervals the actual writer image supplies both. -/
theorem Frame.arraysAt_image (f : Frame) (k : Kind) (m : ℕ → ℕ)
    (apart : f.refs+f.nrefs k ≤ f.descriptors ∨ f.descriptors+5*f.nrows k ≤ f.refs) :
    f.ArraysAt k (f.image k m) := by
  constructor
  · exact fun _ hi => written_at _ _ _ hi
  · intro i hi
    unfold Frame.image
    have outside : ¬(f.descriptors ≤ f.refs+i ∧ f.refs+i-f.descriptors<5*f.nrows k) := by omega
    rw [written,ite_eq_right outside,written_at _ _ _ hi]

/-- Count bits are gathered most-significant first from their real external addresses. -/
def Frame.countDigits (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) : List (ℕ × Bool) :=
  (List.ofFn fun j => (f.external+g.val*f.width+j.val,bits j)).reverse

/-- Unlike private bit-bank indices, these count operands name absolute shared memory. -/
def Frame.countRow (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) : Operand :=
  ⟨f.parameters+g.val,f.zeroAddr,0,f.refs+g.val*f.width,f.countDigits g bits,f.zeroAddr,0⟩

/-- Address relocation preserves the reported value and its gadget coordinate. -/
theorem Frame.count_pair (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) :
    (f.countRow g bits).pair=(f.parameters+g.val,value (List.ofFn bits)) := by
  simp [countRow,countDigits,Operand.pair,List.map_ofFn,Function.comp_def,readDigits_reverse]

private theorem rows (f : Frame) (k : Kind) (m : ℕ → ℕ) (a : f.ArraysAt k m)
    {i j : ℕ} (hi : i<f.nrows k) (hj : j<5) :
    m (f.descriptors+5*i+j)=f.field k (5*i+j) := by
  rw [Nat.add_assoc,a.descriptor _ (by omega)]

/-- The actual allocated five-word count record dereferences the whole canonical count field,
including its little-endian bit order, with no dependence on private-bank offsets. -/
theorem Frame.count_resident {w : ℕ} (f : Frame) (m : Memory w) (a : f.ArraysAt .count (readings m))
    (zero : (m f.zeroAddr).val=0) (g : Fin f.gadgets) (bits : Fin f.width → Bool)
    (data : ∀ j : Fin f.width, (m (f.external+g.val*f.width+j.val)).val=(bits j).toNat) :
    (f.countRow g bits).resident m (f.descriptors+5*g.val) := by
  have hrow (j : ℕ) (hj : j<5) := rows f .count (readings m) a (i := g.val) g.isLt hj
  have r0 := hrow 0 (by decide)
  have r1 := hrow 1 (by decide)
  have r2 := hrow 2 (by decide)
  have r3 := hrow 3 (by decide)
  have r4 := hrow 4 (by decide)
  simp [field,Nat.mul_add_div (by decide : 0<5),readings] at r0 r1 r2 r3 r4
  have hlen : (f.countDigits g bits).length=f.width := by simp [countDigits]
  refine ⟨r0,r1,zero,r2,?_,r4,zero,?_⟩
  · simpa only [countRow,hlen] using r3
  · apply refsAt_of_index
    intro j hj
    change j<(f.countDigits g bits).length at hj
    rw [hlen] at hj
    let t : Fin f.width := ⟨f.width-1-j,by omega⟩
    have rd : (f.countDigits g bits)[j]'(by rwa [hlen])=(f.external+g.val*f.width+t.val,bits t) := by
      simp [countDigits,List.getElem_reverse,t]
    change (m (f.refs+g.val*f.width+j)).val=(f.countDigits g bits)[j].1 ∧
      (m (f.countDigits g bits)[j].1).val=(f.countDigits g bits)[j].2.toNat
    rw [rd]
    have he := Nat.mul_le_mul_right f.width g.isLt
    rw [Nat.succ_mul] at he
    have ref := a.reference (g.val*f.width+j) (by change _<f.gadgets*f.width; omega)
    simp only [readings,refValue,Nat.mul_add_mod_of_lt hj] at ref
    simp only [t]
    exact ⟨by simpa [Nat.add_assoc] using ref,data t⟩

/-- Each actual marked copy names the decoded one-copy parameter and place,
and exactly one bit in the owner's compact use bank. -/
theorem Frame.unary_resident {w : ℕ} (f : Frame) (m : Memory w) (a : f.ArraysAt .unary (readings m))
    (i : ℕ) (hi : i<f.marked*f.copies) (param place : ℕ) (b : Bool)
    (paramAt : (m (f.side+3*(i/f.copies)+1)).val=param)
    (placeAt : (m (f.side+3*(i/f.copies)+1+1)).val=place)
    (bitAt : (m (f.external+i)).val=b.toNat) :
    (unaryOperand (f.side+3*(i/f.copies)+1) (f.side+3*(i/f.copies)+1+1) (f.refs+i)
      (f.external+i) param place b).resident m (f.descriptors+5*i) := by
  have hrow (j : ℕ) (hj : j<5) := rows f .unary (readings m) a (i := i) hi hj
  have r0 := hrow 0 (by decide)
  have r1 := hrow 1 (by decide)
  have r2 := hrow 2 (by decide)
  have r3 := hrow 3 (by decide)
  have r4 := hrow 4 (by decide)
  simp [field,Nat.mul_add_div (by decide : 0<5),readings] at r0 r1 r2 r3 r4
  exact ⟨by rw [r0]; rfl,r1,paramAt,r2,r3,r4,placeAt,a.reference i hi,bitAt,trivial⟩

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end
