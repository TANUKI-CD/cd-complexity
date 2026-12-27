-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeScatterPaddingSetup
import OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm
import OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
import OAI.Computability.BorderVNP.CubeLabelNetworkRun
import OAI.Computability.BorderVNP.RoutingISATableProof
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.GeometryAdvicePrepare

-- OAI/Computability/BorderVNP/CubeScatterPacket.lean
section

/-! # Native scatter of an actual selected cube packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {n b h K s w : ℕ}

/-- Initialize the packet-bank cursor and the constant needed by both scatter calls. -/
def startPacket : Code := .block [.copy 38 24,.constant 59 1]

/-- The first call copies the complete common selector into its reserved prefix. -/
def copySelectors (n K h : ℕ) : Code :=
  .seq startPacket (program (List.replicate (selectorWidth n K h) .selector))

private theorem selectorModes (u : Selector n K h) :
    (selectorPositions u).map (fun p => p.digit.mode) = List.replicate (selectorWidth n K h) .selector := by
  simp only [selectorPositions,List.map_ofFn,Function.comp_def,Position.digit,Digit.mode,List.ofFn_const]

/-- The reserved selector prefix has one position per selector digit. -/
theorem selectors_advance (u : Selector n K h) (c : Cursor) :
    advance (selectorPositions u) c = ⟨c.selector+selectorWidth n K h,c.crossing,c.dest+selectorWidth n K h⟩ := by
  rw [advance_counts]
  let bs := List.ofFn fun j : Fin (selectorWidth n K h) =>
    VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j
  have eq : selectorPositions u = bs.map Position.selector := by simp [selectorPositions,bs,Function.comp_def]
  have fields (l : List Bool) : (l.map Position.selector).filterMap Position.selectorBit = l ∧
      (l.map Position.selector).filterMap Position.crossBit = [] := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons b l ih => simp [List.filterMap_cons,Position.selectorBit,Position.crossBit,ih]
  rw [eq,(fields bs).1,(fields bs).2]
  simp [bs]

/-- Copy the selector from routed source words before the ordinary selector reader decodes its radix index. -/
theorem copySelectors_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (sel : r 36 = word w c.selector) (cross : r 37 = word w c.crossing) (base : r 24 = word w c.dest)
    (input : Prepared src (selectorPositions u) c m) :
    ∃ t es, Runs pub mac (copySelectors n K h) r m es t (image (selectorPositions u) c.dest m) ∧
      TraceOK es [] es.length ∧ traceCost es ≤ 4*selectorWidth n K h+3 ∧
      (advance (selectorPositions u) c).loaded t ∧
      ∀ j : Reg, j ∉ ([36,37,38,59,60] : List Reg) → t j = r j := by
  let pre := effect false r m startPacket
  have runs := effect_runs pub mac false r m startPacket (by decide)
  have hm : pre.mem = m := rfl
  have hc : c.loaded pre.bank := by
    simp (config := {decide := true}) [pre,startPacket,Code.block,effect,Cursor.loaded,Function.update,sel,cross,base]
    rfl
  let ps := selectorPositions u
  let ds := ps.map Position.digit
  let tail := result ds pre.bank m
  have rt := program_run pub mac ds pre.bank m
  have modes : ds.map Digit.mode = List.replicate (selectorWidth n K h) .selector := by
    simpa [ds,ps,List.map_map,Function.comp_def] using selectorModes u
  rw [modes] at rt
  obtain ⟨ready,mem,keep⟩ := result_image src ps c pre.bank m hc input
  have trace := result_trace ds pre.bank m
  have empty : ds.flatMap Digit.choices = [] := by simp [ds,ps,selectorPositions,Position.digit,Digit.choices]
  have len : ds.length = selectorWidth n K h := by simp [ds,ps,selectorPositions]
  have head : TraceOK pre.trace [] pre.trace.length := by simp [pre,startPacket,Code.block,effect,TraceOK,tick]
  have cost : traceCost pre.trace = 2 := rfl
  refine ⟨tail.bank,pre.trace++tail.trace,?_,?_,?_,ready,?_⟩
  · exact mem ▸ runs.seq (hm ▸ rt)
  · simpa [tail,empty] using head.append trace.1
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre.trace + traceCost tail.trace ≤ _
    dsimp only [tail]
    rw [cost]
    have bound := trace.2
    rw [len] at bound
    omega
  · intro j hj
    simp at hj
    have eq := keep j (by simp [hj])
    exact eq.trans (by simp [pre,startPacket,Code.block,effect,Function.update,hj])

/-- A fixed table of opcode sequences for every finite selector, axis and owned bit. -/
def scatterPacket (n b h K s : ℕ) : Code :=
  dispatch (fun k i owner => program (bodyModes b s ((selectorOrder n K h).symm k) i owner))

/-- Running the actual finite dispatcher, followed by its selected opcode list, realizes
the prescribed owned packet with exactly the local private bits and the indicated word budget. -/
theorem scatterPacket_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (r : Bank w) (m : Memory w)
    (c : Cursor) (hc : c.loaded r) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (input : Prepared src (bodyPositions u i owner x z) c m) :
    let ps := bodyPositions u i owner x z
    ∃ t es, Runs pub mac (scatterPacket n b h K s) r m es t (image ps c.dest m) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ 2*(Fintype.card (Selector n K h)+(n+1))+4*bodyWidth n b h s+4 ∧
      (advance ps c).loaded t ∧ ∀ j : Reg, j ∉ ([36,37,38,58,60] : List Reg) → t j = r j := by
  intro ps
  let u' := Function.update r (58 : Reg) 0
  have reg : c.loaded u' := by simpa (config := {decide := true}) [u',Cursor.loaded,Function.update] using hc
  let ds := ps.map Position.digit
  let tail := result ds u' m
  have rt := program_run pub mac ds u' m
  have modes : ds.map Digit.mode = bodyModes b s u i owner := by
    simpa [ds,ps,List.map_map,Function.comp_def] using bodyModes_eq u i owner x z
  rw [modes] at rt
  obtain ⟨ready,mem,keep⟩ := result_image src ps c u' m reg input
  obtain ⟨trace,cost⟩ := result_trace ds u' m
  let k := selectorOrder n K h u
  let pre := List.replicate (dispatchTicks k i owner) (tick w)
  have head : TraceOK pre [] pre.length := by simp [pre,TraceOK,tick]
  have repCost (j : ℕ) : traceCost (List.replicate j (tick w)) = j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change 1+traceCost (List.replicate j (tick w)) = j+1
      omega
  have headcost : traceCost pre = dispatchTicks k i owner := repCost _
  have len : ds.length = bodyWidth n b h s := by simp [ds,ps,bodyPositions]
  refine ⟨tail.bank,pre++tail.trace,?_,?_,?_,ready,?_⟩
  · apply (dispatch_iff _ _ _ hc.2.2.2 fit).mpr
    refine ⟨k,i,owner,key,place,side,tail.trace,rfl,?_⟩
    have ht : tail.mem = image ps c.dest m := mem
    rw [← ht]
    simpa only [k,Equiv.symm_apply_apply] using rt
  · simpa [tail] using head.append trace
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre + traceCost tail.trace ≤ _
    have h := dispatchTicks_le k i owner
    rw [headcost]
    dsimp only [tail]
    rw [len] at cost
    omega
  · intro j hj
    simp at hj
    simpa [u',Function.update,hj] using keep j (by simp [hj])

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPacketInverse.lean
section

/-! # Recovering owned private choices from an actual packet return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- At fixed, valid decoded keys the returning native traces are exactly the realizations of
the physical packet's fixed source modes. All operand loads and branches before the realization
are forced. -/
theorem scatterPacket_iff (u : Selector n K h) (i : Fin (n+1)) (owner : Bool)
    (r : Bank w) (m : Memory w) (one : r 59 = 1) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    {es t mt} :
    Runs pub mac (scatterPacket n b h K s) r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = bodyModes b s u i owner ∧
        let e := result ds (Function.update r (58 : Reg) 0) m
        es = List.replicate (dispatchTicks (selectorOrder n K h u) i owner) (tick w) ++ e.trace ∧
          t = e.bank ∧ mt = e.mem := by
  rw [scatterPacket,dispatch_iff _ _ _ one fit]
  let k := selectorOrder n K h u
  have keyfit (k' : Fin (Fintype.card (Selector n K h))) : k'.val < 2^w :=
    k'.isLt.trans ((le_max_left ..).trans_lt fit)
  have ifit (i' : Fin (n+1)) : 2^i'.val < 2^w :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) i'.isLt.le).trans_lt ((le_max_right ..).trans_lt fit)
  have ofit (bit : Bool) : bit.toNat < 2^w :=
    bit.toNat_le.trans_lt ((Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit))
  constructor
  · rintro ⟨k',i',bit,hk,hi,hbit,fs,rfl,hr⟩
    have ek : k' = k := by
      apply Fin.ext
      simpa only [word_val _ _ (keyfit k'),word_val _ _ (keyfit k)] using congrArg Fin.val (hk.symm.trans (show r 43 = word w k.val from key))
    have ei : i' = i := by
      apply Fin.ext
      apply (Nat.pow_right_injective (by decide : 2 ≤ 2))
      simpa only [word_val _ _ (ifit i'),word_val _ _ (ifit i)] using congrArg Fin.val (hi.symm.trans place)
    have eo : bit = owner := by
      have val := congrArg Fin.val (hbit.symm.trans side)
      change (word w bit.toNat).val = (word w owner.toNat).val at val
      rw [word_val _ _ (ofit bit),word_val _ _ (ofit owner)] at val
      cases bit <;> cases owner <;> simp_all
    subst k'
    subst i'
    subst bit
    rw [show (selectorOrder n K h).symm k = u from Equiv.symm_apply_apply ..] at hr
    obtain ⟨ds,hm,htr,ht,hm'⟩ := program_run_inv _ hr
    exact ⟨ds,hm,congrArg (_++·) htr,ht,hm'⟩
  · rintro ⟨ds,hm,rfl,rfl,rfl⟩
    refine ⟨k,i,owner,key,place,side,_,rfl,?_⟩
    simpa only [k,Equiv.symm_apply_apply,hm] using
      program_run pub mac ds (Function.update r (58 : Reg) 0) m

/-- The entire native realization, including every chronological probe and local guess,
is unique for a prescribed stream of private bits. -/
theorem scatterPacket_unique {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r : Bank w} {m : Memory w}
    (one : r 59 = 1) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es fs t t' mt mt'}
    (run : Runs pub mac (scatterPacket n b h K s) r m es t mt)
    (run' : Runs pub mac (scatterPacket n b h K s) r m fs t' mt')
    (eq : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨ds,hm,rfl,rfl,rfl⟩ := (scatterPacket_iff u i owner r m one key place side fit).mp run
  obtain ⟨xs,hx,rfl,rfl,rfl⟩ := (scatterPacket_iff u i owner r m one key place side fit).mp run'
  have hds := (result_trace ds (Function.update r (58 : Reg) 0) m).1.2.1
  have hxs := (result_trace xs (Function.update r (58 : Reg) 0) m).1.2.1
  simp only [List.flatMap_append,List.append_cancel_left_eq,hds,hxs] at eq
  obtain rfl := choices_injective (hm.trans hx.symm) eq
  exact ⟨rfl,rfl,rfl⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedScatterShape.lean
section

/-! # Reading the selected cube packet and its owner before scattering -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.OwnedVertex Physical Physical.VertexIndex
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- Install the grouping symbol, its coordinate and the half-cube dimension. -/
def loadOwner : Code := .block [.copy 39 3, .copy 40 4, .copy 48 5]

/-- Decode the copied selector and compute the axis and owner keys of the body dispatcher. -/
def decodeOwner : Code := .seq OwnedVertex.selectorShape
  (.seq SelectorRead.reader (.seq loadOwner OwnedVertex.prepareShape))

/-- Cost of reading the selector and preparing the two group keys. -/
def decodeOwnerCost (n width : ℕ) : ℕ :=
  2 + (SelectorRead.init.slots + width * (SelectorRead.step.slots + 1) + 1 + (requireLt 43 42).slots) +
  3 + (shapeSetup.slots + n * (shapeBody.slots + 1) + 1)

/-- Entry words retained by the enclosing owned-row traversal. -/
structure OwnerInput {w n d blocks K h : ℕ} (p : Packet n d blocks) (i : Fin (n+1))
    (high : Bool) (r : Bank w) : Prop where
  /-- Upper endpoint symbol of this strict pair. -/
  upper : readings r 15 = (p.1.1 i).val.2.val
  /-- Orientation of this packet. -/
  orientation : readings r 25 = p.1.2.toNat
  /-- Grouping symbol of the local team. -/
  group : readings r 3 = (groupSymbol p i high).val
  /-- Grouping coordinate. -/
  axis : readings r 4 = i.val
  /-- Number of coordinates other than the grouping coordinate. -/
  dim : readings r 5 = n
  /-- Width in bits of the common selector. -/
  bits : readings r 8 = selectorWidth n K h
  /-- Number of valid common selectors. -/
  count : readings r 9 = Fintype.card (Selector n K h)

/-- The registers written by the key-decoding prefix. -/
def decodeScratch : List Reg := [39,40,41,42,43,44,45,46,48,50,51,52,53,54]

variable {w n d blocks K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The selector reader and the owner calculation run without altering memory or input cursors.
The three keys are the exact ordinal, coordinate place, and local ownership bit. -/
theorem decodeOwner_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (r : Bank w) (m : Memory w) (base : ℕ)
    (entry : OwnerInput (K := K) (h := h) p i high r) (addr : readings r 24 = base)
    (stored : SelectorRead.Stored (readings m) base u)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base + selectorWidth n K h ≤ 2^w) :
    ∃ t es, Runs pub mac decodeOwner r m es t m ∧ TraceOK es [] es.length ∧
      traceCost es ≤ decodeOwnerCost n (selectorWidth n K h) ∧
      t 43 = word w (selectorOrder n K h u).val ∧ t 44 = word w (2^i.val) ∧
      t 45 = wordBit w (ownerBit i p.1.2 high) ∧
      ∀ j : Reg, j ∉ decodeScratch → t j = r j := by
  have cube : 2^(n+1) < 2^w := (le_max_right ..).trans_lt fit
  have two : 2 < 2^w := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n+1)).trans_lt cube
  have half : 2^n < 2^w := (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans_lt cube
  let first := effect false r m OwnedVertex.selectorShape
  have start := effect_runs pub mac false r m OwnedVertex.selectorShape (by decide)
  have hbase : readings first.bank 24 = base := addr
  have hwidth : readings first.bank 41 = selectorWidth n K h := entry.bits
  have hcount : readings first.bank 42 = Fintype.card (Selector n K h) := entry.count
  obtain ⟨es,a,ma,read,costRead,mem,rank,_⟩ := SelectorRead.physical_run
    (pub := pub) (mac := mac) first.bank m base u stored hbase hwidth hcount two room
  have eqMem : ma = m := funext fun j => Fin.ext (congrFun mem j)
  subst ma
  have firstKeep (j : Reg) (hj : j.val < 39) : a j = r j := by
    have k : ∀ j : Reg, j.val < 39 → SelectorRead.reader.keeps j = true ∧
        OwnedVertex.selectorShape.keeps j = true := by decide
    exact (read.keepsReg (k j hj).1).trans (start.keepsReg (k j hj).2)
  let move := effect false a m loadOwner
  have setup := effect_runs pub mac false a m loadOwner (by decide)
  have mu : readings move.bank 15 = (p.1.1 i).val.2.val :=
    (congrArg Fin.val (firstKeep 15 (by decide))).trans entry.upper
  have mo : readings move.bank 25 = p.1.2.toNat :=
    (congrArg Fin.val (firstKeep 25 (by decide))).trans entry.orientation
  have mg : readings move.bank 39 = (groupSymbol p i high).val :=
    (congrArg Fin.val (firstKeep 3 (by decide))).trans entry.group
  have mc : readings move.bank 40 = i.val :=
    (congrArg Fin.val (firstKeep 4 (by decide))).trans entry.axis
  have md : readings move.bank 48 = n :=
    (congrArg Fin.val (firstKeep 5 (by decide))).trans entry.dim
  obtain ⟨fs,t,mt,shape,costShape,place,side,_,mem',_,_⟩ :=
    OwnedVertex.prepareShape_run pub mac p i high move.bank m mu mo mg mc md half two
  have eqMem' : mt = m := funext fun j => Fin.ext (congrFun mem' j)
  subst mt
  let tr := first.trace ++ (es ++ (move.trace ++ fs))
  have run : Runs pub mac decodeOwner r m tr t m := start.seq (read.seq (setup.seq shape))
  have all := run.unsigned_events (by decide)
  have fitWord {v : Word w} {k : ℕ} (eqn : v.val = k) : v = word w k :=
    Fin.ext (eqn.trans (word_val w k (eqn ▸ v.isLt)).symm)
  have rank' : (t 43).val = (selectorOrder n K h u).val :=
    (congrArg Fin.val ((shape.keepsReg (k := 43) (by decide)).trans
      (setup.keepsReg (k := 43) (by decide)))).trans rank
  refine ⟨t,tr,run,⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (all e he).1),fun e he => (all e he).2⟩,
    ?_,fitWord rank',fitWord place,fitWord side,?_⟩
  · have hc₁ : traceCost first.trace = 2 := rfl
    have hc₂ : traceCost move.trace = 3 := rfl
    simp only [tr,traceCost,VPVNP.RAMBuckets.cost_append] at *
    unfold decodeOwnerCost
    omega
  · intro j hj
    exact run.keepsReg ((by decide : ∀ j : Reg, j ∉ decodeScratch → decodeOwner.keeps j = true) j hj)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedScatterPacket.lean
section

/-! # Native callback scattering one selected packet in the owned-row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Common, choice-free part of every path through an owned packet. -/
def ownedPrefix (n K h : ℕ) : Code := .seq (copySelectors n K h) decodeOwner

/-- Full native callback at a valid packet trial. -/
def ownedPacket (n b h K s : ℕ) : Code := .seq (ownedPrefix n K h) (scatterPacket n b h K s)

/-- Tick allowance for a packet callback with its actual radix table and reserved rectangle. -/
def ownedPacketCost (n b h K s : ℕ) : ℕ :=
  4 * selectorWidth n K h + 3 + decodeOwnerCost n (selectorWidth n K h) +
  (2 * (Fintype.card (Selector n K h) + (n+1)) + 4 * bodyWidth n b h s + 4)

/-- The physical copy of a selector stores the bits expected by the ordinary reader. -/
theorem selectorImage_stored (m : Memory w) (base : ℕ) (u : Selector n K h) (one : 1 < 2^w) :
    SelectorRead.Stored (readings (image (selectorPositions u) base m)) base u := by
  intro j
  let bit := VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
    (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j
  have hit := image_at (selectorPositions u) base m
    ⟨j.val, by simpa only [selectorPositions,List.length_ofFn] using j.isLt⟩ (b := bit)
    (by simp [bit,selectorPositions,Position.value])
  exact (congrArg Fin.val hit).trans (word_val _ _ (bit.toNat_le.trans_lt one))

/-- The prefix contains neither nondeterministic bits nor private calls. -/
theorem ownedPrefix_deterministic : (ownedPrefix n K h).deterministic = true := by
  have prog (k : ℕ) : (program (List.replicate k .selector)).deterministic = true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ,program,Code.deterministic,ih,Bool.and_true]
      decide
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide,prog _⟩,by decide⟩

/-- Every valid prefix returns the real selector and owner keys, leaving the two routed
cursors at the end of the selector copy and the beginning of the crossing stream. -/
theorem ownedPrefix_run (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (input : Prepared src (selectorPositions u) c m) :
    ∃ t es, Runs pub mac (ownedPrefix n K h) r m es t (image (selectorPositions u) c.dest m) ∧
      TraceOK es [] es.length ∧ traceCost es ≤ 4*selectorWidth n K h+3+decodeOwnerCost n (selectorWidth n K h) ∧
      (advance (selectorPositions u) c).loaded t ∧ t 43 = word w (selectorOrder n K h u).val ∧
      t 44 = word w (2^i.val) ∧ t 45 = wordBit w (ownerBit i p.1.2 high) ∧
      ∀ j : Reg, j.val < 36 → t j = r j := by
  have base : r 24 = word w c.dest :=
    Fin.ext (addr.trans (word_val _ _ (addr ▸ (r 24).isLt)).symm)
  obtain ⟨a,es,copy,copied,cost,loaded,keep⟩ := copySelectors_run pub mac src u c r m sel cross base input
  let bank := image (selectorPositions u) c.dest m
  have one : 1 < 2^w := (Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit)
  have safe (j : Reg) (hj : j.val < 36) : a j = r j :=
    keep j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,59,60] : List Reg)) j hj)
  have owner : OwnerInput (K := K) (h := h) p i high a := by
    rcases entry with ⟨hu,ho,hg,ha,hn,hw,hk⟩
    exact ⟨(congrArg Fin.val (safe 15 (by decide))).trans hu,(congrArg Fin.val (safe 25 (by decide))).trans ho,
      (congrArg Fin.val (safe 3 (by decide))).trans hg,(congrArg Fin.val (safe 4 (by decide))).trans ha,
      (congrArg Fin.val (safe 5 (by decide))).trans hn,(congrArg Fin.val (safe 8 (by decide))).trans hw,
      (congrArg Fin.val (safe 9 (by decide))).trans hk⟩
  obtain ⟨t,fs,decode,clear,budget,key,place,side,frame⟩ := decodeOwner_run
    (pub := pub) (mac := mac) p i high u a bank c.dest owner
    ((congrArg Fin.val (safe 24 (by decide))).trans addr) (selectorImage_stored m c.dest u one) fit room
  have untouched (j : Reg) (hj : j.val < 39 ∨ j = 59) : t j = a j :=
    frame j ((by decide : ∀ j : Reg, j.val < 39 ∨ j = 59 → j ∉ decodeScratch) j hj)
  refine ⟨t,es++fs,copy.seq decode,by simpa using copied.append clear,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost budget),?_,key,place,side,
    fun j hj => (untouched j (.inl (by omega))).trans (safe j hj)⟩
  exact ⟨(untouched 36 (by decide)).trans loaded.1,(untouched 37 (by decide)).trans loaded.2.1,
    (untouched 38 (by decide)).trans loaded.2.2.1,(untouched 59 (by decide)).trans loaded.2.2.2⟩

/-- A complete selected-packet execution produces the prescribed two-stage bank image.
Only locally owned positions consume choices; every other event has positive sign as well.
All low registers survive for the enclosing trial and symbol-row loops. -/
theorem ownedPacket_run (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (input : Prepared src (selectorPositions u) c m)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (body : Prepared src (bodyPositions u i (ownerBit i p.1.2 high) x z) (advance (selectorPositions u) c)
      (image (selectorPositions u) c.dest m)) :
    let ps := bodyPositions u i (ownerBit i p.1.2 high) x z
    let mid := advance (selectorPositions u) c
    ∃ t es, Runs pub mac (ownedPacket n b h K s) r m es t (image ps mid.dest (image (selectorPositions u) c.dest m)) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ ownedPacketCost n b h K s ∧ (advance ps mid).loaded t ∧
      ∀ j : Reg, j.val < 36 → t j = r j := by
  intro ps mid
  obtain ⟨a,es,pre,clear,hcost,loaded,key,place,side,keep⟩ :=
    ownedPrefix_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room input
  obtain ⟨t,fs,run,trace,budget,hfinal,frame⟩ := scatterPacket_run pub mac src u i (ownerBit i p.1.2 high) a
    (image (selectorPositions u) c.dest m) mid loaded key place side fit x z body
  refine ⟨t,es++fs,pre.seq run,by simpa using clear.append trace,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hcost budget),hfinal,?_⟩
  intro j hj
  exact (frame j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,58,60] : List Reg)) j hj)).trans (keep j hj)

/-- Given its deterministic prefix, every native return has precisely the digit realization
of the dispatched owner, including the exact chronology of the prefix and the digit actions. -/
theorem ownedPacket_iff {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r a : Bank w}
    {m ma : Memory w} {pre} (preRun : Runs pub mac (ownedPrefix n K h) r m pre a ma)
    (one : a 59 = 1) (key : a 43 = word w (selectorOrder n K h u).val)
    (place : a 44 = word w (2^i.val)) (side : a 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es t mt} :
    Runs pub mac (ownedPacket n b h K s) r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = bodyModes b s u i owner ∧
        let e := result ds (Function.update a (58 : Reg) 0) ma
        es = pre ++ (List.replicate (dispatchTicks (selectorOrder n K h u) i owner) (tick w) ++ e.trace) ∧
          t = e.bank ∧ mt = e.mem := by
  constructor
  · intro whole
    obtain ⟨ls,fs,y,my,htr,head,tail⟩ := Runs.seq_iff.mp whole
    obtain ⟨rfl,rfl,rfl⟩ := head.unique_of_deterministic ownedPrefix_deterministic preRun
    obtain ⟨ds,modes,ht,bank,mem⟩ := (scatterPacket_iff u i owner _ _ one key place side fit).mp tail
    exact ⟨ds,modes,htr.trans (congrArg (_ ++ ·) ht),bank,mem⟩
  · rintro ⟨ds,modes,rfl,rfl,rfl⟩
    exact preRun.seq ((scatterPacket_iff u i owner _ _ one key place side fit).mpr ⟨ds,modes,rfl,rfl,rfl⟩)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedScatterRealization.lean
section

/-! # Recovering demand and supply words from a native scatter realization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ}

/-- The body contains only private bits, crossing bits and unused reservations. -/
theorem body_selector_nil (u : Selector n K h) (i : Fin (n+1)) (owner : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (bodyPositions u i owner x z).filterMap Position.selectorBit = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
  cases (bodyOrder n b h s).symm k with
  | inl e => simp only [ownedPosition]; split_ifs <;> rfl
  | inr e => simp only [ownedPosition]; split_ifs <;> rfl

/-- The packet consumes its fixed selector prefix and exactly the declared crossing payload.
The destination reaches the end of its full reservation. -/
theorem ownedPacket_advance (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (c : Cursor)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    advance (bodyPositions u i owner x z) (advance (selectorPositions u) c) =
      ⟨c.selector + selectorWidth n K h,c.crossing + ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i),
        c.dest + bankWidth n b h K s⟩ := by
  rw [selectors_advance,advance_counts,body_selector_nil,body_cross_length]
  simp [bodyPositions,bankWidth,supplyBase,bodyWidth,Nat.add_assoc]

/-- Erase the value of a locally chosen bit, retaining precisely the routed source requirements. -/
def Position.routed : Position → Position
  | .localBit _ => .unused
  | p => p

private theorem ready_routed {src : Set ℕ} {p q : Position} {c : Cursor} {m : Memory w}
    (eqn : p.routed = q.routed) : p.ready src c m ↔ q.ready src c m := by
  cases p <;> cases q <;> simp_all [Position.routed,Position.ready]

private theorem next_routed {p q : Position} {c : Cursor}
    (eqn : p.routed = q.routed) : c.next p = c.next q := by
  cases p <;> cases q <;> simp_all [Position.routed,Cursor.next]

/-- Altering the private choices does not change any routed input or destination address check. -/
theorem Prepared.of_routed {src : Set ℕ} {ps qs : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src ps c m) (eqn : ps.map Position.routed = qs.map Position.routed) : Prepared src qs c m := by
  induction ps generalizing qs c with
  | nil =>
    obtain rfl : qs = [] := by simpa using eqn.symm
    trivial
  | cons p ps ih =>
    cases qs with
    | nil => simp at eqn
    | cons q qs =>
      obtain ⟨head,tail⟩ := List.cons.inj eqn
      exact ⟨(ready_routed head).mp hp.1,next_routed (c := c) head ▸ ih hp.2 tail⟩

/-- Recover a private bit when present, using the prior field value at routed or unused slots. -/
def Digit.merge (prior : Bool) : Digit → Bool
  | .privateBit bit => bit
  | _ => prior

private theorem localDigit {d : Digit} (prior : Bool) (hm : d.mode = .privateBit) :
    Position.digit (.localBit (d.merge prior)) = d := by
  cases d <;> simp_all [Digit.mode,Digit.merge,Position.digit]

private theorem merge_keep {d : Digit} (prior : Bool) (hm : d.mode ≠ .privateBit) :
    d.merge prior = prior := by cases d <;> simp_all [Digit.mode,Digit.merge]

private theorem same_digit {p : Position} {d : Digit} (hm : d.mode = p.digit.mode) (hn : d.mode ≠ .privateBit) :
    p.digit = d := by cases p <;> cases d <;> simp_all [Digit.mode,Position.digit]

/-- Every realizable digit list specifies actual demand and supply functions, extending prior
values on all non-owned demands, crossing supplies and non-owned internal supplies. -/
theorem bodyDigits_recover (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (ds : List Digit)
    (modes : ds.map Digit.mode = bodyModes b s u i owner)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    ∃ x' z', (bodyPositions u i owner x' z').map Position.digit = ds ∧
      (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner → x' e j = x e j) ∧
      (∀ e j, e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner → z' e j = z e j) ∧
      (bodyPositions u i owner x z).map Position.routed = (bodyPositions u i owner x' z').map Position.routed := by
  have known := bodyModes_eq u i owner x z
  have md := modes.trans known.symm
  have len : ds.length = bodyWidth n b h s := by simpa [bodyPositions] using congrArg List.length md
  let field (q : BodySlot n b h s) := ds[(bodyOrder n b h s q).val]'(by rw [len]; exact (bodyOrder n b h s q).isLt)
  have mode (q : BodySlot n b h s) : (field q).mode = (ownedPosition u i owner x z q).digit.mode := by
    have hit := List.ext_getElem_iff.mp md
    let k := bodyOrder n b h s q
    have h1 : k.val < (ds.map Digit.mode).length := by simpa only [List.length_map,len] using k.isLt
    have h2 : k.val < ((bodyPositions u i owner x z).map (fun p => p.digit.mode)).length := by
      simpa only [bodyPositions,List.length_map,List.length_ofFn] using k.isLt
    simpa [field,k,bodyPositions] using hit.2 k.val h1 h2
  let x' (e : Ends n) (j : Fin (h*b)) := (field (.inl (e,j))).merge (x e j)
  let pos (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) : Fin (h*s) :=
    ⟨j.val,j.isLt.trans_le (supplyWidth_le u e s)⟩
  let z' (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) := (field (.inr (e,pos e j))).merge (z e j)
  have xd (e : Ends n) (j : Fin (h*b)) (hn : finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner) :
      x' e j = x e j := by
    apply merge_keep
    rw [mode]
    simp [ownedPosition,hn,Position.digit,Digit.mode]
  have zd (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e))
      (hn : e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner) : z' e j = z e j := by
    apply merge_keep
    rw [mode]
    rcases hn with h | h
    · simp [ownedPosition,pos,j.isLt,h,Position.digit,Digit.mode]
    · by_cases eqn : e.2 = i <;> simp [ownedPosition,pos,j.isLt,eqn,h,Position.digit,Digit.mode]
  have digit (q : BodySlot n b h s) : (ownedPosition u i owner x' z' q).digit = field q := by
    have hm := mode q
    cases q with
    | inl a =>
      rcases a with ⟨e,j⟩
      by_cases side : finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) = owner
      · simp only [ownedPosition,side,ite_true,Position.digit,Digit.mode] at hm
        simpa only [ownedPosition,side,ite_true,x'] using localDigit (x e j) hm
      · simp only [ownedPosition,side,ite_false] at hm ⊢
        exact same_digit hm (by rw [hm]; decide)
    | inr a =>
      rcases a with ⟨e,j⟩
      by_cases hj : j.val < payload (onEdge s) u.2 e
      · simp only [ownedPosition,hj,dite_true] at hm ⊢
        by_cases hi : e.2 = i
        · simp only [hi,ite_true,zd e ⟨j.val,hj⟩ (Or.inl hi)] at hm ⊢
          exact same_digit hm (by rw [hm]; simp [Position.digit,Digit.mode])
        · simp only [hi,ite_false] at hm ⊢
          by_cases side : finTwoEquiv (e.1 i) = owner
          · simp only [side,ite_true,Position.digit,Digit.mode] at hm
            simpa only [side,ite_true,z',pos] using localDigit (z e ⟨j.val,hj⟩) hm
          · simp only [side,ite_false] at hm ⊢
            exact same_digit hm (by rw [hm]; decide)
      · simp only [ownedPosition,hj,dite_false] at hm ⊢
        exact same_digit hm (by rw [hm]; decide)
  refine ⟨x',z',?_,xd,zd,?_⟩
  · apply List.ext_getElem (by simp [bodyPositions,len])
    intro j hj _
    let k : Fin (bodyWidth n b h s) := ⟨j,by simpa [bodyPositions] using hj⟩
    simpa only [field,Equiv.apply_symm_apply,bodyPositions,List.getElem_map,List.getElem_ofFn] using
      digit ((bodyOrder n b h s).symm k)
  · simp only [bodyPositions,List.map_ofFn,Function.comp_def]
    congr 1
    funext k
    cases (bodyOrder n b h s).symm k with
    | inl q => simp only [ownedPosition]; split_ifs <;> rfl
    | inr q =>
      rcases q with ⟨e,j⟩
      by_cases hj : j.val < payload (onEdge s) u.2 e
      · by_cases hi : e.2 = i
        · simp [ownedPosition,hj,hi,zd e ⟨j.val,hj⟩ (.inl hi)]
        · simp only [ownedPosition,hj,dite_true,hi,ite_false]; split_ifs <;> rfl
      · simp [ownedPosition,hj]


variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- All returning packet traces from the same entry bank with the same local choices are identical. -/
theorem ownedPacket_unique {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r a : Bank w}
    {m ma : Memory w} {pre} (preRun : Runs pub mac (ownedPrefix n K h) r m pre a ma)
    (one : a 59 = 1) (key : a 43 = word w (selectorOrder n K h u).val)
    (place : a 44 = word w (2^i.val)) (side : a 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es fs t t' mt mt'}
    (run : Runs pub mac (ownedPacket n b h K s) r m es t mt)
    (run' : Runs pub mac (ownedPacket n b h K s) r m fs t' mt')
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨d₁,m₁,rfl,rfl,rfl⟩ := (ownedPacket_iff preRun one key place side fit).mp run
  obtain ⟨d₂,m₂,rfl,rfl,rfl⟩ := (ownedPacket_iff preRun one key place side fit).mp run'
  have h₁ := (result_trace d₁ (Function.update a (58 : Reg) 0) ma).1.2.1
  have h₂ := (result_trace d₂ (Function.update a (58 : Reg) 0) ma).1.2.1
  simp only [List.flatMap_append,List.append_cancel_left_eq,h₁,h₂] at eqn
  obtain rfl := choices_injective (m₁.trans m₂.symm) eqn
  exact ⟨rfl,rfl,rfl⟩

/-- Invert an arbitrary returning native packet into concrete physical demands and supplies.
The exact trace, memory, cursors, cost, positive signs and non-owned values are all retained. -/
theorem ownedPacket_recover (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (input : Prepared src (selectorPositions u ++ bodyPositions u i (ownerBit i p.1.2 high) x z) c m)
    {es t mt} (run : Runs pub mac (ownedPacket n b h K s) r m es t mt) :
    ∃ x' z', let owner := ownerBit i p.1.2 high
             let ps := bodyPositions u i owner x' z'
             let mid := advance (selectorPositions u) c
             (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner → x' e j = x e j) ∧
             (∀ e j, e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner → z' e j = z e j) ∧
             TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
             traceCost es ≤ ownedPacketCost n b h K s ∧ mt = image ps mid.dest (image (selectorPositions u) c.dest m) ∧
             (advance ps mid).loaded t ∧ ∀ j : Reg, j.val < 36 → t j = r j := by
  let owner := ownerBit i p.1.2 high
  obtain ⟨preIn,bodyIn⟩ := input.split
  obtain ⟨a,pre,preRun,preOK,_,loaded,key,place,side,_⟩ :=
    ownedPrefix_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room preIn
  obtain ⟨ds,modes,real,_,_⟩ := (ownedPacket_iff preRun loaded.2.2.2 key place side fit).mp run
  obtain ⟨x',z',digits,hx,hz,routed⟩ := bodyDigits_recover u i owner ds modes x z
  have bits : es.flatMap TeamRAM.Event.choices = ds.flatMap Digit.choices := by
    rw [real]
    simp only [List.flatMap_append,preOK.2.1,List.nil_append,(result_trace ds _ _).1.2.1]
    simp [tick]
  obtain ⟨t',fs,path,tr,cost,final,keep⟩ :=
    ownedPacket_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room preIn x' z'
      (bodyIn.of_routed routed)
  have eqn := ownedPacket_unique preRun loaded.2.2.2 key place side fit run path
    (bits.trans ((congrArg (List.flatMap Digit.choices) digits).symm.trans tr.2.1.symm))
  exact ⟨x',z',hx,hz,eqn.1 ▸ tr,eqn.1 ▸ cost,eqn.2.2,eqn.2.1 ▸ final,eqn.2.1 ▸ keep⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedPacketRowModel.lean
section

/-! # Exact images and routed streams of an owned cube-packet row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- Inputs of the native callback along one strict symbol row. All per-packet fields refer to
the globally indexed physical packet. -/
structure PacketRowData (n d blocks b h K s : ℕ) where
  /-- Grouping coordinate. -/
  axis : Fin (n+1)
  /-- Increasing symbol pair of this row. -/
  pair : Symbols d
  /-- Whether this team is at the upper group. -/
  high : Bool
  /-- Absolute packet-bank base. -/
  base : ℕ
  /-- Packet-bank stride. -/
  stride : ℕ
  /-- Next incoming selector bit address at row entry. -/
  selector : ℕ
  /-- Next incoming crossing bit address at row entry. -/
  crossing : ℕ
  /-- Common selection encoded in the public routed prefix. -/
  select : Packet n d blocks → Selector n K h
  /-- Assigned physical demand words. -/
  demand : Packet n d blocks → Ends n → Fin (h*b) → Bool
  /-- Assigned physical supply words at the selected edge widths. -/
  supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

/-- The physical packet produced at a selected finite trial. -/
abbrev packet (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t) :=
  (packetRowEquiv D.axis D.pair ⟨t,ok⟩).val

/-- The two source cursors and complete memory after any scan prefix. -/
structure State (w : ℕ) where
  /-- Next selector word. -/
  sel : ℕ
  /-- Next crossing word. -/
  cross : ℕ
  /-- Memory including all preceding packet writes. -/
  mem : Memory w

/-- The body rectangle prepared for the actual owned side of this packet. -/
def body (p : Packet n d blocks) :=
  bodyPositions (D.select p) D.axis (ownerBit D.axis p.1.2 D.high) (D.demand p) (D.supply p)

/-- Routed cursors and destination of the native callback at a selected packet. -/
def cursor (p : Packet n d blocks) (z : State w) : Cursor :=
  ⟨z.sel,z.cross,RoutingISA.OwnedVertex.bankAt D.base D.stride p⟩

/-- The actual crossing length of this selected packet in the chosen cut. -/
def crossLength (p : Packet n d blocks) :=
  ∑ v : Vertex (n+1), payload (onEdge s) (D.select p).2 (v,D.axis)

/-- Scatter both the selector prefix and its selected data rectangle, in their native order. -/
def visit (p : Packet n d blocks) (z : State w) : State w :=
  let c := D.cursor p z
  let prefixImage := image (selectorPositions (D.select p)) c.dest z.mem
  ⟨z.sel+selectorWidth n K h,z.cross+D.crossLength p,image (D.body p) (c.dest+selectorWidth n K h) prefixImage⟩

/-- The exact chronological packet image up to local trial index `k`. -/
def before (m : Memory w) : ℕ → State w
  | 0 => ⟨D.selector,D.crossing,m⟩
  | k+1 =>
    let z := before m k
    match RoutingISA.OwnedVertex.packetAtNat D.axis D.pair k with
    | none => z
    | some p => D.visit p z

/-- A valid trial applies the physical update of its unique packet. -/
theorem before_visit (m : Memory w) (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t) :
    D.before m (t.val+1) = D.visit (D.packet t ok) (D.before m t.val) := by
  rw [before,(RoutingISA.OwnedVertex.selected_fields D.axis D.pair t ok).1]

/-- Invalid other-coordinate digits change neither routed cursor nor memory. -/
theorem before_skip (m : Memory w) (t : Fin (packetTrials n d blocks)) (no : ¬packetTrialValid t) :
    D.before m (t.val+1) = D.before m t.val := by
  rw [before]
  simp only [RoutingISA.OwnedVertex.packetAtNat,t.isLt,dite_true,Fin.eta,packetTrial,no,dite_false]

/-- Prepared source bits and separated destinations at every selected trial, as a condition on the
original row memory. -/
def PreparedRow (src : Set ℕ) (m : Memory w) : Prop :=
  ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t),
    let p := D.packet t ok
    Prepared src (selectorPositions (D.select p) ++ D.body p) (D.cursor p (D.before m t.val)) m

/-- Initial routed input stays resident through every finite prefix. -/
theorem before_source {src : Set ℕ} (m : Memory w) (ready : D.PreparedRow src m) (k : ℕ) :
    ∀ j ∈ src, (D.before m k).mem j = m j := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro j hj
    by_cases hk : k < packetTrials n d blocks
    · let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
      by_cases ok : packetTrialValid t
      · let p := D.packet t ok
        rw [D.before_visit m t ok]
        obtain ⟨pre,suffix⟩ := (prepared_congr _ _ _ _ ih (ready t ok)).split
        rw [selectors_advance] at suffix
        exact (suffix.image_source hj).trans ((pre.image_source hj).trans (ih j hj))
      · rw [D.before_skip m t ok]
        exact ih j hj
    · rw [before]
      simpa only [RoutingISA.OwnedVertex.packetAtNat,hk,dite_false] using ih j hj

/-- Private choices at a candidate: the body word at a selected physical packet and the empty
sequence on an invalid trial. -/
def choices (t : Fin (packetTrials n d blocks)) :=
  if ok : packetTrialValid t then ((D.body (D.packet t ok)).map Position.digit).flatMap Digit.choices else []

end PacketRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedScatterRow.lean
section

/-! # Native selected-packet scatter across a whole strict symbol row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned Physical.VertexIndex
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally Finset

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Entry state of the physical strict-row packet loop. -/
structure Entry (r : Bank w) (m : Memory w) : Prop where
  /-- All fields of the ordinary mixed-radix trial iterator. -/
  scan : packetReady (blocks := blocks) D.axis D.pair D.stride D.base 0 (.ofWords r m)
  /-- Local side's grouping symbol. -/
  group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val
  /-- Grouping coordinate. -/
  axis : readings r 4 = D.axis.val
  /-- Number of remaining coordinates. -/
  dim : readings r 5 = n
  /-- Selector bit width. -/
  width : readings r 8 = selectorWidth n K h
  /-- Cardinality of the selector range. -/
  count : readings r 9 = Fintype.card (Selector n K h)
  /-- Next routed selector word. -/
  selector : r 36 = word w D.selector
  /-- Next routed crossing word. -/
  crossing : r 37 = word w D.crossing

/-- Full physical packet-row postcondition at a chronological trial prefix. -/
structure At (r₀ : Bank w) (m₀ : Memory w) (k : ℕ) (r : Bank w) (m : Memory w) : Prop where
  /-- Persistent low words, excluding the live trial cursor. -/
  low : ∀ j : Reg, j.val < 24 → j ≠ 18 → r j = r₀ j
  /-- Trial cursor. -/
  trial : readings r 18 = k
  /-- Routed selector cursor. -/
  selector : r 36 = word w (D.before m₀ k).sel
  /-- Routed crossing cursor. -/
  crossing : r 37 = word w (D.before m₀ k).cross
  /-- Actual complete memory image. -/
  memory : m = (D.before m₀ k).mem

private theorem bump {r₀ r : Bank w} {m₀ m : Memory w} {k : ℕ} (one : readings r 1 = 1)
    (trial : readings r 18 = k) (cap : k+1 < 2^w) (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → r j = r₀ j)
    (sel : r 36 = word w (D.before m₀ (k+1)).sel) (cross : r 37 = word w (D.before m₀ (k+1)).cross)
    (hm : m = (D.before m₀ (k+1)).mem) : D.At r₀ m₀ (k+1) (bumpBank r 18) m := by
  have fits : (r 18).val + (r 1).val < 2^w := by
    change readings r 18 + readings r 1 < _
    rwa [trial,one]
  refine ⟨fun j hj hn => (Function.update_of_ne hn ..).trans (low j hj hn),?_,sel,cross,hm⟩
  change ((Function.update r 18 (r 18 + r 1)) 18).val = k+1
  rw [Function.update_self,Fin.val_add_eq_of_add_lt fits]
  exact congrArg₂ Nat.add trial one

/-- Actual trial preparation, selector copying and validation, owner dispatch, and private
or routed stores for every selected packet of the row. The only nondeterministic bits are
the assigned local demands and internal supplies, in their native chronological order. -/
theorem scatterRow_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r₀ : Bank w) (m₀ : Memory w) (entry : D.Entry r₀ m₀)
    (prepared : D.PreparedRow src m₀) (positive : 0 < D.stride)
    (width : selectorWidth n K h ≤ D.stride)
    (allocation : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ 2^w)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) :
    TraceRun pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r₀ m₀
      (rowChoices packetTrialValid D.choices)
      ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1)
      (D.At r₀ m₀ (packetTrials n d blocks)) := by
  let N := packetTrials n d blocks
  let I := D.At r₀ m₀
  let addr (t : Fin N) := D.base + trialPacketIndex d ((d*d)^D.axis.val) blocks D.pair.val.1.val D.pair.val.2.val t.val * D.stride
  let P (t : Fin N) (r : Bank w) (m : Memory w) := I t.val r m ∧
    readings r 24 = addr t ∧ readings r 25 = t.val/blocks%2 ∧ readings r 40 = if packetTrialValid t then 1 else 0
  obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩ := entry.scan
  have cap : N < 2^w := by change packetTrials n d blocks < _; rw [← r19]; exact (r₀ 19).isLt
  have regs k r m (hi : I k r m) : readings r 18 = k ∧ readings r 19 = N :=
    ⟨hi.trial,(congrArg Fin.val (hi.low 19 (by decide) (by decide))).trans r19⟩
  have space (t : Fin N) : addr t + D.stride ≤ 2^w := by
    have le := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt (trialPacketIndex_lt D.axis D.pair t))
    rw [Nat.succ_mul] at le
    dsimp only [addr]
    omega
  have prepare (t : Fin N) r m (hi : I t.val r m) :
      TraceRun pub mac (packetCandidate n) r m [] (6*n+19) (P t) := by
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have prep := packetCandidate_run pub mac r m D.axis D.pair t
      ((low 0 (by decide) (by decide)).trans r0) ((low 1 (by decide) (by decide)).trans r1)
      ((low 2 (by decide) (by decide)).trans r2) ((low 10 (by decide) (by decide)).trans r10)
      ((low 11 (by decide) (by decide)).trans r11) ((low 12 (by decide) (by decide)).trans r12)
      ((low 13 (by decide) (by decide)).trans r13) ((low 14 (by decide) (by decide)).trans r14)
      ((low 15 (by decide) (by decide)).trans r15) ((low 16 (by decide) (by decide)).trans r16)
      ((low 17 (by decide) (by decide)).trans r17) hi.trial positive
      ((Nat.lt_add_of_pos_right positive).trans_le (space t))
    apply (packetCandidate_traced prep).mono le_rfl
    rintro y my ⟨⟨base,ori,_,flag,keep,mem⟩,sel,cross⟩
    exact ⟨⟨fun j hj hn => (Fin.ext (keep j hj)).trans (hi.low j hj hn),(keep 18 (by decide)).trans hi.trial,
      sel.trans hi.selector,cross.trans hi.crossing,(funext fun j => Fin.ext (congrFun mem j)).trans hi.memory⟩,base,ori,flag⟩
  have flag t r m (hp : P t r m) : r 40 = r 1 ↔ packetTrialValid t := by
    obtain ⟨hi,_,_,flag⟩ := hp
    have unit : readings r 1 = 1 := (congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans r1
    rw [Fin.ext_iff]
    change readings r 40 = readings r 1 ↔ _
    by_cases h : packetTrialValid t <;> simp [flag,unit,h]
  have visit (t : Fin N) (ok : packetTrialValid t) r m (hp : P t r m) :
      TraceRun pub mac (ownedPacket n b h K s) r m (D.choices t) (ownedPacketCost n b h K s)
        (fun y my => I (t.val+1) (bumpBank y 18) my) := by
    obtain ⟨hi,base,ori,_⟩ := hp
    let p := D.packet t ok
    let c := D.cursor p (D.before m₀ t.val)
    obtain ⟨_,row,orient,rank⟩ := OwnedVertex.selected_fields D.axis D.pair t ok
    have eqRow : p.1.1 D.axis = D.pair := row
    have eqBase : addr t = c.dest := congrArg (fun k => D.base+k*D.stride) rank
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have grp : readings r 3 = (groupSymbol p D.axis D.high).val := by
      rw [groupSymbol,eqRow]
      exact (low 3 (by decide) (by decide)).trans entry.group
    have upper : readings r 15 = (p.1.1 D.axis).val.2.val :=
      (low 15 (by decide) (by decide)).trans (r15.trans ((congrArg (fun q : Symbols d => q.val.2.val) eqRow).symm))
    have fields : OwnerInput (K := K) (h := h) p D.axis D.high r :=
      ⟨upper,ori.trans orient.symm,grp,(low 4 (by decide) (by decide)).trans entry.axis,
        (low 5 (by decide) (by decide)).trans entry.dim,(low 8 (by decide) (by decide)).trans entry.width,
        (low 9 (by decide) (by decide)).trans entry.count⟩
    have ready := prepared_congr _ _ _ m
      (fun j hj => (congrFun hi.memory j).trans (D.before_source m₀ prepared t.val j hj)) (prepared t ok)
    obtain ⟨pre,after⟩ := ready.split
    have room : c.dest+selectorWidth n K h ≤ 2^w := eqBase ▸ (Nat.add_le_add_left width _).trans (space t)
    obtain ⟨y,es,run,trace,cost,final,keep⟩ := ownedPacket_run (pub := pub) (mac := mac) src p D.axis D.high (D.select p)
      c r m fields hi.selector hi.crossing (base.trans eqBase) fit room pre (D.demand p) (D.supply p) after
    rw [ownedPacket_advance] at final
    refine ⟨es,y,_,run,by simpa only [choices,ok,dite_true,body,p] using trace,cost,?_⟩
    apply D.bump ((congrArg Fin.val (keep 1 (by decide))).trans ((low 1 (by decide) (by decide)).trans r1))
      ((congrArg Fin.val (keep 18 (by decide))).trans hi.trial) ((Nat.succ_le_of_lt t.isLt).trans_lt cap)
      (fun j hj hn => (keep j (by omega)).trans (hi.low j hj hn))
    · rw [D.before_visit m₀ t ok]
      exact final.1
    · rw [D.before_visit m₀ t ok]
      exact final.2.1
    · rw [D.before_visit m₀ t ok,selectors_advance,hi.memory]
      rfl
  have skip (t : Fin N) (no : ¬packetTrialValid t) r m (hp : P t r m) : I (t.val+1) (bumpBank r 18) m := by
    have hi := hp.1
    apply D.bump ((congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans r1) hi.trial
      ((Nat.succ_le_of_lt t.isLt).trans_lt cap) hi.low
    · simpa only [D.before_skip m₀ t no] using hi.selector
    · simpa only [D.before_skip m₀ t no] using hi.crossing
    · simpa only [D.before_skip m₀ t no] using hi.memory
  exact traceRow_run (packetCandidate n) (ownedPacket n b h K s) (6*n+19) packetTrialValid D.choices
    (fun _ => ownedPacketCost n b h K s) I P regs prepare flag visit skip r₀ m₀
    ⟨fun _ _ _ => rfl,r18,entry.selector,entry.crossing,rfl⟩

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedPacketTape.lean
section

/-! # Realizing a complete chronological choice tape on a fixed packet row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase
open DiagonalResidueRAM Tally ChoiceTape

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Replace just the bit assignments while retaining the selected ranks and physical layout. -/
def withWords (x : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (D.select p).2 e) → Bool) :=
  { D with demand := x, supply := z }

/-- Both routed input cursors depend only on the public selectors, even if every private bit
is changed. -/
theorem withWords_cursors (x z) (m : Memory w) (k : ℕ) :
    ((D.withWords x z).before m k).sel = (D.before m k).sel ∧
    ((D.withWords x z).before m k).cross = (D.before m k).cross := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [before,before]
    change (match RoutingISA.OwnedVertex.packetAtNat D.axis D.pair k with
      | none => _ | some p => (D.withWords x z).visit p _).sel = _ ∧ _
    split <;> simp_all [visit,withWords,crossLength]

/-- Recovered private fields still meet the initial source conditions as long as every routed
position agrees with its original requirement. -/
theorem prepared_withWords {src : Set ℕ} (m : Memory w) (ready : D.PreparedRow src m) (x z)
    (routed : ∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) :
    (D.withWords x z).PreparedRow src m := by
  intro t ok
  let p := D.packet t ok
  have same : (D.withWords x z).cursor p ((D.withWords x z).before m t.val) = D.cursor p (D.before m t.val) := by
    unfold cursor
    rw [(D.withWords_cursors x z m t.val).1,(D.withWords_cursors x z m t.val).2]
    rfl
  change Prepared src (selectorPositions (D.select p) ++ (D.withWords x z).body p)
    ((D.withWords x z).cursor p ((D.withWords x z).before m t.val)) m
  rw [same]
  exact (ready t ok).of_routed (by simp only [List.map_append,routed,p])

/-- Count the private digit slots of the packet at each actual candidate. -/
def privateWidth (t : Fin (packetTrials n d blocks)) :=
  if ok : packetTrialValid t then
    let p := D.packet t ok
    privateCount (bodyModes b s (D.select p) D.axis (ownerBit D.axis p.1.2 D.high))
  else 0

/-- Bit fields off the visited row or off its owned side retain their original assignments.
In particular, all incoming crossing supplies are preserved. -/
def KeepsExterior (x : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (D.select p).2 e) → Bool) : Prop :=
  ∀ p, (p.1.1 D.axis ≠ D.pair → x p = D.demand p ∧ z p = D.supply p) ∧
    (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) D.axis) ≠ ownerBit D.axis p.1.2 D.high →
      x p e j = D.demand p e j) ∧
    (∀ e j, e.2 = D.axis ∨ finTwoEquiv (e.1 D.axis) ≠ ownerBit D.axis p.1.2 D.high → z p e j = D.supply p e j)

/-- Every prescribed tape admits a physical demand/supply assignment whose native row consumes
its entire predicted prefix. Unvisited or non-owned values stay fixed. -/
theorem realize_tape (tape : ℕ → Bool) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      rowChoices packetTrialValid (D.withWords x z).choices =
        segment tape 0 (offset D.privateWidth (packetTrials n d blocks)) := by
  classical
  let modes (p : Packet n d blocks) := bodyModes b s (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
  let rank (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :=
    ((packetRowEquiv D.axis D.pair).symm ⟨p,hp⟩).val
  let rect (p : Packet n d blocks) := bodyPositions (b := b) (s := s) (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
  have draw (p : Packet n d blocks) :
      ∃ x z, (p.1.1 D.axis ≠ D.pair → x = D.demand p ∧ z = D.supply p) ∧
        (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) D.axis) ≠ ownerBit D.axis p.1.2 D.high →
          x e j = D.demand p e j) ∧
        (∀ e j, e.2 = D.axis ∨ finTwoEquiv (e.1 D.axis) ≠ ownerBit D.axis p.1.2 D.high → z e j = D.supply p e j) ∧
        (D.body p).map Position.routed = (rect p x z).map Position.routed ∧
        ∀ hp : p.1.1 D.axis = D.pair, (rect p x z).map Position.digit =
          fill tape (offset D.privateWidth (rank p hp).val) (modes p) := by
    by_cases hp : p.1.1 D.axis = D.pair
    · have read := fill_spec tape (offset D.privateWidth (rank p hp).val) (modes p)
      obtain ⟨x,z,ds,hx,hz,agree⟩ := bodyDigits_recover (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
        _ read.1 (D.demand p) (D.supply p)
      exact ⟨x,z,fun no => (no hp).elim,hx,hz,agree,fun _ => ds⟩
    · exact ⟨_,_,fun _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl,fun h => (hp h).elim⟩
  choose x z unchanged hx hz routed digits using draw
  refine ⟨x,z,fun p => ⟨unchanged p,hx p,hz p⟩,routed,?_⟩
  apply row_segment
  intro t
  by_cases ok : packetTrialValid t
  · let p := D.packet t ok
    have hp : p.1.1 D.axis = D.pair := (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property
    have inv : rank p hp = t := congrArg Subtype.val ((packetRowEquiv D.axis D.pair).symm_apply_apply ⟨t,ok⟩)
    have hd := digits p hp
    rw [inv] at hd
    rw [ite_eq_left ok,choices,dite_eq_left ok,privateWidth,dite_eq_left ok]
    change ((rect p (x p) (z p)).map Position.digit).flatMap Digit.choices = segment tape _ (privateCount (modes p))
    rw [hd,(fill_spec ..).2]
  · simp [ok,privateWidth,ChoiceTape.segment]

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedPacketRowInverse.lean
section

/-! # Inverting every returning native packet row into physical bit assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem program_native (ms : List Mode) : (program ms).nativeOnly = true := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    exact Bool.and_eq_true_iff.mpr ⟨by cases m <;> decide,ih⟩

/-- The complete packet scan and its dispatch table contain only native instructions. -/
theorem loop_nativeOnly (n b h K s : ℕ) :
    (rowLoop (packetCandidate n) (ownedPacket n b h K s)).nativeOnly = true := by
  have prepare := (packetCandidate n).nativeOnly_of_unsigned (packetCandidate_frame n).1
  have first : (ownedPrefix n K h).nativeOnly = true := by
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨by decide,program_native _⟩,decodeOwner.nativeOnly_of_unsigned (by decide)⟩
  have tail : (scatterPacket n b h K s).nativeOnly = true := dispatch_nativeOnly _ (fun _ _ _ => program_native _)
  simp only [rowLoop,ownedPacket,Code.nativeOnly,prepare,first,tail,Bool.and_self]

/-- All fetched PCs in the complete native packet row carry the native opcode tag. -/
theorem native_tags (n b h K s : ℕ) :
    ∀ pc, (rowLoop (packetCandidate n) (ownedPacket n b h K s)).program.tag pc = .native :=
  Code.program_tag_native _ (loop_nativeOnly n b h K s)

/-- Every actual native return of this entire row recovers physical private assignments, with
the complete trace, sign, cost and final memory of that realization. All original crossing and
non-owned data agree. Two returns on the same chronological word agree in their full state. -/
theorem recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r₀ : Bank w) (m₀ : Memory w) (entry : D.Entry r₀ m₀)
    (prepared : D.PreparedRow src m₀) (positive : 0 < D.stride) (width : selectorWidth n K h ≤ D.stride)
    (allocation : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ 2^w)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    {es t mt} (run : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r₀ m₀ es t mt) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      TraceOK es (rowChoices packetTrialValid (D.withWords x z).choices) es.length ∧
      traceCost es ≤ (∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1 ∧
      (D.withWords x z).At r₀ m₀ (packetTrials n d blocks) t mt := by
  let bs := es.flatMap TeamRAM.Event.choices
  obtain ⟨x,z,outside,routed,tape⟩ := D.realize_tape (ChoiceTape.extend bs)
  let E := D.withWords x z
  have start : E.Entry r₀ m₀ := ⟨entry.scan,entry.group,entry.axis,entry.dim,entry.width,entry.count,
    entry.selector,entry.crossing⟩
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := E.scatterRow_run pub mac src r₀ m₀ start
    (D.prepared_withWords m₀ prepared x z routed) positive width allocation fit
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (packetTrials n d blocks))
  have agree := (congrArg (· ++ a) (tr.2.1.trans tape)).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (native_tags n b h K s) canon run agree
  exact ⟨x,z,outside,routed,tr,cost,state⟩

/-- Equal chronological private choices on two actual returns yield the same whole row path. -/
theorem unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt fs y my}
    (first : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r m es t mt)
    (second : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r m fs y my)
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = y ∧ mt = my :=
  unique_returns (native_tags n b h K s) first second (tail := []) (tail' := []) (by simpa using eqn)

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAPacketTally.lean
section

/-! # Native packet callback for the owned symbol-row scan

The stable register 8 points at eight metadata words. They specify the selector
bit width and number of terms, edge radix, row base, dimension, digit-scratch
base, slot count and edge width. The packet base in register 24 comes from the
owned candidate iterator. Only the row and the digit scratch can change in memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open RoutingISA VPVNP.BurstRAM Cube.Physical Cube.Tally
open scoped Classical

/-- The declared metadata agrees with the chosen physical cube instance. -/
structure Header (mem : ℕ → ℕ) (addr n K h row scratch s : ℕ) : Prop where
  /-- Bits per selector prefix. -/
  bits : mem (addr+0) = selectorWidth n K h
  /-- Number of valid mixed-radix selector ordinals. -/
  terms : mem (addr+1) = Fintype.card (Selector n K h)
  /-- Radix of the ordered edge tuple. -/
  radix : mem (addr+2) = Fintype.card (Edge (n+1))
  /-- Beginning of the current physical pair row. -/
  rowBase : mem (addr+3) = row
  /-- Number of candidate cut directions. -/
  dimension : mem (addr+4) = n+1
  /-- Temporary array for the decoded edge ordinals. -/
  digits : mem (addr+5) = scratch
  /-- Number of edge slots in the selector. -/
  count : mem (addr+6) = h
  /-- Width assigned to each selected edge. -/
  edgeWidth : mem (addr+7) = s

/-- Read an offset of the metadata relative to register 8. -/
def loadField (dst : Reg) (offset : Word 8) : RoutingISA.Code := .block [
  .constant 62 offset, .binary .add 62 8 62, .load dst 62]

/-- Install the selector reader and the accumulator's actual input registers. -/
def setup : RoutingISA.Code := .block [loadField 41 0,loadField 42 1,loadField 44 2,loadField 45 3,
  loadField 46 4,loadField 47 5,loadField 48 6,loadField 49 7]

/-- Read and validate a packet's genuine selector and add its edge contributions. -/
def callback : RoutingISA.Code := .seq setup (.seq SelectorRead.reader RowAccum.packetFromSelector)

/-- Slot and loop allowance for one accepted packet callback. -/
def cost (n K h : ℕ) := setup.slots + (SelectorRead.init.slots+
  selectorWidth n K h*(SelectorRead.step.slots+1)+1+(requireLt 43 42).slots + (15*h+7))

private theorem fieldSafe {w : ℕ} (dst : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ)
    (reg : Reg → ℕ) (addr : reg 8+f.val < 2^w) :
    (loadField dst f).safeReadOnly w p m reg := by
  simp (config := {decide := true}) [loadField,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addr]
  omega

private theorem fieldValue (dst : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (reg : Reg → ℕ) :
    (loadField dst f).evalNat p m reg =
      Function.update (Function.update reg 62 (reg 8+f.val)) dst (m (reg 8+f.val)) := by
  simp (config := {decide := true}) [loadField,Code.block,Code.evalNat,addressOp]

private structure Inputs (r : Reg → ℕ) (n K h row scratch s : ℕ) : Prop where
  width : r 41 = selectorWidth n K h
  terms : r 42 = Fintype.card (Selector n K h)
  radix : r 44 = Fintype.card (Edge (n+1))
  rowBase : r 45 = row
  dimension : r 46 = n+1
  digits : r 47 = scratch
  count : r 48 = h
  edgeWidth : r 49 = s

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem setup_run (r : Bank w) (m : Memory w) (n K h row scratch s : ℕ)
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (addr : readings r 8+7 < 2^w) :
    BoundedRun pub mac setup r m setup.slots (fun z => z.mem = readings m ∧
      (∀ j : Reg, j.val < 41 → z.reg j = readings r j) ∧ Inputs z.reg n K h row scratch s) := by
  let reg := readings r
  let p := readings pub
  let mem := readings m
  have sa (dst : Reg) (f : Word 8) (hf : f.val ≤ 7) (z : Reg → ℕ) (keep : z 8 = reg 8) :
      (loadField dst f).safeReadOnly w p mem z := fieldSafe _ _ _ _ _ (by rw [keep]; change readings r 8+_ < _; omega)
  have safe : setup.safeReadOnly w p mem reg := by
    simp only [setup,Code.block,Code.safeReadOnly]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply sa _ _ (by decide); simp (config := {decide := true}) [fieldValue]
  obtain ⟨es,t,run,cap,eq⟩ := setup.runReadOnly pub mac m r safe
  refine ⟨es,t,m,run,cap,rfl,fun j hj => (congrFun eq j).trans (setup.evalNat_protected _ _ _ (by decide) j hj),?_⟩
  change Inputs (readings t) _ _ _ _ _ _
  rw [eq]
  obtain ⟨a,b,c,d,e,f,g,q⟩ := head
  simp only [Nat.add_zero] at a
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) [setup,Code.block,Code.evalNat,fieldValue,a,b,c,d,e,f,g,q]

/-- The unique decoded selector, with an empty result for malformed inputs. -/
noncomputable def selection (n K h : ℕ) (mem : ℕ → ℕ) (base : ℕ) : Option (Selector n K h) :=
  if good : SelectorRead.Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h))
    then some ((selectorOrder n K h).symm ⟨_,good.2⟩) else none

/-- A stored legal selector is precisely the one decoded by the callback. -/
theorem selection_of_stored {n K h : ℕ} {mem : ℕ → ℕ} {base : ℕ} {u : Selector n K h}
    (stored : SelectorRead.Stored mem base u) : selection n K h mem base = some u := by
  have valid : SelectorRead.Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  simp only [selection,dite_eq_left valid,Option.some.injEq]
  apply (selectorOrder n K h).injective
  exact (Equiv.apply_symm_apply ..).trans (Fin.ext stored.rank)

/-- The actual contribution inferred from the packet bits. Its value on a rejected
prefix is zero, so a prefix sum can be defined on every input bank. -/
noncomputable def contribution {n d blocks : ℕ} (K h b s : ℕ) (mem : ℕ → ℕ) (base : ℕ)
    (p : Packet n d blocks) (j : Fin (n+1)) : ℕ :=
  match selection n K h mem base with
  | none => 0
  | some u => crossCount b s (fun _ => u) (.inl p) j

/-- State produced at the end of the concrete native packet callback. -/
def Added {n d blocks : ℕ} (K h b s : ℕ) (mem : ℕ → ℕ) (packet row scratch : ℕ)
    (p : Packet n d blocks) (z : NatState) : Prop :=
  (∀ j : Fin (n+1), z.mem (row+j.val) = mem (row+j.val) + contribution K h b s mem packet p j) ∧
  ∀ a, (a < row ∨ row+(n+1) ≤ a) → (a < scratch ∨ scratch+h ≤ a) → z.mem a = mem a

/-- Native execution accepts exactly the well-formed selector, adds its physical cut
widths, and preserves every word outside the two bounded work arrays. -/
theorem callback_test {n d blocks K h : ℕ} (r : Bank w) (m : Memory w) (p : Packet n d blocks)
    (b s row scratch packet : ℕ) (rp : readings r 24 = packet)
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (headerRoom : readings r 8+7 < 2^w) (packetRoom : packet+selectorWidth n K h ≤ 2^w)
    (rowRoom : row+(n+1) ≤ 2^w) (digitRoom : scratch+h ≤ 2^w)
    (separate : scratch+h ≤ row ∨ row+(n+1) ≤ scratch)
    (sumRoom : ∀ j < n+1, readings m (row+j)+h*s < 2^w) :
    TestRun pub mac callback r m (cost n K h)
      (SelectorRead.Valid (readings m) packet (selectorWidth n K h) (Fintype.card (Selector n K h)))
      (fun z => Added K h b s (readings m) packet row scratch p z ∧
        ∀ j : Reg, j.val < 41 → z.reg j = readings r j) := by
  let mem := readings m
  let ok := SelectorRead.Valid mem packet (selectorWidth n K h) (Fintype.card (Selector n K h))
  let P (z : NatState) := Added K h b s mem packet row scratch p z ∧
    ∀ j : Reg, j.val < 41 → z.reg j = readings r j
  have first := setup_run (pub := pub) (mac := mac) r m n K h row scratch s head headerRoom
  have second (t : Bank w) (mt : Memory w) (hz : readings mt = mem)
      (low : ∀ j : Reg, j.val < 41 → readings t j = readings r j)
      (input : Inputs (readings t) n K h row scratch s) := by
    have cap : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow (input.terms ▸ (t 42).isLt.le)
    exact SelectorRead.reader_run (pub := pub) (mac := mac) t mt packet _ _ ((low 24 (by decide)).trans rp)
      input.width input.terms (by omega) cap packetRoom
  have complete (good : ok) : BoundedRun pub mac callback r m (cost n K h) P := by
    obtain ⟨u,stored,_⟩ := (SelectorRead.valid_iff_existsUnique mem packet).mp good
    apply first.seq
    rintro t mt ⟨hm,low,input⟩
    have hm' : readings mt = mem := hm
    have read := (second t mt hm' low input).complete (hm' ▸ good)
    apply read.seq
    rintro v mv ⟨hmv,rank,keep⟩
    have keepReg (j : Reg) (h : ¬SelectorRead.Scratch j) : readings v j = readings t j := keep j h
    have back : readings mv = mem := hmv.trans hm'
    have rk : readings v 43 = (selectorOrder n K h u).val :=
      rank.trans (hm' ▸ stored.rank)
    have run := RowAccum.packetFromSelector_run pub mac v mv row scratch b s (fun _ => u) p
      rk ((keepReg 44 (by simp [SelectorRead.Scratch])).trans input.radix) ((keepReg 45 (by simp [SelectorRead.Scratch])).trans input.rowBase)
      ((keepReg 46 (by simp [SelectorRead.Scratch])).trans input.dimension) ((keepReg 47 (by simp [SelectorRead.Scratch])).trans input.digits)
      ((keepReg 48 (by simp [SelectorRead.Scratch])).trans input.count) ((keepReg 49 (by simp [SelectorRead.Scratch])).trans input.edgeWidth)
      rowRoom digitRoom separate (back ▸ sumRoom)
    obtain ⟨es,z,mz,rr,charge,post⟩ := run
    refine ⟨es,z,mz,rr,charge,⟨⟨fun j => ?_,fun a ha hd => (post.2.2 a ha hd).trans (congrFun back a)⟩,?_⟩⟩
    · simpa only [contribution,selection_of_stored stored,back] using post.1 j
    · intro j hj
      have stable : ∀ j : Reg, j.val < 41 → RowAccum.packetFromSelector.keeps j = true := by decide
      have untouched := stable j hj
      have outside : ¬SelectorRead.Scratch j := by
        rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num at hj
      exact (congrArg Fin.val (rr.keepsReg untouched)).trans ((keepReg j outside).trans (low j hj))
  refine ⟨complete,?_⟩
  intro es t mt rr
  obtain ⟨_,_,_,_,_,su,rest⟩ := Runs.seq_iff.mp rr
  obtain ⟨_,_,_,_,_,sr,_⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,hm,low,input⟩ := (first.asTest (by decide)).sound su
  have good := ((second _ _ hm low input).sound sr).1
  change SelectorRead.Valid (readings _) _ _ _ at good
  change readings _ = mem at hm
  rw [hm] at good
  have pass : ok := good
  exact ⟨pass,((complete pass).asTest (by decide)).sound rr |>.2⟩

end Cube.PacketTally

end BorderVNP
end Computability
end OAI

end
