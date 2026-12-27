-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.GeometryAdvicePrepareGather
import Mathlib.Algebra.Order.Floor.Div
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.RoutingISALoops
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import Mathlib.Data.List.GetD

-- OAI/Computability/BorderVNP/GeometryAdviceStripe.lean
section

/-! # Distributed geometry advice in the processors' actual literal fields

Bits of the geometry circuit are stored consecutively in a fixed stripe of each
processor literal. The finite RAM table reads only the occupied prefix of these
stripes. Its destination is a dense sequence of bit words for the shared gate reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Runtime locations and public sizes of the striped advice. -/
structure Stripe where
  /-- Offset of the geometry bits within each processor's literal. -/
  offset : ℕ
  /-- Bits reserved per processor. -/
  width : ℕ
  /-- First dense scratch address. -/
  dense : ℕ
  /-- Total number of native words in the encoded advice. -/
  words : ℕ

/-- Public scalar arguments are actual shared-memory words in the extended frame. -/
def Stripe.At (a : Stripe) (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 96 = a.offset ∧ frameField pub mem 97 = a.width ∧
    frameField pub mem 98 = a.dense ∧ frameField pub mem 100 = a.words ∧ frameField pub mem 101 = w

/-- Source word for the `i`-th bit of the serialized geometry advice. -/
def Stripe.src (a : Stripe) (stride i : ℕ) := i/a.width*stride+a.offset+i%a.width

/-- Source and destination fit the real physical processor fields and memory word. -/
structure Stripe.Fits (a : Stripe) (f : BroadcastFrame) (w frame : ℕ) : Prop where
  /-- Nonempty stripe for Euclidean division. -/
  positive : 0 < a.width
  /-- The literal prefix of each processor contains its assigned stripe. -/
  literal : a.offset+a.width ≤ f.literal
  /-- Only initialized source bits are read. -/
  capacity : a.words*w ≤ f.processors*a.width
  /-- Dense storage is disjoint from physical input and the extended frame. -/
  afterFrame : frame+112 ≤ a.dense
  /-- The dense end sentinel fits the machine word. -/
  denseFit : a.dense+a.words*w < 2^w

/-- Every requested bit is in the literal of the indicated processor. -/
theorem Stripe.src_lt {a : Stripe} {f : BroadcastFrame} {w b i : ℕ} (h : a.Fits f w b)
    (hi : i < a.words*w) : a.src f.stride i < f.processors*f.stride := by
  have hp := (Nat.div_lt_iff_lt_mul h.positive).mpr (hi.trans_le h.capacity)
  have hh := Nat.mul_le_mul_right f.stride (show i/a.width+1 ≤ f.processors from hp)
  have hj := Nat.mod_lt i h.positive
  have hl := h.literal
  have hstride : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
  rw [Nat.succ_mul] at hh
  unfold src; omega

/-- Read geometry locations and form the processor stride and occupied bit count. -/
def beginStripe : Code := .block [
  .constant 0 0,.constant 1 1,.constant 17 2,
  readFrame 2 62 63 1,readFrame 3 62 63 2,readFrame 4 62 63 3,readFrame 5 62 63 4,
  readFrame 6 62 63 96,readFrame 7 62 63 97,readFrame 8 62 63 98,
  readFrame 9 62 63 100,readFrame 10 62 63 101,
  .binary .sub 11 2 1,.binary .mul 11 11 5,.binary .mul 16 4 17,.binary .add 11 16 11,
  .binary .mul 12 9 10,.copy 13 0]

/-- Decode the source processor and bit offset, copy the actual word, and advance. -/
def copyStripeBit : Code := .block [
  .binary .div 14 13 7,.binary .mul 14 14 11,.binary .add 14 14 6,
  .binary .mod 15 13 7,.binary .add 14 14 15,.load 16 14,
  .binary .add 15 8 13,.store 15 16,.binary .add 13 13 1]

/-- Fixed table, independent of the graph, its profiles and its Boolean circuit. -/
def readStripe : Code := .seq beginStripe (.whileLt 13 12 copyStripeBit)

/-- Memory after the first `n` geometry-advice bits have been copied. -/
def Stripe.image (a : Stripe) (stride : ℕ) {α : Type*} (m : ℕ → α) (n j : ℕ) : α :=
  if a.dense ≤ j ∧ j-a.dense < n then m (a.src stride (j-a.dense)) else m j

/-- Read the deinterleaved bit from its dense position. -/
theorem Stripe.image_at {a : Stripe} {stride n i : ℕ} {α : Type*} (m : ℕ → α) (hi : i<n) :
    a.image stride m n (a.dense+i) = m (a.src stride i) := by simp [image,hi]

/-- Other words survive the entire advice-copy prefix. -/
theorem Stripe.image_outside {a : Stripe} {stride n j : ℕ} {α : Type*} (m : ℕ → α)
    (h : j < a.dense ∨ a.dense+n ≤ j) : a.image stride m n j = m j := by
  simp [image, show ¬ (a.dense ≤ j ∧ j-a.dense<n) by omega]

private theorem image_succ (a : Stripe) (stride n : ℕ) {α : Type*} (m : ℕ → α) :
    Function.update (a.image stride m n) (a.dense+n) (m (a.src stride n)) = a.image stride m (n+1) := by
  funext j
  by_cases he : j = a.dense+n
  · subst j
    simp [Stripe.image]
  · rw [Function.update_of_ne he]
    unfold Stripe.image
    split_ifs <;> first | rfl | omega

private structure State (a : Stripe) (stride w : ℕ) (m : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  one : z.reg 1 = 1
  offset : z.reg 6 = a.offset
  width : z.reg 7 = a.width
  dest : z.reg 8 = a.dense
  strideEq : z.reg 11 = stride
  count : z.reg 12 = a.words*w
  cursor : z.reg 13 = i
  mem : z.mem = a.image stride m i

private theorem read_fit {w : ℕ} (d : Reg) (field : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) : (readFrame d 62 63 field).safeReadOnly w pub mem s ↔ pub 0 + field.val < 2^w := by
  simp (config := { decide := true }) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

private theorem setup_run {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (frame : f.At (readings pub) (readings m))
    («given» : a.At w (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) :
    BoundedRun pub mac beginStripe s m beginStripe.slots (State a f.stride w (readings m) 0) := by
  obtain ⟨_,R,r,lit,link,_,_⟩ := frame
  obtain ⟨o,b,d,c,v⟩ := «given»
  have frameRoom : readings pub 0+101 < 2^w := by change (pub 0).val+101 < _; have := space.afterFrame; have := space.denseFit; omega
  have sr : 2*f.literal+(f.teams-1)*f.link < 2^w :=
    (Nat.le_mul_of_pos_left f.stride fit.procs).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have hw : w ≠ 0 := by rintro rfl; simp at frameRoom
  have safe : beginStripe.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [beginStripe,Code.block,Code.safeReadOnly,Code.evalNat,
      read_fit,readFrameFixed,addressOpFits,addressOp,R,lit,link,c,v,hw]
    have := fit.three
    have := space.denseFit
    omega
  obtain ⟨es,z,run,ct,hz⟩ := beginStripe.runReadOnly pub mac m s safe
  refine ⟨es,z,m,run,ct,?_⟩
  constructor
  case mem => funext i; simp [Stripe.image,NatState.ofWords]
  all_goals
    change readings z _ = _
    rw [hz]
    simp (config := {decide := true}) [beginStripe,Code.block,Code.evalNat,readFrameFixed,addressOp,
      BroadcastFrame.stride,R,lit,link,o,b,d,c,v,Nat.mul_comm]

private theorem copy_run {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (i : ℕ) (hi : i<a.words*w) (s : Bank w) (m : Memory w)
    (h : State a f.stride w original i (.ofWords s m)) :
    BoundedRun pub mac copyStripeBit s m copyStripeBit.slots (State a f.stride w original (i+1)) := by
  let z := NatState.ofWords s m
  change State a f.stride w original i z at h
  obtain ⟨hone,hoff,hb,hd,hs,hn,hi',hm⟩ := h
  have before := (a.src_lt space hi).trans_le fit.input
  have atSource : z.mem (a.src f.stride i) = original (a.src f.stride i) :=
    (congrFun hm _).trans (a.image_outside original (Or.inl (by have := space.afterFrame; omega)))
  have srcRoom := lt_trans before (pub 0).isLt
  have destRoom := space.denseFit
  have safe : copyStripeBit.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,hi',hs,hoff,hb,hd,hone,space.positive]
    dsimp only [Stripe.src] at srcRoom
    omega
  apply (copyStripeBit.runFixed pub mac s m safe).mono le_rfl
  intro z' hz
  rw [hz]
  change State a f.stride w original (i+1) (copyStripeBit.fixedEval (readings pub) z)
  constructor
  case mem =>
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      hi',hs,hoff,hb,hd]
    change Function.update z.mem (a.dense+i) (z.mem (a.src f.stride i)) = _
    rw [atSource,hm,image_succ]
  all_goals
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      hi',hs,hoff,hb,hd,hone,hn]

/-- A caller with a different startup frame can reuse the same native stripe loop.
The seven registers give unit, offset, stripe width, dense base, processor stride,
bit count and the initial zero index. -/
theorem copyStripeLoop_runs {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (one : (s 1).val = 1) (off : (s 6).val = a.offset)
    (width : (s 7).val = a.width) (dst : (s 8).val = a.dense) (stride : (s 11).val = f.stride)
    (count : (s 12).val = a.words*w) (zero : (s 13).val = 0) :
    ∃ es z, Runs pub mac (.whileLt 13 12 copyStripeBit) s m es z (a.image f.stride m (a.words*w)) ∧
      traceCost es ≤ (a.words*w)*(copyStripeBit.slots+1)+1 := by
  let I := State a f.stride w (readings m)
  have init : I 0 (.ofWords s m) := ⟨one,off,width,dst,stride,count,zero,by
    funext i; simp [Stripe.image,NatState.ofWords]⟩
  obtain ⟨es,z,mz,run,ct,h⟩ := run_counted_loop pub mac 13 12 copyStripeBit (a.words*w) copyStripeBit.slots I
    (fun _ _ h => ⟨h.cursor,h.count⟩) (fun i hi => copy_run a f pub mac _ fit space i hi) 0 (Nat.zero_le _) s m init
  have out : mz = a.image f.stride m (a.words*w) := by
    funext i
    apply Fin.ext
    simpa only [NatState.ofWords,readings,Stripe.image,apply_ite Fin.val] using congrFun h.mem i
  exact ⟨es,z,out ▸ run,by simpa only [Nat.sub_zero] using ct⟩

/-- Actual word loads deinterleave the complete serialized advice with nine ordinary
instructions and one loop guard per bit. The postcondition gives every memory word. -/
theorem readStripe_runs {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (frame : f.At (readings pub) (readings m))
    («given» : a.At w (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) :
    ∃ es t, Runs pub mac readStripe s m es t (a.image f.stride m (a.words*w)) ∧
      traceCost es ≤ beginStripe.slots+(a.words*w)*(copyStripeBit.slots+1)+1 := by
  obtain ⟨es,t,mt,setup,ct,h⟩ := setup_run a f pub mac s m frame «given» fit space
  have same : mt = m := by
    funext j
    apply Fin.ext
    simpa only [NatState.ofWords,readings,Stripe.image,Nat.not_lt_zero,and_false,ite_false] using congrFun h.mem j
  subst mt
  obtain ⟨fs,z,loop,ft⟩ := copyStripeLoop_runs a f pub mac t m fit space h.one h.offset h.width h.dest
    h.strideEq h.count h.cursor
  refine ⟨_,z,setup.seq loop,?_⟩
  rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryAdviceLiteral.lean
section

/-! # Installing the shared gate payload in the physical processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A finite, canonical Boolean serialization of the descriptor words in low-bit-first
order, as expected by the ordinary physical word decoder. -/
def serialized {w : ℕ} (xs : List (Word w)) : List Bool := (xs.map wordBits).flatten

/-- Serialization has exactly the native word width times the payload word count. -/
theorem serialized_length {w : ℕ} (xs : List (Word w)) : (serialized xs).length = xs.length*w := by
  induction xs with
  | nil => simp [serialized]
  | cons x xs ih => simp [serialized,wordBits,List.length_cons,Nat.succ_mul] at ih ⊢; omega

/-- Fill the occupied part of a processor's literal stripe, retaining the original
literal outside that part. This permits the validator, public header, residue advice
and the private tail to be chosen independently. -/
def Stripe.literal (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool) : List Bool :=
  List.ofFn fun j : Fin old.length =>
    let i := p*a.width+(j.val-a.offset)
    if h : a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ i < bits.length then bits[i]'h.2.2 else old[j.val]

/-- Updating the geometry stripe preserves every processor's fixed literal length. -/
theorem Stripe.literal_length (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool) :
    (a.literal bits p old).length = old.length := List.length_ofFn

/-- Original bit reads outside the reserved stripe, including the residue advice
in the prefix and the bottom-bundle description in the literal suffix. -/
theorem Stripe.literal_outside (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool)
    (j : Fin old.length) (out : j.val < a.offset ∨ a.offset+a.width ≤ j.val) :
    (a.literal bits p old)[j.val]? = old[j.val]? := by
  have h : ¬ (a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ p*a.width+(j.val-a.offset)<bits.length) := by omega
  simp [literal,j.isLt,h]

/-- The physical geometry payload installs a literal of the same size on every actual
processor, preserving the separate exterior and secondary pin fields. -/
def Stripe.install (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L) (bits : List Bool) :
    Pins.ProcessorFields L :=
  { P with literal := fun p => a.literal bits p.val (P.literal p)
           literal_length := fun p => (a.literal_length ..).trans (P.literal_length p) }

/-- Each serialized bit can be read at its precise physical address in the RAM initialized
from the installed processor fields. The final processor may carry a partial stripe. -/
theorem Stripe.installed_bit {w : ℕ} (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (bits : List Bool) (m : Memory w) (image : (a.install P bits).ContainsInput m)
    (widthPos : 0<a.width) (headRoom : a.offset+a.width ≤ L.literal)
    (capacity : bits.length ≤ L.processors*a.width) (i : Fin bits.length) :
    m (a.src L.stride i.val) = DiagonalResidueRAM.word w (bits[i.val].toNat) := by
  let p : Fin L.processors := ⟨i.val/a.width,(Nat.div_lt_iff_lt_mul widthPos).mpr (i.isLt.trans_le capacity)⟩
  have ht := Nat.mod_lt i.val widthPos
  let j : Fin L.literal := ⟨a.offset+i.val%a.width,by omega⟩
  have hp := image.literal p j
  rw [src,Nat.add_assoc]
  change m (p.val*L.stride+j.val) = _
  rw [hp]
  have hj : j.val < (P.literal p).length := (P.literal_length p).symm ▸ j.isLt
  have hindex : p.val*a.width+(j.val-a.offset) = i.val := by
    dsimp only [p,j]
    rw [Nat.add_sub_cancel_left,Nat.div_add_mod']
  have guard : a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ p.val*a.width+(j.val-a.offset)<bits.length :=
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left ht _,hindex ▸ i.isLt⟩
  simp [TeamTapeInputEmit.headerWord,install,literal,hj,guard,hindex,i.isLt]
  rfl

/-- After the native deinterleaver, the contiguous bit words satisfy the exact
little-endian input relation of the physical payload decoder. -/
theorem Stripe.dense_words {w : ℕ} (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (xs : List (Word w)) (m : Memory w) (installed : (a.install P (serialized xs)).ContainsInput m)
    (widthPos : 0<a.width) (headRoom : a.offset+a.width ≤ L.literal) (count : xs.length = a.words)
    (capacity : a.words*w ≤ L.processors*a.width) (hw : 0<w) :
    DiagonalTallyBits.WordsAt (a.image L.stride m (a.words*w)) a.dense (xs.map wordBits) := by
  apply GeometryOutput.wordsAt_of_get
  intro i
  have size : (serialized xs).length = a.words*w := (serialized_length xs).trans (congrArg (· *w) count)
  have hfit : i.val < a.words*w := size ▸ i.isLt
  rw [a.image_at m hfit]
  have hx := a.installed_bit P (serialized xs) m installed widthPos headRoom (size ▸ capacity) i
  rw [hx]
  apply DiagonalResidueRAM.word_val
  cases (serialized xs)[i.val] <;> simp [Nat.one_lt_two_pow hw.ne']

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISABlockAppend.lean
section

/-! # Joining nonempty instruction blocks

Splitting a block at an interior boundary preserves its instruction count and
the full event trace, register bank and memory of each successful execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Normal execution of a sequence splits at the state reached by the first statement. -/
theorem Runs.seq_iff {a b : Code} {s m es t mt} :
    Runs pub macros (.seq a b) s m es t mt ↔
      ∃ u mu fs gs, es = fs ++ gs ∧ Runs pub macros a s m fs u mu ∧
        Runs pub macros b u mu gs t mt := by
  constructor
  · intro run
    cases run with
    | atom ha _ _ => cases ha
    | seq first second => exact ⟨_, _, _, _, rfl, first, second⟩
  · rintro ⟨_, _, _, _, rfl, first, second⟩
    exact first.seq second

private theorem seq_assoc {a b c : Code} {s m es t mt} :
    Runs pub macros (.seq a (.seq b c)) s m es t mt ↔
      Runs pub macros (.seq (.seq a b) c) s m es t mt := by
  constructor
  · intro run
    obtain ⟨_, _, _, _, rfl, first, tail⟩ := Runs.seq_iff.mp run
    obtain ⟨_, _, _, _, rfl, mid, last⟩ := Runs.seq_iff.mp tail
    simpa only [List.append_assoc] using (first.seq mid).seq last
  · intro run
    obtain ⟨_, _, _, _, rfl, head, last⟩ := Runs.seq_iff.mp run
    obtain ⟨_, _, _, _, rfl, first, mid⟩ := Runs.seq_iff.mp head
    simpa only [List.append_assoc] using first.seq (mid.seq last)

/-- Running concatenated nonempty blocks is equivalent to sequencing their executions. -/
theorem Runs.block_append_iff {a b : List Code} (ha : a ≠ []) (hb : b ≠ [])
    {s m es t mt} :
    Runs pub macros (.block (a ++ b)) s m es t mt ↔
      Runs pub macros (.seq (.block a) (.block b)) s m es t mt := by
  obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil hb
  induction a generalizing s m es t mt with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change Runs _ _ (.seq x (.block ((y :: ys) ++ (z :: zs)))) _ _ _ _ _ ↔
        Runs _ _ (.seq (.seq x (.block (y :: ys))) (.block (z :: zs))) _ _ _ _ _
      rw [← seq_assoc]
      simp only [Runs.seq_iff, ih (List.cons_ne_nil _ _)]

/-- The split of a nonempty instruction block introduces no additional opcode slot. -/
theorem Code.slots_block_append {a b : List Code} (ha : a ≠ []) (hb : b ≠ []) :
    (Code.block (a ++ b)).slots = (Code.block a).slots + (Code.block b).slots := by
  obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil hb
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change x.slots + (Code.block ((y :: ys) ++ (z :: zs))).slots =
        x.slots + (Code.block (y :: ys)).slots + (Code.block (z :: zs)).slots
      rw [ih (List.cons_ne_nil _ _), Nat.add_assoc]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMStagedCount.lean
section

/-!
# The advised residue trace count on the delivered literal bits

The deterministic staging trace prefixes every accepting verifier trace
once. Splitting a returning path at the first verifier instruction recovers
both parts uniquely, including all previous-word probes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA

variable {w u v k : ℕ}

/-- Accepting native event histories for the entry reader including all of its staging code. -/
def StagedPaths (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) //
    TeamRAM.execute (stagedReader.program.fetch pub mac) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es}

/-- Removing the uniquely executed staging prefix preserves every native path. -/
noncomputable def prefixEquiv {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (prep : Runs pub mac prepare s m es t mt) :
    Paths pub mac t mt ≃ StagedPaths pub mac s m := by
  let f (z : Paths pub mac t mt) : StagedPaths pub mac s m := ⟨es++z.val,by
    obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp z.property
    exact (show Runs pub mac stagedReader s m (es++z.val) q mq from .seq prep r).execute⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (List.append_cancel_left (congrArg Subtype.val he))
  · intro z
    obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp z.property
    obtain ⟨t',mt',pre,tail,he,hr,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) hr
    exact ⟨⟨tail,rest.execute⟩,Subtype.ext he.symm⟩

/-- The fully staged reader counts the Boolean verifier on its true query.
Only actually delivered individual literal bits and source words are required
in the initial memory. All ordinary scratch registers may be arbitrary. -/
theorem staged_count (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    (Nat.card (StagedPaths pub mac s m) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Sum.elim x y) then (1 : ℤ) else 0 := by
  obtain ⟨z,mz,⟨_,prep,_⟩,ready,query,advice⟩ := prepare_runs pub mac s m base start dense src c x
    L hpub hframe hbits hsrc
  rw [← Nat.card_congr (prefixEquiv prep)]
  have hfit : (frame base (start+6) c).fits w := by
    refine ⟨L.valuation.trans (Nat.le_add_right _ _),?_⟩
    have := L.packed
    change start+6+3*k < _; omega
  exact native_count pub mac base (start+6) c x z mz hfit ready query advice

/-- Every accepted staged path has the exact clock, positive sign and
the same private binary choices as its verifier witness. -/
theorem staged_trace (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) (path : StagedPaths pub mac s m) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧
      TraceOK path.val (List.ofFn y) (prepareTicks u k w + ticks k v) := by
  obtain ⟨z,mz,⟨ps,prep,tp⟩,ready,query,advice⟩ := prepare_runs pub mac s m base start dense src c x
    L hpub hframe hbits hsrc
  obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp path.property
  obtain ⟨z',mz',pre,tail,he,hr,rest⟩ := Runs.seq_iff.mp r
  obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) hr
  have hfit : (frame base (start+6) c).fits w := by
    refine ⟨L.valuation.trans (Nat.le_add_right _ _),?_⟩
    have := L.packed
    change start+6+3*k < _; omega
  obtain ⟨y,hy,ht⟩ := reader_complete pub mac base (start+6) c x z mz hfit ready query advice rest.execute
  exact ⟨y,hy,he ▸ (tp.append ht)⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAPartnerLoop.lean
section

/-! # Checking all incident partners in the native routing program

Each outer iteration skips the local team, runs the supplied check on any other team, and
increments the physical partner register. The forward estimate and the converse below apply to
the same instruction loop, even when a partner's check rejects. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Completeness, time, and soundness of the check at one incident partner. -/
structure PartnerCheck (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (teams team cost : ℕ) (c : Code) (Inv : Bank w → Prop) (ok : ℕ → Prop) : Prop where
  /-- A valid block passes within the declared allowance. -/
  complete : ∀ i < teams, i ≠ team → ∀ s, Inv s → (s 11).val = i → ok i →
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ cost ∧ Inv t ∧ t 11 = s 11
  /-- A returning block has passed the test on its actual physical input. -/
  sound : ∀ i < teams, i ≠ team → ∀ s, Inv s → (s 11).val = i → ∀ {es t mt},
    Runs pub macros c s m es t mt → mt = m ∧ Inv t ∧ t 11 = s 11 ∧ ok i

/-- The partner counter is independent of the persistent setup registers. -/
structure PartnerRegs (teams team : ℕ) (Inv : Bank w → Prop) : Prop where
  /-- Increment register, local team and total team count. -/
  values : ∀ s, Inv s → (s 1).val = 1 ∧ (s 2).val = team ∧ (s 3).val = teams
  /-- Overwriting the loop counter preserves the persistent setup. -/
  counter : ∀ s, Inv s → ∀ v, Inv (Function.update s 11 v)

/-- The literal outer loop, including the branch which skips the caller. -/
def partnerLoop (other : Code) : Code :=
  .whileLt 11 3 (.seq (.ifEq 11 2 .nop other) (.binary .add 11 11 1))

/-- Recover the actual branch of a register equality test. -/
theorem Runs.splitEq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {x y : Reg} {a b : Code} {s m es t mt} (r : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ fs, es = tick w :: fs ∧ Runs pub macros (if s x = s y then a else b) s m fs t mt := by
  cases r with
  | atom ha _ _ => cases ha
  | ifEq h => exact ⟨_,rfl,h⟩

variable {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {R u cost : ℕ} {Inv : Bank w → Prop} {ok : ℕ → Prop} {c : Code}

private theorem increment_partner (ctx : PartnerRegs R u Inv) {s : Bank w} (hs : Inv s)
    (hlt : (s 11).val < R) :
    ∃ t, Runs pub macros (.binary .add 11 11 1) s m [tick w] t m ∧ Inv t ∧
      (t 11).val = (s 11).val + 1 := by
  let t := Function.update s 11 (PrivateRAM.BinaryOp.eval .add (s 11) (s 1))
  have hv := ctx.values s hs
  have hR : R < 2^w := hv.2.2 ▸ (s 3).isLt
  refine ⟨t,Runs.localStep m rfl rfl,ctx.counter s hs _,?_⟩
  simp only [t, Function.update_self, PrivateRAM.BinaryOp.eval, Fin.val_add, hv.1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Every valid incident block gives a returning native loop with a linear per-partner budget. -/
theorem partnerLoop_complete (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    (good : ∀ i < R, i ≠ u → ok i) (s : Bank w) (hs : Inv s) (hle : (s 11).val ≤ R) :
    ∃ es t, Runs pub macros (partnerLoop c) s m es t m ∧
      traceCost es ≤ (R-(s 11).val)*(cost+4)+1 ∧ Inv t ∧ (t 11).val = R := by
  have hv := ctx.values s hs
  by_cases hlt : (s 11).val < R
  · have hlt' : s 11 < s 3 := show (s 11).val < (s 3).val by omega
    have branch : ∃ es t, Runs pub macros (.ifEq 11 2 .nop c) s m es t m ∧
        traceCost es ≤ cost+2 ∧ Inv t ∧ t 11 = s 11 := by
      by_cases he : s 11 = s 2
      · have hn : Runs pub macros .nop s m [tick w] s m := Runs.localStep m rfl rfl
        refine ⟨_,s,Runs.ifEq (by simpa [he] using hn),?_,hs,rfl⟩
        change 2 ≤ cost+2
        omega
      · have hu : (s 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨es,t,r,hb,ht,hc⟩ := check.complete _ hlt hu s hs rfl (good _ hlt hu)
        refine ⟨_,t,Runs.ifEq (by simpa [he] using r),?_,ht,hc⟩
        change 1 + traceCost es ≤ cost+2
        omega
    obtain ⟨bs,v,b,hb,hv',hc⟩ := branch
    obtain ⟨z,r,hz,he⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx hv' (hc ▸ hlt)
    rw [hc] at he
    obtain ⟨fs,t,rr,hr,ht,ho⟩ := partnerLoop_complete ctx check good z hz (by omega)
    refine ⟨_,t,Runs.whileStep hlt' (b.seq r) rr,?_,ht,ho⟩
    change 1 + traceCost ((bs ++ [tick w]) ++ fs) ≤ _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append] at *
    have hn : R-(s 11).val = R-(z 11).val+1 := by omega
    rw [hn,Nat.add_mul,one_mul]
    change 1 + (_ + 1 + _) ≤ _
    omega
  · exact ⟨_,s,Runs.whileDone (show ¬ (s 11).val < (s 3).val by omega),
      by change 1 ≤ _; omega,hs,by omega⟩
termination_by R-(s 11).val
decreasing_by have := congrArg Fin.val hc; omega

/-- At normal return every incident partner was checked, including the last one. -/
theorem partnerLoop_sound (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    {s : Bank w} (hs : Inv s) (start : (s 11).val = 0) {es t mt}
    (run : Runs pub macros (partnerLoop c) s m es t mt) :
    mt = m ∧ Inv t ∧ (t 11).val = R ∧ ∀ i < R, i ≠ u → ok i := by
  let Acc (z : Bank w) (mz : Memory w) := mz = m ∧ Inv z ∧ (z 11).val ≤ R ∧
    ∀ i < (z 11).val, i ≠ u → ok i
  have step : ∀ {z mz es z' mz'}, Acc z mz → z 11 < z 3 →
      Runs pub macros (.seq (.ifEq 11 2 .nop c) (.binary .add 11 11 1)) z mz es z' mz' →
      Acc z' mz' := by
    rintro z mz bs z' mz' ⟨hm,hi,hmax,hprev⟩ hlt body
    subst mz
    have hv := ctx.values z hi
    have hj : (z 11).val < R := hv.2.2 ▸ hlt
    obtain ⟨v,mv,a,b,_,r₁,r₂⟩ := Runs.seq_iff.mp body
    obtain ⟨fs,_,branch⟩ := r₁.splitEq
    have done : mv = m ∧ Inv v ∧ v 11 = z 11 ∧ ((z 11).val ≠ u → ok (z 11).val) := by
      by_cases he : z 11 = z 2
      · rw [ite_eq_left he] at branch
        have hn : Runs pub macros .nop z m [tick w] z m := Runs.localStep m rfl rfl
        obtain ⟨_,hv₁,hm₁⟩ := branch.unique_of_deterministic rfl hn
        subst v
        subst mv
        exact ⟨rfl,hi,rfl,fun h => (h ((congrArg Fin.val he).trans hv.2.1)).elim⟩
      · rw [ite_eq_right he] at branch
        have hu : (z 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨hm,ht,hc,hok⟩ := check.sound _ hj hu z hi rfl branch
        exact ⟨hm,ht,hc,fun _ => hok⟩
    obtain ⟨hmv,ht,hc,hok⟩ := done
    subst mv
    obtain ⟨v',inc,hv',hnext⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx ht (hc ▸ hj)
    obtain ⟨_,hz',hmz'⟩ := r₂.unique_of_deterministic rfl inc
    subst z'
    subst mz'
    rw [hc] at hnext
    refine ⟨rfl,hv',by omega,?_⟩
    intro i hil hu
    by_cases he : i = (z 11).val
    · subst i; exact hok hu
    · exact hprev i (by omega) hu
  obtain ⟨⟨hm,hv,hmax,all⟩,exit⟩ := run.while_invariant 11 3 _ Acc step rfl
    ⟨rfl,hs,by omega,by simp [start]⟩
  have hr := (ctx.values t hv).2.2
  have hn : (t 11).val = R := by change ¬ (t 11).val < (t 3).val at exit; omega
  exact ⟨hm,hv,hn,hn ▸ all⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSequence.lean
section

/-!
# Factoring native returning paths at a sequence boundary

A full event records the complete choice tape consumed by its instruction, including a
private cell call. Hence two returns from the same machine state with compatible event
histories reach the same halt. This identifies the dependent sum of consecutive returns
with the returns of the sequenced program, including the sign of each private call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Two halted prefixes of one event history agree, including the registers and memory
at the halt. The individual instructions may call private machines. -/
theorem NativePrefix.eq_of_shared_events {S : Type*} {P : S → TeamRAM.Instr w S}
    {s m es t mt fs z mz} (a : NativePrefix P s m es t mt) (ha : P t = .accept)
    (b : NativePrefix P s m fs z mz) (hb : P z = .accept)
    {tail tail' : List (TeamRAM.Event w)} (shared : es ++ tail = fs ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  induction a generalizing fs z mz tail tail' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons h _ _ => simp [ha,TeamRAM.Instr.action] at h
  | @cons s m act bits next sign rs t mt actA stepA _ ih =>
    cases b with
    | nil => simp [hb,TeamRAM.Instr.action] at actA
    | @cons _ _ act' bits' next' sign' rs' _ _ actB stepB restB =>
      obtain rfl := Option.some.inj (actA.symm.trans actB)
      have headTail := List.cons.inj shared
      obtain rfl := congrArg TeamRAM.Event.choices headTail.1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (stepA.symm.trans stepB))
      obtain ⟨rfl,rfl,rfl⟩ := ih ha restB hb headTail.2
      exact ⟨rfl,rfl,rfl⟩

/-- Two normal returns of the same structured fragment cannot give distinct prefixes
of a common event history. -/
theorem Runs.eq_of_shared_events {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt fs z mz} (a : Runs pub macros c s m es t mt)
    (b : Runs pub macros c s m fs z mz) {tail tail' : List (TeamRAM.Event w)}
    (shared : es ++ tail = fs ++ tail') : es = fs ∧ t = z ∧ mt = mz := by
  obtain ⟨he, hs, hm⟩ := (DiagonalResidueRAM.at_last a).eq_of_shared_events
    (c.fetch_finish pub macros t) (DiagonalResidueRAM.at_last b) (c.fetch_finish pub macros z) shared
  exact ⟨he,congrArg TeamOpcode.State.reg hs,hm⟩

namespace Evaluator

/-- Normal returning executions with their chronological events, final register bank
and final shared memory. -/
def Returns (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros c s m z.1 z.2.1 z.2.2}

variable (a b : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)

private def join :
    (Σ x : Returns a pub macros s m, Returns b pub macros x.val.2.1 x.val.2.2) →
    Returns (.seq a b) pub macros s m
  | ⟨x,y⟩ => ⟨⟨x.val.1 ++ y.val.1,y.val.2⟩,x.property.seq y.property⟩

/-- Joining successive runs is a bijection. The second run starts in exactly the
register bank and shared memory returned by the first. -/
noncomputable def seqReturnEquiv :
    (Σ x : Returns a pub macros s m, Returns b pub macros x.val.2.1 x.val.2.2) ≃
    Returns (.seq a b) pub macros s m := by
  apply Equiv.ofBijective (join a b pub macros s m)
  constructor
  · rintro ⟨⟨⟨es,t,mt⟩,ra⟩,⟨⟨fs,z,mz⟩,rb⟩⟩ ⟨⟨⟨es',t',mt'⟩,ra'⟩,⟨⟨fs',z',mz'⟩,rb'⟩⟩ h
    have he := congrArg Subtype.val h
    change (⟨es ++ fs,z,mz⟩ : List (TeamRAM.Event w) × Bank w × Memory w) = ⟨es' ++ fs',z',mz'⟩ at he
    obtain ⟨history,final⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl,rfl⟩ := ra.eq_of_shared_events ra' history
    obtain rfl := List.append_cancel_left history
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj final
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨t,mt,fs,gs,he,ra,rb⟩ := Runs.seq_iff.mp run
    exact ⟨⟨⟨⟨fs,t,mt⟩,ra⟩,⟨⟨gs,z,mz⟩,rb⟩⟩,Subtype.ext (Prod.ext he.symm rfl)⟩

/-- The chronological trace of a composed execution and both pieces of its final
state are the expected ones. -/
theorem seqReturnEquiv_val (x : Returns a pub macros s m)
    (y : Returns b pub macros x.val.2.1 x.val.2.2) :
    (seqReturnEquiv a b pub macros s m ⟨x,y⟩).val = (x.val.1 ++ y.val.1,y.val.2) := rfl

/-- The integer weight of the joined execution multiplies the signed weights of its
stages, including the signs returned by private cell programs. -/
theorem seqReturnEquiv_weight (x : Returns a pub macros s m)
    (y : Returns b pub macros x.val.2.1 x.val.2.2) :
    TeamContraction.pathWeight (seqReturnEquiv a b pub macros s m ⟨x,y⟩).val.1 =
      TeamContraction.pathWeight x.val.1 * TeamContraction.pathWeight y.val.1 := by
  rw [seqReturnEquiv_val]
  simp [TeamContraction.pathWeight]

/-- The sum over a finite family of real sequenced returns is the iterated signed
sum over first-stage runs and the second-stage runs available in each resulting state. -/
theorem seqReturn_signed_sum [Fintype (Returns a pub macros s m)]
    [∀ x : Returns a pub macros s m, Fintype (Returns b pub macros x.val.2.1 x.val.2.2)]
    [Fintype (Returns (.seq a b) pub macros s m)] :
    (∑ p : Returns (.seq a b) pub macros s m, TeamContraction.pathWeight p.val.1) =
    ∑ x : Returns a pub macros s m, ∑ y : Returns b pub macros x.val.2.1 x.val.2.2,
      TeamContraction.pathWeight x.val.1 * TeamContraction.pathWeight y.val.1 := by
  classical
  rw [← (seqReturnEquiv a b pub macros s m).sum_comp, Fintype.sum_sigma]
  simp only [seqReturnEquiv_weight]

end Evaluator
end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterDigits.lean
section

/-! # Scattering routed and locally chosen bits to one physical packet

The selector and crossing words have separate read cursors. Every visited packet
position advances the write cursor, including unused reserved positions. Only a
private position issues a binary choice. The ordinary assembly trace, including
the old value observed at each store, is determined by these choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- Origin of a bit in the owned part of the fixed packet reservation. -/
inductive Mode
  | selector | crossing | privateBit | unused
  deriving DecidableEq

/-- Realization of a position. A private position supplies exactly one Boolean choice. -/
inductive Digit
  | selector | crossing | privateBit (bit : Bool) | unused
  deriving DecidableEq

/-- Instruction kind determined before guessing a local bit. -/
def Digit.mode : Digit → Mode
  | .selector => .selector | .crossing => .crossing | .privateBit _ => .privateBit | .unused => .unused

/-- Ordered nondeterministic input consumed by this one instruction fragment. -/
def Digit.choices : Digit → List Bool
  | .privateBit b => [b] | _ => []

/-- The fixed code for one locally guessed bit once its branch is selected. -/
def writeLocal (b : Bool) : Code := .block [
  .constant 60 (if b then 1 else 0), .store 38 60, .binary .add 38 38 59]

/-- One physical source word is loaded at the source cursor and stored at the packet cursor. -/
def copyDigit (src : Reg) : Code := .block [
  .load 60 src, .store 38 60, .binary .add src src 59, .binary .add 38 38 59]

/-- Read cursors are 36 and 37, the destination cursor is 38, and 59 contains one. -/
def Mode.code : Mode → Code
  | .selector => copyDigit 36 | .crossing => copyDigit 37
  | .privateBit => .choose (writeLocal true) (writeLocal false)
  | .unused => .binary .add 38 38 59

/-- Symbolic result of the native opcodes, including chronological read and write events. -/
def Digit.step {w : ℕ} (d : Digit) (s : Bank w) (m : Memory w) : Effect w :=
  effect (match d with | .privateBit b => b | _ => false) s m d.mode.code

/-- Each selected digit has its actual physical execution. -/
theorem step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (d : Digit) (s : Bank w) (m : Memory w) :
    Runs pub mac d.mode.code s m (d.step s m).trace (d.step s m).bank (d.step s m).mem := by
  apply effect_runs
  cases d <;> rfl

/-- Every returning single-slot execution is the realization of one matching digit. -/
theorem step_inv {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {k : Mode} {s : Bank w} {m es t mt} (run : Runs pub mac k.code s m es t mt) :
    ∃ d : Digit, d.mode = k ∧ es = (d.step s m).trace ∧ t = (d.step s m).bank ∧ mt = (d.step s m).mem := by
  cases k with
  | selector => exact ⟨.selector,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .selector ..)⟩
  | crossing => exact ⟨.crossing,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .crossing ..)⟩
  | unused => exact ⟨.unused,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .unused ..)⟩
  | privateBit =>
    cases run with
    | atom ha _ _ => cases ha
    | choose bit body =>
      cases bit
      all_goals
        have equal := body.unique_of_deterministic (by decide)
          (effect_runs _ _ false s m _ (by decide))
        obtain ⟨rfl,rfl,rfl⟩ := equal
      · exact ⟨.privateBit false,rfl,rfl,rfl,rfl⟩
      · exact ⟨.privateBit true,rfl,rfl,rfl,rfl⟩

/-- A digit contributes at most four positive ordinary events. -/
theorem Digit.trace_spec {w : ℕ} (d : Digit) (s : Bank w) (m : Memory w) :
    let tr := (d.step s m).trace
    TraceOK tr d.choices tr.length ∧ tr.length ≤ 4 ∧ traceCost tr = tr.length := by
  cases d with
  | privateBit bit => cases bit <;> simp [Digit.step, Digit.mode, Digit.choices, Mode.code,
      writeLocal,Code.block,effect,TraceOK,choiceTick,tick,traceCost,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra]
  | _ => simp [Digit.step, Digit.mode, Digit.choices, Mode.code,copyDigit,Code.block,
      effect,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]

/-- A fixed packet layout compiles into actual byte-ISA statements, one per reserved word. -/
def program : List Mode → Code
  | [] => .nop
  | a::as => .seq a.code (program as)

/-- Execution on the stream of locally chosen bits. -/
def result {w : ℕ} : List Digit → Bank w → Memory w → Effect w
  | [],s,m => ⟨s,m,[tick w]⟩
  | d::ds,s,m =>
    let head := d.step s m
    let tail := result ds head.bank head.mem
    {tail with trace := head.trace++tail.trace}

/-- Every local-choice assignment realizes a path with exactly the corresponding memory image. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (ds : List Digit) (s : Bank w) (m : Memory w) :
    Runs pub mac (program (ds.map Digit.mode)) s m (result ds s m).trace (result ds s m).bank
      (result ds s m).mem := by
  induction ds generalizing s m with
  | nil => exact Runs.localStep _ rfl rfl
  | cons d ds ih => exact (step_run _ _ _ _ _).seq (ih _ _)

/-- Conversely, every returning run determines the local bit assignment and its complete trace. -/
theorem program_run_inv {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (ks : List Mode) {s : Bank w} {m es t mt} (h : Runs pub mac (program ks) s m es t mt) :
    ∃ ds, ds.map Digit.mode = ks ∧ es = (result ds s m).trace ∧ t = (result ds s m).bank ∧
      mt = (result ds s m).mem := by
  induction ks generalizing s m es t mt with
  | nil => exact ⟨[],rfl,h.unique_of_deterministic (by decide) (program_run _ _ [] ..)⟩
  | cons k ks ih =>
    obtain ⟨_,_,_,_,he,h1,h2⟩ := Runs.seq_iff.mp h
    obtain ⟨d,hd,rfl,rfl,rfl⟩ := step_inv h1
    obtain ⟨ds,hs,rfl,rfl,rfl⟩ := ih h2
    exact ⟨d::ds,by simp [hd,hs],he,rfl,rfl⟩

/-- Native choices, sign, and word-operation cost of a packet layout with all reserved positions. -/
theorem result_trace {w : ℕ} (ds : List Digit) (s : Bank w) (m : Memory w) :
    let tr := (result ds s m).trace
    TraceOK tr (ds.flatMap Digit.choices) tr.length ∧ traceCost tr ≤ 4*ds.length+1 := by
  induction ds generalizing s m with
  | nil => simp [result,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  | cons d ds ih =>
    obtain ⟨h₁,h₂,h₃⟩ := d.trace_spec s m
    obtain ⟨t₁,t₂⟩ := ih (d.step s m).bank (d.step s m).mem
    refine ⟨by simpa [result] using h₁.append t₁, ?_⟩
    simp only [result, traceCost, VPVNP.RAMBuckets.cost_append, List.length_cons]
    change traceCost (d.step s m).trace + traceCost _ ≤ _
    omega

/-- Once the fixed layout is known, the sequence of private choices distinguishes every realization. -/
theorem choices_injective {a b : List Digit} (hm : a.map Digit.mode = b.map Digit.mode)
    (hc : a.flatMap Digit.choices = b.flatMap Digit.choices) : a = b := by
  induction a generalizing b with
  | nil => simpa using hm.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hm
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at hm
      obtain ⟨hh,ht⟩ := hm
      cases x <;> cases y <;> simp [Digit.mode] at hh <;>
        simp [Digit.choices] at hc <;> first
        | exact congrArg (List.cons _) (ih ht hc)
        | exact congrArg₂ List.cons (congrArg Digit.privateBit hc.1) (ih ht hc.2)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterImage.lean
section

/-! # Exact image of a packet scatter with its two routed input streams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- The actual expected bit and the way it reaches its packet slot. -/
inductive Position
  | selector (bit : Bool) | crossing (bit : Bool) | localBit (bit : Bool) | unused

/-- Routed bits carry no local choice. -/
def Position.digit : Position → Digit
  | .selector _ => .selector | .crossing _ => .crossing | .localBit b => .privateBit b | .unused => .unused

/-- Unused reservations have no specified value and retain their incoming word. -/
def Position.value : Position → Option Bool
  | .selector b | .crossing b | .localBit b => some b | .unused => none

/-- The two routed read cursors and the consecutive destination cursor. -/
structure Cursor where
  /-- Address of the next common selector bit. -/
  selector : ℕ
  /-- Address of the next crossing bit after the selector prefix. -/
  crossing : ℕ
  /-- Address of the next reserved word in this packet or singleton block. -/
  dest : ℕ

/-- Each source advances exactly on positions supplied by its corresponding stream. -/
def Cursor.next (c : Cursor) (p : Position) : Cursor :=
  ⟨match p with | .selector _ => c.selector+1 | _ => c.selector,
   match p with | .crossing _ => c.crossing+1 | _ => c.crossing, c.dest+1⟩

/-- The entry ABI of the per-digit scatter. -/
def Cursor.loaded {w : ℕ} (c : Cursor) (s : Bank w) : Prop :=
  s 36 = word w c.selector ∧ s 37 = word w c.crossing ∧ s 38 = word w c.dest ∧ s 59 = 1

/-- Resident, addressable source and a separated packet-bank destination. -/
def Position.ready {w : ℕ} (p : Position) (src : Set ℕ) (c : Cursor) (m : Memory w) : Prop :=
  c.dest ∉ src ∧ c.dest < 2^w ∧ match p with
    | .selector b => c.selector ∈ src ∧ c.selector < 2^w ∧ m c.selector = wordBit w b
    | .crossing b => c.crossing ∈ src ∧ c.crossing < 2^w ∧ m c.crossing = wordBit w b
    | _ => True

/-- The write at a single reserved packet position. -/
def Position.write {w : ℕ} (p : Position) (dst : ℕ) (m : Memory w) : Memory w :=
  match p.value with | some b => Function.update m dst (wordBit w b) | none => m

private theorem ready_congr {w : ℕ} {src : Set ℕ} {c : Cursor} {p : Position} {m m' : Memory w}
    (h : ∀ x ∈ src, m' x = m x) (hp : p.ready src c m) : p.ready src c m' := by
  cases p with
  | selector b | crossing b =>
    obtain ⟨d,e,f,g,i⟩ := hp
    exact ⟨d,e,f,g,(h _ f).trans i⟩
  | localBit _ | unused => exact hp

private theorem writes_outside {w : ℕ} (p : Position) (m : Memory w) {dst x : ℕ} (h : x ≠ dst) :
    p.write dst m x = m x := by
  cases p <;> simp [Position.write,Position.value,Function.update_of_ne h]

/-- Exact word, cursor and register effects of one instruction group. -/
theorem digit_image {w : ℕ} (p : Position) (src : Set ℕ) (c : Cursor) (s : Bank w) (m : Memory w)
    (hc : c.loaded s) (hp : p.ready src c m) :
    let e := p.digit.step s m
    (c.next p).loaded e.bank ∧ e.mem = p.write c.dest m ∧
      ∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = s j := by
  obtain ⟨h36,h37,h38,h59⟩ := hc
  obtain ⟨_,hd,hr⟩ := hp
  have succWord (a : ℕ) : word w a + 1 = word w (a+1) := (word_add w a 1).symm
  cases p with
  | selector b | crossing b =>
    obtain ⟨_,ha,hb⟩ := hr
    simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,Cursor.next,Cursor.loaded,Position.write,Position.value,
      BinaryOp.eval,Function.update,h36,h37,h38,h59,succWord,-word_add,word_val _ _ hd,
      word_val _ _ ha,hb]
    intro j h36' h37' h38' h60'
    simp [h36',h37',h38',h60']
  | localBit b =>
    cases b <;>
      simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,writeLocal,
        Code.block,effect,Cursor.next,Cursor.loaded,Position.write,Position.value,wordBit,
        BinaryOp.eval,Function.update,h36,h37,h38,h59,succWord,-word_add,word_val _ _ hd] <;>
      intro j h36' h37' h38' h60' <;> simp [h38',h60']
  | unused =>
    simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,effect,
      Cursor.next,Cursor.loaded,Position.write,Position.value,BinaryOp.eval,Function.update,
      h36,h37,h38,h59,succWord,-word_add]
    intro j h36' h37' h38' h60'
    simp [h38']

/-- Prescribed routed words and separation for every position in chronological order. -/
def Prepared {w : ℕ} (src : Set ℕ) : List Position → Cursor → Memory w → Prop
  | [],_,_ => True
  | p::ps,c,m => p.ready src c m ∧ Prepared src ps (c.next p) m

/-- A prepared scatter depends only on the contents of its routed source addresses. -/
theorem prepared_congr {w : ℕ} {src : Set ℕ} (ps : List Position) (c : Cursor)
    (m m' : Memory w) (h : ∀ x ∈ src, m' x = m x) (hp : Prepared src ps c m) : Prepared src ps c m' := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih => exact ⟨ready_congr h hp.1, ih _ hp.2⟩

/-- Mathematical writes to the destination bank in native order. -/
def image {w : ℕ} : List Position → ℕ → Memory w → Memory w
  | [],_,m => m
  | p::ps,dst,m => image ps (dst+1) (p.write dst m)

/-- Final routed cursor values after the listed positions. -/
def advance : List Position → Cursor → Cursor
  | [],c => c
  | p::ps,c => advance ps (c.next p)

/-- The entire returned packet bank is the mathematical image; all scratch-free registers
retain their values for the surrounding owned-row scan. -/
theorem result_image {w : ℕ} (src : Set ℕ) (ps : List Position) (c : Cursor) (s : Bank w)
    (m : Memory w) (hc : c.loaded s) (hp : Prepared src ps c m) :
    let e := result (ps.map Position.digit) s m
    (advance ps c).loaded e.bank ∧ e.mem = image ps c.dest m ∧
      ∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = s j := by
  induction ps generalizing c s m with
  | nil => exact ⟨hc,rfl,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨hc',hm,hr⟩ := digit_image p src c s m hc hp.1
    have same (x : ℕ) (hx : x ∈ src) : (p.digit.step s m).mem x = m x := by
      rw [hm]
      exact writes_outside p m (by intro h; exact hp.1.1 (h ▸ hx))
    obtain ⟨endc,endm,endr⟩ := ih _ _ _ hc' (prepared_congr ps _ _ _ same hp.2)
    exact ⟨endc,by simpa only [List.map_cons,result,image,Cursor.next,hm] using endm,
      fun j hj => (endr j hj).trans (hr j hj)⟩

/-- An address outside the packet reservation retains its original contents. -/
theorem image_outside {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) {a : ℕ}
    (ha : a < dst ∨ dst+ps.length ≤ a) : image ps dst m a = m a := by
  induction ps generalizing dst m with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons] at ha
    exact (ih (dst+1) _ (by omega)).trans (writes_outside p m (by omega))

/-- The image of a prepared scatter leaves every word of the routed source region in place. -/
theorem Prepared.image_source {w : ℕ} {src : Set ℕ} {ps : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src ps c m) {a : ℕ} (ha : a ∈ src) : image ps c.dest m a = m a := by
  induction ps generalizing c m with
  | nil => rfl
  | cons p ps ih =>
    have kept (j : ℕ) (hj : j ∈ src) : p.write c.dest m j = m j :=
      writes_outside p m (by intro eqn; exact hp.1.1 (eqn ▸ hj))
    have ready := prepared_congr ps (c.next p) m (p.write c.dest m) kept hp.2
    exact (ih (c := c.next p) ready).trans (kept a ha)

/-- Split a single prepared sequence at its prefix, taking the actual prefix writes and cursor
advances into account in the preparation of the remaining positions. -/
theorem Prepared.split {w : ℕ} {src : Set ℕ} {ps qs : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src (ps ++ qs) c m) :
    Prepared src ps c m ∧ Prepared src qs (advance ps c) (image ps c.dest m) := by
  have orig : Prepared src ps c m ∧ Prepared src qs (advance ps c) m := by
    induction ps generalizing c with
    | nil => exact ⟨trivial,hp⟩
    | cons p ps ih =>
      obtain ⟨pre,tail⟩ := ih (c := c.next p) hp.2
      exact ⟨⟨hp.1,pre⟩,tail⟩
  exact ⟨orig.1,prepared_congr qs _ _ _ (fun _ ha => orig.1.image_source ha) orig.2⟩

/-- Every used slot contains its prescribed bit at its native word address. -/
theorem image_at {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) (k : Fin ps.length)
    {b : Bool} (hb : ps[k].value = some b) : image ps dst m (dst+k.val) = wordBit w b := by
  induction ps generalizing dst m with
  | nil => exact Fin.elim0 k
  | cons p ps ih =>
    refine Fin.cases ?_ (fun j => ?_) k hb
    · intro h
      have e : p.value = some b := h
      rw [image,image_outside _ _ _ (Or.inl (by simp)),Position.write,e]
      simp
    · intro h
      have e := ih (dst+1) (p.write dst m) j h
      simpa [image,Nat.add_assoc,Nat.add_comm 1] using e

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterSingletonLoop.lean
section

/-! # Native singleton scatter over a runtime-sized interval

The loop issues one shared word copy or one binary local choice per physical
bit. Its output memory agrees with the per-position scatter model even though
the instruction table is independent of the length in the register.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Actual guard and ordinary instruction events of the counted native scatter. -/
def walkTrace : List Digit → Bank w → Memory w → List (TeamRAM.Event w)
  | [],_,_ => [tick w]
  | d::ds,r,m => tick w :: ((d.step r m).trace ++ walkTrace ds (d.step r m).bank (d.step r m).mem)

private theorem step_cursors (d : Digit) (r : Bank w) (m : Memory w) (one : r 59 = 1) :
    let t := (d.step r m).bank
    t 59 = 1 ∧ t 57 = r 57 ∧ t 38 = r 38 + 1 := by
  cases d with
  | privateBit b =>
    cases b <;> simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,writeLocal,
      Code.block,effect,BinaryOp.eval,Function.update,one]
  | _ =>
    simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,BinaryOp.eval,Function.update,one]

/-- At the physical cursor and end sentinel, all returning runs are precisely the
listed realizations of the fixed bit source, in the original wire order. -/
theorem walk_iff (mode : Mode) (len start : ℕ) (r : Bank w) (m : Memory w)
    (one : r 59 = 1) (cur : r 38 = word w start) (stop : r 57 = word w (start+len))
    (fits : start+len < 2^w) {es t mt} :
    Runs pub mac (.whileLt 38 57 mode.code) r m es t mt ↔
      ∃ ds, ds.map Digit.mode = List.replicate len mode ∧
        es = walkTrace ds r m ∧ t = (result ds r m).bank ∧ mt = (result ds r m).mem := by
  induction len generalizing start r m es t mt with
  | zero =>
    have ends : r 38 = r 57 := by simp [stop,cur]
    constructor
    · intro h
      cases h with
      | atom ha _ _ => cases ha
      | whileDone => exact ⟨[],rfl,rfl,rfl,rfl⟩
      | whileStep h _ _ => exact False.elim (h.ne ends)
    · rintro ⟨ds,hd,rfl,rfl,rfl⟩
      have eq : ds = [] := by simpa using hd
      subst ds
      exact .whileDone (by rw [ends]; exact lt_irrefl _)
  | succ len ih =>
    have guard : r 38 < r 57 := by
      change (r 38).val < (r 57).val
      rw [cur,stop,word_val _ _ (by omega),word_val _ _ fits]
      omega
    have succInput (d : Digit) :
        let next := (d.step r m).bank
        next 59 = 1 ∧ next 38 = word w (start+1) ∧ next 57 = word w (start+1+len) := by
      obtain ⟨o,e,v⟩ := step_cursors d r m one
      exact ⟨o,by rw [v,cur,word_add,word_one],by rw [e,stop]; congr 1; omega⟩
    constructor
    · intro h
      cases h with
      | atom ha _ _ => cases ha
      | whileDone hg => contradiction
      | whileStep _ first tail =>
        obtain ⟨d,hd,rfl,rfl,rfl⟩ := step_inv first
        obtain ⟨o,c,e⟩ := succInput d
        obtain ⟨ds,hds,rfl,rfl,rfl⟩ := (ih (start+1) _ _ o c e (by omega)).mp tail
        exact ⟨d::ds,by simp [hd,hds,List.replicate_succ],rfl,rfl,rfl⟩
    · rintro ⟨ds,hd,rfl,rfl,rfl⟩
      cases ds with
      | nil => simp [List.replicate_succ] at hd
      | cons d ds =>
        obtain ⟨hm,hds⟩ := List.cons.inj (show d.mode::ds.map Digit.mode = mode::List.replicate len mode by
          simpa [List.replicate_succ] using hd)
        obtain ⟨o,c,e⟩ := succInput d
        exact .whileStep guard (hm ▸ step_run _ _ d r m)
          ((ih (start+1) _ _ o c e (by omega)).mpr ⟨ds,hds,rfl,rfl,rfl⟩)

/-- The only choices are local singleton bits, each made at a positive-sign step. -/
theorem walk_cost (ds : List Digit) (r : Bank w) (m : Memory w) :
    let es := walkTrace ds r m
    TraceOK es (ds.flatMap Digit.choices) es.length ∧ traceCost es ≤ 5*ds.length+1 := by
  induction ds generalizing r m with
  | nil => simp [walkTrace,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  | cons d ds ih =>
    obtain ⟨step,hs,hcost⟩ := d.trace_spec r m
    obtain ⟨rest,hr⟩ := ih (d.step r m).bank (d.step r m).mem
    refine ⟨by simpa [walkTrace] using (step.append rest).cons_tick,?_⟩
    change 1+traceCost ((d.step r m).trace++_) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,List.length_cons]
    change 1+(traceCost (d.step r m).trace+traceCost (walkTrace ds _ _)) ≤ _
    omega

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterRawFrame.lean
section

/-! # Write confinement for arbitrary routed machine words

The byte ISA copies the raw source word, whatever its value. Every position
advances the destination by exactly one word, and no store can modify an
address outside the consecutive destination rectangle. This fact applies to
returning malformed declarations before decoding their crossing payload.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ}

private theorem raw_step (d : Digit) (r : Bank w) (m : Memory w) (base : ℕ)
    (one : r 59 = 1) (address : r 38 = word w base) (room : base < 2^w) :
    let e := d.step r m
    e.bank 38 = word w (base+1) ∧ (∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = r j) ∧
      (∀ x, x ≠ base → e.mem x = m x) ∧ (d.mode ≠ .selector → e.bank 36 = r 36) := by
  have inc : word w base+1 = word w (base+1) := (word_add w base 1).symm
  cases d with
  | privateBit bit =>
    cases bit <;> simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,writeLocal,
      Code.block,effect,BinaryOp.eval,Function.update,one,address,inc,-word_add,word_val _ _ room] <;>
      constructor <;> first | (intro j h36 h37 h38 h60; simp_all) | (intro x hx eqn; exact (hx eqn).elim)
  | selector | crossing | unused =>
    simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,BinaryOp.eval,Function.update,one,address,inc,-word_add,word_val _ _ room]
    first | (constructor <;> first | (intro j h36 h37 h38 h60; simp_all) | (intro x hx eqn; exact (hx eqn).elim))
            | (intro j h36 h37 h38 h60; simp_all)

/-- Exact destination and memory confinement of any realized native digit sequence.
Only selector digits can move the selector cursor. No premise constrains the
crossing cursor, the copied words, or the values of private choices. -/
theorem result_frame (ds : List Digit) (r : Bank w) (m : Memory w) (base : ℕ)
    (one : r 59 = 1) (address : r 38 = word w base) (room : base+ds.length ≤ 2^w) :
    let e := result ds r m
    e.bank 38 = word w (base+ds.length) ∧
      (∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = r j) ∧
      (∀ x, x < base ∨ base+ds.length ≤ x → e.mem x = m x) ∧
      (Mode.selector ∉ ds.map Digit.mode → e.bank 36 = r 36) := by
  induction ds generalizing base r m with
  | nil => exact ⟨address,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  | cons d ds ih =>
    simp only [List.length_cons] at room ⊢
    obtain ⟨ptr,keep,away,sel⟩ := raw_step d r m base one address (by omega)
    obtain ⟨ptr',keep',away',sel'⟩ := ih (d.step r m).bank (d.step r m).mem (base+1)
      ((keep 59 (by decide)).trans one) ptr (by omega)
    refine ⟨by simpa only [result,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1] using ptr',
      fun j hj => (keep' j hj).trans (keep j hj),fun j hj => (away' j (by omega)).trans (away j (by omega)),?_⟩
    intro no
    simp only [List.map_cons,List.mem_cons,not_or] at no
    exact (sel' no.2).trans (sel (Ne.symm no.1))

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryAdvicePrepare.lean
section

/-! # Full geometry-advice staging and gate valuation on physical RAM

The prefix of the bit stream encodes the ordinary six-word header, shared
AND/NOT program and input-address list. Any remaining words are packed in
the same loop and retained for the output reader. The evaluator makes no
private choices, since all geometry inputs are public.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA DiagonalResidueRAM

variable {w u k : ℕ}

/-- Native preparation produces the circuit register frame and query bank, preserves
the entire packed packet, and leaves all memory outside its two write intervals intact. -/
theorem prepare_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool) (suffix : List (Word w))
    (L : Layout base start dense src k w (6+3*k+u+suffix.length))
    (hpub : (pub 0).val+101 < 2^w) (hframe : frame98 pub m dense start (6+3*k+u+suffix.length))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src ++ suffix).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac prepare s m [] (prepareTicks u (6+3*k+u+suffix.length) w) z mz ∧
      (frame base (start+6) c).loaded z ∧ queryLoaded mz base x ∧
      Words mz start (payload w base start c src ++ suffix) ∧
      ∀ a, (a < base ∨ base+2+u ≤ a) → (a < start ∨ start+(6+3*k+u+suffix.length) ≤ a) →
        mz a = m a := by
  let words := payload w base start c src ++ suffix
  let data := words.map BurstRAM.wordBits
  let count := 6+3*k+u+suffix.length
  have hlen : data.length = count := by simp [data,words,count,payload_length]
  have hp : start+count < 2^w := L.packed
  have hd : dense+count*w < 2^w := L.denseFit
  have hv : gateBase base u 0+k ≤ start := L.valuation
  have hW : w < 2^w := Nat.lt_pow_self (by decide)
  have hw₂ : 1 < 2^w := by omega
  obtain ⟨t,rt,hs₀,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := beginPack_runs pub mac s m dense start count hframe hpub
  obtain ⟨es,b,rb,tb,keep,_,_⟩ := DiagonalTallyBits.pack_runs pub mac t m data
    (p := dense) (d := start) (width := w)
    (by rw [hs₀,word_val _ _ (by omega)]) (by rw [hs₁,word_val _ _ (by omega)])
    (by rw [hs₂,word_val _ _ (by omega),hlen]) (by rw [hs₃,word_val _ _ hW])
    (by rw [hs₄]; exact word_val _ _ hw₂) le_rfl
    (by intro bits h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; simp [BurstRAM.wordBits])
    (hlen ▸ hd) (hlen ▸ hp) (hlen ▸ L.denseSeparate) hbits
  let packed := DiagonalTallyBits.outputMemory m start data
  have packRun : Exact pub mac DiagonalTallyBits.pack t m [] (DiagonalTallyBits.ticks count w) b packed :=
    ⟨es,rb,hlen ▸ tb⟩
  have allWords : Words packed start words := words_after_pack m start words
  have headWords := (Words.append allWords).1
  have sources (i : Fin u) : packed (src i) = wordBit w (x i) :=
    (DiagonalTallyBits.outputMemory_outside m start _ data (hlen ▸ L.sourcePacked i)).trans (hsrc i)
  obtain ⟨z,rg,hload⟩ := headerGather_runs pub mac b packed base start src c x
    ((keep 48 (by decide)).trans hs₅) ((keep 63 (by decide)).trans hs₄) hv
    (by dsimp [count] at hp; omega) L.sourceFit L.sourceQuery sources headWords
  refine ⟨z, queryMemory packed base x, ?_, hload, queryMemory_loaded .., ?_, ?_⟩
  · have run := rt.seq (packRun.seq rg)
    simpa only [prepare,prepareTicks,count,Nat.add_assoc,List.nil_append] using run
  · intro i
    rw [queryMemory_outside packed base x _ (.inr (by unfold gateBase at hv; omega))]
    exact allWords i
  · intro a hval hpack
    rw [queryMemory_outside packed base x a hval]
    exact DiagonalTallyBits.outputMemory_outside _ _ _ _ (hlen ▸ hpack)

/-- Running the staged geometry evaluator materializes every shared gate and returns
the validity bit. The packed references and all memory outside the valuation and
packed regions survive the whole run. -/
theorem stage_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool) (suffix : List (Word w))
    (L : Layout base start dense src k w (6+3*k+u+suffix.length))
    (hpub : (pub 0).val+101 < 2^w) (hframe : frame98 pub m dense start (6+3*k+u+suffix.length))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src ++ suffix).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac stage s m [] (stageTicks u k (6+3*k+u+suffix.length) w) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x Fin.elim0)) ∧ z 38 = 1 ∧
      Knows base x Fin.elim0 (c.program.run (Sum.elim x Fin.elim0)) mz ∧
      Words mz start (payload w base start c src ++ suffix) ∧
      ∀ a, (a < base ∨ gateBase base u 0+k ≤ a) → (a < start ∨ start+(6+3*k+u+suffix.length) ≤ a) →
        mz a = m a := by
  obtain ⟨t,mt,rp,hload,hx,hw,hkeep⟩ := prepare_runs pub mac s m base start dense src c x suffix
    L hpub hframe hbits hsrc
  have hv := L.valuation
  have hp := L.packed
  have hf : (frame base (start+6) c).fits w := ⟨by change gateBase base u 0+k ≤ start+6; omega,
    by change start+6+3*k < _; omega⟩
  obtain ⟨z,mz,rv,hbit,hone,hknows,hstable⟩ :=
    evaluate_stores_preserves pub mac base (start+6) c x Fin.elim0 t mt hf hload hx
      (payload_parts (Words.append hw).1).2.1
  refine ⟨z,mz,?_,hbit,hone,hknows,?_,?_⟩
  · simpa [stage,stageTicks] using rp.seq rv
  · intro i
    rw [hstable _ (.inr (by omega))]
    exact hw i
  · intro a hval hpack
    rw [hstable a (by unfold gateBase at hval ⊢; omega)]
    exact hkeep a (by unfold gateBase at hval; omega) hpack

/-- Staging and evaluation cost linearly many ticks in the serialized bit count,
the query length, and the number of shared gates. -/
theorem stageTicks_le (u k count w : ℕ) :
    stageTicks u k count w ≤ 8*count*(w+1)+7*u+14*k+58 := by
  have h := DiagonalTallyBits.ticks_le count w
  unfold stageTicks prepareTicks
  omega

/-- An empty private tape in one returning geometry execution fixes the entire
native execution, including the final registers and memory. -/
theorem stage_unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz fs t mt n} (run : Runs pub mac stage s m es z mz) (h : TraceOK es [] n)
    (other : Runs pub mac stage s m fs t mt) : es = fs ∧ z = t ∧ mz = mt :=
  unique_returns (c := stage) (by decide) run other
    (tail := fs.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [h.2.1])

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end
