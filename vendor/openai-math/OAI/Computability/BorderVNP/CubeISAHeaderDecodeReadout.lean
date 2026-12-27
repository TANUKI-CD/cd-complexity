-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeISALengthScan
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.DiagonalTallyOperandRead
import OAI.Computability.VPVNP.MonicGraphRelation
import OAI.Computability.BorderVNP.CubeISARowAccumDecoder
import OAI.Computability.BorderVNP.CubeLabelISAEdgeRows
import OAI.Computability.BorderVNP.CubeScatterPaddingSetup
import OAI.Computability.BorderVNP.CubeGroupChargeBounds

-- OAI/Computability/BorderVNP/CubeISASelectorRead.lean
section

/-! # Reading the little-endian selector of one physical cube packet

Register 24 contains the packet prefix base, 41 the number of bits, and 42 the
exclusive number of valid selector ranks. The decoded rank returns in 43.
The loop visits the input positions backwards, accumulating high bits first.
Any nonbinary memory word or spare rank takes an actual rejection instruction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SelectorRead

open RoutingISA VPVNP.BurstRAM VPVNP.RAMSerialization Finset

/-- Interpret a possibly malformed word array by testing each addressed word for one.
The native test checks binarity separately, so this defines a value on every input. -/
def decoded (mem : ℕ → ℕ) (base width : ℕ) : Word width :=
  (wordBits width).symm (fun j => decide (mem (base+j.val) = 1))

/-- All input words are bits and the ordinal they encode lies in the selector range. -/
def Valid (mem : ℕ → ℕ) (base width count : ℕ) : Prop :=
  (∀ j < width, mem (base+j) < 2) ∧ (decoded mem base width).val < count

private theorem digit (mem : ℕ → ℕ) (base width k : ℕ) (hk : k < width) :
    (if mem (base+k) = 1 then 1 else 0) = (decoded mem base width).val / 2^k % 2 := by
  let a := decoded mem base width
  have h : a.val.testBit k = decide (mem (base+k)=1) :=
    (VPVNP.LiveHeader.testBit_wordBits a ⟨k,hk⟩).trans (congrFun ((wordBits width).apply_symm_apply _) ⟨k,hk⟩)
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  have e : a.val/2^k%2 = 1 ↔ mem (base+k)=1 := by simpa only [decide_eq_decide] using h
  change _ = a.val/2^k%2
  split <;> omega

/-- The two increments are the cursor and the two-valued alphabet limit. -/
def init : RoutingISA.Code := .block [.constant 50 0,.constant 43 0,.constant 51 1,.constant 52 2]

/-- Reject a nonbinary word. A one increments the doubled accumulator. -/
def appendBit : RoutingISA.Code := .ifLt 54 52
  (.ifEq 54 51 (.binary .add 43 43 51) .nop) .reject

/-- Read the next reverse-indexed input word and double the accumulated prefix. -/
def fetchBit : RoutingISA.Code := .block [.binary .sub 53 41 51,.binary .sub 53 53 50,
  .binary .add 53 24 53,.load 54 53,.binary .add 43 43 43]

/-- Read one addressed source word, starting at the most significant position. -/
def step : RoutingISA.Code := .seq fetchBit (.seq appendBit (.binary .add 50 50 51))

/-- The final unsigned comparison rejects unused ranks. -/
def reader : RoutingISA.Code := .seq init (.seq (.whileLt 50 41 step) (requireLt 43 42))

private theorem append_eval (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) :
    appendBit.evalNat p mem reg =
      if reg 54 = 1 then Function.update reg 43 (reg 43+1) else reg := by
  by_cases h : reg 54 = 1 <;> simp [appendBit,Code.evalNat,addressOp,one,two,h]

private theorem append_safe {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) (fits : reg 54 = 1 → reg 43+1 < 2^w) :
    appendBit.safeReadOnly w p mem reg ↔ reg 54 < 2 := by
  by_cases h : reg 54 = 1
  · simp [appendBit,Code.safeReadOnly,addressOpFits,one,two,h,fits h]
  · simp [appendBit,Code.safeReadOnly,one,two,h]

private theorem append_fit {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) (fits : reg 54 = 1 → reg 43+1 < 2^w) :
    appendBit.relaxReject.safeReadOnly w p mem reg := by
  by_cases h : reg 54 = 1
  · simp [appendBit,Code.relaxReject,Code.safeReadOnly,addressOpFits,one,two,h,fits h]
  · simp [appendBit,Code.relaxReject,Code.safeReadOnly,one,two,h]

private structure At (mem : ℕ → ℕ) (base width count i : ℕ) (z : NatState) : Prop where
  memory : z.mem = mem
  packet : z.reg 24 = base
  bits : z.reg 41 = width
  choices : z.reg 42 = count
  ordinal : z.reg 43 = (decoded mem base width).val / 2^(width-i)
  cursor : z.reg 50 = i
  one : z.reg 51 = 1
  two : z.reg 52 = 2

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem step_test (mem : ℕ → ℕ) (base width count i : ℕ) (s : Bank w) (m : Memory w)
    (room : base+width ≤ 2^w) (word : width ≤ w) (hi : i < width)
    (hs : At mem base width count i (.ofWords s m)) :
    TestRun pub mac step s m step.slots (mem (base+(width-1-i)) < 2) (At mem base width count (i+1)) := by
  let k := width-1-i
  let q := (decoded mem base width).val
  let a := q/2^(k+1)
  let x := mem (base+k)
  have h24 : readings s 24 = base := hs.packet
  have h41 : readings s 41 = width := hs.bits
  have h42 : readings s 42 = count := hs.choices
  have prev : k+1 = width-i := by dsimp [k]; omega
  have h43 : readings s 43 = a := by change readings s 43 = q/2^(k+1); rw [prev]; exact hs.ordinal
  have h50 : readings s 50 = i := hs.cursor
  have h51 : readings s 51 = 1 := hs.one
  have h52 : readings s 52 = 2 := hs.two
  have hm : readings m = mem := hs.memory
  have hk : k < width := by dsimp [k]; omega
  have pfit : base+k < 2^w := by omega
  have ifit : i+1 < 2^w := lt_of_le_of_lt hi (h41 ▸ (s 41).isLt)
  have qfit : q < 2^w := (decoded mem base width).isLt.trans_le (Nat.pow_le_pow_right (by decide) word)
  have readBit := digit mem base width k hk
  have next : a+a+(if x = 1 then 1 else 0) = q/2^k := by
    rw [show (if x = 1 then 1 else 0) = q/2^k%2 from readBit]
    dsimp [a]
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    omega
  have nfit : q/2^k < 2^w := (Nat.div_le_self ..).trans_lt qfit
  have dbl : a+a < 2^w := by omega
  have plus : x = 1 → a+a+1 < 2^w := by intro hx; rw [ite_eq_left hx] at next; omega
  let t := fetchBit.evalNat (readings pub) (readings m) (readings s)
  have ht : t = Function.update (Function.update (Function.update (readings s) 53 (base+k)) 54 x) 43 (a+a) := by
    simp (config := {decide := true}) [t,fetchBit,Code.block,Code.evalNat,addressOp,h24,h41,h50,h51,h43,hm,k,x]
  have t54 : t 54 = x := by simp (config := {decide := true}) [ht]
  have t43 : t 43 = a+a := by simp [ht]
  have t51 : t 51 = 1 := by simp (config := {decide := true}) [ht,h51]
  have t52 : t 52 = 2 := by simp (config := {decide := true}) [ht,h52]
  have ok := append_safe (w := w) (readings pub) (readings m) t t51 t52 (by rw [t54,t43]; exact plus)
  have fit := append_fit (w := w) (readings pub) (readings m) t t51 t52 (by rw [t54,t43]; exact plus)
  have vals := append_eval (readings pub) (readings m) t t51 t52
  rw [t54,t43] at vals
  rw [t54] at ok
  have small : 1 ≤ width := by omega
  have sub : i ≤ width-1 := by omega
  change base+(width-1-i) < 2^w at pfit
  have same : width-(i+1) = k := by dsimp [k]; omega
  have fetch : fetchBit.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetchBit,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      h24,h41,h50,h51,h43,pfit,small,sub,dbl]
  let z := appendBit.evalNat (readings pub) (readings m) t
  have zz : z = Function.update t 43 (q/2^k) := by
    dsimp only [z]
    rw [vals,← next]
    by_cases hx : x = 1
    · simp [hx]
    · simp [hx,← t43]
  have inc : addressOpFits w .add (z 50) (z 51) := by
    simpa (config := {decide := true}) [zz,ht,addressOpFits,h50,h51] using ifit
  apply CubeLengths.readTest _ s m _ _ (by decide)
  · change fetchBit.safeReadOnly w _ _ _ ∧ appendBit.relaxReject.safeReadOnly w _ _ t ∧
      addressOpFits w .add ((appendBit.relaxReject.evalNat (readings pub) (readings m) t) 50)
        ((appendBit.relaxReject.evalNat (readings pub) (readings m) t) 51)
    exact ⟨fetch,fit,by simpa only [Code.evalNat_relaxReject] using inc⟩
  · change (fetchBit.safeReadOnly w _ _ _ ∧ appendBit.safeReadOnly w _ _ t ∧
      addressOpFits w .add (z 50) (z 51)) ↔ x < 2
    simp only [fetch,ok,inc,true_and,and_true]
  · let out := Function.update z (50 : Reg) (z 50+z 51)
    change At mem base width count (i+1) ⟨out,readings m⟩
    refine ⟨hm,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [out,zz,ht,h24,h41,h42,h50,h51,h52,same,q]

/-- Registers changed by the selector reader. All other words survive. -/
def Scratch (j : Reg) : Prop := j = 43 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54

private theorem keeps (j : Reg) (h : ¬ Scratch j) : reader.keeps j = true := by
  simp only [Scratch,not_or] at h
  obtain ⟨h43,h50,h51,h52,h53,h54⟩ := h
  simp [reader,step,fetchBit,appendBit,init,requireLt,Code.block,Code.keeps,h43,h50,h51,h52,h53,h54]

/-- The actual fixed selector reader returns exactly on valid binary, in-range
inputs and outputs the precise rank. The two static words are the selector bit
width and count. Registers outside the declared scratch bank and all memory survive. -/
theorem reader_run (s : Bank w) (m : Memory w) (base width count : ℕ)
    (hb : readings s 24 = base) (hw : readings s 41 = width) (hc : readings s 42 = count)
    (two : 2 < 2^w) (word : width ≤ w) (room : base+width ≤ 2^w) :
    TestRun pub mac reader s m (init.slots+width*(step.slots+1)+1+(requireLt 43 42).slots)
      (Valid (readings m) base width count) (fun z => z.mem = readings m ∧
        z.reg 43 = (decoded (readings m) base width).val ∧ ∀ j, ¬ Scratch j → z.reg j = readings s j) := by
  let mem := readings m
  let I := At mem base width count
  let good i := mem (base+(width-1-i)) < 2
  have one : 1 < 2^w := by omega
  have zero : (decoded mem base width).val/2^width = 0 := Nat.div_eq_of_lt (decoded mem base width).isLt
  have start : TestRun pub mac init s m init.slots True (I 0) := by
    apply CubeLengths.readTest _ s m _ _ (by decide)
    · change init.safeReadOnly _ _ _ _
      simp [init,Code.block,Code.safeReadOnly,one,two]
    · simp [init,Code.block,Code.safeReadOnly,one,two]
    · refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [init,Code.block,Code.evalNat,hb,hw,hc,zero]
  have loop (u : Bank w) (mu : Memory w) (hs : I 0 (.ofWords u mu)) :
      TestRun pub mac (.whileLt 50 41 step) u mu (width*(step.slots+1)+1)
        (∀ j < width, mem (base+j) < 2) (I width) := by
    apply (test_counted_loop 50 41 step width (fun _ => step.slots) good I
      (fun _ _ hz => ⟨hz.cursor,hz.bits⟩) (fun i hi t mt hz => step_test mem base width count i t mt
        room word hi hz) 0 (Nat.zero_le _) u mu hs).mono (by simp) ?_ (fun _ hz => hz)
    constructor
    · intro h j hj
      have rev : width-1-(width-1-j) = j := by omega
      simpa only [good,rev] using h (width-1-j) (Nat.zero_le _) (by omega)
    · intro h j _ hj
      exact h (width-1-j) (by omega)
  have finish (u : Bank w) (mu : Memory w) (hs : I width (.ofWords u mu)) :
      TestRun pub mac (requireLt 43 42) u mu (requireLt 43 42).slots
        ((decoded mem base width).val < count) (I width) := by
    have h43 : readings u 43 = (decoded mem base width).val := by simpa [NatState.ofWords] using hs.ordinal
    have h42 : readings u 42 = count := hs.choices
    apply CubeLengths.readTest _ u mu _ _ (by decide)
    · simp [requireLt,Code.relaxReject,Code.safeReadOnly]
    · simp [requireLt,Code.safeReadOnly,h42,h43]
    · simpa [NatState.ofWords,requireLt,Code.evalNat] using hs
  have all := (start.seq fun u mu hz => (loop u mu hz).seq finish).mono
    (cost' := init.slots+width*(step.slots+1)+1+(requireLt 43 42).slots)
    (ok' := Valid mem base width count) (Q := I width) (by omega) (by simp [Valid]) (fun _ hp => hp)
  have post {es t mt} (r : Runs pub mac reader s m es t mt) (h : I width (.ofWords t mt)) :
      readings mt = mem ∧ readings t 43 = (decoded mem base width).val ∧
        ∀ j, ¬ Scratch j → readings t j = readings s j :=
    ⟨h.memory,by simpa [NatState.ofWords] using h.ordinal,fun j hj => congrArg Fin.val (r.keepsReg (keeps j hj))⟩
  constructor
  · intro valid
    obtain ⟨es,t,mt,r,cap,h⟩ := all.complete valid
    exact ⟨es,t,mt,r,cap,post r h⟩
  · intro es t mt r
    obtain ⟨valid,h⟩ := all.sound r
    exact ⟨valid,post r h⟩

open Tally

variable {n K h : ℕ}

/-- Concrete physical bits of an actual selector in its fixed-width prefix. -/
def Stored (mem : ℕ → ℕ) (base : ℕ) (u : Selector n K h) : Prop :=
  ∀ j : Fin (selectorWidth n K h), mem (base+j.val) =
    (wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j).toNat

/-- The RAM prefix decodes to the selector's actual mixed-radix rank. -/
theorem Stored.rank {mem : ℕ → ℕ} {base : ℕ} {u : Selector n K h} (stored : Stored mem base u) :
    (decoded mem base (selectorWidth n K h)).val = (selectorOrder n K h u).val := by
  let x : Word (selectorWidth n K h) := ⟨(selectorOrder n K h u).val,
    (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩
  have e : decoded mem base (selectorWidth n K h) = x := by
    apply (VPVNP.RAMSerialization.wordBits _).injective
    rw [decoded,Equiv.apply_symm_apply]
    funext j
    rw [stored j]
    change decide ((wordBits _ x j).toNat=1) = wordBits _ x j
    cases wordBits _ x j <;> decide
  exact congrArg Fin.val e

/-- The accepted raw prefixes are exactly the unique encodings of valid physical
selectors, including an empty range, a zero-bit field, and unused binary codes. -/
theorem valid_iff_existsUnique (mem : ℕ → ℕ) (base : ℕ) :
    Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      ∃! u : Selector n K h, Stored mem base u := by
  constructor
  · rintro ⟨bits,rank⟩
    let v := decoded mem base (selectorWidth n K h)
    let u := (selectorOrder n K h).symm ⟨v.val,rank⟩
    have he : (selectorOrder n K h u).val = v.val := by simp [u]
    refine ⟨u,fun j => ?_,fun t ht => (selectorOrder n K h).injective (Fin.ext (ht.rank.symm.trans he.symm))⟩
    have wordEq : (⟨(selectorOrder n K h u).val,he ▸ v.isLt⟩ : Word (selectorWidth n K h)) = v := Fin.ext he
    change mem (base+j.val) = (VPVNP.RAMSerialization.wordBits (selectorWidth n K h)
      ⟨(selectorOrder n K h u).val,he ▸ v.isLt⟩ j).toNat
    rw [wordEq]
    have hb := bits j.val j.isLt
    have e : wordBits _ v j = decide (mem (base+j.val)=1) := congrFun ((VPVNP.RAMSerialization.wordBits _).apply_symm_apply _) j
    rw [e]
    by_cases one : mem (base+j.val)=1 <;> simp [one]
    omega
  · rintro ⟨u,stored,_⟩
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)

/-- On a physical selector bank, the checked native reader returns its true
ordinal to the packet decoder while preserving its caller's data. -/
theorem physical_run (s : Bank w) (m : Memory w) (base : ℕ) (u : Selector n K h)
    (stored : Stored (readings m) base u)
    (hb : readings s 24 = base) (hw : readings s 41 = selectorWidth n K h)
    (hc : readings s 42 = Fintype.card (Selector n K h)) (two : 2 < 2^w)
    (room : base+selectorWidth n K h ≤ 2^w) :
    BoundedRun pub mac reader s m (init.slots+selectorWidth n K h*(step.slots+1)+1+(requireLt 43 42).slots)
      (fun z => z.mem = readings m ∧ z.reg 43 = (selectorOrder n K h u).val ∧
        ∀ j, ¬ Scratch j → z.reg j = readings s j) := by
  have word : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow (hc ▸ (s 42).isLt.le)
  have run := reader_run (pub := pub) (mac := mac) s m base _ _ hb hw hc two word room
  have valid : Valid (readings m) base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  exact (run.complete valid).mono le_rfl (fun _ hz => ⟨hz.1,hz.2.1.trans stored.rank,hz.2.2⟩)

end Cube.SelectorRead

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderDecodeModel.lean
section

/-! # Reading the compact cube declaration into its public word arrays

The source begins after the branch bit and epoch profile. Its first field
is the grouping coordinate. Only upper-triangular symbol pairs occupy input
bits. The RAM output has a zero-filled lower triangle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead

/-- Fixed scalar and array layout, before looking at any candidate bits. -/
structure Layout where
  /-- Address of the secondary declaration header. -/
  header : ℕ
  /-- First source bit address, after the branch and epoch profile. -/
  source : ℕ
  /-- Alphabet size. -/
  d : ℕ
  /-- Number of candidate directions. -/
  a : ℕ
  /-- Width of the grouping coordinate word. -/
  cw : ℕ
  /-- Width of one declared row entry. -/
  rw : ℕ
  /-- Largest legal row entry. -/
  cap : ℕ
  /-- Base of the dense claimed rows. -/
  dense : ℕ
  /-- Base of the public directional totals. -/
  totals : ℕ

/-- Number of physical dense entries, including the zero lower triangle. -/
def Layout.entries (l : Layout) := l.d*l.d*l.a

/-- Address of the next upper-triangular input field at a dense cursor. -/
def Layout.start (l : Layout) := fieldStart l.source l.d l.a l.cw l.rw

/-- The declared coordinate followed by every transmitted row word passes its
individual binary and range tests. -/
def Valid (l : Layout) (m : ℕ → ℕ) : Prop :=
  Cube.SelectorRead.Valid m l.source l.cw l.a ∧
    ∀ k < l.entries, upper l.d l.a k → Cube.SelectorRead.Valid m (l.start k) l.rw (l.cap+1)

/-- Value to store for one dense row entry. -/
def Layout.value (l : Layout) (m : ℕ → ℕ) (k : ℕ) :=
  if upper l.d l.a k then (decoded m (l.start k) l.rw).val else 0

/-- Complete memory image after the coordinate and a prefix of the dense array. -/
def Layout.image (l : Layout) (m : ℕ → ℕ) (k addr : ℕ) :=
  if l.dense ≤ addr ∧ addr < l.dense+k then l.value m (addr-l.dense)
  else if addr = l.header+5 then (decoded m l.source l.cw).val else m addr

/-- The input and all outputs have representable addresses and are disjoint. -/
structure Fits (l : Layout) (w : ℕ) : Prop where
  /-- Literals zero, one and two are available. -/
  small : 2 < 2^w
  /-- The exclusive range bound for row values is representable. -/
  bound : l.cap+1 < 2^w
  /-- Coordinate field fits the decoder's word. -/
  coordWidth : l.cw ≤ w
  /-- Row field fits the decoder's word. -/
  rowWidth : l.rw ≤ w
  /-- Positive cut dimension. -/
  dimension : 0 < l.a
  /-- Exclusive array count fits a counter. -/
  count : l.entries < 2^w
  /-- Last output address for the dense table fits. -/
  denseEnd : l.dense+l.entries ≤ 2^w
  /-- Coordinate cell is addressable. -/
  coordinate : l.header+5 < 2^w
  /-- All cursor positions up to the end are representable. -/
  stream : l.start l.entries < 2^w
  /-- No dense write aliases the coordinate cell. -/
  different : l.header+5 < l.dense ∨ l.dense+l.entries ≤ l.header+5
  /-- The compact input is disjoint from the dense output. -/
  sourceRows : l.start l.entries ≤ l.dense ∨ l.dense+l.entries ≤ l.source
  /-- The compact input is disjoint from the coordinate output. -/
  sourceCoordinate : l.header+5 < l.source ∨ l.start l.entries ≤ l.header+5

/-- Natural input address after the next candidate position. -/
theorem Layout.start_succ (l : Layout) (k : ℕ) :
    l.start (k+1) = l.start k + if upper l.d l.a k then l.rw else 0 := by
  by_cases h : upper l.d l.a k <;> simp [Layout.start,fieldStart,fieldsBefore,h,Nat.add_mul,Nat.add_assoc]

/-- The compact cursor never retreats. -/
theorem Layout.start_mono (l : Layout) : Monotone l.start :=
  monotone_nat_of_le_succ fun k => by rw [l.start_succ]; omega

/-- One dense store extends the exact memory image by a single word. -/
theorem Layout.image_step (l : Layout) (m : ℕ → ℕ) (k : ℕ) :
    Function.update (l.image m k) (l.dense+k) (l.value m k) = l.image m (k+1) := by
  funext addr
  by_cases h : addr = l.dense+k
  · subst addr
    simp [Layout.image]
  · rw [Function.update_of_ne h]
    have eq : l.dense ≤ addr ∧ addr < l.dense+k+1 ↔ l.dense ≤ addr ∧ addr < l.dense+k := by omega
    simp only [Layout.image,← Nat.add_assoc,eq]

/-- Every read in the compact input sees the original word throughout the traversal. -/
theorem Fits.input {l : Layout} {w k addr : ℕ} (room : Fits l w) (m : ℕ → ℕ) (hk : k ≤ l.entries)
    (lo : l.source ≤ addr) (hi : addr < l.start l.entries) : l.image m k addr = m addr := by
  have r := room.sourceRows
  have c := room.sourceCoordinate
  simp [Layout.image,show ¬(l.dense ≤ addr ∧ addr < l.dense+k) by omega,show addr ≠ l.header+5 by omega]

/-- Reader validity and decoded ordinal depend only on the visited compact bits. -/
theorem decoded_congr (m m' : ℕ → ℕ) (base bits count : ℕ) (h : ∀ j < bits, m (base+j) = m' (base+j)) :
    decoded m base bits = decoded m' base bits ∧
    (Cube.SelectorRead.Valid m base bits count ↔ Cube.SelectorRead.Valid m' base bits count) := by
  have he : decoded m base bits = decoded m' base bits := by
    apply congrArg (VPVNP.RAMSerialization.wordBits _).symm
    exact funext fun j => by rw [h j.val j.isLt]
  exact ⟨he,by unfold Cube.SelectorRead.Valid; rw [he]; exact and_congr_left' (forall_congr' fun j =>
    forall_congr' fun hj => by rw [h j hj])⟩

/-- Read primary and secondary metadata; registers 30--34 are also the input
registers for the subsequent column-total computation. -/
def setup : Code := .block [
  readFrame 28 62 63 59, CubeLengths.field 29 2, CubeLengths.field 30 1, CubeLengths.field 31 3,
  CubeLengths.field 32 4, .binary .mul 33 28 28, CubeLengths.field 34 12,
  CubeLengths.field 20 10,CubeLengths.field 21 11,readFrame 22 62 63 63,.constant 62 5,
  .binary .add 22 22 62,readFrame 24 62 63 25,.constant 25 1,.binary .add 24 24 25,
  CubeLengths.field 62 9,.binary .add 24 24 62,.constant 23 0,.copy 41 20,.copy 42 32]

/-- Store the chosen coordinate, advance over its encoded bits, and install the
decoder's width and exclusive bound for the row fields. -/
def beginRows : Code := .block [.store 22 43,.binary .add 24 24 20,.copy 41 21,.binary .add 42 34 25]

/-- Decode the row and column symbol indices from the dense ordinal. -/
def classify : Code := .block [.binary .div 35 23 32,.binary .div 36 35 28,.binary .mod 37 35 28]

/-- A real upper field consumes exactly one width; a lower field only supplies zero. -/
def fieldValue : Code := .ifLt 37 36 (.constant 43 0) (.seq reader (.binary .add 24 24 21))

/-- Store the decoded value or padding zero and advance the dense ordinal. -/
def writeValue : Code := .block [.binary .add 27 30 23,.store 27 43,.binary .add 23 23 25]

/-- One dense table iteration. -/
def step : Code := .seq classify (.seq fieldValue writeValue)

/-- Full fixed instruction sequence for the compact header. -/
def decode : Code := .seq setup (.seq reader (.seq beginRows (.whileLt 23 29 step)))

/-- The public registers retained for column aggregation after the header scan. -/
structure Static (l : Layout) (reg : Reg → ℕ) : Prop where
  /-- Coordinate bit width. -/
  cw : reg 20 = l.cw
  /-- Entry bit width. -/
  rw : reg 21 = l.rw
  /-- Chosen coordinate cell in the secondary header. -/
  chosen : reg 22 = l.header+5
  /-- Unit increment. -/
  one : reg 25 = 1
  /-- Symbol alphabet size. -/
  d : reg 28 = l.d
  /-- Dense loop bound. -/
  count : reg 29 = l.entries
  /-- Row array base. -/
  dense : reg 30 = l.dense
  /-- Total array base. -/
  totals : reg 31 = l.totals
  /-- Direction count. -/
  a : reg 32 = l.a
  /-- Square symbol-row count. -/
  rows : reg 33 = l.d*l.d
  /-- Largest legal entry. -/
  cap : reg 34 = l.cap

/-- The exact registers and prefix memory reached by the traversal. -/
structure State (l : Layout) (old : ℕ → ℕ) (k : ℕ) (z : NatState) : Prop where
  /-- Fixed loop data. -/
  fixed : Static l z.reg
  /-- Current dense entry. -/
  cursor : z.reg 23 = k
  /-- Actual compact-stream pointer. -/
  compact : z.reg 24 = l.start k
  /-- Width of the active row word. -/
  bits : z.reg 41 = l.rw
  /-- Exclusive bound on the active word. -/
  bound : z.reg 42 = l.cap+1
  /-- Image after the first dense entries. -/
  memory : z.mem = l.image old k

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderDecodeStep.lean
section

/-! # Exact native upper-field and padding iterations of the public declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

private def core (j : Reg) : Prop := j=20 ∨ j=21 ∨ j=22 ∨ j=25 ∨ j=28 ∨ j=29 ∨
  j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34

private theorem staticKeep {l : Layout} {r t : Reg → ℕ} (old : Static l r)
    (keep : ∀ j, core j → t j = r j) : Static l t := by
  obtain ⟨a,b,c,d,e,f,g,h,i,k,p⟩ := old
  exact ⟨(keep 20 (by simp [core])).trans a,(keep 21 (by simp [core])).trans b,
    (keep 22 (by simp [core])).trans c,(keep 25 (by simp [core])).trans d,
    (keep 28 (by simp [core])).trans e,(keep 29 (by simp [core])).trans f,
    (keep 30 (by simp [core])).trans g,(keep 31 (by simp [core])).trans h,
    (keep 32 (by simp [core])).trans i,(keep 33 (by simp [core])).trans k,
    (keep 34 (by simp [core])).trans p⟩

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Registers ready to store the next dense value; the compact cursor already
points at the following actual field. -/
private structure WriteState (l : Layout) (old : ℕ → ℕ) (k : ℕ) (z : NatState) : Prop where
  fixed : Static l z.reg
  cursor : z.reg 23 = k
  compact : z.reg 24 = l.start (k+1)
  bits : z.reg 41 = l.rw
  bound : z.reg 42 = l.cap+1
  value : z.reg 43 = l.value old k
  memory : z.mem = l.image old k

private theorem classify_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m)) :
    BoundedRun pub mac classify s m classify.slots (fun z => State l old k z ∧
      z.reg 36 = k/l.a/l.d ∧ z.reg 37 = k/l.a%l.d) := by
  have hd : 0 < l.d := by
    by_contra! zero
    have eq : l.d = 0 := by omega
    simp [Layout.entries,eq] at hk
  have c : readings s 23 = k := hs.cursor
  have a : readings s 32 = l.a := hs.fixed.a
  have d : readings s 28 = l.d := hs.fixed.d
  have safe : classify.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [classify,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,
      a,d,hd,room.dimension]
  obtain ⟨es,t,r,cost,eq⟩ := classify.runReadOnly pub mac m s safe
  have keep (j : Reg) (ne : j ≠ 35 ∧ j ≠ 36 ∧ j ≠ 37) : readings t j = readings s j := by
    simpa [classify,Code.block,Code.evalNat,ne.1,ne.2.1,ne.2.2] using congrFun eq j
  have low (j : Reg) (h : core j) : readings t j = readings s j := by
    apply keep
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨es,t,m,r,cost,⟨staticKeep hs.fixed low,(keep 23 (by decide)).trans hs.cursor,
    (keep 24 (by decide)).trans hs.compact,(keep 41 (by decide)).trans hs.bits,
    (keep 42 (by decide)).trans hs.bound,hs.memory⟩,?_,?_⟩
  · simpa (config := {decide := true}) [classify,Code.block,Code.evalNat,addressOp,a,d,c,NatState.ofWords] using congrFun eq 36
  · simpa (config := {decide := true}) [classify,Code.block,Code.evalNat,addressOp,a,d,c,NatState.ofWords] using congrFun eq 37

private theorem write_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : WriteState l old k (.ofWords s m)) :
    BoundedRun pub mac writeValue s m writeValue.slots (State l old (k+1)) := by
  let z := NatState.ofWords s m
  have h23 : z.reg 23 = k := hs.cursor
  have h30 : z.reg 30 = l.dense := hs.fixed.dense
  have h25 : z.reg 25 = 1 := hs.fixed.one
  have a : l.dense+k < 2^w := by have := room.denseEnd; omega
  have i : k+1 < 2^w := by have := room.count; omega
  have safe : writeValue.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [writeValue,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,
      addressOpFits,h23,h25,h30,i,a]
  apply (writeValue.runFixed pub mac s m safe).mono le_rfl
  intro t ht
  rw [ht]
  change State l old (k+1) (writeValue.fixedEval (readings pub) z)
  have kept (j : Reg) (hj : j ≠ 23 ∧ j ≠ 27) : (writeValue.fixedEval (readings pub) z).reg j = z.reg j := by
    simp [writeValue,Code.block,Code.fixedEval,Code.evalNat,hj.1,hj.2]
  have low (j : Reg) (hj : core j) := kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h43 : z.reg 43 = l.value old k := hs.value
  have hm : z.mem = l.image old k := hs.memory
  refine ⟨staticKeep hs.fixed low,?_,(kept 24 (by decide)).trans hs.compact,
    (kept 41 (by decide)).trans hs.bits,(kept 42 (by decide)).trans hs.bound,?_⟩
  · simp (config := {decide := true}) [writeValue,Code.block,Code.fixedEval,Code.evalNat,addressOp,h23,h25]
  · simp (config := {decide := true}) [writeValue,Code.block,Code.fixedEval,Code.evalNat,addressOp,h23,h30,h43,hm,l.image_step]

private theorem branch {x y : Reg} {yes no : Code} {s : Bank w} {m : Memory w} {T : ℕ} {ok : Prop} {P : NatState → Prop}
    (checked : TestRun pub mac (if s x < s y then yes else no) s m T ok P) :
    TestRun pub mac (.ifLt x y yes no) s m (T+1) ok P := by
  refine ⟨fun good => ?_,?_⟩
  · obtain ⟨es,t,mt,r,cost,post⟩ := checked.complete good
    exact ⟨_,t,mt,.ifLt r,show 1+traceCost es ≤ T+1 by omega,post⟩
  · intro es t mt r
    cases r with
    | atom atomic _ _ => cases atomic
    | ifLt sub => exact checked.sound sub

/-- A uniform physical allowance for one dense entry. It bounds both a zero
write to a padding row and a genuine binary field read. -/
def entryCost (rw : ℕ) := classify.slots + (Cube.SelectorRead.init.slots+rw*(Cube.SelectorRead.step.slots+1)+
  1+(requireLt 43 42).slots+1+1) + writeValue.slots

private theorem choose_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m))
    (low : readings s 36 = k/l.a/l.d) (high : readings s 37 = k/l.a%l.d) :
    TestRun pub mac fieldValue s m
      (Cube.SelectorRead.init.slots+l.rw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots+1+1)
      (upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1)) (WriteState l old k) := by
  let readCost := Cube.SelectorRead.init.slots+l.rw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots
  have cond : s 37 < s 36 ↔ ¬upper l.d l.a k := by
    change readings s 37 < readings s 36 ↔ ¬_ ≤ _
    rw [high,low]; omega
  change TestRun pub mac (.ifLt 37 36 (.constant 43 0) (.seq reader (.binary .add 24 24 21))) s m
    (readCost+1+1) _ _
  apply branch
  by_cases h : upper l.d l.a k
  · rw [ite_eq_right (fun g => cond.mp g h)]
    have lo : l.source ≤ l.start k := by dsimp [Layout.start,fieldStart]; omega
    have finish : l.start k+l.rw ≤ l.start l.entries := by
      simpa only [l.start_succ k,ite_eq_left h] using l.start_mono (show k+1 ≤ l.entries from hk)
    have roomRead : l.start k+l.rw ≤ 2^w := finish.trans room.stream.le
    have hm : readings m = l.image old k := hs.memory
    have same (j : ℕ) (hj : j < l.rw) : readings m (l.start k+j) = old (l.start k+j) := by
      rw [hm]
      apply room.input old hk.le <;> omega
    have ⟨value,valid⟩ := decoded_congr (readings m) old (l.start k) l.rw (l.cap+1) same
    have rd := reader_run (pub := pub) (mac := mac) s m (l.start k) l.rw (l.cap+1)
      hs.compact hs.bits hs.bound room.small room.rowWidth roomRead
    have bump (t : Bank w) (mt : Memory w) (hr : (NatState.ofWords t mt).mem = readings m ∧
        (NatState.ofWords t mt).reg 43 = (decoded (readings m) (l.start k) l.rw).val ∧
        ∀ j, ¬Scratch j → (NatState.ofWords t mt).reg j = readings s j) :
        TestRun pub mac (.binary .add 24 24 21) t mt 1 True (WriteState l old k) := by
      have keep (j : Reg) (hj : ¬Scratch j) : readings t j = readings s j := hr.2.2 j hj
      have ht24 : readings t 24 = l.start k := (keep 24 (by simp [Scratch])).trans hs.compact
      have ht21 : readings t 21 = l.rw := (keep 21 (by simp [Scratch])).trans hs.fixed.rw
      let c := Code.binary .add 24 24 21
      have safe : c.safeReadOnly w (readings pub) (readings mt) (readings t) := by
        change readings t 24 + readings t 21 < 2^w; rw [ht24,ht21]; exact finish.trans_lt room.stream
      obtain ⟨es,u,r,cost,eq⟩ := c.runReadOnly pub mac mt t safe
      have untouched (j : Reg) (hj : j ≠ 24) : readings u j = readings t j := by simpa [c,Code.evalNat,hj] using congrFun eq j
      have stable (j : Reg) (hj : core j) : readings u j = readings s j := by
        rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact (untouched _ (by decide)).trans (keep _ (by simp [Scratch]))
      have hs43 : readings t 43 = (decoded old (l.start k) l.rw).val := hr.2.1.trans (congrArg Fin.val value)
      have run : BoundedRun pub mac c t mt 1 (WriteState l old k) := by
        refine ⟨es,u,mt,r,cost,staticKeep hs.fixed stable,
          (untouched 23 (by decide)).trans ((keep 23 (by simp [Scratch])).trans hs.cursor),?_,
          (untouched 41 (by decide)).trans ((keep 41 (by simp [Scratch])).trans hs.bits),
          (untouched 42 (by decide)).trans ((keep 42 (by simp [Scratch])).trans hs.bound),?_,hr.1.trans hm⟩
        · simpa [NatState.ofWords,c,Code.evalNat,addressOp,ht24,ht21,l.start_succ,h] using congrFun eq 24
        · simpa only [Layout.value,ite_eq_left h,NatState.ofWords] using (untouched 43 (by decide)).trans hs43
      exact run.asTest rfl
    apply (rd.seq bump).mono le_rfl ?_ (fun _ hp => hp)
    simp only [and_true,h,true_implies,valid]
  · rw [ite_eq_left (cond.mpr h)]
    let c := Code.constant 43 0
    obtain ⟨es,t,r,cost,eq⟩ := c.runReadOnly pub mac m s (show (0 : Word 8).val < 2^w from Nat.two_pow_pos _)
    have keep (j : Reg) (hj : j ≠ 43) : readings t j = readings s j := by simpa [c,Code.evalNat,hj] using congrFun eq j
    have core' (j : Reg) (hj : core j) : readings t j = readings s j := by
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact keep _ (by decide)
    have run : BoundedRun pub mac c s m 1 (WriteState l old k) := by
      refine ⟨es,t,m,r,cost,staticKeep hs.fixed core',(keep 23 (by decide)).trans hs.cursor,
        ?_,(keep 41 (by decide)).trans hs.bits,(keep 42 (by decide)).trans hs.bound,?_,hs.memory⟩
      · simpa only [l.start_succ k,ite_eq_right h,Nat.add_zero,NatState.ofWords] using (keep 24 (by decide)).trans hs.compact
      · simpa [c,Code.evalNat,Layout.value,h,NatState.ofWords] using congrFun eq 43
    exact (run.asTest rfl).mono (by omega) (by simp [h]) (fun _ hp => hp)

/-- Every returning dense iteration consumes exactly the prescribed input bits and
stores the prescribed value; malformed upper fields have no returning path. -/
theorem step_test (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m)) :
    TestRun pub mac step s m (entryCost l.rw)
      (upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1))
      (State l old (k+1)) := by
  have first := (classify_run (pub := pub) (mac := mac) l old k s m room hk hs).asTest (by decide)
  apply (first.seq fun t mt hp => (choose_run l old k t mt room hk hp.1 hp.2.1 hp.2.2).seq
    (fun u mu hz => (write_run l old k u mu room hk hz).asTest (by decide))).mono
  · simp [entryCost,Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderDecodeFrame.lean
section

/-! # Installing the compact decoder from the actual primary and secondary frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits

/-- Meaning of the static words read by the compact header program. The source
starts one word past the branch bit and the specified number of epoch bits. -/
structure AtFrame (l : Layout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Frame 63 supplies the secondary header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Frame 59 supplies the grouping alphabet. -/
  d : frameField pub mem 59 = l.d
  /-- Actual common-header bit location after the epoch words. -/
  source : frameField pub mem 25 + 1 + mem (l.header+9) = l.source
  /-- Static claimed table base. -/
  dense : mem (l.header+1) = l.dense
  /-- Static dense table length. -/
  entries : mem (l.header+2) = l.entries
  /-- Static totals table base. -/
  totals : mem (l.header+3) = l.totals
  /-- Direction count. -/
  dimension : mem (l.header+4) = l.a
  /-- Width of the coordinate field. -/
  cw : mem (l.header+10) = l.cw
  /-- Width of each subtotal field. -/
  rw : mem (l.header+11) = l.rw
  /-- Public cap of every subtotal. -/
  cap : mem (l.header+12) = l.cap

/-- State at the first coordinate bit, before any external header field is decoded. -/
structure Initial (l : Layout) (old : ℕ → ℕ) (z : NatState) : Prop where
  /-- All persistent dimensions and pointers are loaded from the physical frames. -/
  fixed : Static l z.reg
  /-- Initially no dense field is processed. -/
  cursor : z.reg 23 = 0
  /-- Source points at the first coordinate bit. -/
  source : z.reg 24 = l.source
  /-- The reader is set to the exact coordinate field width. -/
  width : z.reg 41 = l.cw
  /-- Coordinate limit is the physical direction count. -/
  bound : z.reg 42 = l.a
  /-- Setup reads only the physical memory. -/
  memory : z.mem = old

private theorem primarySafe {w : ℕ} (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (reg : Reg → ℕ)
    (h : p 0+f.val < 2^w) : (readFrame d 62 63 f).safeReadOnly w p m reg := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,h]
  omega

/-- Actual frame traversal leaves a fully initialized coordinate decoder and public
column-aggregation registers. The shared memory is retained byte for byte. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (frame : AtFrame l (readings pub) (readings m)) (room : Fits l w)
    (primary : readings pub 0 + 63 < 2^w) (header : l.header+12 < 2^w) :
    BoundedRun pub mac setup s m setup.slots (Initial l (readings m)) := by
  let p := readings pub
  let mem := readings m
  let reg := readings s
  have pr (d : Reg) (f : Word 8) (hf : f.val ≤ 63) (t : Reg → ℕ) :=
    primarySafe (w := w) d f p mem t (by change readings pub 0+_ < _; omega)
  have sec (d : Reg) (f : Word 8) (hf : f.val ≤ 12) (t : Reg → ℕ) :=
    CubeLengths.fieldSafe d f p mem t primary (by change frameField (readings pub) (readings m) 63+f.val < _
                                                  rw [frame.header]; omega)
  have p59 := pr 28 59 (by decide)
  have p63 := pr 22 63 (by decide)
  have p25 := pr 24 25 (by decide)
  have f2 := sec 29 2 (by decide)
  have f1 := sec 30 1 (by decide)
  have f3 := sec 31 3 (by decide)
  have f4 := sec 32 4 (by decide)
  have f12 := sec 34 12 (by decide)
  have f10 := sec 20 10 (by decide)
  have f11 := sec 21 11 (by decide)
  have f9 := sec 62 9 (by decide)
  obtain ⟨ptr,alphabet,source,dense,entries,totals,a,cw,rw,cap⟩ := frame
  change frameField p mem 63 = l.header at ptr
  change frameField p mem 59 = l.d at alphabet
  change frameField p mem 25 + 1 + mem (l.header+9) = l.source at source
  change mem (l.header+1) = l.dense at dense
  change mem (l.header+2) = l.entries at entries
  change mem (l.header+3) = l.totals at totals
  change mem (l.header+4) = l.a at a
  change mem (l.header+10) = l.cw at cw
  change mem (l.header+11) = l.rw at rw
  change mem (l.header+12) = l.cap at cap
  have lo : l.source ≤ l.start l.entries := by dsimp [Layout.start,fieldStart]; omega
  have sourceFit : l.source < 2^w := lo.trans_lt room.stream
  have start1 : frameField p mem 25 + 1 < 2^w := by omega
  have square : l.d*l.d < 2^w :=
    (Nat.le_mul_of_pos_right (l.d*l.d) room.dimension).trans_lt room.count
  have five : 5 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have head5 : l.header+5 < 2^w := room.coordinate
  have safe : setup.safeReadOnly w p mem reg := by
    simp (config := {decide := true}) [setup,Code.block,Code.safeReadOnly,p59,p63,p25,f2,f1,f3,f4,f12,f10,f11,f9,
      CubeLengths.fieldValue,readFrameFixed,Code.evalNat,addressOpFits,addressOp,alphabet,ptr,source,sourceFit,start1,square,five,one,head5]
  obtain ⟨es,t,r,cost,eq⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,m,r,cost,?_⟩
  change Initial l mem ⟨readings t,mem⟩
  rw [eq]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,rfl⟩ <;>
    simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readFrameFixed,CubeLengths.fieldValue,addressOp,
      ptr,alphabet,source,dense,entries,totals,a,cw,rw,cap,p,mem]

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderDecode.lean
section

/-! # The complete native common-header declaration decoder

The program reads the coordinate and the packed upper-triangular words, writes
the full claimed table, and computes the ordinary column sums in a separate
array. Its success predicate checks every source word in its actual bit range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem begin_run (l : Layout) (old : ℕ → ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hs : Initial l old (.ofWords s m))
    (rank : readings s 43 = (decoded old l.source l.cw).val) :
    BoundedRun pub mac beginRows s m beginRows.slots (State l old 0) := by
  let z := NatState.ofWords s m
  have v20 : z.reg 20 = l.cw := hs.fixed.cw
  have v21 : z.reg 21 = l.rw := hs.fixed.rw
  have v22 : z.reg 22 = l.header+5 := hs.fixed.chosen
  have v23 : z.reg 23 = 0 := hs.cursor
  have v24 : z.reg 24 = l.source := hs.source
  have v25 : z.reg 25 = 1 := hs.fixed.one
  have v34 : z.reg 34 = l.cap := hs.fixed.cap
  have v43 : z.reg 43 = (decoded old l.source l.cw).val := rank
  have hm : z.mem = old := hs.memory
  have end0 : l.source+l.cw = l.start 0 := by simp [Layout.start,fieldStart,fieldsBefore]
  have small : l.source+l.cw < 2^w := end0 ▸ (l.start_mono (Nat.zero_le _)).trans_lt room.stream
  have safe : beginRows.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [beginRows,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,v20,v24,v25,v34,small,room.bound]
  apply (beginRows.runFixed pub mac s m safe).mono le_rfl
  rintro t ht
  rw [ht]
  change State l old 0 (beginRows.fixedEval (readings pub) z)
  have keep (j : Reg) (hj : j ≠ 24 ∧ j ≠ 41 ∧ j ≠ 42) :
      (beginRows.fixedEval (readings pub) z).reg j = z.reg j := by
    simp [beginRows,Code.block,Code.fixedEval,Code.evalNat,hj.1,hj.2.1,hj.2.2]
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hs.fixed
  refine ⟨⟨(keep 20 (by decide)).trans a,(keep 21 (by decide)).trans b,(keep 22 (by decide)).trans c,
    (keep 25 (by decide)).trans d,(keep 28 (by decide)).trans e,(keep 29 (by decide)).trans f,
    (keep 30 (by decide)).trans g,(keep 31 (by decide)).trans h,(keep 32 (by decide)).trans i,
    (keep 33 (by decide)).trans j,(keep 34 (by decide)).trans k⟩,(keep 23 (by decide)).trans v23,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,addressOp,v24,v20,end0]
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,v21]
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,addressOp,v25,v34]
  · funext x
    by_cases hx : x = l.header+5 <;>
      simp [beginRows,Code.block,Code.fixedEval,Code.evalNat,Layout.image,v22,v43,hm,hx]

private theorem coordinate_run (l : Layout) (old : ℕ → ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hs : Initial l old (.ofWords s m)) :
    TestRun pub mac reader s m (Cube.SelectorRead.init.slots+l.cw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots)
      (Cube.SelectorRead.Valid old l.source l.cw l.a)
      (fun z => Initial l old z ∧ z.reg 43 = (decoded old l.source l.cw).val) := by
  have end0 : l.source+l.cw = l.start 0 := by simp [Layout.start,fieldStart,fieldsBefore]
  have fit := (end0 ▸ (l.start_mono (Nat.zero_le _)).trans room.stream.le : l.source+l.cw ≤ 2^w)
  have hm : readings m = old := hs.memory
  apply (reader_run (pub := pub) (mac := mac) s m l.source l.cw l.a hs.source hs.width hs.bound
    room.small room.coordWidth fit).mono le_rfl (by rw [hm]) ?_
  rintro z ⟨mem,rank,keep⟩
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hs.fixed
  refine ⟨⟨⟨(keep 20 (by simp [Scratch])).trans a,(keep 21 (by simp [Scratch])).trans b,
    (keep 22 (by simp [Scratch])).trans c,(keep 25 (by simp [Scratch])).trans d,(keep 28 (by simp [Scratch])).trans e,
    (keep 29 (by simp [Scratch])).trans f,(keep 30 (by simp [Scratch])).trans g,(keep 31 (by simp [Scratch])).trans h,
    (keep 32 (by simp [Scratch])).trans i,(keep 33 (by simp [Scratch])).trans j,(keep 34 (by simp [Scratch])).trans k⟩,
    (keep 23 (by simp [Scratch])).trans hs.cursor,(keep 24 (by simp [Scratch])).trans hs.source,
    (keep 41 (by simp [Scratch])).trans hs.width,(keep 42 (by simp [Scratch])).trans hs.bound,
    mem.trans hm⟩,hm ▸ rank⟩

/-- Cost of the coordinate reader and every entry in the rectangular scan. -/
def cost (l : Layout) := setup.slots + (Cube.SelectorRead.init.slots+l.cw*(Cube.SelectorRead.step.slots+1)+1+
  (requireLt 43 42).slots + (beginRows.slots + (l.entries*(entryCost l.rw+1)+1)))

/-- Exact native decoding of every compact field, including rejection of spare
binary codes. The declared table and coordinate are the only changed words. -/
theorem decode_run (l : Layout) (s : Bank w) (m : Memory w) (room : Fits l w)
    (frame : AtFrame l (readings pub) (readings m)) (primary : readings pub 0+63 < 2^w) (header : l.header+12 < 2^w) :
    TestRun pub mac decode s m (cost l) (Valid l (readings m)) (State l (readings m) l.entries) := by
  let old := readings m
  let first := (setup_run pub mac s m l frame room primary header).asTest (by decide)
  let good k := upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1)
  have loop (t : Bank w) (mt : Memory w) (hs : State l old 0 (.ofWords t mt)) :=
    test_counted_loop (pub := pub) (macros := mac) 23 29 step l.entries (fun _ => entryCost l.rw) good (State l old)
      (fun _ _ hz => ⟨hz.cursor,hz.fixed.count⟩)
      (fun k hk u mu hz => step_test l old k u mu room hk hz) 0 (Nat.zero_le _) t mt hs
  apply (first.seq fun t mt hz => (coordinate_run l old t mt room hz).seq fun u mu hp =>
    ((begin_run l old u mu room hp.1 hp.2).asTest (by decide)).seq loop).mono
  · simp [cost]
  · simp [Valid,good,old]
  · exact fun _ hp => hp

/-- Compact decoding followed by the genuine column-total materialization pass. -/
def program : Code := .seq decode HeaderTotals.program

/-- Complete output image of the decoded coordinate, dense claim, and derived totals. -/
def Layout.finalImage (l : Layout) (mem : ℕ → ℕ) :=
  HeaderTotals.image (l.image mem l.entries) l.dense l.totals l.a (l.d*l.d) l.a

/-- The whole decoder including totals returns exactly on valid compact words. It
computes every total in native word operations, bounded by the public cap. -/
theorem program_run (l : Layout) (s : Bank w) (m : Memory w) (room : Fits l w)
    (frame : AtFrame l (readings pub) (readings m)) (primary : readings pub 0+63 < 2^w) (header : l.header+12 < 2^w)
    (totalsRoom : l.totals+l.a ≤ 2^w) (different : l.dense+l.entries ≤ l.totals ∨ l.totals+l.a ≤ l.dense)
    (sumRoom : l.d*l.d*l.cap < 2^w) :
    TestRun pub mac program s m (cost l + HeaderTotals.cost l.a (l.d*l.d)) (Valid l (readings m))
      (fun z => z.mem = l.finalImage (readings m)) := by
  let old := readings m
  have dec := decode_run (pub := pub) (mac := mac) l s m room frame primary header
  have strengthened : TestRun pub mac decode s m (cost l) (Valid l old)
      (fun z => State l old l.entries z ∧ Valid l old) := by
    exact ⟨fun ok => (dec.complete ok).mono le_rfl (fun _ hp => ⟨hp,ok⟩),
      fun r => ⟨(dec.sound r).1,(dec.sound r).2,(dec.sound r).1⟩⟩
  apply (strengthened.seq (b := HeaderTotals.program) (cb := HeaderTotals.cost l.a (l.d*l.d))
    (ob := True) (Q := fun z => z.mem = l.finalImage old) ?_).mono le_rfl (by simp [old]) (fun _ hp => hp)
  rintro t mt ⟨hs,valid⟩
  have hm : readings mt = l.image old l.entries := hs.memory
  have bounded (j : ℕ) (hj : j < l.a) (k : ℕ) (hk : k < l.d*l.d) :
      readings mt (l.dense+k*l.a+j) ≤ l.cap := by
    have key : k*l.a+j < l.entries := by
      calc _ < (k+1)*l.a := by rw [Nat.add_mul]; omega
           _ ≤ _ := Nat.mul_le_mul_right _ hk
    rw [hm]
    have inside : l.dense ≤ l.dense+k*l.a+j ∧ l.dense+k*l.a+j < l.dense+l.entries := by omega
    simp only [Layout.image,ite_eq_left inside,show l.dense+k*l.a+j-l.dense = k*l.a+j by omega,Layout.value]
    split
    · exact Nat.le_of_lt_succ ((valid.2 _ key ‹_›).2)
    · exact Nat.zero_le _
  apply ((HeaderTotals.run pub mac t mt l.dense l.totals l.a (l.d*l.d) l.cap hs.fixed.dense hs.fixed.totals
    hs.fixed.a hs.fixed.rows (by have := room.small; omega) room.denseEnd totalsRoom different sumRoom bounded).asTest (by decide)).mono
    le_rfl Iff.rfl
  intro z hz
  simpa only [hm,Layout.finalImage] using hz

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedVertexEmit.lean
section

/-! # Validating and emitting one team-owned packet's vertex references

The callback reads the selected term from the packet bank, inserts the
group bit in every local vertex rank, writes three-word references, and
advances the output cursor by the exact number of words written.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Copy the persistent group, coordinate, dimension and output cursor to
the scratch inputs of the half-cube writer. -/
def moveShape : Code := .block [.copy 39 3,.copy 40 4,.copy 48 5,.copy 47 7]

/-- Advance the directory cursor by three words for each vertex just written. -/
def advanceDirectory : Code := .block [
  .constant 50 3, .binary .mul 50 50 46, .binary .add 7 7 50]

/-- Prepare and write the half-cube once its selector has passed validation. -/
def emitDecoded : Code := .seq moveShape (.seq prepareShape (.seq pass advanceDirectory))

/-- Full native callback for an owned packet, beginning with its actual bit prefix. -/
def emitPacket : Code := .seq SelectorRead.reader emitDecoded

/-- Tick allowance including selector validation, shape, all three stores per
vertex, and the final cursor advance. -/
def emitPacketCost (n width : ℕ) : ℕ :=
  SelectorRead.init.slots+width*(SelectorRead.step.slots+1)+1+(requireLt 43 42).slots +
    (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3)))

variable {w n d blocks : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem advance_run (s : Bank w) (m : Memory w) {out count : ℕ}
    (cursor : readings s 7 = out) (len : readings s 46 = count) (small : 3 < 2^w)
    (fit : out+3*count < 2^w) :
    BoundedRun pub macros advanceDirectory s m 3 (fun z => z.reg 7 = out+3*count ∧ z.mem = readings m) := by
  have prod : 3*count < 2^w := by omega
  have safe : advanceDirectory.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [advanceDirectory,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOp,addressOpFits,NatState.ofWords,small,len,cursor,prod,fit]
  apply (advanceDirectory.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  simp (config := {decide := true}) [advanceDirectory,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    NatState.ofWords,len,cursor]

private theorem decoded_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w) {bank out sel : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (term : readings s 43 = sel) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    BoundedRun pub macros emitDecoded s m
      (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3))) fun z =>
      z.reg 7 = out+3*2^n ∧
      z.mem = image out bank sel (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) := by
  have safe : moveShape.fixedSafe w (readings pub) (.ofWords s m) := by simp [moveShape,Code.block,Code.fixedSafe,Code.safeReadOnly]
  apply (moveShape.runFixed pub macros s m safe).seq
  intro u mu hu
  have hl (r : Reg) (hr : r.val < 39) : readings u r = readings s r := by
    exact (congrArg (fun z : NatState => z.reg r) hu).trans
      (moveShape.fixedEval_protected _ _ (by decide) _ hr)
  have data : readings u 39 = readings s 3 ∧ readings u 40 = readings s 4 ∧
      readings u 48 = readings s 5 ∧ readings u 47 = readings s 7 ∧
      readings u 43 = readings s 43 ∧ readings mu = readings m := by
    change (NatState.ofWords u mu).reg 39 = _ ∧ (NatState.ofWords u mu).reg 40 = _ ∧
      (NatState.ofWords u mu).reg 48 = _ ∧ (NatState.ofWords u mu).reg 47 = _ ∧
      (NatState.ofWords u mu).reg 43 = _ ∧ (NatState.ofWords u mu).mem = _
    rw [hu]
    simp (config := {decide := true}) [moveShape,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords]
  obtain ⟨g,c,e,o,tr,mem⟩ := data
  have cap : 2^n < 2^w := by omega
  have shape := prepareShape_run pub macros p i high u mu ((hl 15 (by decide)).trans upper)
    ((hl 25 (by decide)).trans ori) (g.trans group) (c.trans coord) (e.trans dim) cap (by omega)
  apply shape.seq
  rintro v mv ⟨scale,digit,count,hm,keep,output⟩
  have bank' : (v 24).val = bank := (keep 24 (by decide)).trans ((hl 24 (by decide)).trans base)
  have sel' : (v 43).val = sel := (keep 43 (by decide)).trans (tr.trans term)
  have out' : (v 47).val = out := output.trans (o.trans cursor)
  change readings mv = readings mu at hm
  have run := pass_run pub macros i (ownerBit i p.1.2 high) v mv scale digit count
    (by rw [out']; exact fit.le) indices small
  apply run.seq
  rintro t mt ⟨img,low⟩
  have pointer := (low 7 (by decide)).trans ((keep 7 (by decide)).trans ((hl 7 (by decide)).trans cursor))
  have length := (low 46 (by decide)).trans count
  apply (advance_run t mt pointer length small fit).mono le_rfl
  intro z hz
  rw [bank',sel',out',hm,mem] at img
  exact ⟨hz.1,hz.2.trans img⟩

/-- A genuine returning packet callback exists precisely for a valid selector
prefix. Its memory image records that exact selected term and every vertex
of the incident group, and its output cursor advances by `3 * 2^n`. -/
theorem emitPacket_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w) {bank out width count : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (bits : readings s 41 = width) (choices : readings s 42 = count)
    (word : width ≤ w) (input : bank+width ≤ 2^w) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros emitPacket s m (emitPacketCost n width)
      (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        (∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j) ∧
        z.reg 41 = width ∧ z.reg 42 = count := by
  let sel := (SelectorRead.decoded (readings m) bank width).val
  let Q (z : NatState) := z.reg 7 = out+3*2^n ∧ z.mem =
    image out bank sel (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n)
  have r := SelectorRead.reader_run (pub := pub) (mac := macros) s m bank width count base bits choices
    (by omega) word input
  have tail u mu (h : (NatState.ofWords u mu).mem = readings m ∧ readings u 43 = sel ∧
      ∀ j, ¬ SelectorRead.Scratch j → readings u j = readings s j) :
      TestRun pub macros emitDecoded u mu
        (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3))) True Q := by
    obtain ⟨mem,rank,keep⟩ := h
    apply ((decoded_run p i high u mu ((keep 15 (by unfold SelectorRead.Scratch; decide)).trans upper)
      ((keep 25 (by unfold SelectorRead.Scratch; decide)).trans ori) ((keep 3 (by unfold SelectorRead.Scratch; decide)).trans group)
      ((keep 4 (by unfold SelectorRead.Scratch; decide)).trans coord) ((keep 5 (by unfold SelectorRead.Scratch; decide)).trans dim)
      ((keep 24 (by unfold SelectorRead.Scratch; decide)).trans base) ((keep 7 (by unfold SelectorRead.Scratch; decide)).trans cursor)
      rank fit indices small).mono le_rfl ?_).asTest (by decide)
    rintro z ⟨hz,himg⟩
    exact ⟨hz,himg.trans (congrArg (fun mm => image out bank sel (2^i.val)
      (ownerBit i p.1.2 high).toNat mm (2^n)) mem)⟩
  have checked := (r.seq tail).mono (Nat.le_refl _)
    (show SelectorRead.Valid (readings m) bank width count ∧ True ↔ SelectorRead.Valid (readings m) bank width count by simp)
    (fun _ (hq : Q _) => hq)
  have preserved : ∀ j : Reg, (j.val < 24 ∧ j ≠ 7 ∨ j = 41 ∨ j = 42) →
      emitPacket.keeps j = true := by decide
  have post {es t mt} (run : Runs pub macros emitPacket s m es t mt) (hq : Q (.ofWords t mt)) :=
    And.intro hq.1 (And.intro hq.2 (And.intro (fun j hj hne =>
      congrArg Fin.val (run.keepsReg (preserved j (.inl ⟨hj,hne⟩)))) (And.intro
      ((congrArg Fin.val (run.keepsReg (preserved 41 (.inr (.inl rfl))))).trans bits)
      ((congrArg Fin.val (run.keepsReg (preserved 42 (.inr (.inr rfl))))).trans choices))))
  constructor
  · intro valid
    obtain ⟨es,t,mt,run,cap,hq⟩ := checked.complete valid
    exact ⟨es,t,mt,run,cap,post run hq⟩
  · intro es t mt run
    obtain ⟨valid,hq⟩ := checked.sound run
    exact ⟨valid,post run hq⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedVertexCallback.lean
section

/-! # Restoring static selector widths inside the owned packet scan

The persistent loop bank carries the selector width and range in registers
8 and 9. Two copies install them for the checked reader before the callback.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Copy the preserved selector dimensions to the selector reader's registers. -/
def selectorShape : Code := .seq (.copy 41 8) (.copy 42 9)

/-- Full owned-row callback with the static width and count restored. -/
def vertexCallback : Code := .seq selectorShape emitPacket

/-- Reading, validating and emitting the selected vertices costs two width
copies in addition to the selector-and-writer cost. The output bank starts at
the old cursor, and all persistent words other than the new cursor survive. -/
theorem vertexCallback_run {w n d blocks : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) (s : Bank w) (m : Memory w)
    {bank out width count : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (bits : readings s 8 = width) (choices : readings s 9 = count)
    (word : width ≤ w) (input : bank+width ≤ 2^w) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros vertexCallback s m (2+emitPacketCost n width)
      (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        ∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j := by
  have init := (selectorShape.runFixed pub macros s m ⟨trivial,trivial⟩).asTest (by decide)
  have tail u mu (h : NatState.ofWords u mu = selectorShape.fixedEval (readings pub) (.ofWords s m)) :
      TestRun pub macros emitPacket u mu (emitPacketCost n width)
        (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        ∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j := by
    have keep j (hj : j.val < 41) : readings u j = readings s j :=
      (congrArg (fun z : NatState => z.reg j) h).trans (selectorShape.fixedEval_protected _ _ (by decide) j hj)
    have data : (NatState.ofWords u mu).reg 41 = width ∧ (NatState.ofWords u mu).reg 42 = count ∧
        (NatState.ofWords u mu).mem = readings m := by
      rw [h]
      simp (config := {decide := true}) [selectorShape,Code.fixedEval,Code.evalNat,NatState.ofWords,bits,choices]
    have hm : readings mu = readings m := data.2.2
    have run := emitPacket_run (pub := pub) (macros := macros) p i high u mu ((keep 15 (by decide)).trans upper)
      ((keep 25 (by decide)).trans ori) ((keep 3 (by decide)).trans group)
      ((keep 4 (by decide)).trans coord) ((keep 5 (by decide)).trans dim)
      ((keep 24 (by decide)).trans base) ((keep 7 (by decide)).trans cursor)
      data.1 data.2.1 word input fit indices small
    apply run.mono le_rfl (by rw [hm])
    rintro z ⟨hz,img,stable,_,_⟩
    exact ⟨hz,hm ▸ img,fun j hj hne => (stable j hj hne).trans (keep j (by omega))⟩
  exact (init.seq tail).mono le_rfl (by simp) (fun _ h => h)

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedVertexFold.lean
section

/-! # The packed directory after each owned packet trial

A successful row trial appends exactly one half-cube at the current cursor.
Failed digit trials leave both the cursor and the directory alone. The
resulting initial segment preserves every word below the output bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- Bank address of the actual packet at its globally stable ordinal. -/
def bankAt (base stride : ℕ) (p : Packet n d blocks) := base + packetIndex p * stride

/-- Optional local trial, also defined past the end of the finite counter for
the natural prefix recursion. -/
def packetAtNat (i : Fin (n+1)) (pair : Symbols d) (k : ℕ) : Option (Packet n d blocks) :=
  if hk : k < packetTrials n d blocks then packetTrial i pair ⟨k,hk⟩ else none

/-- Append one packet using the original selector bank and the directory
memory accumulated from earlier packets. -/
def appendPacket (i : Fin (n+1)) (high : Bool) (base stride width : ℕ) (initial : ℕ → ℕ)
    (p : Packet n d blocks) (z : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) :=
  let bank := bankAt base stride p
  let selector := (SelectorRead.decoded initial bank width).val
  (z.1+3*2^n, image z.1 bank selector (2^i.val) (ownerBit i p.1.2 high).toNat z.2 (2^n))

/-- Cursor and physical shared memory after the first `k` local row trials. -/
def rowImage (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (out,initial)
  | k+1 =>
    let z := rowImage i pair high base stride width out initial k
    match packetAtNat (blocks := blocks) i pair k with
    | some p => appendPacket i high base stride width initial p z
    | none => z

/-- An owned row's cursor advances monotonically, and the input bank below
the output interval retains all its words. -/
theorem rowImage_frame (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    let z := rowImage (blocks := blocks) i pair high base stride width out initial k
    out ≤ z.1 ∧ ∀ addr < out, z.2 addr = initial addr := by
  induction k with
  | zero => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => exact ih
    | some p =>
      refine ⟨Nat.le_add_right_of_le ih.1, fun a ha => ?_⟩
      exact (image_outside _ _ _ _ _ _ _ a (.inl (ha.trans_le ih.1))).trans (ih.2 a ha)

/-- Addresses past the current append cursor retain the original word. -/
theorem rowImage_above (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    let z := rowImage (blocks := blocks) i pair high base stride width out initial k
    ∀ addr, z.1 ≤ addr → z.2 addr = initial addr := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => exact ih
    | some p =>
      intro a ha
      exact (image_outside _ _ _ _ _ _ _ a (.inr ha)).trans (ih a ((Nat.le_add_right ..).trans ha))

/-- Once a packet is selected its row order, orientation and global bank address
agree with the arithmetic callback inputs at that counter. -/
theorem selected_fields (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) :
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    packetAtNat i pair t.val = some p ∧ p.1.1 i = pair ∧
    p.1.2.toNat = t.val/blocks%2 ∧
    trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val = packetIndex p := by
  refine ⟨by simp [packetAtNat,packetTrial,t.isLt,h],(packetRowEquiv i pair ⟨t,h⟩).property,?_,
    trialPacketIndex_eq i pair ⟨t,h⟩⟩
  change (packetDigits n d blocks t).1.2.toNat = _
  rw [(packetDigits_values t).2.1]
  have hr := Nat.mod_lt (t.val / blocks) (by decide : 0 < 2)
  by_cases he : t.val/blocks%2 = 1
  · simp [he]
  · simp [he]; omega

/-- Selectors in any unchanged prefix have the same validity test and decoded rank. -/
theorem selector_read_congr {x y : ℕ → ℕ} {base width count : ℕ}
    (agree : ∀ j < width, x (base+j) = y (base+j)) :
    SelectorRead.decoded x base width = SelectorRead.decoded y base width ∧
    (SelectorRead.Valid x base width count ↔ SelectorRead.Valid y base width count) := by
  have val : SelectorRead.decoded x base width = SelectorRead.decoded y base width := by
    unfold SelectorRead.decoded
    apply congrArg
    funext j
    rw [agree j.val j.isLt]
  refine ⟨val,?_⟩
  unfold SelectorRead.Valid
  rw [val]
  exact and_congr_left' (forall_congr' fun j => imp_congr_right fun hj => by rw [agree j hj])

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedVertexCapacity.lean
section

/-! # Exact capacity of the owned vertex directory

The cursor charges only valid packet trials. At the end of the row the
number of charged packets is precisely the physical strict-pair count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Finset

variable {n d blocks : ℕ}

/-- Number of physically selected packets before a local counter. -/
def selectedPrefix (i : Fin (n+1)) (pair : Symbols d) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, (packetAtNat (blocks := blocks) i pair j).isSome.toNat

/-- The cursor reflects precisely the emitted triples at every intermediate trial. -/
theorem rowImage_cursor (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    (rowImage (blocks := blocks) i pair high base stride width out initial k).1 =
      out + selectedPrefix (blocks := blocks) i pair k * (3*2^n) := by
  induction k with
  | zero => simp [rowImage, selectedPrefix]
  | succ k ih =>
    rw [rowImage]
    have hs : selectedPrefix (blocks := blocks) i pair (k+1) =
        selectedPrefix (blocks := blocks) i pair k + (packetAtNat (blocks := blocks) i pair k).isSome.toNat :=
      sum_range_succ ..
    rw [hs]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => simpa using ih
    | some p => simp [appendPacket,ih,Nat.add_mul,Nat.add_assoc]

/-- The final number of selected packets equals the explicit physical row cardinality. -/
theorem selectedPrefix_end (i : Fin (n+1)) (pair : Symbols d) :
    selectedPrefix (blocks := blocks) i pair (packetTrials n d blocks) = 2*blocks*(d.choose 2)^n := by
  unfold selectedPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  have part (t : Fin (packetTrials n d blocks)) :
      (packetAtNat (blocks := blocks) i pair t.val).isSome.toNat = if packetTrialValid t then 1 else 0 := by
    by_cases h : packetTrialValid t <;> simp [packetAtNat,packetTrial,t.isLt,h]
  simp_rw [part]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype]
  exact (Fintype.card_congr (packetRowEquiv i pair)).trans (card_packets_row i pair)

/-- Any one selected packet and all earlier output records fit inside the
exact row-sized buffer. -/
theorem selectedPrefix_capacity (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) :
    selectedPrefix (blocks := blocks) i pair t.val + 1 ≤ 2*blocks*(d.choose 2)^n := by
  rw [← selectedPrefix_end i pair]
  have e : selectedPrefix (blocks := blocks) i pair (t.val+1) =
      selectedPrefix (blocks := blocks) i pair t.val + 1 := by
    unfold selectedPrefix
    rw [sum_range_succ, (selected_fields i pair t h).1]
    rfl
  rw [← e]
  apply sum_le_sum_of_subset_of_nonneg (range_mono t.isLt)
  exact fun _ _ _ => Nat.zero_le _

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderDecodeReadout.lean
section

/-! # Individual words returned by the native declaration decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open Cube.SelectorRead Finset

/-- A visited dense entry is exactly its decoded upper value or lower zero. -/
theorem Layout.imageEntry (l : Layout) (old : ℕ → ℕ) {k : ℕ} (hk : k < l.entries) :
    l.image old l.entries (l.dense+k) = l.value old k := by
  simp [Layout.image,hk]

/-- The compact decoder stores the precise coordinate word at the secondary
header's fifth offset. -/
theorem Layout.finalCoordinate (l : Layout) (old : ℕ → ℕ)
    (dense : l.header+5 < l.dense ∨ l.dense+l.entries ≤ l.header+5)
    (totals : l.header+5 < l.totals ∨ l.totals+l.a ≤ l.header+5) :
    l.finalImage old (l.header+5) = (decoded old l.source l.cw).val := by
  simp only [Layout.finalImage,HeaderTotals.image,Layout.image,
    ite_eq_right (show ¬(l.totals ≤ l.header+5 ∧ l.header+5 < l.totals+l.a) by omega),
    ite_eq_right (show ¬(l.dense ≤ l.header+5 ∧ l.header+5 < l.dense+l.entries) by omega),ite_true]

/-- The subsequent column pass preserves each decoded dense word. -/
theorem Layout.finalEntry (l : Layout) (old : ℕ → ℕ) {k : ℕ} (hk : k < l.entries)
    (separate : l.dense+l.entries ≤ l.totals ∨ l.totals+l.a ≤ l.dense) :
    l.finalImage old (l.dense+k) = l.value old k := by
  simp only [Layout.finalImage,HeaderTotals.image,
    ite_eq_right (show ¬(l.totals ≤ l.dense+k ∧ l.dense+k < l.totals+l.a) by omega),l.imageEntry old hk]

/-- Each public total is the exact natural sum of the dense decoded values in its column. -/
theorem Layout.finalTotal (l : Layout) (old : ℕ → ℕ) {j : ℕ} (hj : j < l.a) :
    l.finalImage old (l.totals+j) = ∑ k ∈ range (l.d*l.d), l.value old (k*l.a+j) := by
  simp only [Layout.finalImage,HeaderTotals.image,ite_eq_left (show l.totals ≤ l.totals+j ∧ l.totals+j < l.totals+l.a by omega),
    Nat.add_sub_cancel_left,HeaderTotals.sumAt]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [Nat.add_assoc]
  apply l.imageEntry
  calc k*l.a+j < (k+1)*l.a := by rw [Nat.add_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right l.a hk

/-- Every word outside the coordinate cell, dense claimed rows, and totals is
preserved, including the actual-row table in a disjoint allocation. -/
theorem Layout.finalOutside (l : Layout) (old : ℕ → ℕ) {x : ℕ} (coordinate : x ≠ l.header+5)
    (dense : x < l.dense ∨ l.dense+l.entries ≤ x) (totals : x < l.totals ∨ l.totals+l.a ≤ x) :
    l.finalImage old x = old x := by
  simp only [Layout.finalImage,HeaderTotals.image,Layout.image,
    ite_eq_right (show ¬(l.totals ≤ x ∧ x < l.totals+l.a) by omega),
    ite_eq_right (show ¬(l.dense ≤ x ∧ x < l.dense+l.entries) by omega),ite_eq_right coordinate]

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end
