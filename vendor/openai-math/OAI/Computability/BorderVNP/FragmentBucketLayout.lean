-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ModelExtension
import OAI.Computability.VPVNP.HCForward
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.TransmissionCost

-- OAI/Computability/BorderVNP/CrossingSplit.lean
section

/-!
# Balanced cut factorizations at the border

For each balanced subset of the parties, §4.3 uses two local tables coupled by one
rank index. Equation (4.3) puts the target in the Zariski closure of the *sums* of
these contractions. Selecting the set-multilinear coefficients is a polynomial map
on the degree component, so the balanced expansion of actual circuits passes to this
closure even when the tables themselves have no limits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Field K]

/-- The attainable coefficient arrays obtained by summing one contraction on each balanced
party cut. The rank wire is padded to the same `r` labels on every cut. -/
def balancedCutSums (I J K : Type*) [Fintype I] [DecidableEq I] [Field K]
    (r : ℕ) : Set ((I → J) → K) :=
  {A | ∃ F : (S : Finset I) → CutFactors S (Fin r) J K,
    ∀ a : I → J, A a = ∑ S : Finset I with
      Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I,
        (F S).matrix (fun i ↦ a i.val) (fun i ↦ a i.val)}

/-- Padded rank wires retain the specified rank bound on every flattening. -/
theorem mem_balancedCutSums_rank {r : ℕ} {A : (I → J) → K}
    (h : A ∈ balancedCutSums I J K r) :
    ∃ M : (S : Finset I) → Matrix (S → J) (↥(Sᶜ : Finset I) → J) K,
      (∀ a : I → J, A a = ∑ S : Finset I with
        Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I,
          M S (fun i ↦ a i.val) (fun i ↦ a i.val)) ∧ ∀ S, (M S).rank ≤ r := by
  obtain ⟨F, hF⟩ := h
  exact ⟨fun S => (F S).matrix, hF, fun S => by simpa using (F S).rank_le⟩

private noncomputable def pad {B : Type*} [Fintype B] (r : ℕ)
    {S : Finset I} (F : CutFactors S B J K) : CutFactors S (Fin r) J K :=
  ⟨.of fun x z => if hz : z.val < Fintype.card B then
      F.left x ((Fintype.equivFin B).symm ⟨z, hz⟩) else 0,
   .of fun z y => if hz : z.val < Fintype.card B then
      F.right ((Fintype.equivFin B).symm ⟨z, hz⟩) y else 0⟩

omit [Fintype J] in
private theorem pad_matrix {B : Type*} [Fintype B] {r : ℕ} (h : Fintype.card B ≤ r)
    {S : Finset I} (F : CutFactors S B J K) : (pad r F).matrix = F.matrix := by
  classical
  ext x y
  let e : B ↪ Fin r := (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb h)
  let f (i : Fin r) := (pad r F).left x i * (pad r F).right i y
  change ∑ i, f i = ∑ b, F.left x b * F.right b y
  calc
    ∑ i, f i = ∑ i ∈ Finset.univ.map e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hout : ¬ i.val < Fintype.card B := by
        intro hin
        apply hi
        apply Finset.mem_map.mpr
        refine ⟨(Fintype.equivFin B).symm ⟨i, hin⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        simp [e]
      simp [f, pad, hout]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro b _
      simp [f, e, pad, (Fintype.equivFin B b).isLt]

/-- Exact circuits contribute arrays of the factored form in (4.3). The number of graded
states gives the explicit common bound on all rank wires. -/
theorem circuit_mem_balancedCutSums {s r : ℕ} (c : Circuit K (I × J) s)
    (hI : 3 ≤ Fintype.card I)
    (hr : Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) ≤ r) :
    (fun a : I → J => c.polynomial.coeff (partyExponent Finset.univ a)) ∈
      balancedCutSums I J K r := by
  classical
  obtain ⟨F, hF, hzero⟩ := c.exists_balanced_cutFactors hI
  have h := (Circuit.card_balancedStates_le I J s).trans hr
  refine ⟨fun S => pad r (F S), fun a => ?_⟩
  simp_rw [pad_matrix h]
  rw [hF]
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro S hS hnot
  rw [hzero S (fun hbal => hnot (Finset.mem_filter.mpr ⟨hS, hbal⟩))]
  rfl

/-- Selecting the set-multilinear coefficients in a degree-component approximation gives
the closure of balanced, rank-bounded contractions, over the very same ambient field. -/
theorem geometricApprox_balancedCutSums {s r : ℕ} {p : MvPolynomial (I × J) K}
    (hI : 3 ≤ Fintype.card I)
    (h : geometricApprox (Fintype.card I) s p)
    (hr : Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) ≤ r) :
    (fun a : I → J => p.coeff (partyExponent Finset.univ a)) ∈
      imageClosure (balancedCutSums I J K r) := by
  classical
  let idx (a : I → J) : DegreeMonomial (I × J) (Fintype.card I) :=
    ⟨partyExponent Finset.univ a, by simp⟩
  have hmap := imageClosure_polynomial h (fun a => X (idx a))
  simp only [eval_X] at hmap
  apply imageClosure_mono _ hmap
  rintro A ⟨v, ⟨m, hm, c, rfl⟩, rfl⟩
  apply circuit_mem_balancedCutSums c hI
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) hr

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeCableHostScatter.lean
section

/-! # The per-bit host scatter of a packed crossing cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Cached descriptor of one cable at one owned endpoint and its bank layout. -/
structure BitFields where
  /-- Width of this cable. -/
  width : ℕ
  /-- Directed bin index. -/
  key : ℕ
  /-- First physical ordinal of this cable in its bin. -/
  start : ℕ
  /-- Zero for a singleton bin, nonzero for a packet bin. -/
  kind : ℕ
  /-- First packet number of this oriented bin. -/
  first : ℕ
  /-- Cube vertex at this endpoint. -/
  vertex : ℕ
  /-- Zero or one for the selected port at this vertex. -/
  side : ℕ
  /-- First destination bit of this cable's incident port. -/
  dest : ℕ
  /-- Base of the singleton banks. -/
  singletonBase : ℕ
  /-- Base of the packet banks. -/
  packetBase : ℕ
  /-- Number of blocks in each bin. -/
  blocks : ℕ
  /-- Number of bits in one block. -/
  bc : ℕ
  /-- Width of one packet bank. -/
  bankWidth : ℕ
  /-- Size of the selector prefix of one packet bank. -/
  selectorWidth : ℕ

/-- Decode the actual cached words of the native row-stage ABI. -/
def BitFields.read (r : Reg → ℕ) : BitFields :=
  ⟨r 15,r 16,r 17,r 18,r 19,r 20,r 21,r 22,r 12,r 24,r 25,r 26,r 27,r 28⟩

/-- The two physical banks use the ordinal within the entire directed bin. -/
def BitFields.source (f : BitFields) (j : ℕ) : ℕ :=
  let ord := f.start+j
  if f.kind = 0 then f.singletonBase + f.key*(f.blocks*f.bc) + ord
  else f.packetBase + (f.first + ord/f.bc)*f.bankWidth + f.selectorWidth +
    (2*f.vertex+f.side)*f.bc + ord%f.bc

/-- The cached row fields and the three arithmetic constants have been loaded. -/
def BitFields.Ready (f : BitFields) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ read z.reg = f

/-- Physical word bounds needed by one cable's bit traversal. -/
structure BitFields.Fits (f : BitFields) (w : ℕ) : Prop where
  /-- The last actual within-bin ordinal fits. -/
  ordinals : f.start+f.width ≤ 2^w
  /-- The contiguous destination range fits. -/
  destination : f.dest+f.width ≤ 2^w
  /-- The singleton bin stride fits when the singleton branch runs. -/
  stride : f.kind = 0 → f.blocks*f.bc < 2^w
  /-- Every divisor on an executed packet branch is nonzero. -/
  divisor : f.kind ≠ 0 → 0 < f.width → 0 < f.bc
  /-- Every packet-number computation fits. -/
  packet : ∀ j < f.width, f.kind ≠ 0 → f.first+(f.start+j)/f.bc < 2^w
  /-- The doubled vertex and port index fit. -/
  port : f.kind ≠ 0 → 0 < f.width → 2*f.vertex+f.side < 2^w
  /-- Each actual bit source address fits. -/
  source : ∀ j < f.width, f.source j < 2^w

/-- All row and configuration registers, including the outer cable cursor, survive. -/
def Kept (r t : Reg → ℕ) := ∀ i : Reg, i.val < 30 → i ≠ 23 → t i = r i

/-- Contents after exactly the first `k` bits have been copied. -/
def BitFields.image (f : BitFields) (before : ℕ → ℕ) (k a : ℕ) :=
  if f.dest ≤ a ∧ a < f.dest+k then before (f.source (a-f.dest)) else before a

/-- Computing one singleton bit address uses the full directed-bin capacity. -/
def singletonSource : Code := .block [.binary .mul 31 25 26,.binary .mul 31 16 31,
  .binary .add 31 12 31,.binary .add 31 31 30]

/-- Compute the packet number, the endpoint's port and its lane within the block. -/
def packetSource : Code := .block [.binary .div 31 30 26,.binary .add 31 19 31,
  .binary .mul 31 31 27,.binary .add 31 24 31,.binary .add 31 31 28,
  .binary .mul 32 2 20,.binary .add 32 32 21,.binary .mul 32 32 26,
  .binary .add 31 31 32,.binary .mod 32 30 26,.binary .add 31 31 32]

/-- Read one source bit and write it to its cable-relative port position. -/
def copyBit : Code := .block [.binary .add 30 17 23,.ifEq 18 0 singletonSource packetSource,
  .load 32 31,.binary .add 33 22 23,.store 33 32]

/-- Advance only the within-cable cursor after the source read and destination store. -/
def scatterStep : Code := copyBit.seq (.binary .add 23 23 1)

/-- Scatter all real bits of this owned cable; zero-width cables only pay setup and the guard. -/
def scatterBits : Code := .seq (.copy 23 0) (.whileLt 23 15 scatterStep)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeCableHostScatterRun.lean
section

/-! # Executing the singleton and packet host scatters in finite native words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem ready_of_kept {f : BitFields} {z t : NatState} (ready : f.Ready z)
    (keep : Kept z.reg t.reg) : f.Ready t := by
  refine ⟨(keep 0 (by decide) (by decide)).trans ready.1,
    (keep 1 (by decide) (by decide)).trans ready.2.1,
    (keep 2 (by decide) (by decide)).trans ready.2.2.1,?_⟩
  rw [← ready.2.2.2]
  simp only [BitFields.read]
  congr 1 <;> exact keep _ (by decide) (by decide)

private theorem image_succ (f : BitFields) (before : ℕ → ℕ) (j : ℕ) :
    Function.update (f.image before j) (f.dest+j) (before (f.source j)) = f.image before (j+1) := by
  funext a
  by_cases same : a = f.dest+j
  · subst a
    simp [BitFields.image]
  · rw [Function.update_of_ne same]
    by_cases h : f.dest ≤ a ∧ a < f.dest+j
    · simp [BitFields.image,h,show f.dest ≤ a ∧ a < f.dest+(j+1) by omega]
    · simp [BitFields.image,h,show ¬(f.dest ≤ a ∧ a < f.dest+(j+1)) by omega]

private theorem step_kept (pub : Arg → ℕ) (z : NatState) :
    Kept z.reg (scatterStep.fixedEval pub z).reg := by
  intro r hr ne
  change Function.update _ 23 _ r = _
  rw [Function.update_of_ne ne]
  exact copyBit.fixedEval_protected _ _ (by decide) _ hr

set_option maxHeartbeats 1200000 in
private theorem run_step {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (before : ℕ → ℕ)
    (separate : ∀ j < f.width, f.source j < f.dest ∨ f.dest+f.width ≤ f.source j)
    (j : ℕ) (hj : j < f.width) (s : Bank w) (m : Memory w)
    (ready : f.Ready (.ofWords s m)) (index : (s 23).val = j) (mem : readings m = f.image before j) :
    BoundedRun pub macros scatterStep s m scatterStep.slots (fun t =>
      Kept (readings s) t.reg ∧ t.reg 23 = j+1 ∧ t.mem = f.image before (j+1)) := by
  let z := NatState.ofWords s m
  obtain ⟨r0,r1,r2,fields⟩ := ready
  change z.reg 0 = 0 at r0
  change z.reg 1 = 1 at r1
  change z.reg 2 = 2 at r2
  change z.reg 23 = j at index
  change BitFields.read z.reg = f at fields
  have r12 := congrArg BitFields.singletonBase fields
  have r16 := congrArg BitFields.key fields
  have r17 := congrArg BitFields.start fields
  have r18 := congrArg BitFields.kind fields
  have r19 := congrArg BitFields.first fields
  have r20 := congrArg BitFields.vertex fields
  have r21 := congrArg BitFields.side fields
  have r22 := congrArg BitFields.dest fields
  have r24 := congrArg BitFields.packetBase fields
  have r25 := congrArg BitFields.blocks fields
  have r26 := congrArg BitFields.bc fields
  have r27 := congrArg BitFields.bankWidth fields
  have r28 := congrArg BitFields.selectorWidth fields
  dsimp only [BitFields.read] at r12 r16 r17 r18 r19 r20 r21 r22 r24 r25 r26 r27 r28
  have src := fit.source j hj
  have dest : f.dest+j < 2^w := by have := fit.destination; omega
  have ordinal : f.start+j < 2^w := by have := fit.ordinals; omega
  have inc : j+1 < 2^w := by
    have r15 := congrArg BitFields.width fields
    have bound := (s 15).isLt
    change (s 15).val = f.width at r15
    omega
  have safe : scatterStep.fixedSafe w (readings pub) z := by
    by_cases single : f.kind = 0
    · rw [BitFields.source,ite_eq_left single] at src
      have a : f.key*(f.blocks*f.bc) < 2^w := by omega
      have b : f.singletonBase+f.key*(f.blocks*f.bc) < 2^w := by omega
      simp (config := {decide := true}) [scatterStep,copyBit,singletonSource,Code.block,Code.fixedSafe,
        Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r1,r12,r16,r17,
        r18,r22,r25,r26,single,ordinal,fit.stride single,a,b,src,dest,inc]
    · rw [BitFields.source,ite_eq_right single] at src
      have bpos := fit.divisor single (Nat.zero_lt_of_lt hj)
      have packet := fit.packet j hj single
      have port := fit.port single (Nat.zero_lt_of_lt hj)
      have a : (f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have b : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have c : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth < 2^w := by omega
      have v : 2*f.vertex < 2^w := by omega
      have vs : (2*f.vertex+f.side)*f.bc < 2^w := by omega
      have s0 : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth+
        (2*f.vertex+f.side)*f.bc < 2^w := by omega
      simp (config := {decide := true}) [scatterStep,copyBit,packetSource,Code.block,Code.fixedSafe,
        Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r1,r2,r17,r18,r19,
        r20,r21,r22,r24,r26,r27,r28,single,ordinal,bpos,packet,port,a,b,c,v,vs,s0,src,dest,inc]
  apply (scatterStep.runFixed pub macros s m safe).mono le_rfl
  rintro t rfl
  refine ⟨step_kept _ _, ?_, ?_⟩
  · change (scatterStep.fixedEval (readings pub) z).reg 23 = _
    have k23 := copyBit.fixedEval_protected (readings pub) z (lo := 30) (by decide) 23 (by decide)
    have k1 := copyBit.fixedEval_protected (readings pub) z (lo := 30) (by decide) 1 (by decide)
    simp only [scatterStep,Code.fixedEval,Code.evalNat,addressOp,Function.update_self,k23,k1,index,r1]
  · have read : z.mem (f.source j) = before (f.source j) := by
      change readings m (f.source j) = _
      rw [mem,BitFields.image,ite_eq_right (by rcases separate j hj with hs|hs <;> omega)]
    have wrote : (scatterStep.fixedEval (readings pub) z).mem =
        Function.update z.mem (f.dest+j) (z.mem (f.source j)) := by
      by_cases single : f.kind = 0
      · simp (config := {decide := true}) [BitFields.source,scatterStep,copyBit,singletonSource,Code.block,
          Code.fixedEval,Code.evalNat,addressOp,index,r0,r12,r16,r17,r18,r22,r25,r26,single]
      · simp (config := {decide := true}) [BitFields.source,scatterStep,copyBit,packetSource,Code.block,
          Code.fixedEval,Code.evalNat,addressOp,index,r0,r2,r17,r18,r19,r20,r21,r22,r24,r26,r27,r28,single]
    change (scatterStep.fixedEval (readings pub) z).mem = _
    rw [wrote,read]
    change Function.update (readings m) _ _ = _
    rw [mem,image_succ]

/-- The actual finite-word scatter visits each bit once, retains all caller
registers except its inner cursor and scratch bank, and modifies only the
cable's contiguous port interval. Both branches read the original source bit. -/
theorem run_scatterBits {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w)
    (separate : ∀ j < f.width, f.source j < f.dest ∨ f.dest+f.width ≤ f.source j)
    (s : Bank w) (m : Memory w) (ready : f.Ready (.ofWords s m)) :
    BoundedRun pub macros scatterBits s m (2+f.width*(scatterStep.slots+1)) (fun z =>
      Kept (readings s) z.reg ∧ z.reg 23 = f.width ∧ z.mem = f.image (readings m) f.width) := by
  let P (j : ℕ) (z : NatState) := Kept (readings s) z.reg ∧ z.reg 23 = j ∧ z.mem = f.image (readings m) j
  have regs (j : ℕ) (z : NatState) (hz : P j z) : z.reg 23 = j ∧ z.reg 15 = f.width := by
    exact ⟨hz.2.1,(hz.1 15 (by decide) (by decide)).trans (congrArg BitFields.width ready.2.2.2)⟩
  have step (j : ℕ) (hj : j < f.width) (u : Bank w) (mu : Memory w) (hz : P j (.ofWords u mu)) :
      BoundedRun pub macros scatterStep u mu scatterStep.slots (P (j+1)) := by
    apply (run_step pub macros f fit (readings m) separate j hj u mu (ready_of_kept ready hz.1) hz.2.1 hz.2.2).mono le_rfl
    rintro z ⟨keep,rest⟩
    exact ⟨fun r hr ne => (keep r hr ne).trans (hz.1 r hr ne),rest⟩
  have init := (Code.copy 23 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 23 15 scatterStep) (t := (f.width-0)*(scatterStep.slots+1)+1) (Q := P f.width)
    (fun u mu hu => run_counted_loop pub macros 23 15 scatterStep f.width scatterStep.slots P regs step
      0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨fun r _ ne => Function.update_of_ne ne ..,ready.1,?_⟩
        funext a
        change readings m a = f.image (readings m) 0 a
        simp only [BitFields.image,Nat.add_zero,ite_eq_right (show ¬(f.dest ≤ a ∧ a < f.dest) by omega)]))
  exact run.mono (by change 1+((f.width-0)*(scatterStep.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega)
    (fun _ x => x)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingBits.lean
section

/-! # Physical verification of a directed bin's unused bits

The verifier uses the identical singleton and packet addressing instructions as
the actual host scatter. It checks both physical endpoint banks without writing
the memory and consumes time proportional to the inspected padding interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM HostScatter
open private requireEq_return from OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
open OAI.Computability.BorderVNP.Cube.HostScatter (ready_of_kept)

/-- Compute and load the bit at the within-bin ordinal start+cursor. -/
def readBit : Code := .block [.binary .add 30 17 23,.ifEq 18 0 singletonSource packetSource,.load 32 31]

/-- Reject exactly a nonzero loaded bit, and advance to the next slot on success. -/
def bitStep : Code := .seq readBit (.seq (requireEq 32 0) (.binary .add 23 23 1))

/-- Visit the entire cached interval of the actual physical singleton or packet bank. -/
def bits : Code := .seq (.copy 23 0) (.whileLt 23 15 bitStep)

private theorem checkedEq {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (x y : Reg) :
    TestRun pub macros (requireEq x y) s m (requireEq x y).slots (s x = s y) (· = NatState.ofWords s m) := by
  have run (eq : s x = s y) : BoundedRun pub macros (requireEq x y) s m (requireEq x y).slots (· = NatState.ofWords s m) := by
    have safe : (requireEq x y).fixedSafe w (readings pub) (.ofWords s m) := by
      simp [requireEq,Code.fixedSafe,NatState.ofWords,readings,eq,Code.safeReadOnly]
    refine ((requireEq x y).runFixed pub macros s m safe).mono le_rfl ?_
    intro z h
    simpa [requireEq,Code.fixedEval,Code.evalNat,NatState.ofWords,readings,eq] using h
  refine ⟨run,?_⟩
  intro es t mt h
  have eq := requireEq_return h
  exact ⟨eq,((run eq).asTest (by rfl)).sound h |>.2⟩

set_option maxHeartbeats 1200000 in
/-- The arithmetic in both genuine source-address branches fits the physical words
and loads the actual memory bit. Every cache register survives. -/
theorem run_readBit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (j : ℕ) (hj : j < f.width) (s : Bank w) (m : Memory w)
    (ready : f.Ready (.ofWords s m)) (index : (s 23).val = j) :
    BoundedRun pub macros readBit s m readBit.slots (fun z =>
      (∀ r : Reg, r.val < 30 → z.reg r = (s r).val) ∧ z.mem = readings m ∧ z.reg 32 = readings m (f.source j)) := by
  let z := NatState.ofWords s m
  change z.reg 23 = j at index
  obtain ⟨r0,r1,r2,fields⟩ := ready
  change z.reg 0 = 0 at r0
  change z.reg 2 = 2 at r2
  obtain ⟨r15,r16,r17,r18,r19,r20,r21,r22,r12,r24,r25,r26,r27,r28⟩ :=
    BitFields.mk.inj (show BitFields.read z.reg = f from fields)
  have src := fit.source j hj
  have ordinal : f.start+j < 2^w := by have := fit.ordinals; omega
  have safe : readBit.fixedSafe w (readings pub) z := by
    by_cases single : f.kind = 0
    · rw [BitFields.source,ite_eq_left single] at src
      have a : f.key*(f.blocks*f.bc) < 2^w := by omega
      have b : f.singletonBase+f.key*(f.blocks*f.bc) < 2^w := by omega
      simp (config := {decide := true}) [readBit,singletonSource,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r12,r16,r17,r18,r25,r26,single,
        ordinal,fit.stride single,a,b,src]
    · rw [BitFields.source,ite_eq_right single] at src
      have bpos := fit.divisor single (Nat.zero_lt_of_lt hj)
      have packet := fit.packet j hj single
      have port := fit.port single (Nat.zero_lt_of_lt hj)
      have a : (f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have b : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have c : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth < 2^w := by omega
      have v : 2*f.vertex < 2^w := by omega
      have vs : (2*f.vertex+f.side)*f.bc < 2^w := by omega
      have s0 : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth+(2*f.vertex+f.side)*f.bc < 2^w := by omega
      simp (config := {decide := true}) [readBit,packetSource,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r2,r17,r18,r19,r20,r21,r24,r26,r27,r28,
        single,ordinal,bpos,packet,port,a,b,c,v,vs,s0,src]
  refine (readBit.runFixed pub macros s m safe).mono le_rfl ?_
  rintro _ rfl
  refine ⟨fun r hr => readBit.fixedEval_protected (readings pub) z (by decide) r hr,?_⟩
  change (readBit.fixedEval (readings pub) z).mem = z.mem ∧
    (readBit.fixedEval (readings pub) z).reg 32 = z.mem (f.source j)
  by_cases single : f.kind = 0
  · simp (config := {decide := true}) [readBit,BitFields.source,singletonSource,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,index,r0,r12,r16,r17,r18,r25,r26,single]
  · simp (config := {decide := true}) [readBit,BitFields.source,packetSource,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,index,r0,r2,r17,r18,r19,r20,r21,r24,r26,r27,r28,single]

/-- Cost charged for one physical bit and its loop guard. -/
def bitCost := readBit.slots+(requireEq 32 0).slots+2

/-- The native padding scan is an exact test, including the empty interval. It
preserves the complete memory and the public cache and outer pair cursor. -/
theorem run_bits {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (s : Bank w) (m : Memory w) (ready : f.Ready (.ofWords s m)) :
    TestRun pub macros bits s m (2+f.width*bitCost) (∀ j < f.width, readings m (f.source j)=0)
      (fun z => Kept (readings s) z.reg ∧ z.mem=readings m) := by
  let I (j : ℕ) (z : NatState) := Kept (readings s) z.reg ∧ z.reg 23=j ∧ z.mem=readings m
  have regs (j : ℕ) (z : NatState) (hz : I j z) : z.reg 23=j ∧ z.reg 15=f.width := by
    exact ⟨hz.2.1,congrArg BitFields.width (ready_of_kept ready hz.1).2.2.2⟩
  have step (j : ℕ) (hj : j<f.width) (t : Bank w) (mt : Memory w) (h : I j (.ofWords t mt)) :
      TestRun pub macros bitStep t mt (readBit.slots+((requireEq 32 0).slots+1))
        (readings m (f.source j)=0) (I (j+1)) := by
    have rd := (run_readBit pub macros f fit j hj t mt (ready_of_kept ready h.1) h.2.1).asTest (by decide)
    refine (rd.seq (b := .seq (requireEq 32 0) (.binary .add 23 23 1))
      (ob := readings m (f.source j)=0 ∧ True) (cb := (requireEq 32 0).slots+1) ?_).mono le_rfl (by simp) (fun _ => id)
    intro t₁ m₁ rdout
    obtain ⟨kept,mem,bit⟩ := rdout
    have same (i : Reg) (hi : i.val<30) (hne : i ≠ 23) : (t₁ i).val=(s i).val := (kept i hi).trans (h.1 i hi hne)
    have zr : (t₁ 0).val = 0 := (same 0 (by decide) (by decide)).trans ready.1
    have one : (t₁ 1).val = 1 := (same 1 (by decide) (by decide)).trans ready.2.1
    have cur : (t₁ 23).val=j := (kept _ (by decide)).trans h.2.1
    have tested : t₁ 32=t₁ 0 ↔ readings m (f.source j)=0 := by
      rw [Fin.ext_iff]
      rw [show (t₁ 32).val = readings m (f.source j) from bit.trans (congrFun h.2.2 _),zr]
    have check := (checkedEq pub macros t₁ m₁ 32 0).mono le_rfl tested (fun _ => id)
    apply check.seq
    intro t₂ m₂ eq
    have same₂ := congrArg NatState.reg eq
    have mem₂ := congrArg NatState.mem eq
    have inc : j+1 < 2^w := by
      have cap := (s 15).isLt
      have wd : (s 15).val = f.width := congrArg BitFields.width ready.2.2.2
      omega
    have ix : (t₂ 23).val=j := (congrFun same₂ 23).trans cur
    have un : (t₂ 1).val=1 := (congrFun same₂ 1).trans one
    have safe : (Code.binary .add 23 23 1).fixedSafe w (readings pub) (.ofWords t₂ m₂) := by
      simpa [Code.fixedSafe,Code.safeReadOnly,NatState.ofWords,readings,addressOpFits,ix,un] using inc
    apply ((Code.binary .add 23 23 1).runFixed pub macros t₂ m₂ safe).asTest (by decide) |>.mono le_rfl Iff.rfl
    rintro z rfl
    refine ⟨?_,?_,mem₂.trans (mem.trans h.2.2)⟩
    · intro i hi hne
      change Function.update _ 23 _ i = _
      rw [Function.update_of_ne hne]
      exact (congrFun same₂ i).trans (same i hi hne)
    · simp only [Code.fixedEval,Code.evalNat,addressOp,Function.update_self,NatState.ofWords,readings,ix,un]
  have init := ((Code.copy 23 0).runFixed pub macros s m trivial).asTest (by decide)
  refine (init.seq (b := .whileLt 23 15 bitStep) (cb := (∑ _j ∈ Finset.Ico 0 f.width, bitCost)+1)
    (ob := ∀ j, 0 ≤ j → j < f.width → readings m (f.source j)=0) (Q := I f.width) ?_).mono ?_ (by simp) ?_
  · intro t mt eq
    apply (test_counted_loop 23 15 bitStep f.width (fun _ => readBit.slots+((requireEq 32 0).slots+1))
      (fun j => readings m (f.source j)=0) I regs step 0 (Nat.zero_le _) t mt ?_).mono ?_ Iff.rfl (fun _ => id)
    · rw [eq]; exact ⟨fun r _ h => Function.update_of_ne h ..,ready.1,rfl⟩
    · unfold bitCost
      rw [show readBit.slots+((requireEq 32 0).slots+1)+1 = readBit.slots+(requireEq 32 0).slots+2 by omega]
  · simp [Code.slots,Nat.add_comm]; omega
  · intro z hz; exact ⟨hz.1,hz.2.2⟩

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PrivatePlacementPass.lean
section

/-! # Native placement of private descriptions after supplied cell inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open VPVNP.BurstRAM

/-- Geometry and public dimensions read at the start of the placement pass. -/
structure Layout where
  /-- Start of the public frame. -/
  frame : ℕ
  /-- The two-word placement table for original sites. -/
  raw : ℕ
  /-- Number of original sites. -/
  entries : ℕ
  /-- Padded description width. -/
  desc : ℕ
  /-- Number of final cells. -/
  cells : ℕ
  /-- Number of physical cables. -/
  cables : ℕ
  /-- Base of the two incidence words per cable. -/
  incidence : ℕ
  /-- Reserved address capacity for the checked report tail following supplied words. -/
  gap : ℕ

/-- Supplied counts follow the two incidence entries of each physical cable. -/
def Layout.supplied (l : Layout) := l.incidence+2*l.cables

/-- Zero-initialized running counts immediately follow the supplied counts. -/
def Layout.scratch (l : Layout) := l.supplied+l.cells

/-- Original cell destination in the first word of a placement record. -/
def Layout.owner (l : Layout) (before : ℕ → ℕ) (i : ℕ) := before (l.raw+2*i)

/-- Total private description width in earlier records assigned to cell `c`. -/
def prefixCounts (owner : ℕ → ℕ) (desc i c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if owner j = c then desc else 0

/-- Read public configuration, calculate the two count-array pointers, and clear the row index. -/
def setup : Code := .block [
  .constant 1 1, .constant 2 2, readFrame 3 62 63 64, readFrame 4 62 63 66,
  readFrame 5 62 63 69, readFrame 6 62 63 87, readFrame 7 62 63 11,
  readFrame 8 62 63 7, .binary .mul 8 2 8, .binary .add 6 6 8,
  .binary .add 7 6 7, readFrame 9 62 63 92, .constant 8 8, .binary .add 9 9 8,
  .load 9 9, .constant 10 0]

/-- Read the original cell, write its new private slot, and add one description
width to that cell's running count. -/
def step : Code := .block [
  .binary .mul 11 2 10, .binary .add 11 3 11, .load 12 11, .binary .add 11 11 1,
  .binary .add 13 6 12, .load 14 13, .binary .add 15 7 12, .load 16 15,
  .binary .add 17 14 9, .binary .add 17 17 16, .store 11 17, .binary .add 16 16 5, .store 15 16,
  .binary .add 10 10 1]

/-- The pass traverses the original sites exactly once. -/
def program : Code := .seq setup (.whileLt 10 4 step)

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PrivatePlacementImage.lean
section

/-! # Running counts and output slots in the private placement pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

/-- Concrete frame words needed to initialize the placement registers. -/
structure Layout.Fields (l : Layout) (before : ℕ → ℕ) : Prop where
  /-- Placement pointer, number of original sites, and description width. -/
  raw : before (l.frame+64) = l.raw ∧ before (l.frame+66) = l.entries ∧ before (l.frame+69) = l.desc
  /-- Incidence pointer, cell count, and cable count. -/
  geometry : before (l.frame+87) = l.incidence ∧ before (l.frame+11) = l.cells ∧ before (l.frame+7) = l.cables
  /-- The task-control subdirectory stores the reserved tail capacity at offset eight. -/
  gap : before (before (l.frame+92)+8) = l.gap

/-- Word fit and separation of the three addressed arrays. -/
structure Layout.Fits (l : Layout) (w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- Frame fields fit their physical addresses. -/
  frame : l.frame+92 < 2^w
  /-- The tail-capacity word in the secondary control directory is addressable. -/
  control : before (l.frame+92)+8 < 2^w
  /-- The initialized scratch pointer fits even when its array is empty. -/
  base : l.scratch < 2^w
  /-- Both count arrays fit, including the last scratch cell. -/
  counts : l.scratch+l.cells ≤ 2^w
  /-- Every two-word raw placement record is addressable. -/
  raw : l.raw+2*l.entries ≤ 2^w
  /-- Placements are outside both consecutive count arrays. -/
  apart : l.scratch+l.cells ≤ l.raw ∨ l.raw+2*l.entries ≤ l.supplied
  /-- Each genuine record names a final cell. -/
  owners : ∀ i < l.entries, l.owner before i < l.cells
  /-- The two values stored for this record are representable machine words. -/
  values : ∀ i < l.entries, let c := l.owner before i
    let n := prefixCounts (l.owner before) l.desc i c
    before (l.supplied+c)+l.gap+n < 2^w ∧ n+l.desc < 2^w

/-- Exact partial output, running count for every cell, and every untouched word. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Every counter is the total width of the already visited descriptions for that cell. -/
  counters : ∀ c < l.cells, mem (l.scratch+c) = prefixCounts (l.owner before) l.desc i c
  /-- Completed slots follow the supplied inputs and the reserved report-tail capacity for each cell. -/
  slots : ∀ j < i, let c := l.owner before j
    mem (l.raw+2*j+1) = before (l.supplied+c)+l.gap+prefixCounts (l.owner before) l.desc j c
  /-- The entire complement of the counters and populated slot words is preserved. -/
  outside : ∀ x, (∀ j < i, x ≠ l.raw+2*j+1) → (x < l.scratch ∨ l.scratch+l.cells ≤ x) → mem x = before x

private theorem apart (l : Layout) {w : ℕ} {before : ℕ → ℕ} (fit : l.Fits w before)
    {x : ℕ} (lo : l.raw ≤ x) (hi : x < l.raw+2*l.entries) :
    x < l.supplied ∨ l.scratch+l.cells ≤ x := by rcases fit.apart with h|h <;> omega

/-- The first word of each record retains its original destination cell. -/
theorem Layout.Image.owner_eq {l : Layout} {before mem : ℕ → ℕ} {i j w : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hj : j < l.entries) :
    mem (l.raw+2*j) = l.owner before j := by
  apply image.outside _ (fun k _ => by omega)
  have := apart l fit (x := l.raw+2*j) (by omega) (by omega)
  dsimp only [Layout.scratch] at *
  omega

/-- The supplied-count array survives all writes by the placement pass. -/
theorem Layout.Image.supplied_eq {l : Layout} {before mem : ℕ → ℕ} {i w c : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hi : i ≤ l.entries) (hc : c < l.cells) :
    mem (l.supplied+c) = before (l.supplied+c) := by
  apply image.outside
  · intro j hj
    have := apart l fit (x := l.raw+2*j+1) (by omega) (by omega)
    dsimp only [Layout.scratch] at *
    omega
  · left; dsimp only [Layout.scratch]; omega

private theorem prefix_next (owner : ℕ → ℕ) (desc i c : ℕ) :
    prefixCounts owner desc (i+1) c = prefixCounts owner desc i c + if owner i=c then desc else 0 :=
  Finset.sum_range_succ ..

/-- The two stores extend the exact placement image by one original site. -/
theorem Layout.Image.step {l : Layout} {before mem : ℕ → ℕ} {i w : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hi : i < l.entries) :
    let c := l.owner before i
    let n := prefixCounts (l.owner before) l.desc i c
    l.Image before (i+1) (Function.update (Function.update mem (l.raw+2*i+1)
      (before (l.supplied+c)+l.gap+n)) (l.scratch+c) (n+l.desc)) := by
  intro c n
  have hc : c < l.cells := fit.owners i hi
  have sep {j b : ℕ} (hj : j < l.entries) (hb : b < l.cells) : l.raw+2*j+1 ≠ l.scratch+b := by
    have := apart l fit (x := l.raw+2*j+1) (by omega) (by omega)
    dsimp only [Layout.scratch] at *
    omega
  constructor
  · intro b hb
    rw [prefix_next]
    by_cases eq : c=b
    · subst b
      rw [Function.update_self,ite_eq_left (show l.owner before i = c from rfl)]
    · rw [ite_eq_right eq,Nat.add_zero,Function.update_of_ne (by omega : l.scratch+b ≠ l.scratch+c),
        Function.update_of_ne (sep hi hb).symm,image.counters b hb]
      exact (Nat.add_zero _).symm
  · intro j hj
    rw [Function.update_of_ne (sep (by omega : j < l.entries) hc)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · rw [Function.update_of_ne (by omega : l.raw+2*j+1 ≠ l.raw+2*i+1)]
      exact image.slots j hj
    · exact Function.update_self ..
  · intro x notSlot notCounter
    rw [Function.update_of_ne (by omega : x ≠ l.scratch+c),Function.update_of_ne (notSlot i i.lt_succ_self)]
    exact image.outside x (fun j hj => notSlot j (hj.trans i.lt_succ_self)) notCounter

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeDirectedInterval.lean
section

/-! # Directed label-pair intervals in the physical cable directory

The three words in each processed cable row are its source cell, destination
cell and width. A live row adds its width to the directed pair of its cell
labels, even when the two labels coincide. A cable internal to one cell has
already been absorbed, and receives a dummy ordinal of zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Addresses of the processed geometry, chosen cell labels and the two public output arrays. -/
structure Layout where
  /-- The address of the shared frame. -/
  frame : ℕ
  /-- Base of the three-word processed cable rows. -/
  cables : ℕ
  /-- Number of processed cable rows. -/
  count : ℕ
  /-- Base of the per-cell label array. -/
  labels : ℕ
  /-- Number of product-alphabet labels. -/
  alphabet : ℕ
  /-- Base of the directed square width table. -/
  widths : ℕ
  /-- Base of the cable-order interval start table. -/
  ordinals : ℕ

/-- The three processed columns and their label codes are read directly from the caller's RAM. -/
def Layout.src (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i)

/-- Destination cell number in the processed cable row. -/
def Layout.dst (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+1)

/-- Public width of the processed cable. -/
def Layout.width (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+2)

/-- Row-major directed pair address; the orientation is the cable's public source order. -/
def Layout.key (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  m (l.labels+l.src m i)*l.alphabet + m (l.labels+l.dst m i)

/-- Total width of the live cables in one directed bin up to a given row. -/
def Layout.prefix (l : Layout) (m : ℕ → ℕ) (j k : ℕ) :=
  ∑ i ∈ Finset.range j, if l.src m i ≠ l.dst m i ∧ l.key m i = k then l.width m i else 0

/-- The stored ordinal is the prefix width of the cable's ordered pair, for a live cable. -/
def Layout.ordinal (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  if l.src m i = l.dst m i then 0 else l.prefix m i (l.key m i)

/-- Configuration words read by the native setup. -/
def Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop :=
  m (l.frame+6) = l.cables ∧ m (l.frame+7) = l.count ∧ m (l.frame+48) = l.labels ∧
    m (l.frame+56) = l.alphabet ∧ m (l.frame+57) = l.widths ∧ m (l.frame+58) = l.ordinals

/-- Register values reserved throughout the native scan. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => l.cables | 4 => l.count
  | 5 => l.labels | 6 => l.alphabet | 7 => l.widths | 8 => l.ordinals | 9 => l.alphabet^2 | _ => 0

/-- Ready configuration with all cable and scratch pointers loaded. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop := ∀ j : Reg, j.val ≤ 9 → z.reg j = l.regValue j.val

/-- A scratch-only instruction block retains the persistent setup registers. -/
theorem Layout.Ready.fixed {l : Layout} {z : NatState} (h : l.Ready z)
    {c : Code} (hc : c.protects 10 = true) (pub : Arg → ℕ) : l.Ready (c.fixedEval pub z) :=
  fun j hj => (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- Input addresses, scratch allocations, and total directed widths fit the native word. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Frame pointer addition and its largest field offset fit. -/
  frameFit : l.frame+58 < 2^w
  /-- Cable scanning counter fits. -/
  countFit : l.count < 2^w
  /-- Clearing the square table uses a word-sized limit. -/
  squareFit : l.alphabet^2 < 2^w
  /-- Each three-word cable interval is addressable. -/
  cableFit : l.cables + 3*l.count ≤ 2^w
  /-- Every label read is addressable and contains an in-range product-alphabet code. -/
  labelsFit : ∀ i < l.count, ∀ c ∈ [l.src m i, l.dst m i], l.labels+c < 2^w ∧ m (l.labels+c) < l.alphabet
  /-- Width output interval fits. -/
  widthsFit : l.widths + l.alphabet^2 ≤ 2^w
  /-- Ordinal output interval fits. -/
  ordinalsFit : l.ordinals+l.count ≤ 2^w
  /-- The two output intervals are disjoint. -/
  disjoint : ∀ k < l.alphabet^2, ∀ i < l.count, l.widths+k ≠ l.ordinals+i
  /-- Every processed row and label lookup avoids both output intervals. -/
  input : ∀ i < l.count, ∀ a ∈ [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,
    l.labels+l.src m i,l.labels+l.dst m i],
    (¬(l.widths ≤ a ∧ a < l.widths+l.alphabet^2)) ∧ (¬(l.ordinals ≤ a ∧ a < l.ordinals+l.count))
  /-- Cumulative bin widths do not overflow in the selected word size. -/
  volume : ∀ i ≤ l.count, ∀ k, l.prefix m i k < 2^w

/-- An exact prefix image of both output arrays, retaining all other memory. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (j : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Width after the first `j` descriptors. -/
  widths : ∀ k < l.alphabet^2, mem (l.widths+k) = l.prefix before j k
  /-- Ordinal of each completed descriptor. -/
  ordinals : ∀ i < j, mem (l.ordinals+i) = l.ordinal before i
  /-- Contents away from both output arrays. -/
  outside : ∀ x, ¬(l.widths ≤ x ∧ x < l.widths+l.alphabet^2) →
    ¬(l.ordinals ≤ x ∧ x < l.ordinals+l.count) → mem x = before x

/-- The directed ordered-pair index lies inside its square, even for matching labels. -/
theorem Layout.key_lt {l : Layout} {w : ℕ} {m : ℕ → ℕ} (h : l.Fits w m) {i : ℕ} (hi : i < l.count) :
    l.key m i < l.alphabet^2 := by
  have hs := (h.labelsFit i hi (l.src m i) (by simp)).2
  have hd := (h.labelsFit i hi (l.dst m i) (by simp)).2
  calc
    _ < (m (l.labels+l.src m i)+1)*l.alphabet := by dsimp [Layout.key]; rw [Nat.add_mul,one_mul]; omega
    _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans_eq (pow_two l.alphabet).symm

/-- Saving the start and advancing a bin count only for a live crossing. -/
def Layout.store (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  if l.src before i = l.dst before i then Function.update mem (l.ordinals+i) 0 else
    let a := l.widths+l.key before i
    Function.update (Function.update mem (l.ordinals+i) (mem a)) a (mem a+l.width before i)

/-- Prefix and ordinal identities are preserved by both genuine native stores. -/
theorem Layout.Image.store {l : Layout} {w j : ℕ} {before mem : ℕ → ℕ} (h : l.Image before j mem)
    (fit : l.Fits w before) (hj : j < l.count) : l.Image before (j+1) (l.store before mem j) := by
  have hkey := l.key_lt fit hj
  constructor
  · intro k hk
    have sep := fit.disjoint k hk j hj
    by_cases hc : l.src before j = l.dst before j
    · simp [Layout.store,hc, Function.update_of_ne sep, h.widths k hk, Layout.prefix, Finset.sum_range_succ]
    · by_cases he : k = l.key before j
      · subst k
        simp [Layout.store,hc,h.widths _ hkey,Layout.prefix,Finset.sum_range_succ]
      · have ha : l.widths+k ≠ l.widths+l.key before j := by omega
        simp [Layout.store,hc,Function.update_of_ne ha,Function.update_of_ne sep,
          h.widths k hk,Layout.prefix,Finset.sum_range_succ,Ne.symm he]
  · intro i hi
    have sep := (fit.disjoint _ hkey i (by omega)).symm
    by_cases eq : i = j
    · subst i
      by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,Layout.ordinal,hc,Function.update_of_ne sep,h.widths _ hkey]
    · have ha : l.ordinals+i ≠ l.ordinals+j := by omega
      have hv := h.ordinals i (by omega)
      by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,hc,Function.update_of_ne sep,Function.update_of_ne ha,hv]
  · intro x hx hy
    have hxo : x ≠ l.ordinals+j := by intro he; apply hy; omega
    have hxw : x ≠ l.widths+l.key before j := by intro he; apply hx; omega
    by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,hc,Function.update_of_ne hxo,
      Function.update_of_ne hxw,h.outside x hx hy]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeDirectedIntervalInit.lean
section

/-! # Native initialization of the directed cable interval scan

The public setup loads the six pointers and sizes from the frame. A counted loop
clears the entire square table, including equal-label pairs. It makes no writes
to cable ordinals. Their entries are assigned when the scan reaches the cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load the geometry and scratch configuration, then compute the square table length. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 3,
  readFrame 3 62 63 6, readFrame 4 62 63 7, readFrame 5 62 63 48,
  readFrame 6 62 63 56, readFrame 7 62 63 57, readFrame 8 62 63 58,
  .binary .mul 9 6 6]

private theorem read_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState) :
    (readFrame d 62 63 f).fixedEval pub s = ⟨Function.update
      (Function.update (Function.update s.reg 63 f.val) 62 (pub 0+f.val)) d
        (s.mem (pub 0+f.val)), s.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

private theorem read_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub s := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedSafe, Code.fixedEval,
    Code.safeReadOnly, Code.evalNat, addressOpFits, hf]
  omega

/-- Execute the fixed configuration code from any incoming register bank. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  obtain ⟨h3,h4,h5,h6,h7,h8⟩ := fields
  have hs : l.alphabet*l.alphabet < 2^w := by simpa only [pow_two] using fit.squareFit
  have ha := fit.frameFit
  have hf' : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 58) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    read_safe d f _ _ _ (by rw [hf']; omega)
  apply (Code.runFixed setup pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · intro j hj
      rcases j with ⟨j,hj'⟩
      change j ≤ 9 at hj
      interval_cases j <;>
        simp (config := { decide := true }) [setup, Code.block, read_eval, Code.fixedEval, Code.evalNat,
          addressOp, NatState.ofWords, hf', h3,h4,h5,h6,h7,h8, Layout.regValue, pow_two]
    · simp (config := { decide := true }) [setup, Code.block, read_eval, Code.fixedEval, Code.evalNat,
        NatState.ofWords]
  · simp (config := { decide := true }) [setup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, read_eval, NatState.ofWords, hf', h6, hs,
      fs _ _ _ (by decide : (6 : Word 8).val ≤ 58), fs _ _ _ (by decide : (7 : Word 8).val ≤ 58),
      fs _ _ _ (by decide : (48 : Word 8).val ≤ 58), fs _ _ _ (by decide : (56 : Word 8).val ≤ 58),
      fs _ _ _ (by decide : (57 : Word 8).val ≤ 58), fs _ _ _ (by decide : (58 : Word 8).val ≤ 58)]
    constructor
    · rintro rfl
      simp at ha
    · omega

/-- Clear one directed label-pair entry on each loop iteration. -/
def clear : Code := .block [
  .copy 13 0, .whileLt 13 9 (.block [.binary .add 14 7 13, .store 14 0, .binary .add 13 13 1])]

private theorem zero_succ (base n : ℕ) (mem : ℕ → ℕ) :
    Function.update (zeroPrefix base n mem) (base+n) 0 = zeroPrefix base (n+1) mem := by
  funext a
  by_cases h : a = base+n
  · simp [h,zeroPrefix]
  · rw [Function.update_of_ne h]
    have he : (base ≤ a ∧ a < base+n) ↔ (base ≤ a ∧ a < base+(n+1)) := by omega
    simp only [zeroPrefix, he]

/-- After clearing, all directed widths are zero and the other addresses have their incoming words. -/
theorem run_clear {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m))
    (widthsFit : l.widths+l.alphabet^2 ≤ 2^w) (squareFit : l.alphabet^2 < 2^w) :
    BoundedRun pub macros clear s m (4*l.alphabet^2+2)
      (fun z => l.Ready z ∧ z.mem = zeroPrefix l.widths (l.alphabet^2) (readings m)) := by
  let b := Code.block [.binary .add 14 7 13, .store 14 0, .binary .add 13 13 1]
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ z.mem = zeroPrefix l.widths i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 9 = l.alphabet^2 :=
    ⟨h.2.1, h.1 9 (by decide)⟩
  have step (i : ℕ) (hi : i < l.alphabet^2) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1 0 (by decide)
    have h1 : z.reg 1 = 1 := h.1 1 (by decide)
    have h7 : z.reg 7 = l.widths := h.1 7 (by decide)
    have h13 : z.reg 13 = i := h.2.1
    have fit : l.widths+i < 2^w := by omega
    have inc : i+1 < 2^w := by omega
    have hs : b.fixedSafe w (readings pub) z := by
      simp (config := { decide := true }) [b, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.safeReadOnly, Code.evalNat, addressOpFits, h1,h7,h13,fit,inc]
    apply (b.runFixed pub macros u mu hs).mono (by decide)
    rintro y rfl
    refine ⟨Layout.Ready.fixed h.1 (c := b) (by decide) _, ?_, ?_⟩
    · change (b.fixedEval (readings pub) z).reg 13 = i+1
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h13,h1]
    · change (b.fixedEval (readings pub) z).mem = _
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h7,h13,h0]
      rw [show z.mem = _ from h.2.2, zero_succ]
  have start := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := start.seq (b := .whileLt 13 9 b) (t := (l.alphabet^2-0)*(3+1)+1) (Q := P (l.alphabet^2))
    (fun u mu hu => run_counted_loop pub macros 13 9 b (l.alphabet^2) 3 P regs step 0 (Nat.zero_le _) u mu (by
      rw [hu]
      refine ⟨Layout.Ready.fixed ready (c := .copy 13 0) (by decide) _, ?_, ?_⟩
      · simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]
      · funext a
        simp [zeroPrefix, Code.fixedEval, NatState.ofWords]))
  exact run.mono (by change 1+(l.alphabet^2-0)*(3+1)+1 ≤ _; omega) fun _ h => ⟨h.1,h.2.2⟩

/-- Load the geometry configuration and initialize its pair-width scratch array. -/
def init : Code := .seq setup clear

/-- Full native initialization, with the instruction budget uniform in the incoming bank and memory. -/
theorem run_init {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros init s m (setup.slots+(4*l.alphabet^2+2))
      (fun z => l.Ready z ∧ z.mem = zeroPrefix l.widths (l.alphabet^2) (readings m)) := by
  apply (run_setup pub macros s m l fit hf fields).seq
  intro u mu hu
  exact (run_clear pub macros l u mu hu.1 fit.widthsFit fit.squareFit).mono le_rfl
    fun z hz => ⟨hz.1, by rw [hz.2, show readings mu = readings m from hu.2]⟩

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeDirectedIntervalKernel.lean
section

/-! # Native per-cable instruction block for the public cube-packet interval pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Read the two processed cells and their width. Preserve direction, and add the
whole live cable to its ordered-label counter with one native store per result. -/
def cableStep : Code := .block [
  .binary .mul 14 2 13, .binary .add 14 3 14, .load 15 14,
  .binary .add 14 14 1, .load 16 14, .binary .add 14 14 1, .load 17 14,
  .binary .add 18 8 13,
  .ifEq 15 16 (.store 18 0) (.block [
    .binary .add 19 5 15, .load 19 19, .binary .add 20 5 16, .load 20 20,
    .binary .mul 19 19 6, .binary .add 19 19 20, .binary .add 19 7 19,
    .load 20 19, .store 18 20, .binary .add 20 20 17, .store 19 20]),
  .binary .add 13 13 1]

set_option maxHeartbeats 2000000 in
/-- The fixed native instruction block reads this cable's real row and label words,
stores its correct ordered-bin ordinal, and retains every other completed interval. -/
theorem run_cableStep {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (image : l.Image before i (readings m)) :
    BoundedRun pub macros cableStep s m cableStep.slots (fun z =>
      l.Ready z ∧ z.reg 13 = i+1 ∧ l.Image before (i+1) z.mem) := by
  let z := NatState.ofWords s m
  have r0 : z.reg 0 = 0 := ready 0 (by decide)
  have r1 : z.reg 1 = 1 := ready 1 (by decide)
  have r2 : z.reg 2 = 3 := ready 2 (by decide)
  have r3 : z.reg 3 = l.cables := ready 3 (by decide)
  have r5 : z.reg 5 = l.labels := ready 5 (by decide)
  have r6 : z.reg 6 = l.alphabet := ready 6 (by decide)
  have r7 : z.reg 7 = l.widths := ready 7 (by decide)
  have r8 : z.reg 8 = l.ordinals := ready 8 (by decide)
  have r13 : z.reg 13 = i := idx
  have same (a : ℕ) (ha : a ∈ [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,
      l.labels+l.src before i,l.labels+l.dst before i]) : z.mem a = before a :=
    image.outside _ (fit.input i hi a ha).1 (fit.input i hi a ha).2
  have e0 : z.mem (l.cables+3*i) = l.src before i := same _ (by simp)
  have e1 : z.mem (l.cables+3*i+1) = l.dst before i := same _ (by simp)
  have e2 : z.mem (l.cables+3*i+1+1) = l.width before i := same (l.cables+3*i+2) (by simp)
  have ls : z.mem (l.labels+l.src before i) = before (l.labels+l.src before i) := same _ (by simp)
  have ld : z.mem (l.labels+l.dst before i) = before (l.labels+l.dst before i) := same _ (by simp)
  have key := l.key_lt fit hi
  have width := image.widths _ key
  change z.mem (l.widths+l.key before i) = l.prefix before i (l.key before i) at width
  have keyEq : before (l.labels+l.src before i)*l.alphabet+before (l.labels+l.dst before i) = l.key before i := rfl
  have a0 : 3*i < 2^w := by have := fit.cableFit; omega
  have a1 : l.cables+3*i < 2^w := by have := fit.cableFit; omega
  have a2 : l.cables+3*i+1 < 2^w := by have := fit.cableFit; omega
  have a3 : l.cables+3*i+1+1 < 2^w := by have := fit.cableFit; omega
  have ao : l.ordinals+i < 2^w := by have := fit.ordinalsFit; omega
  have ai : i+1 < 2^w := by have := fit.countFit; omega
  have asrc := (fit.labelsFit i hi (l.src before i) (by simp)).1
  have adst := (fit.labelsFit i hi (l.dst before i) (by simp)).1
  have ak : l.key before i < 2^w := key.trans fit.squareFit
  have am : before (l.labels+l.src before i)*l.alphabet < 2^w := by omega
  have aw : l.widths+l.key before i < 2^w := by have := fit.widthsFit; omega
  have updateFits (hc : l.src before i ≠ l.dst before i) :
      z.mem (l.widths+l.key before i)+l.width before i < 2^w := by
    rw [width]
    simpa [Layout.prefix,Finset.sum_range_succ,hc] using fit.volume (i+1) hi (l.key before i)
  have safe : cableStep.fixedSafe w (readings pub) z := by
    by_cases eq : l.src before i = l.dst before i
    · simp (config := {decide := true}) [cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r0,r1,r2,r3,r8,r13,e0,e1,e2,
        eq,a0,a1,a2,a3,ai,ao]
    · simp (config := {decide := true}) [cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,e2,ls,ld,
        keyEq,eq,a0,a1,a2,a3,ai,ao,asrc,adst,ak,am,aw,updateFits eq]
  apply (cableStep.runFixed pub macros s m safe).mono le_rfl
  rintro t rfl
  refine ⟨ready.fixed (c := cableStep) (by decide) _,?_,?_⟩
  · change (cableStep.fixedEval (readings pub) z).reg 13 = i+1
    by_cases eq : l.src before i = l.dst before i <;>
      simp (config := {decide := true}) [cableStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        r0,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,eq]
  have wrote : (cableStep.fixedEval (readings pub) z).mem = l.store before z.mem i := by
    by_cases eq : l.src before i = l.dst before i <;>
      simp (config := {decide := true}) [cableStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        r0,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,e2,ls,ld,keyEq,eq,Layout.store]
  rw [wrote]
  exact image.store fit hi

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeDirectedIntervalPass.lean
section

/-! # Native scan of all processed cable descriptors in their public row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Scan only cable rows, independently of their widths. -/
def cablePass : Code := .block [.copy 13 0,.whileLt 13 4 cableStep]

/-- The native pass consumes one fixed block per input descriptor and leaves the
entire directed width and ordinal image in RAM. It accepts empty directories. -/
theorem run_cablePass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (image : l.Image before 0 (readings m)) :
    BoundedRun pub macros cablePass s m (2+l.count*(cableStep.slots+1))
      (fun z => l.Ready z ∧ l.Image before l.count z.mem) := by
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ l.Image before i z.mem
  have regs (i : ℕ) (z : NatState) (hz : P i z) : z.reg 13 = i ∧ z.reg 4 = l.count :=
    ⟨hz.2.1,hz.1 4 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (s : Bank w) (m : Memory w) (hz : P i (.ofWords s m)) :
      BoundedRun pub macros cableStep s m cableStep.slots (P (i+1)) :=
    run_cableStep pub macros l before fit hi s m hz.1 hz.2.1 hz.2.2
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 4 cableStep) (t := (l.count-0)*(cableStep.slots+1)+1) (Q := P l.count)
    (fun u mu hu => run_counted_loop pub macros 13 4 cableStep l.count cableStep.slots P regs step
      0 (Nat.zero_le _) u mu (by
        rw [hu]
        exact ⟨ready.fixed (c := .copy 13 0) (by decide) _,ready 0 (by decide),image⟩))
  exact run.mono (by change 1+((l.count-0)*(cableStep.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega) fun _ h => ⟨h.1,h.2.2⟩

/-- The cleared square array is the image of the empty prefix, with arbitrary previous memory. -/
theorem cleared_image (l : Layout) (before : ℕ → ℕ) :
    l.Image before 0 (zeroPrefix l.widths (l.alphabet^2) before) := by
  constructor
  · intro k hk
    simp [zeroPrefix,Layout.prefix,hk]
  · intro i hi
    omega
  · intro x hx _
    simp [zeroPrefix,hx]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeDirectedIntervalPrepare.lean
section

/-! # Setting up and running the directed interval pass on the real public frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Complete native program for the ordered-pair intervals at the beginning of Section 8.2. -/
def prepare : Code := .seq init cablePass

/-- Exact postcondition and a linear cost in the square label array and number of
cable descriptors. The cost is independent of the sum of the cable widths. -/
theorem run_prepare {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros prepare s m (setup.slots + (4*l.alphabet^2+2) + (2+l.count*(cableStep.slots+1)))
      (fun z => l.Ready z ∧ l.Image (readings m) l.count z.mem) := by
  apply (run_init pub macros l s m fit hf fields).seq
  intro u mu hu
  exact run_cablePass pub macros l (readings m) fit u mu hu.1 (by rw [show readings mu = _ from hu.2]; exact cleared_image l _)

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeHostScatterLayout.lean
section

/-! # Actual public pointers for restoring each cell's external cable inputs

The directed-bin prefix and the canonical pair metadata determine the source.
The supplied two-sided physical slot directory determines the destination.
A team touches a bit only at a crossing endpoint of a cell that it owns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Physical bases and sizes of the inputs to the final host-cable scatter. -/
structure Layout where
  /-- Common public frame. -/
  frame : ℕ
  /-- Three-word cable directory. -/
  cables : ℕ
  /-- Number of cable rows. -/
  count : ℕ
  /-- Per-cell chosen label. -/
  labels : ℕ
  /-- Number of product-alphabet labels. -/
  alphabet : ℕ
  /-- Within-bin starting ordinal per cable. -/
  ordinals : ℕ
  /-- Two words per cell, its owner and external bit-bank base. -/
  cells : ℕ
  /-- Two relative external offsets per cable, in source/destination order. -/
  relative : ℕ
  /-- Kind, first packet and antipodal vertex number per ordered label pair. -/
  pairs : ℕ
  /-- Base of the padded singleton bit array. -/
  singles : ℕ
  /-- Base of the packet bit banks. -/
  packets : ℕ
  /-- Number of blocks per directed pair. -/
  blocks : ℕ
  /-- Fixed block width. -/
  bc : ℕ
  /-- Uniform packet bank width. -/
  bankWidth : ℕ
  /-- Number of selector bits before the demand-end slots. -/
  selectorWidth : ℕ
  /-- Executing physical team. -/
  team : ℕ

/-- Persistent native registers occupied by the public configuration. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => l.cables | 5 => l.count | 6 => l.labels
  | 7 => l.alphabet | 8 => l.ordinals | 9 => l.cells | 10 => l.relative | 11 => l.pairs | 12 => l.singles
  | 24 => l.packets | 25 => l.blocks | 26 => l.bc | 27 => l.bankWidth | 28 => l.selectorWidth | 29 => l.team
  | _ => 0

/-- Configuration words already loaded from the public frame. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, (j.val ≤ 12 ∨ 24 ≤ j.val ∧ j.val ≤ 29) → z.reg j = l.regValue j.val

/-- Endpoint cell in the real cable directory. -/
def Layout.cell (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) := m (l.cables+3*i+side.toNat)

/-- Width of the real cable. -/
def Layout.width (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+2)

/-- The directed ordered-label key read from the two chosen labels. -/
def Layout.key (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  m (l.labels+l.cell m i false)*l.alphabet+m (l.labels+l.cell m i true)

/-- The corresponding endpoint's physical owner. -/
def Layout.owner (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) := m (l.cells+2*l.cell m i side)

/-- Test before entering the bit loop, retaining arbitrary padding rows and internal cell cables. -/
def Layout.Owned (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : Prop :=
  l.width m i ≠ 0 ∧ l.cell m i false ≠ l.cell m i true ∧ l.owner m i side = l.team

instance (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : Decidable (l.Owned m i side) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The absolute start of this cable's exterior interval in its endpoint's cell. -/
def Layout.dest (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  m (l.cells+2*l.cell m i side+1) + m (l.relative+2*i+side.toNat)

/-- Read the appropriate singleton slot or packet's antipodal demand end, using the
within-pair ordinal, packet block division and the two public endpoint orientations. -/
def Layout.source (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) (j : ℕ) :=
  let k := l.key m i
  let a := l.pairs+3*k
  let ord := m (l.ordinals+i)+j
  if m a = 0 then l.singles + k*(l.blocks*l.bc) + ord else
    l.packets+(m (a+1)+ord/l.bc)*l.bankWidth+l.selectorWidth+
      (2*m (a+2)+side.toNat)*l.bc+ord%l.bc

/-- Header and metadata reads needed before the bit loop. -/
def Layout.rowReads (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : List ℕ :=
  let c := l.cell m i side
  let a := l.pairs+3*l.key m i
  [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,l.cells+2*c,l.cells+2*c+1,
   l.relative+2*i+side.toNat,l.labels+l.cell m i false,l.labels+l.cell m i true,
   l.ordinals+i,a,a+1,a+2]

/-- Input metadata and source-bit addresses whose initial values are retained throughout the pass. -/
def Layout.Input (l : Layout) (m : ℕ → ℕ) (a : ℕ) : Prop :=
  ∃ i < l.count, ∃ side : Bool, a ∈ l.rowReads m i side ∨
    (l.Owned m i side ∧ ∃ j < l.width m i, a = l.source m i side j)

/-- Memory agrees with the input on all future directory and bit-source reads. -/
def Layout.Frozen (l : Layout) (before mem : ℕ → ℕ) : Prop :=
  ∀ a, l.Input before a → mem a = before a

/-- One endpoint pass copies only its actual contiguous interval. -/
def Layout.copyEnd (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (a : ℕ) :=
  if l.Owned before i side ∧ l.dest before i side ≤ a ∧ a < l.dest before i side+l.width before i
  then before (l.source before i side (a-l.dest before i side)) else mem a

/-- Entire memory after scanning the first `i` cables and visiting both endpoints. -/
def Layout.prefix (l : Layout) (before : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => before
  | i+1 => l.copyEnd before (l.copyEnd before (l.prefix before i) i false) i true

/-- Count of physical bit copies at an endpoint, including zero copies for nonowned or internal cables. -/
def Layout.bits (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  if l.Owned m i side then l.width m i else 0

/-- Total bit work is the incident width of crossing endpoints assigned to this team. -/
def Layout.incident (l : Layout) (m : ℕ → ℕ) :=
  ∑ i ∈ Finset.range l.count, (l.bits m i false + l.bits m i true)

/-- Finite word and separation conditions for the native cable pass. The source bits
and dynamic metadata avoid the written external interval of every owned endpoint. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Positive block and packet width allow the native division and products. -/
  positive : 0 < l.bc ∧ 0 < l.bankWidth
  /-- The loop's terminal counter fits. -/
  countFit : l.count < 2^w
  /-- The three-word directory fits. -/
  directory : l.cables+3*l.count ≤ 2^w
  /-- The selected owner's table is readable even for nonowned live endpoints. -/
  ownerFit : ∀ i < l.count, ∀ side, l.width m i ≠ 0 → l.cell m i false ≠ l.cell m i true →
    l.cells+2*l.cell m i side < 2^w
  /-- Metadata reads of owned endpoints fit. -/
  rowFit : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ a ∈ l.rowReads m i side, a < 2^w
  /-- Absolute source address of every copied bit fits. -/
  sourceFit : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ j < l.width m i, l.source m i side j < 2^w
  /-- Padded bin stride and the starting-ordinal counter fit even at zero key. -/
  stride : l.blocks*l.bc < 2^w
  /-- Starting ordinal plus the occupied width stays in the padded interval. -/
  ordFit : ∀ i < l.count, ∀ side, l.Owned m i side → m (l.ordinals+i)+l.width m i ≤ l.blocks*l.bc
  /-- Each written interval is addressable. -/
  destFit : ∀ i < l.count, ∀ side, l.Owned m i side → l.dest m i side+l.width m i ≤ 2^w
  /-- All metadata and source bits lie outside every actual write interval. -/
  disjoint : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ a, l.Input m a →
    a < l.dest m i side ∨ l.dest m i side+l.width m i ≤ a

/-- One copied destination interval preserves every immutable metadata and source word. -/
theorem Layout.Frozen.copyEnd {l : Layout} {w i : ℕ} {before mem : ℕ → ℕ} (h : l.Frozen before mem)
    (fit : l.Fits w before) (hi : i < l.count) (side : Bool) : l.Frozen before (l.copyEnd before mem i side) := by
  intro a ha
  by_cases ho : l.Owned before i side
  · have hx := fit.disjoint i hi side ho a ha
    simp only [Layout.copyEnd,ho,true_and]
    rw [ite_eq_right (by omega)]
    exact h a ha
  · simp only [Layout.copyEnd,ho,false_and,ite_false]
    exact h a ha

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentBucketLayout.lean
section

/-! # Physical arrays of the per-cell sparse input interval directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA

/-- Bases of the source quadruples, two-word cell headers, output triples and
one writable cursor per cell. All counts are in words or records as indicated. -/
structure Layout where
  /-- Base address of the four-word input records, each carrying a cell index and three payload words. -/
  quads : ℕ
  /-- Number of input records to distribute among the cells. -/
  rows : ℕ
  /-- Number of cell buckets in the directory. -/
  cells : ℕ
  /-- Base address of the two-word headers holding each cell’s start and record count. -/
  pairs : ℕ
  /-- Base address of the three-word payload records after stable grouping by cell. -/
  triples : ℕ
  /-- Base address of the writable cursor for each cell during the distribution pass. -/
  cursors : ℕ

/-- Half-open disjoint address ranges, allowing either physical order. -/
def apart (a width b size : ℕ) : Prop := a+width ≤ b ∨ b+size ≤ a

/-- Exact allocated extents, including the zero-row and zero-cell cases. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  literals : 4 < 2^w
  rowCount : l.rows < 2^w
  cellCount : l.cells < 2^w
  quadEnd : l.quads+4*l.rows ≤ 2^w
  pairEnd : l.pairs+2*l.cells ≤ 2^w
  tripleEnd : l.triples+3*l.rows ≤ 2^w
  cursorEnd : l.cursors+l.cells ≤ 2^w
  qp : apart l.quads (4*l.rows) l.pairs (2*l.cells)
  qt : apart l.quads (4*l.rows) l.triples (3*l.rows)
  qc : apart l.quads (4*l.rows) l.cursors l.cells
  pt : apart l.pairs (2*l.cells) l.triples (3*l.rows)
  pc : apart l.pairs (2*l.cells) l.cursors l.cells
  tc : apart l.triples (3*l.rows) l.cursors l.cells

/-- Six persistent register values for all three stable counting-sort passes. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  z.reg 2 = l.quads ∧ z.reg 3 = l.rows ∧ z.reg 4 = l.cells ∧
    z.reg 5 = l.pairs ∧ z.reg 6 = l.triples ∧ z.reg 7 = l.cursors

/-- The input emission has produced these sparse positive intervals, in public
occurrence order. Positivity of their lengths is checked by the producer. -/
structure Layout.Input (l : Layout) (tag : Fin l.rows → Fin l.cells)
    (payload : Fin l.rows → Fin 3 → ℕ) (mem : ℕ → ℕ) : Prop where
  cell : ∀ i, mem (l.quads+4*i.val) = (tag i).val
  field : ∀ i j, mem (l.quads+4*i.val+1+j.val) = payload i j

/-- Writes within disjoint half-open arrays cannot alter the same address. -/
theorem apart_ne {a b w v i j : ℕ} (h : apart a w b v) (hi : i < w) (hj : j < v) : a+i ≠ b+j := by
  rcases h with h|h <;> omega

end FragmentBucket

end BorderVNP
end Computability
end OAI

end
