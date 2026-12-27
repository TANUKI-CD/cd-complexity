-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeHostScatterCoupling
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.CubeISALengthScan
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.CubeLabelBinOrdinals

-- OAI/Computability/BorderVNP/CubeGroupWeightFrame.lean
section

/-! # Public frame and raw-wire charge for the native group-weight computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Inputs read from the main frame, the declaration header and the table of powers. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  groups : mem (l.frame+59) = l.groups
  axes : mem (l.frame+60) = l.axes
  header : mem (l.frame+63) = l.header
  weights : mem (l.frame+75) = l.weights
  cells : mem (l.frame+11) = l.cells
  labels : mem (l.frame+48) = l.labels
  demands : mem (l.frame+51) = l.demands
  powers : mem (l.frame+62) = l.powers
  alphabet : mem (l.frame+56) = l.alphabet
  blockWidth : mem (l.frame+61) = l.blockWidth
  axis : mem (l.header+5) = l.axis
  rows : mem (l.header+1) = l.rows
  selectors : mem (l.header+6) = l.selectors
  blocks : mem (l.header+7) = l.blocks
  place : mem (l.powers+l.axis) = l.place

/-- Bounds on the addresses and on the actual unsigned intermediate products. -/
structure Layout.SetupRoom (l : Layout) (w : ℕ) : Prop where
  frame : l.frame+75 < 2^w
  header : l.header+7 < 2^w
  place : l.powers+l.axis < 2^w
  positive : 0 < l.groups
  scale : 1000000 < 2^w
  square : l.groups*l.groups < 2^w
  twice : 2*l.alphabet < 2^w
  packet : l.blocks*l.blockWidth < 2^w
  oneEnd : l.blocks*l.blockWidth*(l.alphabet/l.groups) < 2^w
  bothEnds : l.raw < 2^w

/-- For a nonempty product of alphabets, the final weight bound controls every
multiplication used in the raw-wire calculation, including at zero block width. -/
theorem Layout.setupRoom_of_fits {l : Layout} {w : ℕ} {mem : ℕ → ℕ} (fit : l.Fits w mem)
    (alphabet : l.alphabet = l.groups^l.axes) (axes : 0 < l.axes)
    (frame : l.frame+75 < 2^w) (header : l.header+7 < 2^w) (place : l.powers+l.axis < 2^w)
    (scale : 1000000 < 2^w) (twice : 2*l.alphabet < 2^w) : l.SetupRoom w := by
  have le : l.groups ≤ l.alphabet := alphabet ▸ Nat.le_self_pow axes.ne' _
  have qpos := Nat.div_pos le fit.positive
  have rest : 0 < 2*l.alphabet-l.alphabet/l.groups := by
    have := Nat.div_le_self l.alphabet l.groups
    have := fit.positive
    omega
  have raw : l.raw < 2^w :=
    (Nat.le_add_left l.raw _).trans_lt (fit.weightsFit 0 fit.positive)
  have oneEnd := (Nat.le_mul_of_pos_right (l.blocks*l.blockWidth*(l.alphabet/l.groups)) rest).trans_lt raw
  exact ⟨frame,header,place,fit.positive,scale,fit.square,twice,
    (Nat.le_mul_of_pos_right _ qpos).trans_lt oneEnd,oneEnd,raw⟩

private def loadFields : Code := .block [
  readFrame 3 62 63 59, readFrame 4 62 63 60, readFrame 27 62 63 63, readFrame 8 62 63 75,
  readFrame 9 62 63 11, readFrame 10 62 63 48, readFrame 11 62 63 51, readFrame 21 62 63 62,
  readFrame 20 62 63 56, readFrame 17 62 63 61]

private def loadHeader : Code := .block [
  SharedRows.indirect 5 5, SharedRows.indirect 6 1, SharedRows.indirect 7 6, SharedRows.indirect 16 7,
  .binary .add 62 21 5, .load 12 62]

private def calculate : Code := .block [
  .constant 0 0, .constant 1 1, .constant 15 100, .binary .mul 2 15 15, .binary .mul 2 2 15,
  .binary .mul 14 3 3, .binary .div 18 20 3, .binary .add 19 20 20, .binary .sub 19 19 18,
  .binary .mul 13 16 17, .binary .mul 13 13 18, .binary .mul 13 13 19]

/-- Obtain the actual RAM inputs and form the million-scaled coefficient and the
raw charge `blocks * blockWidth * (alphabet/groups) * (2*alphabet - alphabet/groups)`. -/
def setup : Code := .block [loadFields,loadHeader,calculate]

/-- Exact length of the deterministic straight-line setup. -/
theorem setup_slots : setup.slots = 66 := by decide

private def fieldParam (l : Layout) : ℕ → ℕ
  | 3 => l.groups | 4 => l.axes | 27 => l.header | 8 => l.weights | 9 => l.cells
  | 10 => l.labels | 11 => l.demands | 21 => l.powers | 20 => l.alphabet
  | 17 => l.blockWidth | _ => 0

private def Loaded (l : Layout) (z : NatState) :=
  ∀ j ∈ ([3,4,27,8,9,10,11,21,20,17] : List Reg), z.reg j = fieldParam l j.val

private def headerParam (l : Layout) : ℕ → ℕ
  | 5 => l.axis | 6 => l.rows | 7 => l.selectors | 16 => l.blocks | 12 => l.place
  | j => fieldParam l j

private def HeaderLoaded (l : Layout) (z : NatState) :=
  ∀ j ∈ ([3,4,5,6,7,8,9,10,11,12,16,17,20] : List Reg), z.reg j = headerParam l j.val

private theorem run_fields {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (h : l.Fields (readings m)) (room : l.SetupRoom w)
    (hf : (pub 0).val = l.frame) :
    BoundedRun pub macros loadFields s m loadFields.slots (fun z => Loaded l z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have safe (d : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 75) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := room.frame; omega)
  apply (loadFields.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨?_,by simp [loadFields,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst j <;>
      simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,readFrame_fixedEval,
        NatState.ofWords,hp,h.groups,h.axes,h.header,h.weights,h.cells,h.labels,h.demands,h.powers,
        h.alphabet,h.blockWidth,fieldParam]
  · simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,safe]

private theorem run_header {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (h : l.Fields (readings m)) (room : l.SetupRoom w)
    (hl : Loaded l (.ofWords s m)) :
    BoundedRun pub macros loadHeader s m loadHeader.slots (fun z => HeaderLoaded l z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have hdr : z.reg 27 = l.header := hl _ (by decide)
  have pw : z.reg 21 = l.powers := hl _ (by decide)
  have ax : z.mem (l.header+5) = l.axis := h.axis
  have rb : z.mem (l.header+1) = l.rows := h.rows
  have sc : z.mem (l.header+6) = l.selectors := h.selectors
  have bl : z.mem (l.header+7) = l.blocks := h.blocks
  have pl : z.mem (l.powers+l.axis) = l.place := h.place
  have safe : loadHeader.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [loadHeader,SharedRows.indirect,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,hdr,pw,ax,room.place]
    have := room.header
    have hn : w ≠ 0 := by rintro rfl; norm_num at this
    omega
  apply (loadHeader.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨?_,by simp [loadHeader,SharedRows.indirect,Code.block,Code.fixedEval,NatState.ofWords]⟩
  intro j hj
  change (loadHeader.fixedEval _ z).reg j = _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with he|he|he|he|he|he|he|he|he|he|he|he|he <;> subst j <;>
    simp (config := {decide := true}) [loadHeader,SharedRows.indirect,Code.block,Code.fixedEval,
      Code.evalNat,addressOp,hdr,pw,ax,rb,sc,bl,pl,headerParam] <;> exact hl _ (by decide)

private theorem run_calculate {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (room : l.SetupRoom w)
    (hl : HeaderLoaded l (.ofWords s m)) :
    BoundedRun pub macros calculate s m calculate.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have d : z.reg 3 = l.groups := hl _ (by decide)
  have b : z.reg 16 = l.blocks := hl _ (by decide)
  have bw : z.reg 17 = l.blockWidth := hl _ (by decide)
  have alph : z.reg 20 = l.alphabet := hl _ (by decide)
  have hd : l.alphabet/l.groups ≤ 2*l.alphabet := by
    rw [two_mul]
    exact (Nat.div_le_self ..).trans (Nat.le_add_right ..)
  have safe : calculate.fixedSafe w (readings pub) z := by
    have raw := room.bothEnds
    simp only [Layout.raw] at raw
    have hn : w ≠ 0 := by rintro rfl; have := room.scale; norm_num at this
    have hs := room.scale
    simp (config := {decide := true}) [calculate,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,d,b,bw,alph,hd,room.positive,room.square,
      room.packet,room.oneEnd,raw,← two_mul,room.twice,hn]
    omega
  apply (calculate.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨?_,by simp [calculate,Code.block,Code.fixedEval,NatState.ofWords]⟩
  intro j hj
  change (calculate.fixedEval _ z).reg j = _
  rcases j with ⟨j,hj'⟩
  change j < 15 at hj
  interval_cases j <;> simp (config := {decide := true}) [calculate,Code.block,Code.fixedEval,
    Code.evalNat,addressOp,d,b,bw,alph,Layout.param,Layout.raw,two_mul] <;> exact hl _ (by decide)

/-- The native setup loads the grouping coordinate and histogram inputs and computes
the raw-wire charge. All shared memory survives the sixty-six instructions. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (h : l.Fields (readings m)) (room : l.SetupRoom w)
    (hf : (pub 0).val = l.frame) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  apply (run_fields pub macros l s m h room hf).seq
  rintro s' m' ⟨hl,hm⟩
  change readings m' = readings m at hm
  apply (run_header pub macros l s' m' (hm ▸ h) room hl).seq
  rintro s'' m'' ⟨hh,hm'⟩
  change readings m'' = readings m' at hm'
  exact (run_calculate pub macros l s'' m'' room hh).mono le_rfl fun z hz =>
    ⟨hz.1,hz.2.trans (hm'.trans hm)⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupWeightImage.lean
section

/-! # Exact memory image of the sparse histogram updates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

/-- Target symbol and additive increment of one public row. -/
def Phase.target (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i : ℕ) := match p with
  | .init => i | .shared => i/l.groups | .data => l.symbol orig i

/-- Joint-weight increment for a declaration or incoming-cell descriptor. -/
def Phase.delta (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i : ℕ) := match p with
  | .init => 0
  | .shared => 1000000*l.rowCharge orig i (i/l.groups)
  | .data => 1000000*orig (l.demands+i)

/-- Store the initial raw charge or add the incident contribution to its actual symbol. -/
def Phase.step (p : Phase) (l : Layout) (orig mem : ℕ → ℕ) (i : ℕ) :=
  let addr := l.weights + p.target l orig i
  Function.update mem addr (if p = .init then l.raw else mem addr+p.delta l orig i)

/-- Every target belongs to the actual alphabet. -/
theorem Phase.target_lt {l : Layout} {orig : ℕ → ℕ} (p : Phase) (hd : 0 < l.groups)
    {i : ℕ} (hi : i < p.count l) : p.target l orig i < l.groups := by
  cases p with
  | init => exact hi
  | shared => exact (Nat.div_lt_iff_lt_mul hd).2 hi
  | data => exact Nat.mod_lt _ hd

private theorem charge_target (p : Phase) (hp : p ≠ .init) (l : Layout)
    (orig : ℕ → ℕ) (i : ℕ) :
    p.value l orig (i+1) (p.target l orig i) =
      p.value l orig i (p.target l orig i) + p.delta l orig i := by
  cases p with
  | init => contradiction
  | shared =>
    simp [Phase.value,Phase.target,Phase.delta,TeamNative.scaledWeight,Layout.sharedTotal,
      Finset.sum_range_succ,Nat.mul_add]
    omega
  | data =>
    simp [Phase.value,Phase.target,Phase.delta,TeamNative.scaledWeight,Layout.dataTotal,
      Layout.dataCharge,Finset.sum_range_succ,Nat.mul_add]
    omega

/-- A total-word bound controls every intermediate additive update of the RAM pass. -/
theorem Image.incrementFits {p : Phase} {l : Layout} {orig mem : ℕ → ℕ} {i w : ℕ}
    (h : Image p l orig mem i) (f : l.Fits w orig) (hp : p ≠ .init) (hi : i < p.count l) :
    mem (l.weights+p.target l orig i)+p.delta l orig i < 2^w := by
  have ht := p.target_lt (orig := orig) f.positive hi
  rw [h.weights _ ht, ← charge_target p hp]
  exact (value_le_weight p hp _ _ hi).trans_lt (f.weightsFit _ ht)

/-- A single concrete store moves the exact histogram image to its next prefix. -/
theorem Image.advance {p : Phase} {l : Layout} {orig mem : ℕ → ℕ} {i : ℕ}
    (h : Image p l orig mem i) (hd : 0 < l.groups) (hi : i < p.count l) :
    Image p l orig (p.step l orig mem i) (i+1) := by
  have ht := p.target_lt (orig := orig) hd hi
  constructor
  · intro s hs
    by_cases he : s = p.target l orig i
    · subst s
      rw [Phase.step, Function.update_self]
      by_cases hp : p = .init
      · subst p
        simp [Phase.value,Phase.target]
      · rw [ite_eq_right hp, h.weights _ ht, ← charge_target p hp]
    · rw [Phase.step, Function.update_of_ne (show l.weights+s ≠ l.weights+p.target l orig i by omega),
        h.weights _ hs]
      cases p with
      | init =>
        change s ≠ i at he
        simp [Phase.value, show s < i+1 ↔ s < i by omega]
      | shared =>
        change s ≠ i/l.groups at he
        simp [Phase.value,Layout.sharedTotal,Finset.sum_range_succ,Layout.rowCharge,Ne.symm he]
      | data =>
        change s ≠ l.symbol orig i at he
        simp [Phase.value,Layout.dataTotal,Finset.sum_range_succ,Layout.dataCharge,Ne.symm he]
  · intro a ha
    rw [Phase.step,Function.update_of_ne (ha _ ht)]
    exact h.outside a ha

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupWeightRead.lean
section

/-! # Native reads of a declared shared row or receiving-cell demand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Look up a strict pair in its sorted declaration row and add the fixed selector prefix. -/
def sharedWidth : Code := .block [
  .ifLt 21 22 (.block [.binary .mul 23 21 3,.binary .add 23 23 22])
    (.block [.binary .mul 23 22 3,.binary .add 23 23 21]),
  .binary .mul 23 23 4,.binary .add 23 6 23,.binary .add 23 23 5,
  .load 26 23,.binary .add 26 26 7]

/-- Read the target group into register 21 and the unscaled increment into 26. -/
def Phase.readRow : Phase → Code
  | .init => .nop
  | .shared => .block [.binary .div 21 20 3,.binary .mod 22 20 3,
      .ifEq 21 22 (.copy 26 0) sharedWidth]
  | .data => .block [.binary .add 22 10 20,.load 21 22,.binary .div 21 21 12,
      .binary .mod 21 21 3,.binary .add 22 11 20,.load 26 22]

private theorem pairKey_lt {d s t : ℕ} (hs : s < d) (ht : t < d) :
    s*d+t < d*d := calc
  _ < s*d+d := Nat.add_lt_add_left ht _
  _ = (s+1)*d := (Nat.succ_mul _ _).symm
  _ ≤ d*d := Nat.mul_le_mul_right _ hs

private theorem sharedWidth_run {l : Layout} {orig : ℕ → ℕ} {w : ℕ} (pub : Arg → ℕ)
    (z : NatState) (ready : l.Ready z) (fit : l.Fits w orig) {s t : ℕ} (hs : s < l.groups)
    (ht : t < l.groups) (h21 : z.reg 21 = s) (h22 : z.reg 22 = t)
    (he : z.mem (l.rowAddr s t) = orig (l.rowAddr s t))
    (hwidth : orig (l.rowAddr s t)+l.selectors < 2^w) :
    sharedWidth.fixedSafe w pub z ∧
      (sharedWidth.fixedEval pub z).reg 26 = orig (l.rowAddr s t)+l.selectors ∧
      (sharedWidth.fixedEval pub z).reg 21 = s ∧ (sharedWidth.fixedEval pub z).mem = z.mem := by
  have h3 : z.reg 3 = l.groups := ready 3 (by decide)
  have h4 : z.reg 4 = l.axes := ready 4 (by decide)
  have h5 : z.reg 5 = l.axis := ready 5 (by decide)
  have h6 : z.reg 6 = l.rows := ready 6 (by decide)
  have h7 : z.reg 7 = l.selectors := ready 7 (by decide)
  have ha := fit.rows s hs t ht
  have sq := fit.square
  by_cases hst : s < t
  · have key := pairKey_lt hs ht
    simp only [Layout.rowAddr,min_eq_left hst.le,max_eq_right hst.le] at he hwidth ha ⊢
    simp (config := {decide := true}) [sharedWidth, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,h3,h4,h5,h6,h7,h21,h22,hst,he,hwidth]
    omega
  · have key := pairKey_lt ht hs
    have hts := le_of_not_gt hst
    simp only [Layout.rowAddr,min_eq_right hts,max_eq_left hts] at he hwidth ha ⊢
    simp (config := {decide := true}) [sharedWidth, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,h3,h4,h5,h6,h7,h21,h22,hst,he,hwidth]
    omega

/-- With the actual memory image, every word operation in the physical read fits
and the target and charge coincide with the semantic histogram update. -/
theorem Phase.readRow_sound (p : Phase) (hp : p ≠ .init) {w : ℕ} (pub : Arg → ℕ)
    (l : Layout) (orig : ℕ → ℕ) (z : NatState) (i : ℕ) (hi : i < p.count l)
    (fit : l.Fits w orig) (ready : l.Ready z) (im : Image p l orig z.mem i) (hc : z.reg 20 = i) :
    p.readRow.fixedSafe w pub z ∧
      (p.readRow.fixedEval pub z).reg 21 = p.target l orig i ∧
      1000000*(p.readRow.fixedEval pub z).reg 26 = p.delta l orig i ∧
      (p.readRow.fixedEval pub z).mem = z.mem := by
  have r3 : z.reg 3 = l.groups := ready 3 (by decide)
  have hd := fit.positive
  cases p with
  | init => contradiction
  | data =>
    have r10 : z.reg 10 = l.labels := ready 10 (by decide)
    have r11 : z.reg 11 = l.demands := ready 11 (by decide)
    have r12 : z.reg 12 = l.place := ready 12 (by decide)
    have hplace : 0 < l.place := pow_pos hd _
    have hl := im.outside _ (fit.labelSep i hi)
    have hw := im.outside _ (fit.dataSep i hi)
    simp (config := {decide := true}) [Phase.readRow,Phase.target,Phase.delta,Layout.symbol,
      Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      r3,r10,r11,r12,hc,hd,hplace,hl,hw,fit.labels i hi,fit.demands i hi]
  | shared =>
    let s := i/l.groups
    let t := i%l.groups
    have hs : s < l.groups := (Nat.div_lt_iff_lt_mul hd).2 hi
    have ht : t < l.groups := Nat.mod_lt _ hd
    let before := Code.block [.binary .div 21 20 3,.binary .mod 22 20 3]
    let mid := before.fixedEval pub z
    have mid21 : mid.reg 21 = s := by
      simp (config := {decide := true}) [mid,before,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,hc,r3,s]
    have mid22 : mid.reg 22 = t := by
      simp (config := {decide := true}) [mid,before,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,hc,r3,t]
    have midready : l.Ready mid := fun a ha =>
      (before.fixedEval_protected _ _ (by decide) a ha).trans (ready a ha)
    have beforeSafe : before.fixedSafe w pub z := by
      simp (config := {decide := true}) [before,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.evalNat,Code.safeReadOnly,addressOpFits,r3,hd]
    have he := im.outside _ (fit.rowSep s hs t ht)
    have hm : mid.mem = z.mem := rfl
    by_cases hs' : s = t
    · have r0 : mid.reg 0 = 0 := midready 0 (by decide)
      change (_ ∧ _ ∧ (Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedSafe w pub mid) ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 21 = s ∧
        1000000*((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 26 = _ ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).mem = _
      exact ⟨⟨beforeSafe.1,beforeSafe.2,by simp [Code.fixedSafe,Code.safeReadOnly,mid21,mid22,hs']⟩,
        by simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,mid21,mid22,hs'],
        by simp [Code.fixedEval,Code.evalNat,mid21,mid22,hs',r0,Phase.delta,Layout.rowCharge,
          show i/l.groups = i%l.groups from hs'],
        by simp [Code.fixedEval,mid21,mid22,hs',hm]⟩
    · have hwidth : orig (l.rowAddr s t)+l.selectors < 2^w := by
        have inc := im.incrementFits fit (by decide) hi
        change _ + 1000000*(if s = s ∧ s ≠ t then orig (l.rowAddr s t)+l.selectors else 0) < _ at inc
        rw [ite_eq_left ⟨rfl,hs'⟩] at inc
        omega
      obtain ⟨safe,width,target,mem⟩ := sharedWidth_run pub mid midready fit hs ht mid21 mid22
        (hm ▸ he) hwidth
      change (_ ∧ _ ∧ (Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedSafe w pub mid) ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 21 = s ∧
        1000000*((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 26 = _ ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).mem = _
      refine ⟨⟨beforeSafe.1,beforeSafe.2,?_⟩,?_,?_,?_⟩ <;>
        simp only [Code.fixedSafe,Code.fixedEval,mid21,mid22,ite_eq_right hs']
      · exact safe
      · exact target
      · change 1000000*(sharedWidth.fixedEval pub mid).reg 26 =
          1000000*(if s = s ∧ s ≠ t then orig (l.rowAddr s t)+l.selectors else 0)
        rw [width,ite_eq_left ⟨rfl,hs'⟩]
      · exact mem.trans hm

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupWeightPass.lean
section

/-! # Counted native loops constructing the joint group weights -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Initialize one word of the histogram. -/
def initWeight : Code := .block [.binary .add 27 8 20,.store 27 13]

/-- Scale the read width by a million and add it to its symbol's physical word. -/
def addWeight : Code := .block [.binary .mul 26 2 26,.binary .add 27 8 21,
  .load 28 27,.binary .add 28 28 26,.store 27 28]

/-- One output update and cursor advance in a public pass. -/
def Phase.body (p : Phase) : Code := .seq (if p = .init then initWeight else p.readRow.seq addWeight)
    (.binary .add 20 20 1)

/-- Register containing the actual length of a pass. -/
def Phase.boundReg : Phase → Reg | .init => 3 | .shared => 14 | .data => 9

/-- Native scan of a single input interval. -/
def Phase.scan (p : Phase) : Code := .seq (.copy 20 0) (.whileLt 20 p.boundReg p.body)

/-- Exact instruction allowance including both loop boundary guards. -/
def Phase.ticks (p : Phase) (l : Layout) := p.count l*(p.body.slots+1)+2

/-- The three pass loops read the shape registers left by the setup. -/
theorem Phase.bound {l : Layout} {z : NatState} (p : Phase) (h : l.Ready z) :
    z.reg p.boundReg = p.count l := by
  cases p <;> exact h _ (by decide)

private theorem update_run {p : Phase} {w : ℕ} (pub : Arg → ℕ) (l : Layout)
    (orig : ℕ → ℕ) (z : NatState) (i : ℕ) (hi : i < p.count l)
    (fit : l.Fits w orig) (ready : l.Ready z) (im : Image p l orig z.mem i) (hc : z.reg 20 = i) :
    let c := if p = .init then initWeight else p.readRow.seq addWeight
    c.fixedSafe w pub z ∧ (c.fixedEval pub z).mem = p.step l orig z.mem i ∧
      (c.fixedEval pub z).reg 20 = i ∧ l.Ready (c.fixedEval pub z) := by
  have r8 : z.reg 8 = l.weights := ready 8 (by decide)
  by_cases hp : p = .init
  · subst p
    have r13 : z.reg 13 = l.raw := ready 13 (by decide)
    have hw := fit.weights i hi
    refine ⟨?_,?_,?_,fun j hj => (initWeight.fixedEval_protected _ _ (by decide) j hj).trans (ready j hj)⟩ <;>
      simp (config := {decide := true}) [initWeight,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,r8,r13,hc,hw,Phase.step,Phase.target]
  · rw [ite_eq_right hp]
    obtain ⟨safe,target,delta,mem⟩ := p.readRow_sound hp pub l orig z i hi fit ready im hc
    let mid := p.readRow.fixedEval pub z
    have kept (a : Reg) (ha : a.val < 21) : mid.reg a = z.reg a :=
      p.readRow.fixedEval_protected _ z (by cases p <;> decide) a ha
    have r2 : mid.reg 2 = 1000000 := (kept 2 (by decide)).trans (ready 2 (by decide))
    have r8' : mid.reg 8 = l.weights := (kept 8 (by decide)).trans r8
    have r20 : mid.reg 20 = i := (kept 20 (by decide)).trans hc
    change mid.reg 21 = p.target l orig i at target
    change 1000000*mid.reg 26 = p.delta l orig i at delta
    change mid.mem = z.mem at mem
    have ht := p.target_lt (orig := orig) fit.positive hi
    have haddr := fit.weights _ ht
    have inc := im.incrementFits fit hp hi
    have hdelta : p.delta l orig i < 2^w := by omega
    change (_ ∧ addWeight.fixedSafe w pub mid) ∧ (addWeight.fixedEval pub mid).mem = _ ∧
      (addWeight.fixedEval pub mid).reg 20 = _ ∧ l.Ready (addWeight.fixedEval pub mid)
    refine ⟨⟨safe,?_⟩,?_,?_,fun j hj =>
      (addWeight.fixedEval_protected _ mid (by decide) j hj).trans ((kept j (by omega)).trans (ready j hj))⟩ <;>
      simp (config := {decide := true}) [addWeight,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,Phase.step,hp,r8',r20,r2,
        target,delta,mem,hdelta,haddr,inc]

/-- Execute an entire real histogram pass with its physical loop counter and bound. -/
theorem Phase.run_scan {w : ℕ} (p : Phase) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (orig : ℕ → ℕ) (s : Bank w) (m : Memory w) (fit : l.Fits w orig)
    (ready : l.Ready (.ofWords s m)) (init : Image p l orig (readings m) 0) :
    BoundedRun pub macros p.scan s m (p.ticks l)
      (fun z => l.Ready z ∧ Image p l orig z.mem (p.count l)) := by
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 20 = i ∧ Image p l orig z.mem i
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 20 = i ∧ z.reg p.boundReg = p.count l :=
    ⟨h.2.1,p.bound h.1⟩
  have step (i : ℕ) (hi : i < p.count l) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros p.body u mu p.body.slots (P (i+1)) := by
    let z := NatState.ofWords u mu
    let c := if p = .init then initWeight else p.readRow.seq addWeight
    let mid := c.fixedEval (readings pub) z
    obtain ⟨safe,mem,r20,hr⟩ := update_run (readings pub) l orig z i hi fit h.1 h.2.2 h.2.1
    change mid.reg 20 = i at r20
    have r1 : mid.reg 1 = 1 := hr 1 (by decide)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (p.bound h.1 ▸ (u p.boundReg).isLt)
    have safe' : p.body.fixedSafe w (readings pub) z :=
      ⟨safe,show mid.reg 20 + mid.reg 1 < 2^w by rwa [r20,r1]⟩
    apply (p.body.runFixed pub macros u mu safe').mono le_rfl
    rintro y rfl
    let c' := Code.binary .add 20 20 1
    change P (i+1) (c'.fixedEval (readings pub) mid)
    refine ⟨fun j hj => (c'.fixedEval_protected _ mid (by decide) j hj).trans (hr j hj), ?_, ?_⟩
    · simp [c',Code.fixedEval,Code.evalNat,addressOp,r20,r1]
    · change Image p l orig mid.mem (i+1)
      rw [mem]
      exact h.2.2.advance fit.positive hi
  have run := ((Code.copy 20 0).runFixed pub macros s m trivial).seq
    (b := .whileLt 20 p.boundReg p.body) (t := (p.count l-0)*(p.body.slots+1)+1) (Q := P (p.count l))
    (fun u mu hu => run_counted_loop pub macros 20 p.boundReg p.body (p.count l) p.body.slots P regs
      step 0 (by omega) u mu (by
        rw [hu]
        refine ⟨fun j hj => (Code.fixedEval_protected _ _ _ (by decide) j hj).trans (ready j hj),?_,init⟩
        simpa [Code.fixedEval,Code.evalNat,Layout.param] using ready 0 (by decide)))
  exact run.mono (by
    change 1+((p.count l-0)*(p.body.slots+1)+1) ≤ p.count l*(p.body.slots+1)+2
    rw [Nat.sub_zero]; omega) fun _ h => ⟨h.1,h.2.2⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupWeightProgram.lean
section

/-! # Native sparse assembly of the actual team-weight vector -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- All three histogram passes start from the ordinary allocated input frame. -/
def program : Code := .block [setup,Phase.init.scan,Phase.shared.scan,Phase.data.scan]

/-- Each group, ordered declaration pair and packed cell is visited once. -/
def ticks (l : Layout) := setup.slots + (Phase.init.ticks l + (Phase.shared.ticks l + Phase.data.ticks l))

/-- Complete output in the physical frame-75 interval. -/
structure Result (l : Layout) (orig mem : ℕ → ℕ) : Prop where
  /-- Each public group has its exact rational charge in millionths of a word. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = l.weight orig s
  /-- Every other physical word survives the histogram program. -/
  outside : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → mem a = orig a

/-- From actual declared lengths, cell labels and receiving data words, the finite
program computes each weight exactly, preserving every other memory address. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (room : l.SetupRoom w) (fit : l.Fits w (readings m)) :
    BoundedRun pub macros program s m (ticks l) (fun z => Result l (readings m) z.mem) := by
  apply (run_setup pub macros l s m fields room hf).seq
  rintro u mu ⟨hr,hm⟩
  change readings mu = readings m at hm
  have initial : Image .init l (readings m) (readings mu) 0 := by
    rw [hm]
    exact ⟨fun _ _ => by simp [Phase.value], fun _ _ => rfl⟩
  apply (Phase.init.run_scan pub macros l _ u mu fit hr initial).seq
  rintro v mv ⟨hr',ht⟩
  have shared : Image .shared l (readings m) (readings mv) 0 := by
    refine ⟨fun k hk => ?_, ht.outside⟩
    have hv := ht.weights k hk
    simpa [Phase.value,Phase.count,hk,NatState.ofWords,Layout.sharedTotal,TeamNative.scaledWeight] using hv
  apply (Phase.shared.run_scan pub macros l _ v mv fit hr' shared).seq
  rintro u' mu' ⟨hr'',hs⟩
  have data : Image .data l (readings m) (readings mu') 0 := by
    refine ⟨fun k hk => ?_, hs.outside⟩
    simpa [Phase.value,Phase.count,NatState.ofWords,Layout.dataTotal] using hs.weights k hk
  apply (Phase.data.run_scan pub macros l _ u' mu' fit hr'' data).mono le_rfl
  exact fun _ h => ⟨h.2.weights,h.2.outside⟩

/-- Deterministic public bytecode suffices for all three passes. -/
theorem program_deterministic : program.deterministic = true := by decide

/-- A constant setup, a linear scan of cells and a quadratic scan of the symbol
alphabet give the tick bound. -/
theorem ticks_le (l : Layout) :
    ticks l ≤ setup.slots + 32*(l.groups*l.groups+l.cells+l.groups)+6 := by
  change setup.slots + (l.groups*(Phase.init.body.slots+1)+2 +
    (l.groups*l.groups*(Phase.shared.body.slots+1)+2 + (l.cells*(Phase.data.body.slots+1)+2))) ≤ _
  have h0 : Phase.init.body.slots+1 ≤ 32 := by decide
  have h1 : Phase.shared.body.slots+1 ≤ 32 := by decide
  have h2 : Phase.data.body.slots+1 ≤ 32 := by decide
  have b0 := Nat.mul_le_mul_left l.groups h0
  have b1 := Nat.mul_le_mul_left (l.groups*l.groups) h1
  have b2 := Nat.mul_le_mul_left l.cells h2
  rw [show 32*(l.groups*l.groups+l.cells+l.groups) = (l.groups*l.groups)*32+l.cells*32+l.groups*32 by ring]
  omega

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupWeightSchedule.lean
section

/-! # Composing the sparse weight pass with native least-load assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed group schedule first computes frame 75, then assigns the groups from it. -/
def schedule : Code := program.seq TeamNative.assignGroupsNative

/-- The final physical arrays of the combined schedule. -/
structure ScheduleResult (l : Layout) (teams : TeamNative.Layout) (orig mem : ℕ → ℕ) : Prop where
  /-- Computed joint weights remain available after team assignment. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = l.weight orig s
  /-- Every team holds the exact result of the greedy traversal of these actual weights. -/
  totals : ∀ j : Fin (teams.r+1), mem (teams.totals+j.val) = TeamNative.loads teams.r (l.weight orig) l.groups j
  /-- Every group has the first minimizing team in public order. -/
  owners : ∀ s < l.groups, mem (teams.owners+s) = (TeamNative.owner teams.r (l.weight orig) s).val
  /-- All addresses outside the three output arrays retain their original word. -/
  other : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → (∀ j : Fin (teams.r+1), a ≠ teams.totals+j.val) →
    (∀ s < l.groups, a ≠ teams.owners+s) → mem a = orig a

/-- The finite schedule reads the actual symbol rows and deliveries, builds each
joint group weight and writes the first-minimum owners and resulting team totals. -/
theorem run_schedule {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (teams : TeamNative.Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (room : l.SetupRoom w) (fit : l.Fits w (readings m))
    (al : teams.Allocated w) (frameFit : l.frame+77 < 2^w)
    (frame : teams.Frame l.frame (readings m)) (hg : teams.groups = l.groups)
    (hw : teams.weights = l.weights)
    (sep : ∀ f ∈ ([1,74,75,76,77] : List ℕ), ∀ i < l.groups, l.frame+f ≠ l.weights+i)
    (hsum : ∑ i ∈ Finset.range l.groups, l.weight (readings m) i < 2^w) :
    BoundedRun pub macros schedule s m (ticks l+TeamNative.assignmentTicks teams)
      (fun z => ScheduleResult l teams (readings m) z.mem) := by
  apply (run_program pub macros l s m hf fields room fit).seq
  intro u mu hu
  change Result l (readings m) (readings mu) at hu
  have tf : teams.Frame (readings pub 0) (readings mu) := by
    rw [hf]
    exact ⟨(hu.outside _ (sep 1 (by decide))).trans frame.teamCount,
      (hu.outside _ (sep 74 (by decide))).trans frame.groupCount,
      (hu.outside _ (sep 75 (by decide))).trans frame.weightBase,
      (hu.outside _ (sep 76 (by decide))).trans frame.totalBase,
      (hu.outside _ (sep 77 (by decide))).trans frame.ownerBase⟩
  have run := TeamNative.run_assignGroupsNative pub macros u mu teams (l.weight (readings m))
    al (hf ▸ frameFit) tf (by rw [hg,hw]; exact hu.weights) (hg ▸ hsum)
  apply run.mono le_rfl
  intro z hz
  obtain ⟨_,ht⟩ := hz
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have hi' : i < teams.groups := hg ▸ hi
    exact (ht.other _ (hw ▸ al.weightsTotals i hi') (hw ▸ al.weightsOwners i hi')).trans (hu.weights i hi)
  · rw [← hg]
    exact ht.totals
  · rw [← hg]
    exact ht.owners
  · intro a ha ht' ho
    exact (ht.other a ht' (hg ▸ ho)).trans (hu.outside a ha)

/-- The histogram and least-load scans are entirely deterministic. -/
theorem schedule_deterministic : schedule.deterministic = true := by decide

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamBudgetFrame.lean
section

/-! # Exact word limits for the team budgets in Section 8.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Number of teams, crossing scale from (7.2), and the team-total array. -/
structure Layout where
  /-- Physical team count. -/
  teams : ℕ
  /-- Public length-dependent scale, frame 31. -/
  X₀ : ℕ
  /-- Pointer to the total weight of each team. -/
  totals : ℕ

/-- Maximum integer team weight in millionths. -/
def Layout.teamLimit (l : Layout) := 1000000*l.X₀/256

/-- Maximum aggregate integer weight in millionths. -/
def Layout.totalLimit (l : Layout) := 1000000*l.X₀*l.teams/1024

/-- The individual integer comparison expresses exactly the paper's rational limit. -/
theorem Layout.le_teamLimit (l : Layout) (v : ℕ) :
    v ≤ l.teamLimit ↔ TeamNative.unscale v ≤ (l.X₀ : ℚ)/256 := by
  rw [Layout.teamLimit,Nat.le_div_iff_mul_le (by decide),TeamNative.unscale,
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_cast
  rw [Nat.mul_comm 1000000 l.X₀]

/-- The aggregate integer comparison expresses the rational aggregate cap. -/
theorem Layout.le_totalLimit (l : Layout) (v : ℕ) :
    v ≤ l.totalLimit ↔ TeamNative.unscale v ≤ (l.X₀ : ℚ)*l.teams/1024 := by
  rw [Layout.totalLimit,Nat.le_div_iff_mul_le (by decide),TeamNative.unscale,
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_cast
  rw [mul_comm (l.X₀*l.teams) 1000000, ← Nat.mul_assoc]

/-- Public frame words read at entry. -/
structure Layout.Fields (l : Layout) (frame : ℕ) (m : ℕ → ℕ) : Prop where
  teams : m (frame+1) = l.teams
  X₀ : m (frame+31) = l.X₀
  totals : m (frame+76) = l.totals

/-- Word bounds for preparing limits and addressing all the total words. -/
structure Layout.Fits (l : Layout) (frame w : ℕ) : Prop where
  frameFit : frame+76 < 2^w
  million : 1000000 < 2^w
  scaled : 1000000*l.X₀ < 2^w
  allScaled : 1000000*l.X₀*l.teams < 2^w
  address : ∀ i < l.teams, l.totals+i < 2^w

/-- Start the two budget tests from the actual allocated frame.
Register 5 holds the remaining aggregate allowance. -/
def setup : Code := .block [.constant 0 0,.constant 1 1,
  readFrame 2 62 63 1, readFrame 3 62 63 76, readFrame 7 62 63 31,
  .constant 8 100,.binary .mul 9 8 8,.binary .mul 9 9 8,.binary .mul 9 9 7,
  .constant 10 128,.binary .add 10 10 10,.binary .div 4 9 10,
  .binary .add 10 10 10,.binary .add 10 10 10,.binary .mul 9 9 2,.binary .div 5 9 10]

/-- Sum of the initial segment of actual team-total words. -/
def Layout.prefix (l : Layout) (mem : ℕ → ℕ) (i : ℕ) := ∑ k ∈ Finset.range i, mem (l.totals+k)

/-- Successful scan state, including exact remaining budget and all memory words. -/
structure Prefix (l : Layout) (m : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  mem : z.mem = m
  cursor : z.reg 0 = i
  one : z.reg 1 = 1
  teams : z.reg 2 = l.teams
  totals : z.reg 3 = l.totals
  limit : z.reg 4 = l.teamLimit
  remaining : z.reg 5 = l.totalLimit - l.prefix m i
  within : l.prefix m i ≤ l.totalLimit

/-- Actual frame reads return both integer caps and the empty prefix. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w)
    (h : l.Fields (readings pub 0) (readings m)) (fit : l.Fits (readings pub 0) w) :
    BoundedRun pub macros setup s m setup.slots (Prefix l (readings m) 0) := by
  have safe (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 76) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by have := fit.frameFit; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro z rfl
    constructor <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,
        Code.evalNat,addressOp,NatState.ofWords,Layout.teamLimit,Layout.totalLimit,Layout.prefix,
        h.teams,h.totals,h.X₀]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,readFrame_fixedEval,Code.evalNat,addressOp,addressOpFits,NatState.ofWords,
      safe _ _ _ (by decide : (1:Word 8).val ≤ 76),safe _ _ _ (by decide : (76:Word 8).val ≤ 76),
      safe _ _ _ (by decide : (31:Word 8).val ≤ 76), h.teams,h.X₀,fit.million,fit.scaled,fit.allScaled]
    have hv := fit.million
    have hw : w ≠ 0 := by rintro rfl; simp at hv
    omega

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamBudgetGuard.lean
section

/-! # Exact native rejection of team schedules exceeding their physical budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- After testing the current word against both limits, subtract it from the
remaining aggregate allowance and advance to the next team. -/
def row : Code := .block [.binary .add 21 3 0,.load 22 21,
  .ifLt 4 22 .reject (.ifLt 5 22 .reject (.block [.binary .sub 5 5 22,.binary .add 0 0 1]))]

/-- Public, memory-preserving check of all the actual team totals. -/
def check : Code := setup.seq (.whileLt 0 2 row)

/-- Both capacity checks of Section 8.2 in scaled integer units. -/
def Layout.Passes (l : Layout) (m : ℕ → ℕ) : Prop :=
  (∀ i < l.teams, m (l.totals+i) ≤ l.teamLimit) ∧ l.prefix m l.teams ≤ l.totalLimit

private theorem prefix_good {l : Layout} {m : ℕ → ℕ} :
    (∀ i, 0 ≤ i → i < l.teams →
      m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit) ↔ l.Passes m := by
  constructor
  · intro h
    refine ⟨fun i hi => (h i (by omega) hi).1, ?_⟩
    cases he : l.teams with
    | zero => simp [Layout.prefix]
    | succ r => exact (h r (by omega) (by omega)).2
  · rintro ⟨h,hs⟩ i _ hi
    exact ⟨h i hi,(Finset.sum_le_sum_of_subset (Finset.range_mono hi)).trans hs⟩

private theorem row_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (m : ℕ → ℕ) (frame : ℕ) (fit : l.Fits frame w) (i : ℕ) (hi : i < l.teams)
    (s : Bank w) (mu : Memory w) (h : Prefix l m i (.ofWords s mu)) :
    TestRun pub macros row s mu row.slots
      (m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit) (Prefix l m (i+1)) := by
  let ok := m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit
  have r0 : readings s 0 = i := h.cursor
  have r1 : readings s 1 = 1 := h.one
  have r2 : readings s 2 = l.teams := h.teams
  have r3 : readings s 3 = l.totals := h.totals
  have r4 : readings s 4 = l.teamLimit := h.limit
  have r5 : readings s 5 = l.totalLimit-l.prefix m i := h.remaining
  have hm : readings mu = m := h.mem
  have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (h.teams ▸ (s 2).isLt)
  have addr := fit.address i hi
  have old := h.within
  have next : l.prefix m (i+1) = l.prefix m i + m (l.totals+i) := Finset.sum_range_succ ..
  have res : TestRun pub macros row s mu row.slots ok (fun z => ok → Prefix l m (i+1) z) := by
    apply CubeLengths.readTest _ _ _ _ _ (by decide)
    · by_cases hp : l.teamLimit < m (l.totals+i) <;>
        by_cases ha : l.totalLimit-l.prefix m i < m (l.totals+i) <;>
        simp (config := {decide := true}) [row,Code.block,Code.relaxReject,Code.safeReadOnly,Code.evalNat,
          addressOp,addressOpFits,r0,r1,r3,r4,r5,hm,addr,inc,hp,ha]
      omega
    · by_cases hp : l.teamLimit < m (l.totals+i) <;>
        by_cases ha : l.totalLimit-l.prefix m i < m (l.totals+i) <;>
        simp (config := {decide := true}) [row,Code.block,Code.safeReadOnly,Code.evalNat,
          addressOp,addressOpFits,r0,r1,r3,r4,r5,hm,addr,inc,hp,ha,ok,next] <;> omega
    · rintro ⟨hp,ha⟩
      have hper := not_lt.mpr hp
      have hrem : ¬ l.totalLimit-l.prefix m i < m (l.totals+i) := by omega
      constructor <;>
        simp (config := {decide := true}) [row,Code.block,Code.evalNat,addressOp,r0,r1,r2,r3,r4,r5,hm,
          hper,hrem,next] <;> omega
  exact ⟨fun good => (res.complete good).mono le_rfl (fun _ h' => h' good),fun r =>
    ⟨(res.sound r).1, (res.sound r).2 (res.sound r).1⟩⟩

/-- The check returns exactly for arrays satisfying the individual and aggregate
limits. A malformed word can be rejected before any budget subtraction. -/
theorem check_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w)
    (fields : l.Fields (readings pub 0) (readings m)) (fit : l.Fits (readings pub 0) w) :
    TestRun pub macros check s m (setup.slots+l.teams*(row.slots+1)+1) (l.Passes (readings m))
      (fun z => z.mem = readings m) := by
  let I := Prefix l (readings m)
  let good i := readings m (l.totals+i) ≤ l.teamLimit ∧ l.prefix (readings m) (i+1) ≤ l.totalLimit
  have regs (i : ℕ) (z : NatState) (h : I i z) : z.reg 0 = i ∧ z.reg 2 = l.teams :=
    ⟨h.cursor,h.teams⟩
  have step (i : ℕ) (hi : i < l.teams) (u : Bank w) (mu : Memory w)
      (h : I i (.ofWords u mu)) : TestRun pub macros row u mu row.slots (good i) (I (i+1)) :=
    row_test pub macros l (readings m) _ fit i hi u mu h
  have start := (run_setup pub macros l s m fields fit).asTest (by decide)
  apply (start.seq fun u mu hz => test_counted_loop 0 2 row l.teams (fun _ => row.slots)
    good I regs step 0 (Nat.zero_le _) u mu hz).mono
  · simp [Finset.sum_const,Nat.add_assoc]
  · simpa only [true_and] using (show True ∧ (∀ i, 0 ≤ i → i < l.teams → good i) ↔ _ by
      rw [true_and]; exact prefix_good)
  · exact fun _ hz => hz.mem

/-- The reflected check uses the paper's rational limits on actual word totals. -/
theorem Layout.passes_iff_rational (l : Layout) (m : ℕ → ℕ) :
    l.Passes m ↔ (∀ i < l.teams, TeamNative.unscale (m (l.totals+i)) ≤ (l.X₀ : ℚ)/256) ∧
      TeamNative.unscale (l.prefix m l.teams) ≤ (l.X₀ : ℚ)*l.teams/1024 := by
  simp only [Layout.Passes,l.le_teamLimit,l.le_totalLimit]

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderDecodeTotals.lean
section

/-! # Native construction of the cube declaration's column totals

The two counted loops sum the actual claimed row words and store one total
per coordinate. A column accumulator occupies one register; the claimed
row array is preserved. These totals subsequently undergo the least-minimum
check and are derived entirely from the decoded common declaration.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderTotals

open VPVNP.BurstRAM Finset

/-- Prefix of the `j`-th column in the row-major claimed table. -/
def sumAt (mem : ℕ → ℕ) (base dim j k : ℕ) : ℕ :=
  ∑ l ∈ range k, mem (base+l*dim+j)

/-- Shared memory after storing the first `columns` totals. -/
def image (mem : ℕ → ℕ) (base target dim rows columns : ℕ) (x : ℕ) :=
  if target ≤ x ∧ x < target+columns then sumAt mem base dim (x-target) rows else mem x

private theorem store_image (mem : ℕ → ℕ) (base target dim rows j : ℕ) :
    Function.update (image mem base target dim rows j) (target+j) (sumAt mem base dim j rows) =
      image mem base target dim rows (j+1) := by
  funext x
  by_cases he : x = target+j
  · subst x
    simp [image]
  · rw [Function.update_of_ne he]
    have same : (target ≤ x ∧ x < target+j) ↔ (target ≤ x ∧ x < target+(j+1)) := by omega
    simp only [image, same]

/-- Setup for scanning the dense table in column order. -/
def init : Code := .block [.constant 36 1, .constant 37 0]

/-- Reset the row cursor and the column accumulator. -/
def beginColumn : Code := .block [.constant 38 0, .constant 39 0]

/-- Read a single claimed row word and add it to the running column sum. -/
def entry : Code := .block [.binary .mul 40 38 32, .binary .add 40 30 40,
  .binary .add 40 40 37, .load 41 40, .binary .add 39 39 41, .binary .add 38 38 36]

/-- Write a completed column and advance the coordinate cursor. -/
def endColumn : Code := .block [.binary .add 40 31 37, .store 40 39, .binary .add 37 37 36]

/-- One column visits exactly the row count stored in register 33. -/
def column : Code := .seq beginColumn (.seq (.whileLt 38 33 entry) endColumn)

/-- Native table pass, given claimed and total bases in 30 and 31, dimension in
32, and row count in 33. -/
def program : Code := .seq init (.whileLt 37 32 column)

/-- The exact upper bound from the loop guards, arithmetic, probes, and stores. -/
def cost (dim rows : ℕ) : ℕ := 3+dim*(7*rows+7)

private def ready (base target dim rows : ℕ) (z : NatState) :=
  z.reg 30 = base ∧ z.reg 31 = target ∧ z.reg 32 = dim ∧ z.reg 33 = rows ∧ z.reg 36 = 1

private theorem ready_keep {base target dim rows : ℕ} {z : NatState} {c : Code} (env : Arg → ℕ)
    (h : ready base target dim rows z) (pr : c.protects 37 = true) :
    ready base target dim rows (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected _ z pr 30 (by decide)).trans h.1,
    (c.fixedEval_protected _ z pr 31 (by decide)).trans h.2.1,
    (c.fixedEval_protected _ z pr 32 (by decide)).trans h.2.2.1,
    (c.fixedEval_protected _ z pr 33 (by decide)).trans h.2.2.2.1,
    (c.fixedEval_protected _ z pr 36 (by decide)).trans h.2.2.2.2⟩

/-- Execute the complete sparse public header pass. Every claimed word is
read exactly once and each returned total is the corresponding mathematical
column sum, including when the column or row count is zero. -/
theorem run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base target dim rows cap : ℕ)
    (rb : (r 30).val = base) (rt : (r 31).val = target) (rd : (r 32).val = dim)
    (rr : (r 33).val = rows) (one : 1 < 2^w)
    (srcRoom : base+rows*dim ≤ 2^w) (dstRoom : target+dim ≤ 2^w)
    (sep : base+rows*dim ≤ target ∨ target+dim ≤ base)
    (wordRoom : rows*cap < 2^w)
    (bounded : ∀ j < dim, ∀ k < rows, readings m (base+k*dim+j) ≤ cap) :
    BoundedRun pub mac program r m (cost dim rows) fun z =>
      z.mem = image (readings m) base target dim rows dim := by
  let sums := sumAt (readings m) base dim
  let img := image (readings m) base target dim rows
  let P j z := ready base target dim rows z ∧ z.reg 37 = j ∧ z.mem = img j
  have preg j z (h : P j z) : z.reg 37 = j ∧ z.reg 32 = dim := ⟨h.2.1,h.1.2.2.1⟩
  have pstep j (hj : j < dim) (u : Bank w) (mm : Memory w) (hz : P j (.ofWords u mm)) :
      BoundedRun pub mac column u mm (7*rows+6) (P (j+1)) := by
    let Q k z := P j z ∧ z.reg 38 = k ∧ z.reg 39 = sums j k
    have qreg k z (h : Q k z) : z.reg 38 = k ∧ z.reg 33 = rows := ⟨h.2.1,h.1.1.2.2.2.1⟩
    have qstep k (hk : k < rows) (v : Bank w) (mv : Memory w) (hq : Q k (.ofWords v mv)) :
        BoundedRun pub mac entry v mv 6 (Q (k+1)) := by
      let z := NatState.ofWords v mv
      obtain ⟨⟨hr,h37,hm⟩,h38,h39⟩ := hq
      obtain ⟨h30,h31,h32,h33,h36⟩ := hr
      have stride : k*dim+j < rows*dim :=
        (Nat.add_lt_add_left hj _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right dim hk)
      have addr : base+k*dim+j < 2^w := by omega
      have keep : img j (base+k*dim+j) = readings m (base+k*dim+j) := by
        unfold img image
        rw [ite_eq_right (by omega)]
      have load : (NatState.ofWords v mv).mem (base+k*dim+j) = readings m (base+k*dim+j) := (congrFun hm _).trans keep
      have next : sums j (k+1) = sums j k + readings m (base+k*dim+j) := sum_range_succ ..
      have sumFit : sums j (k+1) < 2^w := by
        calc
          _ ≤ ∑ _ ∈ range (k+1), cap :=
            sum_le_sum fun l hl => bounded j hj l ((mem_range.mp hl).trans_le hk)
          _ = (k+1)*cap := by simp
          _ ≤ rows*cap := Nat.mul_le_mul_right cap hk
          _ < _ := wordRoom
      have safe : entry.fixedSafe w (readings pub) z := by
        have vfit : k+1 < 2^w := Nat.lt_of_le_of_lt hk (rr ▸ (r 33).isLt)
        simp (config := {decide := true}) [entry,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
          Code.safeReadOnly,addressOpFits,addressOp,z,h30,h32,h36,h37,h38,h39,load]
        omega
      apply (entry.runFixed pub mac v mv safe).mono le_rfl
      rintro y rfl
      refine ⟨⟨ready_keep _ (z := z) ⟨h30,h31,h32,h33,h36⟩ (by decide),
        (entry.fixedEval_protected _ z (by decide : entry.protects 38 = true) 37 (by decide)).trans h37,hm⟩,?_,?_⟩ <;>
        simp (config := {decide := true}) [entry,Code.block,Code.fixedEval,Code.evalNat,addressOp,
          h30,h32,h36,h37,h38,h39,load,next]
    have start := beginColumn.runFixed pub mac u mm (by
      simp [beginColumn,Code.block,Code.fixedSafe,Code.safeReadOnly])
    have initQ (v : Bank w) (mv : Memory w) (h : NatState.ofWords v mv =
        beginColumn.fixedEval (readings pub) (.ofWords u mm)) : Q 0 (.ofWords v mv) := by
      rw [h]
      refine ⟨⟨ready_keep _ hz.1 (by decide),
        (beginColumn.fixedEval_protected _ _ (by decide : beginColumn.protects 38 = true) 37 (by decide)).trans hz.2.1,
        hz.2.2⟩,?_,?_⟩ <;> simp (config := {decide := true}) [beginColumn,Code.block,Code.fixedEval,Code.evalNat,sums,sumAt]
    have finish (v : Bank w) (mv : Memory w) (hq : Q rows (.ofWords v mv)) :
        BoundedRun pub mac endColumn v mv 3 (P (j+1)) := by
      let z := NatState.ofWords v mv
      obtain ⟨⟨hr,h37,hm⟩,_,h39⟩ := hq
      obtain ⟨h30,h31,h32,h33,h36⟩ := hr
      have safe : endColumn.fixedSafe w (readings pub) z := by
        have inc : j+1 < 2^w := Nat.lt_of_le_of_lt hj (rd ▸ (r 32).isLt)
        simp (config := {decide := true}) [endColumn,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
          Code.safeReadOnly,addressOpFits,addressOp,z,h31,h36,h37]
        omega
      apply (endColumn.runFixed pub mac v mv safe).mono le_rfl
      rintro y rfl
      refine ⟨ready_keep _ (z := z) ⟨h30,h31,h32,h33,h36⟩ (by decide),?_,?_⟩
      · simp (config := {decide := true}) [endColumn,Code.block,Code.fixedEval,Code.evalNat,addressOp,h36,h37]
      · simp (config := {decide := true}) [endColumn,Code.block,Code.fixedEval,Code.evalNat,addressOp,h31,h37,h39,hm,
          img,sums,store_image]
    have stage := start.seq fun v mv hh => (run_counted_loop pub mac 38 33 entry rows 6 Q qreg qstep 0
      (Nat.zero_le _) v mv (initQ v mv hh)).seq finish
    exact stage.mono (by change 2+((rows-0)*(6+1)+1+3) ≤ _; omega) fun _ h => h
  have initial := init.runFixed pub mac r m (by
    change 1 < 2^w ∧ 0 < 2^w
    omega)
  have p0 (u : Bank w) (mm : Memory w) (he : NatState.ofWords u mm = init.fixedEval (readings pub) (.ofWords r m)) :
      P 0 (.ofWords u mm) := by
    rw [he]
    refine ⟨?_,?_,?_⟩
    · simp (config := {decide := true}) [ready,init,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings,rb,rt,rd,rr]
    · simp (config := {decide := true}) [init,Code.block,Code.fixedEval,Code.evalNat]
    · funext x
      simp [init,Code.block,Code.fixedEval,Code.evalNat,img,image,NatState.ofWords]
  have stage := initial.seq fun u mm he => run_counted_loop pub mac 37 32 column dim (7*rows+6) P
    preg pstep 0 (Nat.zero_le _) u mm (p0 u mm he)
  exact stage.mono (by unfold cost; change 2+((dim-0)*(7*rows+6+1)+1) ≤ _; rw [Nat.sub_zero]; exact le_of_eq (by ring)) fun _ h => h.2.2

end RoutingISA.HeaderTotals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePairDirectoryModel.lean
section

/-! # Numeric fields of the ordered label-pair directory

The cube rank uses digits in radix `d²` and the orientation uses the first
coordinate. The remaining comparison bits form the vertex ordinal. All label
digits are read least significant first.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open Finset RoutingISA

/-- Symbol at coordinate `i` of the packed product label. -/
def digit (d x i : ℕ) := x / d^i % d

/-- Rank of the increasing pair of symbols at one coordinate. -/
def pairDigit (d u v i : ℕ) := min (digit d u i) (digit d v i)*d + max (digit d u i) (digit d v i)

/-- One bit recording whether the source symbol is the larger symbol. -/
def flip (d u v i : ℕ) := (decide (digit d v i < digit d u i)).toNat

/-- Rank of the prefix of the sorted symbol pairs. -/
def cubeRank (d u v k : ℕ) := ∑ i ∈ range k, pairDigit d u v i * (d*d)^i

/-- Binary ordinal of the vertex on coordinates beyond the first. -/
def vertexNo (d u v k : ℕ) := ∑ i ∈ range k, if i=0 then 0 else flip d u v i*2^(i-1)

/-- Orientation of the nonempty prefix. -/
def orientation (d u v k : ℕ) := if k=0 then 0 else flip d u v 0

/-- The prefix is a packet precisely if its two labels differ at every scanned symbol. -/
def kind (d u v : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => if digit d u i = digit d v i then 0 else kind d u v i

/-- The numeric kind discriminates full pairs from retained singletons. -/
theorem kind_one_iff (d u v k : ℕ) : kind d u v k = 1 ↔ ∀ i < k, digit d u i ≠ digit d v i := by
  induction k with
  | zero => simp [kind]
  | succ k ih => rw [kind, Nat.forall_lt_succ_right, ← ih]; split <;> simp_all

/-- Bank ordinal of block zero of this oriented packet. -/
def firstPacketIndex (d u v k blocks : ℕ) := (cubeRank d u v k*2 + orientation d u v k)*blocks

/-- The pair rank is a genuine radix-`d²` digit. -/
theorem pairDigit_lt (d u v i : ℕ) (hd : 0 < d) : pairDigit d u v i < d*d := by
  have hu : digit d u i < d := Nat.mod_lt _ hd
  have hv : digit d v i < d := Nat.mod_lt _ hd
  have hlo : min (digit d u i) (digit d v i) + 1 ≤ d := (min_le_left ..).trans_lt hu
  have hhi : max (digit d u i) (digit d v i) < d := max_lt hu hv
  have h := Nat.mul_le_mul_right d hlo
  rw [Nat.succ_mul] at h
  unfold pairDigit
  omega

/-- The accumulated prefix fits the corresponding radix power. -/
theorem cubeRank_lt (d u v k : ℕ) (hd : 0 < d) : cubeRank d u v k < (d*d)^k := by
  induction k with
  | zero => simp [cubeRank]
  | succ k ih =>
    have h := Nat.mul_le_mul_left ((d*d)^k) (Nat.succ_le_of_lt (pairDigit_lt d u v k hd))
    rw [Nat.mul_succ] at h
    simp only [cubeRank, Finset.sum_range_succ, pow_succ]
    change cubeRank d u v k + _ < _
    rw [Nat.mul_comm (pairDigit d u v k)]
    omega

/-- The accumulated vertex ordinal fits in the binary digit bound. -/
theorem vertexNo_lt (d u v k : ℕ) : vertexNo d u v k < 2^k := by
  induction k with
  | zero => simp [vertexNo]
  | succ k ih =>
    have hb : flip d u v k ≤ 1 := Bool.toNat_le _
    have hp : 2^(k-1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := Nat.mul_le_mul_right (2^(k-1)) hb
    simp only [Nat.one_mul] at hm
    simp only [vertexNo, Finset.sum_range_succ, pow_succ]
    change vertexNo d u v k + _ < _
    split <;> omega

/-- Layout loaded from the common frame and declaration header. -/
structure Layout where
  /-- Native frame base. -/
  frame : ℕ
  /-- Declaration-header address from frame word 63. -/
  header : ℕ
  /-- Symbol count per coordinate. -/
  d : ℕ
  /-- Number of product coordinates. -/
  axes : ℕ
  /-- Blocks in each ordered pair. -/
  blocks : ℕ
  /-- First word of the three-field directory. -/
  table : ℕ

/-- Number of product labels. -/
def Layout.Z (l : Layout) := l.d^l.axes

/-- Number of ordered label pairs. -/
def Layout.count (l : Layout) := l.Z*l.Z

/-- Register ABI for the outer pair loop. Register 9 is its counter. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => l.d | 4 => l.axes | 5 => l.Z
  | 6 => l.blocks | 7 => l.table | 8 => l.count | 10 => l.d*l.d | _ => 0

/-- Registers fixed throughout both counted loops. -/
def Layout.Ready (l : Layout) (z : NatState) := ∀ j : Reg, j.val ≤ 10 → j.val ≠ 9 → z.reg j = l.param j.val

/-- Runtime capacities for the actual addresses and ordinary numeric intermediates. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  positive : 0 < l.d
  axes : l.axes < 2^w
  radix : l.d*l.d < 2^w
  vertices : 2^l.axes < 2^w
  /-- Includes the unscaled oriented ordinal even if the number of blocks is zero. -/
  packets : 2*l.count*(l.blocks+1) < 2^w
  directory : l.table + 3*l.count < 2^w
  frame : l.frame+91 < 2^w
  header : l.header+7 < 2^w

/-- The radix-square width and the ordered-pair table have identical capacity. -/
theorem Layout.radixPower (l : Layout) : (l.d*l.d)^l.axes = l.count := by rw [mul_pow]; rfl

/-- Directory field at an absolute linear index. -/
def Layout.entry (l : Layout) (q f : ℕ) : ℕ :=
  let u := q/l.Z
  let v := q%l.Z
  match f with
  | 0 => kind l.d u v l.axes
  | 1 => firstPacketIndex l.d u v l.axes l.blocks
  | _ => vertexNo l.d u v l.axes

/-- Prefix image of the actual directory in shared word memory. -/
structure Image (l : Layout) (orig : ℕ → ℕ) (q : ℕ) (mem : ℕ → ℕ) : Prop where
  fields : ∀ i < q, ∀ f < 3, mem (l.table+3*i+f) = l.entry i f
  outside : ∀ a, (a < l.table ∨ l.table+3*q ≤ a) → mem a = orig a

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePairDirectoryFrame.lean
section

/-! # Loading the native label-pair directory configuration from the real frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Physical frame values for the directory pass. Blocks are loaded indirectly
from the eighth word of the declaration header. -/
structure Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop where
  alphabet : m (l.frame+56) = l.Z
  symbols : m (l.frame+59) = l.d
  axes : m (l.frame+60) = l.axes
  header : m (l.frame+63) = l.header
  blocks : m (l.header+7) = l.blocks
  table : m (l.frame+91) = l.table

/-- Set the three small constants, load the true public field values, and
compute the squared digit radix and the number of ordered label pairs. -/
def setup : Code := .block [.constant 0 0,.constant 1 1,.constant 2 2,
  readFrame 3 62 63 59, readFrame 4 62 63 60, readFrame 5 62 63 56,
  readFrame 11 62 63 63, .constant 63 7,.binary .add 62 11 63,.load 6 62,
  readFrame 7 62 63 91,.binary .mul 8 5 5,.binary .mul 10 3 3]

set_option maxHeartbeats 2000000 in
/-- The fixed setup returns the exact ABI used by the pair loops and leaves
the shared memory unchanged. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have fs (dst : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 91) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe dst f _ z w (by rw [hp]; have := fit.frame; omega)
  have hc : l.Z*l.Z < 2^w := by change l.count < _; have := fit.directory; omega
  have h7 : 7 < 2^w := by have := fit.header; omega
  have h2 : 2 < 2^w := by omega
  have h1 : 1 < 2^w := by omega
  have h0 : 0 < 2^w := Nat.two_pow_pos _
  apply (setup.runFixed pub mac s m ?_).mono le_rfl
  · rintro z rfl
    constructor
    · intro j hj hn
      rcases j with ⟨j, hj'⟩
      change j ≤ 10 at hj
      change j ≠ 9 at hn
      interval_cases j <;> simp_all (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,readFrame_fixedEval,NatState.ofWords,Layout.param,Layout.count,fields.symbols,fields.axes,
        fields.alphabet,fields.header,fields.table,fields.blocks]
    · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,readFrame_fixedEval,NatState.ofWords,hp,fields.header,fields.alphabet,fields.symbols,
      fs _ _ _ (by decide : (59 : Word 8).val ≤ 91), fs _ _ _ (by decide : (60 : Word 8).val ≤ 91),
      fs _ _ _ (by decide : (56 : Word 8).val ≤ 91), fs _ _ _ (by decide : (63 : Word 8).val ≤ 91),
      fs _ _ _ (by decide : (91 : Word 8).val ≤ 91),fit.header,fit.radix,hc,h7,h2,h1,h0]

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingLoop.lean
section

/-! # Native ordered-pair scan of both cable padding intervals

The endpoint code may have a different cost on every row and side. The bound sums
those costs, so a long interval contributes only at a site that actually visits it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM Finset

/-- Check the source end, then the destination end, and advance the directory cursor. -/
def pairStep (endpoint : Bool → Code) : Code :=
  .seq (endpoint false) (.seq (endpoint true) (.binary .add 13 13 1))

/-- A runtime loop over the ordered-pair directory in register 5. -/
def forPairs (endpoint : Bool → Code) : Code :=
  .seq (.copy 13 0) (.whileLt 13 5 (pairStep endpoint))

/-- One copy, a final loop test, and per row one guard, one increment, and both endpoints. -/
def pairBudget (count : ℕ) (cost : ℕ → Bool → ℕ) : ℕ :=
  2 + ∑ i ∈ range count, (cost i false + cost i true + 2)

/-- The native ordered-pair loop returns precisely when both ends pass at every
row. In particular, the output of the first endpoint is the input to the second,
and the arithmetic increment is checked at the physical word width. -/
theorem test_forPairs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (endpoint : Bool → Code) (count : ℕ) (cost : ℕ → Bool → ℕ) (good : ℕ → Bool → Prop)
    (stable : NatState → Prop)
    (regs : ∀ z, stable z → z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 5 = count)
    (write : ∀ z v, stable z → stable ⟨Function.update z.reg 13 v,z.mem⟩)
    (check : ∀ i < count, ∀ side s m, stable (.ofWords s m) → (s 13).val = i →
      TestRun pub mac (endpoint side) s m (cost i side) (good i side)
        (fun z => stable z ∧ z.reg 13 = i))
    (s : Bank w) (m : Memory w) (hs : stable (.ofWords s m)) :
    TestRun pub mac (forPairs endpoint) s m (pairBudget count cost)
      (∀ i < count, ∀ side, good i side) (fun z => stable z ∧ z.reg 13 = count) := by
  let Inv (i : ℕ) (z : NatState) := stable z ∧ z.reg 13 = i
  let budget (i : ℕ) := cost i false + (cost i true + 1)
  have bound : count < 2^w := (regs _ hs).2.2 ▸ (s 5).isLt
  have increment (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (h : Inv i (.ofWords t mt)) :
      TestRun pub mac (.binary .add 13 13 1) t mt 1 True (Inv (i+1)) := by
    let z := NatState.ofWords t mt
    have one : z.reg 1 = 1 := (regs z h.1).2.1
    have cursor : z.reg 13 = i := h.2
    have safe : (Code.binary .add 13 13 1).fixedSafe w (readings pub) z := by
      change z.reg 13 + z.reg 1 < 2^w
      omega
    apply (((Code.binary .add 13 13 1).runFixed pub mac t mt safe).asTest rfl).mono le_rfl Iff.rfl
    rintro _ rfl
    change Inv (i+1) ⟨Function.update z.reg 13 (z.reg 13 + z.reg 1), z.mem⟩
    rw [cursor,one]
    exact ⟨write z (i+1) h.1,by simp⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (h : Inv i (.ofWords t mt)) :
      TestRun pub mac (pairStep endpoint) t mt (budget i) (∀ side, good i side) (Inv (i+1)) := by
    have a := (check i hi false t mt h.1 h.2).seq (fun u mu hu =>
      (check i hi true u mu hu.1 hu.2).seq (fun v mv hv => increment i hi v mv hv))
    apply a.mono le_rfl _ fun _ => id
    exact ⟨fun ⟨hf,ht,_⟩ side => by cases side <;> assumption,fun hg => ⟨hg false,hg true,trivial⟩⟩
  have initial : TestRun pub mac (.copy 13 0) s m 1 True (Inv 0) := by
    apply (((Code.copy 13 0).runFixed pub mac s m trivial).asTest rfl).mono le_rfl Iff.rfl
    rintro _ rfl
    let z := NatState.ofWords s m
    change Inv 0 ⟨Function.update z.reg 13 (z.reg 0),z.mem⟩
    rw [(regs z hs).1]
    exact ⟨write z 0 hs,by simp⟩
  have walk := initial.seq (fun t mt ht =>
    test_counted_loop 13 5 (pairStep endpoint) count budget (fun i => ∀ side, good i side)
      Inv (fun _ z h => ⟨h.2,(regs z h.1).2.2⟩) step 0 (Nat.zero_le _) t mt ht)
  apply walk.mono _ _ fun _ => id
  · simp only [Nat.Ico_zero_eq_range,budget,pairBudget,Nat.add_assoc,Nat.reduceAdd]
    omega
  · exact ⟨fun h i hi => h.2 i (Nat.zero_le _) hi,fun h => ⟨trivial,fun i _ hi => h i hi⟩⟩

/-- Summing endpoint allowances charges the per-bit cost only to the number of
owned slots and the metadata cost only to the number of ordered pairs. -/
theorem pairBudget_le (count overhead perBit : ℕ) (cost owned : ℕ → Bool → ℕ)
    (cap : ∀ i < count, ∀ side, cost i side ≤ overhead + perBit * owned i side) :
    pairBudget count cost ≤ 2 + count * (2*overhead+2) +
      perBit * ∑ i ∈ range count, (owned i false + owned i true) := by
  unfold pairBudget
  calc
    _ ≤ 2 + ∑ i ∈ range count, ((2*overhead+2) + perBit * (owned i false + owned i true)) := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro i hi
      have a := cap i (mem_range.mp hi) false
      have b := cap i (mem_range.mp hi) true
      rw [Nat.mul_add]
      omega
    _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,Nat.add_assoc,Nat.mul_add]

/-- A loop of deterministic endpoint checks has a unique event trace and return state. -/
theorem forPairs_deterministic (endpoint : Bool → Code)
    (hd : ∀ side, (endpoint side).deterministic = true) : (forPairs endpoint).deterministic = true := by
  simp [forPairs,pairStep,Code.deterministic,hd]

/-- Every event of a successful unsigned padding scan has sign plus and empty choices. -/
theorem forPairs_unsigned (endpoint : Bool → Code)
    (hu : ∀ side, (endpoint side).unsigned = true) : (forPairs endpoint).unsigned = true := by
  simp [forPairs,pairStep,Code.unsigned,hu]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelISAEdgeRows.lean
section

/-! # Identifying native cable contributions with the public mean numerators -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice

/-- The width descriptor viewed from its source (direction zero) or its destination. -/
def orientedCable {C : Type*} (dir : ℕ) (c other : C) (width : ℕ) : Traffic C :=
  if dir = 0 then .cable c other width else .cable other c width

/-- The two integers computed by the native edge fragment are the scaled
conditional bin means before and after the trial. The old prefix fixes the
opposite endpoint exactly when its ordinal precedes the current cell. -/
theorem edgeContrib_rows {n z : ℕ} (s : Finset (Fin n)) (x : Fin n → Fin (z+1))
    (c other : Fin n) (v u j : Fin (z+1)) (dir width : ℕ) (hc : c ∉ s)
    (hne : other ≠ c) (hprefix : other ∈ s ↔ other < c) :
    let own := if dir = 0 then u.val else j.val
    let opp := if dir = 0 then j.val else u.val
    let b := edgeBefore (z+1) c.val other.val (x other).val opp width
    let row := orientedCable dir c other width
    b = rowNat s x (.inl (u,j)) row ∧
      edgeAfter (z+1) v.val own b =
        rowNat (insert c s) (Function.update x c v) (.inl (u,j)) row := by
  dsimp only
  by_cases hd : dir = 0 <;> by_cases ho : other < c
  all_goals
    have hm : other ∈ s ↔ other.val < c.val := hprefix
    simp only [hd,ite_true,ite_false,orientedCable,rowNat,edgeBefore,edgeAfter,factor,
      hc,Finset.mem_insert,Function.update_self,Function.update_of_ne hne,hne,
      hm,Fin.ext_iff,← Fin.lt_def,ho,false_or,or_false]
  all_goals split_ifs <;> simp_all

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end
