-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.VPVNP.HCForward
import OAI.Computability.BorderVNP.CubeISAOwnedDigits
import OAI.Computability.BorderVNP.CubeGroupChargeBounds
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.CubeISALengthScan
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank

-- OAI/Computability/BorderVNP/CrossingThreeJunction.lean
section

/-!
# Local tables for the split crossing tensor

Each terminal cable copies its external word. The opposite junction reads the opposite
terminals and every bridge. The two split junctions read only their respective terminals
and bridges, and both read the same rank word. Unused rank words contribute zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators Classical
open VPVNP

/-- A fixed labeling of the possible words on one cable. -/
noncomputable def cableLabels (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Extend a rank factor to all words of the minimal integral bit width, assigning zero to
unused words. -/
noncomputable def rankEntry {K : Type*} [Zero K] {r : ℕ} (f : Fin r → K)
    (w : Fin (Nat.clog 2 r) → Bool) : K :=
  if h : (cableLabels _ w).val < r then f ⟨(cableLabels _ w).val, h⟩ else 0

/-- Summing the product of two padded rank factors preserves the original rank contraction. -/
theorem sum_rankEntry_mul {K : Type*} [CommSemiring K] {r : ℕ} (f g : Fin r → K) :
    ∑ w, rankEntry f w * rankEntry g w = ∑ i, f i * g i := by
  classical
  let e := (Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2) r)).trans
    (cableLabels _).symm.toEmbedding
  let t (w : Fin (Nat.clog 2 r) → Bool) := rankEntry f w * rankEntry g w
  change ∑ w, t w = _
  calc
    _ = ∑ w ∈ Finset.univ.map e, t w := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      have h : ¬ (cableLabels _ w).val < r := by
        intro hin
        apply hw
        apply Finset.mem_map.mpr
        refine ⟨⟨(cableLabels _ w).val, hin⟩, Finset.mem_univ _, ?_⟩
        apply (cableLabels _).injective
        simp [e]
      simp [t, rankEntry, h]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      simp [t, rankEntry, e, i.isLt]

/-- The index assigned to each terminal or bridge on a side of the crossing. -/
def sideLabels {D p q : ℕ} (x : Fin D → Fin q) (bridge : Fin p → Fin q) :
    (Fin D ⊕ Fin p) → Fin q := Sum.elim x bridge

variable {D p m r : ℕ} (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1)

local notation "N" => junctionNetwork m r negative I moveLeft z hz
local notation "Word" => Fin m → Bool
local notation "RankWord" => Fin (Nat.clog 2 r) → Bool

private abbrev Visible (side : Bool) :=
  ∀ e : {e : (N).Edge // (N).src e = .inr (.inr side) ∨ (N).dst e = .inr (.inr side)},
    Fin ((N).width e.val) → Bool

private def cutWord {side : Bool}
    (a : Visible (m := m) (r := r) negative I moveLeft z hz side) :
    (i : Fin D ⊕ Fin p) → decide (i ∈ I) = side → Word
  | .inl j, hj => a ⟨.inl (j, negative j), Or.inr (by simp [junctionNetwork, hj])⟩
  | .inr j, hj => a ⟨.inr (.inl j), Or.inr (by simp [junctionNetwork, hj])⟩

/-- All local tensors in the three-junction representation. A terminal equality table
forces a unique copy on its cable, and the cut uses zero-padded left and right factors. -/
noncomputable def junctionTables {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K) : (N).Tables K
  | .inl port, a, x => if a ⟨.inl port, Or.inl rfl⟩ = x ⟨port, rfl⟩ then 1 else 0
  | .inr (.inl ()), a, _ => opposite (sideLabels
      (fun i => cableLabels _ (a ⟨.inl (i, !negative i), Or.inr (by cases h : negative i <;> simp [junctionNetwork, h])⟩))
      (fun j => cableLabels _ (a ⟨.inr (.inl j), Or.inl rfl⟩)))
  | .inr (.inr true), a, _ => rankEntry (fun k => F.left (fun i => cableLabels _
      (cutWord negative I moveLeft z hz a i.val (decide_eq_true i.property))) k)
      (a ⟨.inr (.inr ()), Or.inl rfl⟩)
  | .inr (.inr false), a, _ => rankEntry (fun k => F.right k (fun i => cableLabels _
      (cutWord negative I moveLeft z hz a i.val (decide_eq_false (Finset.mem_compl.mp i.property)))))
      (a ⟨.inr (.inr ()), Or.inr rfl⟩)

private def assembleAssignment (x : (Fin D × Bool) → Word) (j : Fin p → Word) (k : RankWord) :
    (N).Assignment
  | .inl t => x t
  | .inr (.inl b) => j b
  | .inr (.inr ()) => k

private def junctionAssignmentEquiv :
    (((Fin D × Bool) → Word) × (Fin p → Word) × RankWord) ≃ (N).Assignment where
  toFun a := assembleAssignment negative I moveLeft z hz a.1 a.2.1 a.2.2
  invFun a := (fun i => a (.inl i), fun b => a (.inr (.inl b)), a (.inr (.inr ())))
  left_inv _ := rfl
  right_inv a := by funext e; rcases e with t | ⟨b | ⟨⟩⟩ <;> rfl

private theorem cutWord_assemble {side : Bool} (x : (Fin D × Bool) → Word) (j : Fin p → Word)
    (k : RankWord) (i : Fin D ⊕ Fin p) (hi : decide (i ∈ I) = side) :
    cutWord negative I moveLeft z hz
      (fun e => assembleAssignment negative I moveLeft z hz x j k e.val) i hi =
      Sum.elim (fun t => x (t, negative t)) j i := by
  cases i <;> rfl

/-- Decode the selected terminals and a bridge assignment into the party labels of a side. -/
noncomputable def junctionLabels (m : ℕ) (negative : Fin D → Bool) (x : Ports (fun _ : Fin D × Bool => m))
    (j : Fin p → Fin (2 ^ m)) : (Fin D ⊕ Fin p) → Fin (2 ^ m) :=
  sideLabels (fun i => cableLabels m (x (i, negative i))) j

set_option backward.isDefEq.respectTransparency false in
private theorem assignment_product {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K)
    (x x' : (Fin D × Bool) → Word) (j : Fin p → Word) (k : RankWord) :
    ∏ v : (N).Site, (N).read (junctionTables negative I moveLeft z hz F opposite)
      (assembleAssignment negative I moveLeft z hz x' j k) x v =
      (if x' = x then 1 else 0) * (opposite (junctionLabels m (fun i => !negative i) x' (fun b => cableLabels m (j b))) *
        (rankEntry (fun a => F.left (fun i => junctionLabels m negative x' (fun b => cableLabels m (j b)) i.val) a) k *
         rankEntry (fun a => F.right a (fun i => junctionLabels m negative x' (fun b => cableLabels m (j b)) i.val)) k)) := by
  classical
  change (∏ v : (Fin D × Bool) ⊕ (Unit ⊕ Bool), (N).read _ _ x v) = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  have hcut (i : Fin D ⊕ Fin p) : cableLabels m (Sum.elim (fun t => x' (t, negative t)) j i) =
      junctionLabels m negative x' (fun b => cableLabels m (j b)) i := by cases i <;> rfl
  simp only [Network.read, junctionTables, Fintype.prod_unique]
  simp_rw [cutWord_assemble, hcut]
  have hterm : (∏ t : Fin D × Bool, (if x' t = x t then (1 : K) else 0)) =
      (if x' = x then 1 else 0) := by
    rw [Fintype.prod_boole]
    congr 1
    exact propext funext_iff.symm
  rw [← hterm]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  by_cases ht : x' t = x t <;> simp [assembleAssignment, ht]

set_option backward.isDefEq.respectTransparency false in
/-- Contracting the three junctions first sums over the shared rank label and then
sums over all bridges. Each valid terminal assignment contributes exactly once. -/
theorem junctionNetwork_value {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K) (x : Ports (fun _ : Fin D × Bool => m)) :
    (N).value (junctionTables negative I moveLeft z hz F opposite) x =
      ∑ j, opposite (junctionLabels m (fun i => !negative i) x j) *
        F.matrix (fun i => junctionLabels m negative x j i.val)
          (fun i => junctionLabels m negative x j i.val) := by
  classical
  unfold Network.value
  rw [← (junctionAssignmentEquiv (m := m) (r := r) negative I moveLeft z hz).sum_comp]
  change (∑ a : (((Fin D × Bool) → Word) × (Fin p → Word) × RankWord), ∏ v : (N).Site, (N).read _ (assembleAssignment negative I moveLeft z hz a.1 a.2.1 a.2.2) x v) = _
  simp only [Fintype.sum_prod_type, assignment_product,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [← Finset.mul_sum, sum_rankEntry_mul]
  let e := Equiv.piCongrRight (fun _ : Fin p => cableLabels m)
  exact e.sum_comp (fun j => opposite (junctionLabels m (fun i => !negative i) x j) *
    F.matrix (fun i => junctionLabels m negative x j i.val) (fun i => junctionLabels m negative x j i.val))

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedPacketRank.lean
section

/-! # Stable packet ordinals in the global bank

The address is independent of which symbol row or team discovers a packet.
Each coordinate contributes its increasing pair in base `d²`; orientation
and block number are the two final fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- Global packet index in the row-major cube, orientation and block bank. -/
def packetIndex (p : Packet n d blocks) : ℕ :=
  ((finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)).val * 2 +
    p.1.2.toNat) * blocks + p.2.val

private theorem rank_tail (t : Fin (packetTrials n d blocks)) :
    (finFunctionFinEquiv (fun j => finProdFinEquiv ((packetDigits n d blocks t).1.1 j))).val =
      t.val / blocks / 2 := by
  let code := (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1
  have he (j : Fin n) : finProdFinEquiv ((packetDigits n d blocks t).1.1 j) =
      finFunctionFinEquiv.symm code j := Equiv.apply_symm_apply ..
  rw [funext he, Equiv.apply_symm_apply]
  rfl

/-- Arithmetic address computed on a packet trial. -/
def trialPacketIndex (d place blocks lo hi trial : ℕ) : ℕ :=
  (insertDigit (d*d) place (lo*d+hi) (trial / blocks / 2) * 2 +
    trial / blocks % 2) * blocks + trial % blocks

/-- Reading the index on a valid local trial produces the same global index
as directly reading the resulting physical packet. -/
theorem trialPacketIndex_eq (i : Fin (n+1)) (s : Symbols d)
    (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val.val =
      packetIndex (packetRowEquiv i s t).val := by
  let x := packetDigits n d blocks t.val
  let p := (packetRowEquiv i s t).val
  have codes : (fun j => finProdFinEquiv (p.1.1 j).val) =
      i.insertNth (α := fun _ => Fin (d*d)) (finProdFinEquiv s.val)
        (fun j => finProdFinEquiv (x.1.1 j)) := by
    apply Fin.eq_insertNth_iff.mpr
    exact ⟨by simp [p, packetRowEquiv], by ext j; simp [p, packetRowEquiv, Fin.removeNth, x]⟩
  have orientation : x.1.2.toNat = t.val.val / blocks % 2 := by
    rw [(packetDigits_values t.val).2.1]
    have hr := Nat.mod_lt (t.val.val / blocks) (by decide : 0 < 2)
    by_cases h : t.val.val / blocks % 2 = 1
    · simp [h]
    · simp [h]; omega
  change _ = ((finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)).val * 2 +
    x.1.2.toNat) * blocks + x.2.val
  rw [codes, rank_insertNth, rank_tail, orientation, (packetDigits_values t.val).1]
  simp [trialPacketIndex, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Different packets always have distinct canonical indices, including when
the traversals see the same packet from two incident symbols. -/
theorem packetIndex_injective : Function.Injective (@packetIndex n d blocks) := by
  let encode (p : Packet n d blocks) : Fin ((d*d)^(n+1)*2*blocks) :=
    finProdFinEquiv (finProdFinEquiv (finFunctionFinEquiv
      (fun j => finProdFinEquiv (p.1.1 j).val), finTwoEquiv.symm p.1.2), p.2)
  have val (p : Packet n d blocks) : (encode p).val = packetIndex p := by
    have h (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
    simp only [encode, finProdFinEquiv, Equiv.coe_fn_mk, h, packetIndex]
    ring
  intro p q eqn
  have he : encode p = encode q := Fin.ext ((val p).trans (eqn.trans (val q).symm))
  have parts := finProdFinEquiv.injective he
  have fields := finProdFinEquiv.injective (congrArg Prod.fst parts)
  have hblock : p.2 = q.2 := congrArg (fun x : Fin ((d*d)^(n+1)*2) × Fin blocks => x.2) parts
  have horient : p.1.2 = q.1.2 := finTwoEquiv.symm.injective (congrArg (fun x : Fin ((d*d)^(n+1)) × Fin 2 => x.2) fields)
  refine Prod.ext (Prod.ext (funext fun j => Subtype.ext ?_) horient) hblock
  exact finProdFinEquiv.injective (congrFun (finFunctionFinEquiv.injective (congrArg Prod.fst fields)) j)

/-- Every candidate address, including a rejected one, fits in the padded
global packet bank. Thus a single interval allocation covers the entire scan. -/
theorem trialPacketIndex_lt (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks)) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val <
      (d*d)^(n+1)*2*blocks := by
  let low := finProdFinEquiv.symm t
  let upper := finProdFinEquiv.symm low.1
  let full : Fin ((d*d)^(n+1)) := finFunctionFinEquiv (i.insertNth (α := fun _ => Fin (d*d))
    (finProdFinEquiv s.val) (finFunctionFinEquiv.symm upper.1))
  let addr := finProdFinEquiv (finProdFinEquiv (full, upper.2), low.2)
  have hf : full.val = insertDigit (d*d) ((d*d)^i.val) (s.val.1.val*d+s.val.2.val)
      (t.val/blocks/2) := by
    dsimp only [full]
    rw [rank_insertNth, Equiv.apply_symm_apply]
    change insertDigit _ _ (s.val.2.val + d*s.val.1.val) _ = _
    rw [show s.val.2.val + d*s.val.1.val = s.val.1.val*d+s.val.2.val by ring]
    rfl
  have eqn : addr.val = trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val := by
    change t.val%blocks + blocks*(t.val/blocks%2 + 2*full.val) = _
    rw [hf]
    unfold trialPacketIndex
    ring
  exact eqn ▸ addr.isLt

/-- A bounded packet-bank interval supplies the word bound for address
preparation on every local counter, independently of the grouping row. -/
theorem trialPacketBase_lt {w stride base : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (t : Fin (packetTrials n d blocks)) (hs : 0 < stride)
    (allocation : base + (d*d)^(n+1)*2*blocks*stride ≤ 2^w) :
    base + trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val * stride < 2^w :=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (trialPacketIndex_lt i s t) hs) _).trans_le allocation

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedAddress.lean
section

/-! # Native address preparation on one local packet trial

The unmodified low registers carry the alphabet, grouping-coordinate power,
block count, two ordered symbols, bank stride, base, and local cursor. The
fragment returns the packet base in register 24, its orientation in 25,
its stable index in 26 and its other-coordinate digit string in 29.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Prepare the packet index and bank address from the current owned-row cursor. -/
def preparePacket : Code := .block [
  .binary .mod 28 18 13, .binary .div 29 18 13,
  .binary .mod 25 29 2, .binary .div 29 29 2,
  .binary .mul 30 14 10, .binary .add 30 30 15,
  .binary .mod 31 29 12, .binary .div 32 29 12,
  .binary .mul 32 11 32, .binary .add 32 30 32, .binary .mul 32 12 32,
  .binary .add 26 31 32, .binary .mul 26 26 2, .binary .add 26 26 25,
  .binary .mul 26 26 13, .binary .add 26 26 28, .binary .mul 24 26 16,
  .binary .add 24 17 24]

private theorem partsFit {w d place blocks lo hi t stride base : ℕ}
    (hp : 0 < place) (hb : 0 < blocks) (hs : 0 < stride)
    (bound : base + trialPacketIndex d place blocks lo hi t * stride < 2^w) :
    let x := t / blocks / 2
    let v := lo*d+hi
    let y := d*d*(x/place)
    let z := place*(v+y)
    let a := x%place+z
    let o := a*2+t/blocks%2
    let k := o*blocks+t%blocks
    lo*d < 2^w ∧ v < 2^w ∧ y < 2^w ∧ v+y < 2^w ∧ z < 2^w ∧
      a < 2^w ∧ a*2 < 2^w ∧ o < 2^w ∧ o*blocks < 2^w ∧ k < 2^w ∧ k*stride < 2^w := by
  dsimp only
  unfold trialPacketIndex insertDigit at bound
  have left (x y : ℕ) (hy : 0 < y) : x ≤ x*y := Nat.le_mul_of_pos_right _ hy
  have right (x y : ℕ) (hy : 0 < y) : x ≤ y*x := Nat.le_mul_of_pos_left _ hy
  generalize hx : t / blocks / 2 = x at *
  generalize hq : d*d*(x/place) = y at *
  generalize ho : t/blocks%2 = o at *
  generalize hr : t%blocks = r at *
  have h₁ := left (((x%place+place*(lo*d+hi+y))*2+o)*blocks+r) stride hs
  have h₂ := left ((x%place+place*(lo*d+hi+y))*2+o) blocks hb
  have h₃ := right (lo*d+hi+y) place hp
  omega

/-- The eighteen native operations return the global packet address and retain
the registers below 24 and the entire memory. The single allocation bound covers
all products and sums in the calculation. -/
theorem preparePacket_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {d place blocks lo hi trial stride base : ℕ}
    (r2 : readings s 2 = 2) (r10 : readings s 10 = d) (r11 : readings s 11 = d*d)
    (r12 : readings s 12 = place) (r13 : readings s 13 = blocks)
    (r14 : readings s 14 = lo) (r15 : readings s 15 = hi)
    (r16 : readings s 16 = stride) (r17 : readings s 17 = base) (r18 : readings s 18 = trial)
    (hp : 0 < place) (hb : 0 < blocks) (hs : 0 < stride)
    (bound : base + trialPacketIndex d place blocks lo hi trial * stride < 2^w) :
    BoundedRun pub macros preparePacket s m 18 (fun z =>
      let k := trialPacketIndex d place blocks lo hi trial
      z.reg 24 = base+k*stride ∧ z.reg 25 = trial/blocks%2 ∧ z.reg 26 = k ∧
      z.reg 29 = trial/blocks/2 ∧ (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧
      z.mem = readings m) := by
  let st := NatState.ofWords s m
  have fit := partsFit hp hb hs bound
  dsimp only at fit
  have safe : preparePacket.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [preparePacket, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOp, addressOpFits, st, NatState.ofWords,
      r2,r10,r11,r12,r13,r14,r15,r16,r17,r18, hp, hb]
    unfold trialPacketIndex insertDigit at bound
    tauto
  apply (preparePacket.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  refine ⟨?_,?_,?_,?_,fun j hj => preparePacket.fixedEval_protected _ st (by decide) j hj, rfl⟩ <;>
    simp (config := {decide := true}) [preparePacket, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,
      trialPacketIndex, insertDigit]

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALengthImage.lean
section

/-! # The row-array and coordinate checks on physical cube declarations

Unordered pairs use their smaller symbol first. A full array has one row
at each square-grid position and a zero row at every unused position below
the diagonal. A single local row can also be checked separately by the same code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Physical

variable {n d : ℕ}

/-- Row-major ordinal, with the coordinate varying fastest. -/
def entryOrder (d a : ℕ) : (Fin d × Fin d) × Fin a ≃ Fin (d*d*a) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- Ordinary word offset of the entry in the square symbol-pair table. -/
theorem entryOrder_val (s t : Fin d) (j : Fin (n+1)) :
    (entryOrder d (n+1) ((s,t),j)).val = (s.val*d+t.val)*(n+1)+j.val := by
  change j.val+(n+1)*(t.val+d*s.val) = _
  ac_rfl

/-- Image of an unordered-pair row array, including its zero padding. -/
def StoredRows (mem : ℕ → ℕ) (base : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) : Prop :=
  ∀ (s t : Fin d) (j : Fin (n+1)), mem (base + (entryOrder d (n+1) ((s,t),j)).val) =
    if s ≤ t then rows (Sym2.mk s t) j else 0

/-- A word-by-word scan of the two dense arrays agrees precisely on the finite
unordered-pair declarations, including diagonal pairs and an empty alphabet. -/
theorem rowsAgree_iff (l : Layout) (mem : ℕ → ℕ) {actual claimed : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (count : l.entries = d*d*(n+1)) (left : StoredRows mem l.actual actual)
    (right : StoredRows mem l.claimed claimed) :
    RowsAgree l mem ↔ ∀ r j, claimed r j = actual r j := by
  constructor
  · intro eq r j
    let p := Sym2.sortEquiv r
    let k := entryOrder d (n+1) (p.val,j)
    have hk : k.val < l.entries := by rw [count]; exact k.isLt
    have h := eq k.val hk
    have hr : Sym2.mk p.val.1 p.val.2 = r := Sym2.sortEquiv.symm_apply_apply r
    have a := left p.val.1 p.val.2 j
    have b := right p.val.1 p.val.2 j
    rw [ite_eq_left p.property,hr] at a b
    exact b.symm.trans (h.symm.trans a)
  · intro eq i hi
    have range : i < d*d*(n+1) := count ▸ hi
    obtain ⟨⟨⟨s,t⟩,j⟩,h⟩ := (entryOrder d (n+1)).surjective ⟨i,range⟩
    have e : (entryOrder d (n+1) ((s,t),j)).val = i := congrArg Fin.val h
    rw [← e,left,right,eq]

/-- On a single symbol row the local scan checks exactly its coordinate entries. -/
theorem localRowsAgree_iff (l : Layout) (mem : ℕ → ℕ) (actual claimed : Fin (n+1) → ℕ)
    (count : l.entries = n+1) (left : ∀ j : Fin (n+1), mem (l.actual+j.val) = actual j)
    (right : ∀ j : Fin (n+1), mem (l.claimed+j.val) = claimed j) :
    RowsAgree l mem ↔ ∀ j, claimed j = actual j := by
  constructor
  · intro h j
    simpa [left,right] using (h j.val (by rw [count]; exact j.isLt)).symm
  · intro h j hj
    let k : Fin (n+1) := ⟨j,count ▸ hj⟩
    exact (left k).trans ((h k).symm.trans (right k).symm)

variable {blocks K h : ℕ}

/-- The physical table stores the actual selector subtotals, the claimed rows and
the crossing counts of the selected packets and singleton wires. -/
structure PhysicalImage (l : Layout) (mem : ℕ → ℕ) (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d) : Prop where
  /-- Number of entries in the full padded array. -/
  count : l.entries = d*d*(n+1)
  /-- Number of coordinates. -/
  dimension : l.coordinates = n+1
  /-- Coordinate word carried by the public declaration. -/
  coordinate : l.chosen = D.1.val
  /-- Row values recomputed from the actual packet and singleton contributions. -/
  actual : StoredRows mem l.actual (Cube.subtotals itemRow (crossCount b s select) D.1)
  /-- Advertised pair rows as addressed by the scan. -/
  claimed : StoredRows mem l.claimed D.2
  /-- Actual directional crossing counts. -/
  totals : ∀ j : Fin (n+1), mem (l.totals+j.val) = cutWidth b s select j

/-- The native equality and minimum tests are precisely the paper's passing
declaration predicate on its concrete physical table. -/
theorem PhysicalImage.passes {l : Layout} {mem : ℕ → ℕ} {b s : ℕ}
    {select : Packet n d blocks → Selector n K h} {D : LengthDeclaration n d}
    (image : PhysicalImage l mem b s select D) :
    RowsAgree l mem ∧ Least l mem ↔ passesLengths b s select D := by
  rw [rowsAgree_iff l mem image.count image.actual image.claimed,least_iff_first l mem image.dimension,
    image.coordinate, show (fun i : Fin (n+1) => mem (l.totals+i.val)) = cutWidth b s select from
      funext image.totals, Fin.val_inj]
  change _ ↔ (∀ r j, D.2 r j = Cube.subtotals itemRow (crossCount b s select) D.1 r j) ∧ _
  constructor <;> rintro ⟨row,minimal⟩ <;> refine ⟨row,?_⟩
  · simpa only [row,sum_pair_lengths] using minimal
  · simpa only [row,sum_pair_lengths] using minimal

/-- Full native verification of the physical declaration, with measured word
ticks, preservation of memory, and rejection of every incorrect declaration. -/
theorem physical_check_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (regs : Bank w) (m : Memory w) (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (fit : Fits w (readings pub) (readings m))
    (image : PhysicalImage (layout (readings pub) (readings m)) (readings m) b s select D) :
    TestRun pub mac check regs m
      (rowSetup.slots + (d*d*(n+1))*(rowBody.slots+1)+1 +
       (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2))
      (passesLengths b s select D) (Kept (readings regs) (readings m)) :=
  (check_run regs m fit).mono (by rw [image.count,image.dimension]) image.passes (fun _ hp => hp)

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderOffsets.lean
section

/-! # Compact offsets of the cube declaration in the common header

The coordinate word comes first. The remaining words visit sorted symbol
pairs in row-major order with candidate cuts varying fastest. The native
dense row table includes a zero lower triangle, but this triangle consumes
no input bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open RoutingISA.CubeLengths

/-- Whether dense row-major field `k` belongs to the unordered-pair triangle. -/
def upper (d a k : ℕ) : Prop := k/a/d ≤ k/a%d

instance (d a k : ℕ) : Decidable (upper d a k) := inferInstanceAs (Decidable (_ ≤ _ : Prop))

/-- The number of actual declaration fields preceding the dense table cursor. -/
def fieldsBefore (d a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => fieldsBefore d a k + (decide (upper d a k)).toNat

/-- Address of the next actual field at this dense cursor. -/
def fieldStart (source d a cw rw k : ℕ) : ℕ := source+cw+fieldsBefore d a k*rw

/-- Division and remainder in the native loop test exactly the ordered pair
used by the square table's finite enumeration. -/
theorem upper_iff {d a : ℕ} (k : Fin (d*d*a)) :
    upper d a k.val ↔ ((entryOrder d a).symm k).1.1 ≤ ((entryOrder d a).symm k).1.2 := Iff.rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedEndpoints.lean
section

/-! # Native endpoint addresses of a singleton trial

The ordered row symbols are inserted into the two tail addresses before the
singleton filter tests the pair. These are exactly the public base-`d` codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Both native endpoint addresses coincide with the full public product labels
of the trial, including labels on a diagonal row. -/
theorem singleEndpointCodes {n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) :
    let u := (singleOrderedPairs i a b t).val
    (finFunctionFinEquiv u.1).val = insertDigit d (d^i.val) a.val (t.val / d^n) ∧
      (finFunctionFinEquiv u.2).val = insertDigit d (d^i.val) b.val (t.val % d^n) := by
  change (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin d) a
    (finFunctionFinEquiv.symm (finProdFinEquiv.symm t).1))).val = _ ∧
    (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin d) b
    (finFunctionFinEquiv.symm (finProdFinEquiv.symm t).2))).val = _
  rw [rank_insertNth, rank_insertNth, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

end Cube.Physical.Owned

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Insert each fixed grouping symbol into the corresponding quotient or remainder
tail. Outputs 24 and 25 are the public labels, 29 and 30 their unmodified tails. -/
def prepareSingle : Code := .block [
  .binary .div 29 18 11, .binary .mod 30 18 11,
  .binary .mod 31 29 12, .binary .div 32 29 12, .binary .mul 32 10 32,
  .binary .add 32 14 32, .binary .mul 32 12 32, .binary .add 24 31 32,
  .binary .mod 31 30 12, .binary .div 32 30 12, .binary .mul 32 10 32,
  .binary .add 32 15 32, .binary .mul 32 12 32, .binary .add 25 31 32]

private theorem digitFits {d p a t limit : ℕ} (hp : 0 < p)
    (hf : insertDigit d p a t < limit) :
    d*(t/p) < limit ∧ a+d*(t/p) < limit ∧ p*(a+d*(t/p)) < limit := by
  have := Nat.le_mul_of_pos_left (a+d*(t/p)) hp
  unfold insertDigit at hf
  omega

/-- Exact fourteen-tick preparation. Only the actual endpoint codes have to
fit; all intermediate natural products and sums then fit as well. -/
theorem prepareSingle_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {d place tails a b trial : ℕ}
    (r10 : readings s 10 = d) (r11 : readings s 11 = tails) (r12 : readings s 12 = place)
    (r14 : readings s 14 = a) (r15 : readings s 15 = b) (r18 : readings s 18 = trial)
    (hp : 0 < place) (ht : 0 < tails)
    (srcFit : insertDigit d place a (trial/tails) < 2^w)
    (dstFit : insertDigit d place b (trial%tails) < 2^w) :
    BoundedRun pub macros prepareSingle s m 14 (fun z =>
      z.reg 24 = insertDigit d place a (trial/tails) ∧
      z.reg 25 = insertDigit d place b (trial%tails) ∧ z.reg 29 = trial/tails ∧
      z.reg 30 = trial%tails ∧ (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hs := digitFits hp srcFit
  have hd := digitFits hp dstFit
  have safe : prepareSingle.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [prepareSingle, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOp, addressOpFits, st, NatState.ofWords,
      r10,r11,r12,r14,r15,r18,hp,ht]
    unfold insertDigit at srcFit dstFit
    tauto
  apply (prepareSingle.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  refine ⟨?_,?_,?_,?_,fun j hj => prepareSingle.fixedEval_protected _ st (by decide) j hj, rfl⟩ <;>
    simp (config := {decide := true}) [prepareSingle, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, r10,r11,r12,r14,r15,r18,insertDigit]

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedFilter.lean
section

/-! # Native validity tests for packet and singleton row counters

The fixed dimension is unrolled in the instruction table. Packet trials check
that the two symbols in each remaining digit increase. Singleton trials first
compare the grouping symbols and then the remaining endpoint digits. Neither
scan allocates or touches shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Every pair digit in the remaining packet label has increasing symbols. -/
abbrev strictDigits (n d x : ℕ) : Prop :=
  ∀ j : Fin n, let v := x / (d*d)^j.val % (d*d)
               v / d < v % d

/-- The two remaining endpoint labels share a symbol. -/
abbrev commonDigits (n d x y : ℕ) : Prop :=
  ∃ j : Fin n, x / d^j.val % d = y / d^j.val % d

/-- The packet filter reads exactly the other-coordinate fields of the owned
mixed-radix counter. -/
theorem strictDigits_iff_trial {n d blocks : ℕ} (t : Fin (packetTrials n d blocks)) :
    strictDigits n d (t.val / blocks / 2) ↔ packetTrialValid t := by
  apply forall_congr' fun j => ?_
  change _ ↔ ((packetDigits n d blocks t).1.1 j).1.val < ((packetDigits n d blocks t).1.1 j).2.val
  rw [((packetDigits_values t).2.2 j).1, ((packetDigits_values t).2.2 j).2]

/-- The singleton test combines equality at the grouping coordinate with
agreement among the candidate's remaining source and destination digits. -/
theorem commonDigits_iff_trial {n d : ℕ} (i : Fin (n+1)) (a b : Fin d)
    (t : Fin (singlePairTrials n d)) :
    (a.val = b.val ∨ commonDigits n d (t.val / d^n) (t.val % d^n)) ↔
      singleTrialValid i a b t := by
  rw [singleTrialValid_iff, Fin.ext_iff]
  apply or_congr_right
  apply exists_congr fun j => ?_
  rw [Fin.ext_iff, (singleOtherLabels_values t j).1, (singleOtherLabels_values t j).2]

private theorem strict_succ (n d x : ℕ) :
    strictDigits (n+1) d x ↔ x % (d*d) / d < x % (d*d) % d ∧ strictDigits n d (x / (d*d)) := by
  unfold strictDigits
  rw [Fin.forall_fin_succ]
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

private theorem common_succ (n d x y : ℕ) :
    commonDigits (n+1) d x y ↔ x%d = y%d ∨ commonDigits n d (x/d) (y/d) := by
  unfold commonDigits
  rw [Fin.exists_fin_succ]
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

private def packetStep : Code := .block [
  .binary .mod 41 29 11, .binary .div 29 29 11, .binary .div 42 41 10, .binary .mod 43 41 10]

/-- Set register 40 to one iff every remaining packet symbol pair increases. -/
def packetFilter : ℕ → Code
  | 0 => .copy 40 1
  | n+1 => .seq packetStep (.ifLt 42 43 (packetFilter n) (.copy 40 0))

private def singleStep : Code := .block [
  .binary .mod 41 29 10, .binary .mod 42 30 10, .binary .div 29 29 10, .binary .div 30 30 10]

private def singleTail : ℕ → Code
  | 0 => .copy 40 0
  | n+1 => .seq singleStep (.ifEq 41 42 (.copy 40 1) (singleTail n))

/-- Set register 40 to one iff the endpoint labels share a coordinate. -/
def singleFilter (n : ℕ) : Code := .ifEq 14 15 (.copy 40 1) (singleTail n)

/-- The complete packet test has a linear opcode count. -/
theorem packetFilter_slots (n : ℕ) : (packetFilter n).slots = 6*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => change 4 + (1 + (packetFilter n).slots + 1) = _; omega

private theorem singleTail_slots (n : ℕ) : (singleTail n).slots = 6*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => change 4 + (1 + 1 + (singleTail n).slots) = _; omega

/-- The complete singleton test has a linear opcode count. -/
theorem singleFilter_slots (n : ℕ) : (singleFilter n).slots = 6*n+3 := by
  change 1+1+(singleTail n).slots = _
  rw [singleTail_slots]
  omega

/-- The packet filter preserves all low registers, including the packet base,
orientation, and global index returned by address preparation. -/
theorem packetFilter_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (packetFilter n).protects k = true := by
  induction n <;> simp [packetFilter, packetStep, Code.block, Code.protects, *] <;> omega

private theorem singleTail_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (singleTail n).protects k = true := by
  induction n <;> simp [singleTail, singleStep, Code.block, Code.protects, *] <;> omega

/-- Both prepared endpoint addresses survive the singleton test. -/
theorem singleFilter_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (singleFilter n).protects k = true := by
  simp [singleFilter, Code.protects, singleTail_protects n hk]
  omega

/-- The packet test has one deterministic control path on each register bank. -/
theorem packetFilter_deterministic (n : ℕ) : (packetFilter n).deterministic = true := by
  induction n <;> simp [packetFilter, packetStep, Code.block, Code.deterministic, *]

private theorem singleTail_deterministic (n : ℕ) : (singleTail n).deterministic = true := by
  induction n <;> simp [singleTail, singleStep, Code.block, Code.deterministic, *]

/-- The singleton test has one deterministic control path on each register bank. -/
theorem singleFilter_deterministic (n : ℕ) : (singleFilter n).deterministic = true := by
  simp [singleFilter, Code.deterministic, singleTail_deterministic]

private theorem packet_correct {w : ℕ} (env : Arg → ℕ) (n : ℕ) (z : NatState) {d x : ℕ}
    (h0 : z.reg 0 = 0) (h1 : z.reg 1 = 1) (h10 : z.reg 10 = d) (h11 : z.reg 11 = d*d)
    (hx : z.reg 29 = x) (hd : 0 < d) :
    (packetFilter n).fixedSafe w env z ∧
      ((packetFilter n).fixedEval env z).reg 40 = (if strictDigits n d x then 1 else 0) ∧
      ((packetFilter n).fixedEval env z).mem = z.mem := by
  induction n generalizing x z with
  | zero => simp [packetFilter, Code.fixedSafe, Code.safeReadOnly, Code.fixedEval, Code.evalNat, h1]
  | succ n ih =>
    let t := packetStep.fixedEval env z
    have keep (j : Reg) (hj : j.val < 29) : t.reg j = z.reg j :=
      packetStep.fixedEval_protected env z (by decide) j hj
    have safe : packetStep.fixedSafe w env z := by
      simp (config := {decide := true}) [packetStep, Code.block, Code.fixedSafe, Code.safeReadOnly,
        Code.fixedEval, Code.evalNat, addressOpFits, h10,h11, hd, Nat.mul_pos hd hd]
    have fields : t.reg 29 = x/(d*d) ∧ t.reg 42 = x%(d*d)/d ∧ t.reg 43 = x%(d*d)%d := by
      simp (config := {decide := true}) [t,packetStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,hx,h10,h11]
    have tail := ih t ((keep 0 (by decide)).trans h0) ((keep 1 (by decide)).trans h1)
      ((keep 10 (by decide)).trans h10) ((keep 11 (by decide)).trans h11) fields.1
    change (packetStep.fixedSafe w env z ∧
        (if t.reg 42 < t.reg 43 then (packetFilter n).fixedSafe w env t else True)) ∧
      (if t.reg 42 < t.reg 43 then (packetFilter n).fixedEval env t else
        (Code.copy 40 0).fixedEval env t).reg 40 = _ ∧
      (if t.reg 42 < t.reg 43 then (packetFilter n).fixedEval env t else
        (Code.copy 40 0).fixedEval env t).mem = _
    have hm : t.mem = z.mem := rfl
    rw [fields.2.1, fields.2.2]
    by_cases h : x%(d*d)/d < x%(d*d)%d
    · simpa only [strict_succ, h, ite_true, true_and] using And.intro (And.intro safe tail.1)
        (And.intro tail.2.1 (tail.2.2.trans hm))
    · simp only [strict_succ, h, ite_false, false_and, safe, and_true, Code.fixedEval,
        Code.evalNat, Function.update_self, (keep 0 (by decide)).trans h0, hm]

private theorem single_correct {w : ℕ} (env : Arg → ℕ) (n : ℕ) (z : NatState) {d x y : ℕ}
    (h0 : z.reg 0 = 0) (h1 : z.reg 1 = 1) (h10 : z.reg 10 = d)
    (hx : z.reg 29 = x) (hy : z.reg 30 = y) (hd : 0 < d) :
    (singleTail n).fixedSafe w env z ∧
      ((singleTail n).fixedEval env z).reg 40 = (if commonDigits n d x y then 1 else 0) ∧
      ((singleTail n).fixedEval env z).mem = z.mem := by
  induction n generalizing x y z with
  | zero => simp [singleTail, Code.fixedSafe, Code.safeReadOnly, Code.fixedEval, Code.evalNat, h0]
  | succ n ih =>
    let t := singleStep.fixedEval env z
    have keep (j : Reg) (hj : j.val < 29) : t.reg j = z.reg j :=
      singleStep.fixedEval_protected env z (by decide) j hj
    have safe : singleStep.fixedSafe w env z := by
      simp (config := {decide := true}) [singleStep, Code.block, Code.fixedSafe, Code.safeReadOnly,
        Code.fixedEval, Code.evalNat, addressOpFits, h10, hd]
    have fields : t.reg 29 = x/d ∧ t.reg 30 = y/d ∧ t.reg 41 = x%d ∧ t.reg 42 = y%d := by
      simp (config := {decide := true}) [t,singleStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,hx,hy,h10]
    have tail := ih t ((keep 0 (by decide)).trans h0) ((keep 1 (by decide)).trans h1)
      ((keep 10 (by decide)).trans h10) fields.1 fields.2.1
    change (singleStep.fixedSafe w env z ∧
        (if t.reg 41 = t.reg 42 then True else (singleTail n).fixedSafe w env t)) ∧
      (if t.reg 41 = t.reg 42 then (Code.copy 40 1).fixedEval env t else
        (singleTail n).fixedEval env t).reg 40 = _ ∧
      (if t.reg 41 = t.reg 42 then (Code.copy 40 1).fixedEval env t else
        (singleTail n).fixedEval env t).mem = _
    have hm : t.mem = z.mem := rfl
    rw [fields.2.2.1, fields.2.2.2]
    by_cases h : x%d = y%d
    · simp [h, safe, common_succ, Code.fixedEval, Code.evalNat, (keep 1 (by decide)).trans h1, hm]
    · simpa [h, common_succ, hm] using And.intro (And.intro safe tail.1)
        (And.intro tail.2.1 (tail.2.2.trans hm))

/-- Run the native packet filter at word width `w`. The divisor hypotheses
are the only arithmetic guards. All memory and all registers below 29 survive. -/
theorem packetFilter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (n : ℕ) {d x : ℕ}
    (r0 : readings s 0 = 0) (r1 : readings s 1 = 1) (r10 : readings s 10 = d)
    (r11 : readings s 11 = d*d) (r29 : readings s 29 = x) (hd : 0 < d) :
    BoundedRun pub macros (packetFilter n) s m (6*n+1) (fun z =>
      z.reg 40 = (if strictDigits n d x then 1 else 0) ∧
      (∀ j : Reg, j.val < 29 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hc := packet_correct (w := w) (readings pub) n st r0 r1 r10 r11 r29 hd
  apply ((packetFilter n).runFixed pub macros s m hc.1).mono (packetFilter_slots n).le
  rintro z rfl
  exact ⟨hc.2.1, (packetFilter n).fixedEval_protected _ st (packetFilter_protects n le_rfl), hc.2.2⟩

/-- Run the native singleton filter on the fixed ordered row and the two
remaining labels. The full prepared endpoints and memory survive. -/
theorem singleFilter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (n : ℕ) {d a b x y : ℕ}
    (r0 : readings s 0 = 0) (r1 : readings s 1 = 1) (r10 : readings s 10 = d)
    (r14 : readings s 14 = a) (r15 : readings s 15 = b)
    (r29 : readings s 29 = x) (r30 : readings s 30 = y) (hd : 0 < d) :
    BoundedRun pub macros (singleFilter n) s m (6*n+3) (fun z =>
      z.reg 40 = (if a = b ∨ commonDigits n d x y then 1 else 0) ∧
      (∀ j : Reg, j.val < 29 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hc := single_correct (w := w) (readings pub) n st r0 r1 r10 r29 r30 hd
  have rg14 : st.reg 14 = a := r14
  have rg15 : st.reg 15 = b := r15
  have safe : (singleFilter n).fixedSafe w (readings pub) st := by
    by_cases h : a = b <;> simp [singleFilter,Code.fixedSafe,Code.safeReadOnly,rg14,rg15,h,hc.1]
  apply ((singleFilter n).runFixed pub macros s m safe).mono (singleFilter_slots n).le
  rintro z rfl
  refine ⟨?_,(singleFilter n).fixedEval_protected _ st (singleFilter_protects n le_rfl),?_⟩
  · have rg1 : st.reg 1 = 1 := r1
    change (if st.reg 14 = st.reg 15 then (Code.copy 40 1).fixedEval _ st else
      (singleTail n).fixedEval _ st).reg 40 = _
    by_cases h : a = b <;> simp [rg14,rg15,h,hc.2.1, Code.fixedEval, Code.evalNat,rg1]
  · change (if st.reg 14 = st.reg 15 then (Code.copy 40 1).fixedEval _ st else
      (singleTail n).fixedEval _ st).mem = _
    rw [rg14,rg15]
    split
    · rfl
    · exact hc.2.2

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedPrepare.lean
section

/-! # Preparing and classifying a physical row candidate

These fixed native fragments return stable packet or endpoint addresses together
with the mathematical validity bit for the local counter. The row loop can
branch directly on register 40 and hand the prepared addresses to its callback.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube Cube.Physical.Owned

/-- Decode the row counter, compute its global packet address, and test its
other-coordinate symbol digits. -/
def packetCandidate (n : ℕ) : Code := .seq preparePacket (packetFilter n)

/-- Prepare both endpoint addresses and test whether the pair is a singleton. -/
def singleCandidate (n : ℕ) : Code := .seq prepareSingle (singleFilter n)

/-- Exact opcode count for a complete packet candidate. -/
theorem packetCandidate_slots (n : ℕ) : (packetCandidate n).slots = 6*n+19 := by
  change 18+(packetFilter n).slots = _
  rw [packetFilter_slots]
  omega

/-- Exact opcode count for a complete singleton candidate. -/
theorem singleCandidate_slots (n : ℕ) : (singleCandidate n).slots = 6*n+17 := by
  change 14+(singleFilter n).slots = _
  rw [singleFilter_slots]
  omega

/-- Packet preparation and classification have a unique native execution. -/
theorem packetCandidate_deterministic (n : ℕ) : (packetCandidate n).deterministic = true := by
  change (true && (packetFilter n).deterministic) = true
  simp [packetFilter_deterministic]

/-- Singleton preparation and classification have a unique native execution. -/
theorem singleCandidate_deterministic (n : ℕ) : (singleCandidate n).deterministic = true := by
  change (true && (singleFilter n).deterministic) = true
  simp [singleFilter_deterministic]

/-- Both halves of the packet fragment reserve the low registers for the row loop. -/
theorem packetCandidate_protects (n : ℕ) : (packetCandidate n).protects 24 = true := by
  change (true && (packetFilter n).protects 24) = true
  simp [packetFilter_protects n (by decide : 24 ≤ 29)]

/-- Both halves of the singleton fragment reserve the low registers for the row loop. -/
theorem singleCandidate_protects (n : ℕ) : (singleCandidate n).protects 24 = true := by
  change (true && (singleFilter n).protects 24) = true
  simp [singleFilter_protects n (by decide : 24 ≤ 29)]

/-- The native packet fragment returns the actual validity bit, packet-bank
address, orientation, and stable numeric index. On a passing candidate,
`trialPacketIndex_eq` identifies this index with that of the physical packet. -/
theorem packetCandidate_run {n d blocks w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) {stride base : ℕ}
    (r0 : readings r 0 = 0) (r1 : readings r 1 = 1) (r2 : readings r 2 = 2)
    (r10 : readings r 10 = d) (r11 : readings r 11 = d*d)
    (r12 : readings r 12 = (d*d)^i.val) (r13 : readings r 13 = blocks)
    (r14 : readings r 14 = pair.val.1.val) (r15 : readings r 15 = pair.val.2.val)
    (r16 : readings r 16 = stride) (r17 : readings r 17 = base) (r18 : readings r 18 = t.val)
    (hs : 0 < stride)
    (bound : base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride < 2^w) :
    BoundedRun pub macros (packetCandidate n) r m (6*n+19) (fun z =>
      let k := trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val
      z.reg 24 = base + k*stride ∧ z.reg 25 = t.val/blocks%2 ∧ z.reg 26 = k ∧
      z.reg 40 = (if packetTrialValid t then 1 else 0) ∧
      (∀ j : Reg, j.val < 24 → z.reg j = readings r j) ∧ z.mem = readings m) := by
  have hd : 0 < d := Nat.zero_lt_of_lt pair.val.1.isLt
  have hb : 0 < blocks := by
    by_contra! h
    have hz : blocks = 0 := by omega
    have ht := t.isLt
    simp [packetTrials,hz] at ht
  have prep := preparePacket_run pub macros r m r2 r10 r11 r12 r13 r14 r15 r16 r17 r18
    (pow_pos (Nat.mul_pos hd hd) _) hb hs bound
  unfold packetCandidate
  rw [show 6*n+19 = 18+(6*n+1) by omega]
  apply prep.seq
  rintro u mu ⟨h24,h25,h26,h29,keep,hm⟩
  have run := packetFilter_run pub macros u mu n ((keep 0 (by decide)).trans r0)
    ((keep 1 (by decide)).trans r1) ((keep 10 (by decide)).trans r10)
    ((keep 11 (by decide)).trans r11) h29 hd
  apply run.mono le_rfl
  rintro z ⟨h40,stable,mem⟩
  refine ⟨(stable 24 (by decide)).trans h24, (stable 25 (by decide)).trans h25,
    (stable 26 (by decide)).trans h26, ?_,fun j hj => (stable j (by omega)).trans (keep j hj),mem.trans hm⟩
  simpa only [strictDigits_iff_trial t] using h40

/-- The singleton fragment returns the true whole endpoint label codes and
the exact validity bit for the ordered row. It preserves the low loop registers
and all shared memory, on accepted and rejected candidates alike. -/
theorem singleCandidate_run {n d w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a b : Fin d)
    (t : Fin (singlePairTrials n d))
    (r0 : readings r 0 = 0) (r1 : readings r 1 = 1) (r10 : readings r 10 = d)
    (r11 : readings r 11 = d^n) (r12 : readings r 12 = d^i.val)
    (r14 : readings r 14 = a.val) (r15 : readings r 15 = b.val) (r18 : readings r 18 = t.val)
    (srcFit : (finFunctionFinEquiv (singleOrderedPairs i a b t).val.1).val < 2^w)
    (dstFit : (finFunctionFinEquiv (singleOrderedPairs i a b t).val.2).val < 2^w) :
    BoundedRun pub macros (singleCandidate n) r m (6*n+17) (fun z =>
      let p := (singleOrderedPairs i a b t).val
      z.reg 24 = (finFunctionFinEquiv p.1).val ∧ z.reg 25 = (finFunctionFinEquiv p.2).val ∧
      z.reg 40 = (if singleTrialValid i a b t then 1 else 0) ∧
      (∀ j : Reg, j.val < 24 → z.reg j = readings r j) ∧ z.mem = readings m) := by
  have hd : 0 < d := Nat.zero_lt_of_lt a.isLt
  obtain ⟨src,dst⟩ := singleEndpointCodes i a b t
  have prep := prepareSingle_run pub macros r m r10 r11 r12 r14 r15 r18 (pow_pos hd _) (pow_pos hd _)
    (src ▸ srcFit) (dst ▸ dstFit)
  unfold singleCandidate
  rw [show 6*n+17 = 14+(6*n+3) by omega]
  apply prep.seq
  rintro u mu ⟨h24,h25,h29,h30,keep,hm⟩
  have run := singleFilter_run pub macros u mu n ((keep 0 (by decide)).trans r0)
    ((keep 1 (by decide)).trans r1) ((keep 10 (by decide)).trans r10)
    ((keep 14 (by decide)).trans r14) ((keep 15 (by decide)).trans r15) h29 h30 hd
  apply run.mono le_rfl
  rintro z ⟨h40,stable,mem⟩
  refine ⟨(stable 24 (by decide)).trans (h24.trans src.symm),
    (stable 25 (by decide)).trans (h25.trans dst.symm), ?_,
    fun j hj => (stable j (by omega)).trans (keep j hj),mem.trans hm⟩
  simpa only [commonDigits_iff_trial i a b t] using h40

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISARowAccum.lean
section

/-! # Counting the selected directions of one physical cube packet

The selector supplies one directed edge per slot. A word encodes its vertex
followed by its direction in mixed radix, so its remainder modulo the cube
dimension is the candidate cut. Each slot causes one increment by the edge
width in the contiguous row array, irrespective of the size of the tensor table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase Physical
open scoped BigOperators

/-- The physical edge-width sum in a direction is the sum of selector slots in that direction. -/
theorem packet_direction_sum {n d blocks h K : ℕ} (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks) (j : Fin (n+1)) :
    crossCount b s select (.inl p) j = ∑ k : Fin h, if ((select p).2 k).2 = j then s else 0 := by
  classical
  simp only [crossCount,payload]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨v,c⟩ := (select p).2 k
  by_cases eq : c = j
  · subst c
    simp [onEdge]
  · simp [onEdge, Ne.symm eq,eq]

/-- RAM image after the first `i` selected directions have been tallied. -/
def packetImage (original : ℕ → ℕ) (base width : ℕ) (dir : ℕ → ℕ) (i a : ℕ) : ℕ :=
  original a + ∑ k ∈ Finset.range i, if a = base + dir k then width else 0

private theorem packetImage_succ (old : ℕ → ℕ) (base width : ℕ) (dir : ℕ → ℕ) (i : ℕ) :
    Function.update (packetImage old base width dir i) (base+dir i)
      (packetImage old base width dir i (base+dir i) + width) =
      packetImage old base width dir (i+1) := by
  funext a
  by_cases eq : a = base+dir i <;>
    simp [packetImage,eq,Finset.sum_range_succ,Nat.add_assoc]

/-- The final RAM image adds exactly the physical packet's contribution in each candidate cut. -/
theorem packetImage_crossCount {n d blocks K h : ℕ} (b s base : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks) (old dir : ℕ → ℕ)
    (digits : ∀ k : Fin h, dir k = ((select p).2 k).2.val) (j : Fin (n+1)) :
    packetImage old base s dir h (base+j) = old (base+j) + crossCount b s select (.inl p) j := by
  rw [packet_direction_sum, packetImage, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [digits, Nat.add_left_cancel_iff, Fin.val_inj]
  split <;> split <;> simp_all

/-- A fixed packet step. Registers 45–49 contain row base, dimension, selector base,
slot count and width. The cursor is 50, and 55 holds one. -/
def packetStep : RoutingISA.Code := .block [
  .binary .add 51 47 50, .load 52 51, .binary .mod 52 52 46,
  .binary .add 53 45 52, .load 54 53, .binary .add 54 54 49, .store 53 54,
  .binary .add 50 50 55]

/-- Initialize the two private loop registers and tally every selected slot. -/
def packetLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1])
  (.whileLt 50 48 packetStep)

private def packetReady (base dim src count width : ℕ) (z : NatState) : Prop :=
  z.reg 45 = base ∧ z.reg 46 = dim ∧ z.reg 47 = src ∧ z.reg 48 = count ∧ z.reg 49 = width

private theorem packetReady_keep {base dim src count width : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : packetReady base dim src count width z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    packetReady base dim src count width (c.fixedEval env z) := by
  obtain ⟨a,b,d,e,f⟩ := hz
  exact ⟨(c.fixedEval_protected env z hc 45 (by decide)).trans a,
    (c.fixedEval_protected env z hc 46 (by decide)).trans b,
    (c.fixedEval_protected env z hc 47 (by decide)).trans d,
    (c.fixedEval_protected env z hc 48 (by decide)).trans e,
    (c.fixedEval_protected env z hc 49 (by decide)).trans f⟩

/-- The actual packet fragment reads every compact edge ordinal and writes its width to
the corresponding candidate total. It leaves every other address intact. -/
theorem packetLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base dim src count width : ℕ)
    (rb : (r 45).val = base) (rd : (r 46).val = dim) (rs : (r 47).val = src)
    (rc : (r 48).val = count) (rwth : (r 49).val = width)
    (hd : 0 < dim) (room : base+dim ≤ 2^w) (inputs : src+count ≤ 2^w)
    (disjoint : src+count ≤ base ∨ base+dim ≤ src)
    (fit : ∀ j < dim, readings m (base+j) + count*width < 2^w) :
    BoundedRun pub macros packetLoop r m (9*count+3) (fun z =>
      z.mem = packetImage (readings m) base width (fun k => (m (src+k)).val % dim) count) := by
  let old := readings m
  let dir k := (m (src+k)).val % dim
  let image := packetImage old base width dir
  let P i z := packetReady base dim src count width z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧ z.mem = image i
  have dlt (i) : dir i < dim := Nat.mod_lt _ hd
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt hd).trans_lt (rd ▸ (r 46).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 48 = count := ⟨hz.2.1,hz.1.2.2.2.1⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros packetStep t mt 8 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : packetReady base dim src count width z := hp.1
    obtain ⟨b,d,s,_,v⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have mem : z.mem = image i := hp.2.2.2
    have no (k : ℕ) : src+i ≠ base+dir k := by have := dlt k; omega
    have input : z.mem (src+i) = (m (src+i)).val := by simp [mem,image,packetImage,no,old,readings]
    have da : z.mem (src+i) % dim = dir i := congrArg (· % dim) input
    have acc : z.mem (base+dir i) + width < 2^w := by
      have le : ∑ k ∈ Finset.range i, (if base+dir i = base+dir k then width else 0) ≤ i*width := by
        simpa using Finset.sum_le_sum (s := Finset.range i)
          (g := fun _ => width) (f := fun k => if base+dir i = base+dir k then width else 0)
          (fun _ _ => by split <;> omega)
      have mul := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at mul
      have cap := fit _ (dlt i)
      change readings m _ + _ < _ at cap
      rw [mem]
      change readings m _ + _ + width < _
      omega
    have aFit : src+i < 2^w := by omega
    have bFit : base+dir i < 2^w := by have := dlt i; omega
    have iFit : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rc ▸ (r 48).isLt)
    have safe : packetStep.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [packetStep, RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
        RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,
        addressOpFits,addressOp,b,d,s,v,idx,one,da,hd,aFit,bFit,acc,iFit]
    apply (packetStep.runFixed pub macros t mt safe).mono (by decide)
    rintro y rfl
    change P (i+1) (packetStep.fixedEval (readings pub) z)
    refine ⟨packetReady_keep hp.1 (by decide) _,?_,?_,?_⟩
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,one]
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,one]
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,b,d,s,v,idx,da]
      rw [mem]
      exact packetImage_succ ..
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1]
  have ready : packetReady base dim src count width (.ofWords r m) := ⟨rb,rd,rs,rc,rwth⟩
  have run := (init.runFixed pub macros r m (by
    simp [init, RoutingISA.Code.block, RoutingISA.Code.fixedSafe, RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 48 packetStep) (t := (count-0)*(8+1)+1) (Q := P count)
    (fun t mt eq => run_counted_loop pub macros 50 48 packetStep count 8 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨packetReady_keep ready (by decide) _,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
          RoutingISA.Code.evalNat,image,old,NatState.ofWords]
      funext a
      simp [packetImage]))
  exact run.mono (by change 2+(count-0)*(8+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISARowAccumSingleton.lean
section

/-! # Counting singleton cut bits from the two packed endpoint labels

Repeated quotient and remainder by the alphabet size give the endpoint
symbols in coordinate order. A singleton contributes one bit in precisely
those directions in which the two symbols differ.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical

/-- Crossing bit determined by the two radix digits at a candidate cut. -/
def unequalDigit (d x y i : ℕ) : ℕ :=
  if x / d^i % d = y / d^i % d then 0 else 1

/-- The native digit comparison gives the physical crossing bit for the actual endpoint labels. -/
theorem unequalDigit_crossCount {n d blocks h K : ℕ} (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (z : SingleSlot n d blocks (h*b)) (j : Fin (n+1)) :
    unequalDigit d (finFunctionFinEquiv z.1.val.1).val (finFunctionFinEquiv z.1.val.2).val j =
      crossCount b s select (.inr z) j := by
  have digit (u : Label (n+1) d) : (finFunctionFinEquiv u).val / d^j.val % d = (u j).val :=
    congrArg (fun v : Label (n+1) d => (v j).val) (finFunctionFinEquiv.symm_apply_apply u)
  rw [unequalDigit,digit z.1.val.1,digit z.1.val.2]
  by_cases eq : z.1.val.1 j = z.1.val.2 j <;> simp [crossCount,eq,Fin.val_inj]

/-- Image after the singleton has updated the first `i` candidate cuts. -/
def singleImage (original : ℕ → ℕ) (base d x y i a : ℕ) : ℕ :=
  original a + if base ≤ a ∧ a < base+i then unequalDigit d x y (a-base) else 0

private theorem singleImage_succ (old : ℕ → ℕ) (base d x y i : ℕ) :
    Function.update (singleImage old base d x y i) (base+i)
      (singleImage old base d x y i (base+i) + unequalDigit d x y i) =
    singleImage old base d x y (i+1) := by
  funext a
  by_cases eq : a = base+i
  · subst a
    simp [singleImage]
  · rw [Function.update_of_ne eq]
    have same : (base ≤ a ∧ a < base+i) ↔ (base ≤ a ∧ a < base+(i+1)) := by omega
    simp only [singleImage,same]

/-- The final memory word for cut `j` contains exactly the physical singleton contribution. -/
theorem singleImage_crossCount {n d blocks h K : ℕ} (old : ℕ → ℕ) (base b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (z : SingleSlot n d blocks (h*b)) (j : Fin (n+1)) :
    singleImage old base d (finFunctionFinEquiv z.1.val.1) (finFunctionFinEquiv z.1.val.2)
        (n+1) (base+j) = old (base+j) + crossCount b s select (.inr z) j := by
  rw [singleImage, ite_eq_left (by have := j.isLt; omega), Nat.add_sub_cancel_left,
    unequalDigit_crossCount b s select z j]

/-- Registers 45–47 hold the row base, dimension and radix. Registers 51,52 are
successive quotients of the input labels. -/
def singleStep : RoutingISA.Code := .block [
  .binary .mod 53 51 47, .binary .mod 54 52 47,
  .ifEq 53 54 (.constant 54 0) (.copy 54 55),
  .binary .add 53 45 50, .load 56 53, .binary .add 56 56 54, .store 53 56,
  .binary .div 51 51 47, .binary .div 52 52 47, .binary .add 50 50 55]

/-- Tally all singleton cuts, taking the ordered packed labels from registers 24 and 25. -/
def singleLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1,.copy 51 24,.copy 52 25])
  (.whileLt 50 46 singleStep)

private def singleReady (base dim d : ℕ) (z : NatState) : Prop :=
  z.reg 45 = base ∧ z.reg 46 = dim ∧ z.reg 47 = d

private theorem singleReady_keep {base dim d : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : singleReady base dim d z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    singleReady base dim d (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected env z hc 45 (by decide)).trans hz.1,
    (c.fixedEval_protected env z hc 46 (by decide)).trans hz.2.1,
    (c.fixedEval_protected env z hc 47 (by decide)).trans hz.2.2⟩

/-- Each scanned coordinate takes boundedly many physical instructions. The final
image adds one bit exactly on the differing coordinates and preserves every other word. -/
theorem singleLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base dim d x y : ℕ)
    (rb : (r 45).val = base) (rdim : (r 46).val = dim) (rd : (r 47).val = d)
    (rx : (r 24).val = x) (ry : (r 25).val = y)
    (hd : 0 < d) (room : base+dim ≤ 2^w)
    (fit : ∀ j < dim, readings m (base+j) + unequalDigit d x y j < 2^w) :
    BoundedRun pub macros singleLoop r m (13*dim+5) (fun z =>
      z.mem = singleImage (readings m) base d x y dim) := by
  let image := singleImage (readings m) base d x y
  let P i z := singleReady base dim d z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧
    z.reg 51 = x / d^i ∧ z.reg 52 = y / d^i ∧ z.mem = image i
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt hd).trans_lt (rd ▸ (r 47).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 46 = dim := ⟨hz.2.1,hz.1.2.1⟩
  have step (i : ℕ) (hi : i < dim) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros singleStep t mt 12 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : singleReady base dim d z := hp.1
    obtain ⟨b,_,rad⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have xq : z.reg 51 = x / d^i := hp.2.2.2.1
    have yq : z.reg 52 = y / d^i := hp.2.2.2.2.1
    have mem : z.mem = image i := hp.2.2.2.2.2
    have old : z.mem (base+i) = readings m (base+i) := by simp [mem,image,singleImage]
    have room' : base+i < 2^w := by omega
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rdim ▸ (r 46).isLt)
    have safe : singleStep.fixedSafe w (readings pub) z := by
      have cap := fit i hi
      by_cases eq : x / d^i % d = y / d^i % d <;>
        simp [unequalDigit,eq] at cap <;>
        simp (config := {decide := true}) [singleStep,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
          RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,addressOpFits,
          addressOp,b,rad,idx,one,xq,yq,eq,old,cap,room',inc,hd]
    apply (singleStep.runFixed pub macros t mt safe).mono (by decide)
    rintro u rfl
    change P (i+1) (singleStep.fixedEval (readings pub) z)
    refine ⟨singleReady_keep hp.1 (by decide) _,?_⟩
    have endmem := singleImage_succ (readings m) base d x y i
    change Function.update (image i) (base+i) (image i (base+i) + unequalDigit d x y i) = image (i+1) at endmem
    rw [← mem] at endmem
    by_cases eq : x / d^i % d = y / d^i % d <;>
      simp (config := {decide := true}) [singleStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,rad,b,one,idx,xq,yq,eq,Nat.div_div_eq_div_mul,pow_succ] <;>
      simpa [unequalDigit,eq] using endmem
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1,.copy 51 24,.copy 52 25]
  have ready : singleReady base dim d (.ofWords r m) := ⟨rb,rdim,rd⟩
  have run := (init.runFixed pub macros r m (by
    simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 46 singleStep) (t := (dim-0)*(12+1)+1) (Q := P dim)
    (fun t mt eq => run_counted_loop pub macros 50 46 singleStep dim 12 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨singleReady_keep ready (by decide) _,?_⟩
      simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,NatState.ofWords,readings,rx,ry]
      funext a
      simp [image,singleImage]))
  exact run.mono (by change 4+(dim-0)*(12+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISARowAccumDecoder.lean
section

/-! # Native radix decoding of the physical selector word

The selector numbering puts its copy number above all the directed-edge
digits. Starting with the whole encoded selector, one quotient and remainder
per slot recover the canonical edge ordinal while leaving the copy number
in the final quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical Tally

/-- The edge ordinal in the physical packet bank gives the direction as its low digit. -/
theorem edgeOrder_mod {a : ℕ} (e : Edge a) : (edgeOrder a e).val % a = e.2.val := by
  rw [edgeOrder_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e.2.isLt]

/-- Every low-order radix digit of the full canonical selector is its indicated edge. -/
theorem selectorOrder_digit {n h K : ℕ} (u : Selector n K h) (i : Fin h) :
    (selectorOrder n K h u).val / Fintype.card (Edge (n+1))^i.val % Fintype.card (Edge (n+1)) =
      (edgeOrder (n+1) (u.2 i)).val := by
  let E := Fintype.card (Edge (n+1))
  let f : Fin h → Fin E := fun k => edgeOrder (n+1) (u.2 k)
  have hE : 0 < E := Fintype.card_pos
  have digit : (finFunctionFinEquiv f).val / E^i.val % E = (f i).val :=
    congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply f) i)
  change ((finFunctionFinEquiv f).val + E^h*u.1.val) / E^i.val % E = (f i).val
  have exp : h = i.val+(1+(h-i.val-1)) := by have := i.isLt; omega
  have factor : E^h*u.1.val = E^i.val*(E*(E^(h-i.val-1)*u.1.val)) := by
    have he := congrArg (E ^ ·) exp
    rw [pow_add, pow_add, pow_one] at he
    rw [he]
    ac_rfl
  rw [factor,Nat.add_mul_div_left _ _ (pow_pos hE _),Nat.add_mul_mod_self_left,digit]

/-- Decoded digit array after the first `i` stores. -/
def digitImage (old : ℕ → ℕ) (dst radix code i a : ℕ) : ℕ :=
  if dst ≤ a ∧ a < dst+i then code / radix^(a-dst) % radix else old a

private theorem digitImage_succ (old : ℕ → ℕ) (dst radix code i : ℕ) :
    Function.update (digitImage old dst radix code i) (dst+i) (code / radix^i % radix) =
      digitImage old dst radix code (i+1) := by
  funext a
  by_cases eq : a = dst+i
  · subst a
    simp [digitImage]
  · rw [Function.update_of_ne eq]
    have same : (dst ≤ a ∧ a < dst+i) ↔ (dst ≤ a ∧ a < dst+(i+1)) := by omega
    simp only [digitImage,same]

/-- Fixed quotient, remainder and store sequence for the next edge ordinal. -/
def decodeStep : RoutingISA.Code := .block [
  .binary .mod 52 51 44, .binary .add 53 47 50, .store 53 52,
  .binary .div 51 51 44, .binary .add 50 50 55]

/-- Decode the word in register 43 in radix 44 into `r48` words at address `r47`. -/
def decodeLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1,.copy 51 43])
  (.whileLt 50 48 decodeStep)

private def decodeReady (dst radix count : ℕ) (z : NatState) : Prop :=
  z.reg 44 = radix ∧ z.reg 47 = dst ∧ z.reg 48 = count

private theorem decodeReady_keep {dst radix count : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : decodeReady dst radix count z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    decodeReady dst radix count (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected env z hc 44 (by decide)).trans hz.1,
    (c.fixedEval_protected env z hc 47 (by decide)).trans hz.2.1,
    (c.fixedEval_protected env z hc 48 (by decide)).trans hz.2.2⟩

/-- Execute the actual selector decoder. The complete selector word is preserved in
register 43 and the scratch array contains all of its indicated low-order edge ordinals. -/
theorem decodeLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (dst radix count code : ℕ)
    (rc : (r 43).val = code) (rd : (r 44).val = radix)
    (rb : (r 47).val = dst) (rh : (r 48).val = count)
    (pos : 0 < radix) (room : dst+count ≤ 2^w) :
    BoundedRun pub macros decodeLoop r m (6*count+4) (fun z =>
      z.mem = digitImage (readings m) dst radix code count ∧
      ∀ k : Reg, k.val < 50 → z.reg k = (r k).val) := by
  let image := digitImage (readings m) dst radix code
  let P i z := decodeReady dst radix count z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧
    z.reg 51 = code / radix^i ∧ z.mem = image i ∧ ∀ k : Reg, k.val < 50 → z.reg k = (r k).val
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt pos).trans_lt (rd ▸ (r 44).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 48 = count := ⟨hz.2.1,hz.1.2.2⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros decodeStep t mt 5 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : decodeReady dst radix count z := hp.1
    obtain ⟨d,b,_⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have q : z.reg 51 = code / radix^i := hp.2.2.2.1
    have mem : z.mem = image i := hp.2.2.2.2.1
    have rfit : dst+i < 2^w := by omega
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rh ▸ (r 48).isLt)
    have safe : decodeStep.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
        RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,addressOpFits,
        d,b,idx,one,pos,rfit,inc]
    apply (decodeStep.runFixed pub macros t mt safe).mono (by decide)
    rintro y rfl
    change P (i+1) (decodeStep.fixedEval (readings pub) z)
    refine ⟨decodeReady_keep hp.1 (by decide) _,?_,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,one]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,one]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,q,d,Nat.div_div_eq_div_mul,pow_succ]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,q,d,b,mem,image,digitImage_succ]
    · intro k hk
      exact (decodeStep.fixedEval_protected _ z (lo := 50) (by decide) k hk).trans (hp.2.2.2.2.2 k hk)
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1,.copy 51 43]
  have ready : decodeReady dst radix count (.ofWords r m) := ⟨rd,rb,rh⟩
  have run := (init.runFixed pub macros r m (by
    simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 48 decodeStep) (t := (count-0)*(5+1)+1) (Q := P count)
    (fun t mt eq => run_counted_loop pub macros 50 48 decodeStep count 5 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨decodeReady_keep ready (by decide) _,?_,?_,?_,?_,?_⟩
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat]
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat]
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat,
          NatState.ofWords,readings,rc]
      · funext a
        simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,NatState.ofWords,image,digitImage]
      · intro k hk
        exact init.fixedEval_protected _ _ (lo := 50) (by decide) k hk))
  exact run.mono (by change 3+(count-0)*(5+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end
