-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
import OAI.Computability.BorderVNP.DiagonalTallyOperandRead
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.PackedDirectoryLoop
import OAI.Computability.BorderVNP.CrossingCellBox
import OAI.Computability.BorderVNP.CubeLabelBinOrdinals
import OAI.Computability.BorderVNP.CubeISAOwnedScan
import OAI.Computability.BorderVNP.CubeMeanPacked
import Mathlib.Data.List.TakeDrop
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
import OAI.Computability.BorderVNP.DiagonalCubeNetwork
import OAI.Computability.BorderVNP.PrivatePlacementProof
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.RoutingISAAddress

-- OAI/Computability/BorderVNP/DiagonalTallyCubeSuffix.lean
section

/-! # Building cube tally operands from the chosen ID array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyPacketEmit (written written_before written_at written_step)

/-- Dimensions and physical addresses of the append operation. -/
structure Frame where
  /-- Number of existing private-cell operands. -/
  prior : ℕ
  /-- Number of actual owned cube vertices. -/
  count : ℕ
  /-- Beginning of the five-word operand table. -/
  descriptors : ℕ
  /-- Actual output of the selected cube ID reader. -/
  ids : ℕ
  /-- Source word holding zero. -/
  zeroAddr : ℕ
  /-- Number of parameter coordinates before the gadget bank. -/
  parameters : ℕ

/-- Actual frame seeds supplied by the cell pass and packet-vertex pass. -/
def Frame.resident (f : Frame) (d : ℕ) (m : ℕ → ℕ) : Prop :=
  m (d+35)=f.prior ∧ m (d+46)=f.count ∧ m (d+44)=f.descriptors ∧
    m (d+71)=f.ids ∧ m (d+81)=f.zeroAddr ∧ m (d+95)=f.parameters

/-- Start of the cube suffix following all previously checked cell summaries. -/
def Frame.start (f : Frame) : ℕ := f.descriptors+5*f.prior

/-- Runtime descriptor fields. The frame word at slot 82 already contains the address
of a true literal word and is therefore a one-element reference vector. -/
def Frame.field (f : Frame) (d i : ℕ) : ℕ :=
  let k := i%5
  if k=0 then f.parameters else if k=1 then f.ids+i/5 else if k=2 then d+82 else if k=3 then d+83 else f.zeroAddr

/-- Complete suffix writes and final update of the dynamic operand count. -/
def Frame.image (f : Frame) (d : ℕ) (m : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (written f.start (f.field d) m (5*f.count)) (d+35) (f.prior+f.count)

/-- Read the old count and public addresses, prepare the suffix cursor and directory
addresses, and compute the final count. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 5,
  readFrame 5 62 63 35,readFrame 6 62 63 46,readFrame 7 62 63 44,readFrame 8 62 63 71,
  readFrame 9 62 63 81,readFrame 10 62 63 95,.publicWord 11 0,.constant 12 82,
  .binary .add 11 11 12,.binary .add 12 11 1,.binary .mul 13 4 5,.binary .add 13 7 13,
  .copy 14 6,.binary .add 15 5 6,.copy 16 0]

/-- Write the five words for a single vertex, including a dynamic ID pointer and
the directory word serving as a one-element vector of literal-bit addresses. -/
def step : Code := .block [.binary .mul 19 4 16,.binary .add 20 13 19,.binary .add 18 8 16,
  .store 20 10,.binary .add 20 20 1,.store 20 18,.binary .add 20 20 1,.store 20 11,
  .binary .add 20 20 1,.store 20 12,.binary .add 20 20 1,.store 20 9,.binary .add 16 16 1]

/-- Write every cube operand and install the total cell-plus-cube record count. -/
def appendCubeOperands : Code := .block [setup,.whileLt 16 14 step,writeFrame 15 62 63 35]

private structure State (f : Frame) (d i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  z0 : z.reg 0=0
  z1 : z.reg 1=1
  z2 : z.reg 2=2
  z3 : z.reg 3=3
  z4 : z.reg 4=5
  ids : z.reg 8=f.ids
  zeroAddr : z.reg 9=f.zeroAddr
  parameters : z.reg 10=f.parameters
  oneRef : z.reg 11=d+82
  oneEnd : z.reg 12=d+83
  start : z.reg 13=f.start
  count : z.reg 14=f.count
  total : z.reg 15=f.prior+f.count
  cursor : z.reg 16=i
  mem : z.mem=written f.start (f.field d) orig (5*i)

variable {w : ℕ}

private theorem step_runs (f : Frame) (d : ℕ) (orig : ℕ → ℕ) (i : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (hi : i<f.count) (hroom : f.start+5*f.count<2^w) (hid : f.ids+f.count<2^w)
    (hs : State f d i orig (.ofWords s m)) :
    BoundedRun pub mac step s m step.slots (State f d (i+1) orig) := by
  let z := NatState.ofWords s m
  change State f d i orig z at hs
  have init := hs
  obtain ⟨z0,z1,z2,z3,z4,idb,zAddr,par,oRef,oEnd,start,count,total,cursor,mem⟩ := hs
  have safe : step.fixedSafe w (readings pub) z := by
    simp [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,z1,z4,idb,start,cursor]
    omega
  apply (step.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change State f d (i+1) orig (step.fixedEval (readings pub) z)
  constructor
  case cursor => simp [step,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,cursor,z1]
  case mem =>
    simp [step,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,z1,z4,idb,zAddr,par,
      oRef,oEnd,start,cursor,mem]
    rw [show 5*(i+1) = 5*i+1+1+1+1+1 by omega]
    conv_rhs => rw [← written_step,← written_step,← written_step,← written_step,← written_step]
    simp [Frame.field,Nat.mul_add_div (by decide : 0<5),Nat.add_assoc]
  all_goals
    rwa [Code.fixedEval_protected step _ z (show step.protects 16 = true by decide) _ (by decide)]

/-- Exact native assembly of the cube suffix. The preceding cell descriptors survive
when the frame and operand banks occupy disjoint intervals. -/
theorem appendCubeOperands_runs (f : Frame) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hr : f.resident (pub 0).val (readings m))
    (hdir : (pub 0).val+95<2^w) (hspace : f.start+5*f.count<2^w)
    (hids : f.ids+f.count<2^w) :
    ∃ es t mt, Runs pub mac appendCubeOperands s m es t mt ∧
      traceCost es ≤ setup.slots+f.count*(step.slots+1)+1+(writeFrame 15 62 63 35).slots ∧
      readings mt=f.image (pub 0).val (readings m) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) := by
  obtain ⟨prior,count,desc,ids,zeroAddr,param⟩ := hr
  simp only [readings] at prior count desc ids zeroAddr param
  change f.descriptors+5*f.prior+5*f.count<2^w at hspace
  have hw : w≠0 := by rintro rfl; simp at hdir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      readings,Function.update,addressOpFits,addressOp,hw,prior,count,desc] at ⊢
    omega
  obtain ⟨a,t,ra,ha,ht⟩ := setup.runReadOnly pub mac m s safe
  have init : State f (pub 0).val 0 (readings m) (.ofWords t m) := by
    constructor
    case mem => funext j; simp [written,NatState.ofWords]
    all_goals
      change readings t _ = _
      rw [ht]
      simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,
        prior,count,desc,ids,zeroAddr,param,Frame.start]
  obtain ⟨b,u,mu,rb,hb,hu⟩ := run_counted_loop pub mac 16 14 step f.count step.slots
    (fun i => State f (pub 0).val i (readings m)) (fun _ _ h => ⟨h.cursor,h.count⟩)
    (fun i hi su mu h => step_runs f _ _ i pub mac su mu hi hspace hids h) 0 (by omega) t m init
  let z := NatState.ofWords u mu
  have endSafe : (writeFrame 15 62 63 35).fixedSafe w (readings pub) z := by
    simp [writeFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,readings]; omega
  obtain ⟨c,y,my,rc,hc,hy⟩ := (writeFrame 15 62 63 35).runFixed pub mac u mu endSafe
  have run := ra.seq (rb.seq rc)
  refine ⟨_,_,_,run,?_,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary appendCubeOperands = true by decide) run⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    simp only [Nat.sub_zero] at hb
    omega
  · have h := congrArg NatState.mem hy
    change readings my=((writeFrame 15 62 63 35).fixedEval (readings pub) z).mem at h
    rw [h]
    change State f (pub 0).val f.count (readings m) z at hu
    simp [writeFrame,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,Frame.image,
      hu.total,hu.mem,readings]

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyCubeSuffixRead.lean
section

/-! # Reading the physically assembled cube operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit DiagonalTallyMaterialize

/-- All source words and earlier cell descriptors outside the count update survive. -/
theorem Frame.image_before (f : Frame) (d : ℕ) (m : ℕ → ℕ) {a : ℕ}
    (ha : a<f.start) (hn : a≠d+35) : f.image d m a=m a := by
  rw [Frame.image,Function.update_of_ne hn,written_before _ _ _ ha]

/-- The actual five-word write for each vertex is readable in native memory. -/
theorem Frame.image_field (f : Frame) (d : ℕ) (m : ℕ → ℕ) (hdis : d+35<f.start)
    {i k : ℕ} (hi : i<f.count) (hk : k<5) :
    f.image d m (f.start+5*i+k) = f.field d (5*i+k) := by
  rw [Frame.image,Function.update_of_ne (by omega),Nat.add_assoc,written_at _ _ _ (by omega)]

/-- The compiled suffix reaches the genuine chosen ID and the designated true and
zero literal words at each owned vertex. -/
theorem Frame.packetOperand_resident {w : ℕ} (f : Frame) (d : ℕ) (m mt : Memory w)
    (out : readings mt=f.image d (readings m)) (i : ℕ) (hi : i<f.count)
    (hdir : d+95<f.start) (hids : f.ids+f.count≤f.start) (hz : f.zeroAddr<f.start)
    (trueAddr : ℕ) (ht : trueAddr<f.start)
    (hidframe : f.ids+i≠d+35) (hzframe : f.zeroAddr≠d+35) (htframe : trueAddr≠d+35)
    (hptr : (m (d+82)).val=trueAddr) (hzero : (m f.zeroAddr).val=0)
    (hone : (m trueAddr).val=1) :
    (packetOperand f.parameters (f.ids+i) f.zeroAddr (d+82) trueAddr (m (f.ids+i)).val).resident
      mt (f.start+5*i) := by
  have load (a : ℕ) (ha : a<f.start) (hn : a≠d+35) : (mt a).val=(m a).val := by
    change readings mt a=readings m a
    rw [out,f.image_before _ _ ha hn]
  have row (k : ℕ) (hk : k<5) :
      (mt (f.start+5*i+k)).val = f.field d (5*i+k) := by
    change readings mt (f.start+5*i+k) = _
    rw [out,f.image_field _ _ (by omega) hi hk]
  have hdr := row 0 (by decide)
  have a := row 1 (by decide)
  have b := row 2 (by decide)
  have c := row 3 (by decide)
  have e := row 4 (by decide)
  simp [Frame.field,Nat.mul_add_div (by decide : 0<5)] at hdr a b c e
  change (mt (f.start+5*i)).val=f.parameters ∧ (mt (f.start+5*i+1)).val=f.ids+i ∧
    (mt (f.ids+i)).val=(m (f.ids+i)).val ∧ (mt (f.start+5*i+2)).val=d+82 ∧
    (mt (f.start+5*i+3)).val=d+82+1 ∧ (mt (f.start+5*i+4)).val=f.zeroAddr ∧
    (mt f.zeroAddr).val=0 ∧ (mt (d+82)).val=trueAddr ∧ (mt trueAddr).val=1 ∧ True
  exact ⟨hdr,a,load (f.ids+i) (by omega) hidframe,b,c,e,(load _ hz hzframe).trans hzero,
    (load (d+82) (by omega) (by omega)).trans hptr,(load _ ht htframe).trans hone,trivial⟩

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalRoutedTallies.lean
section

/-! # Parameter rows by current physical owner and cube lookup rows by actual table ID

The binary use slots of the substituted polynomial are indexed by their original
batch. The same slots are processed in RAM by the present owner of their current
host cell. Summing the physical natural-number rows reindexes every slot once.
The scalar rows are already indexed by physical ownership in the mathematical tally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped BigOperators Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
variable (tags : N.Tables (Entry (Fin H) (Fin U))) (x : Ports bits)
variable (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
variable (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
variable (a : Path N cell n d blocks b h K s)

/-- Current processor team that reads the use bit of one weighted unary occurrence. -/
def routedPowerOwner (i : PowerSlot (Fin T) (Fin H) B) : Fin T :=
  pathOwner label team a (.inl (words.site i))

/-- Increment of a natural parameter subtotal from this actual original power slot. -/
noncomputable def routedPower (i : PowerSlot (Fin T) (Fin H) B) (p : Fin H) : ℕ :=
  slotPower i (words.localUse (pathEdges slot a) (fun _ j => x j.val) i.1 i.2.1 i.2.2) p

/-- The owner's parameter subtotal is a natural sum over the occurrences in its
current host cells, including repeated powers with the same parameter and place. -/
noncomputable def routedParameterRow (t : Fin T) (p : Fin H) : ℕ :=
  ∑ i : {i : PowerSlot (Fin T) (Fin H) B // routedPowerOwner tags words label team a i = t},
    routedPower slot tags x words a i.val p

omit [Fintype Cell] in
/-- All parameter rows together recover the exponent of the original batch-indexed
tally. Several batches' powers at a given place can have the same physical owner. -/
theorem sum_routedParameterRow (p : Fin H) :
    (∑ t, routedParameterRow slot tags x words label team a t p) =
      (pathTally slot tags x pos words label team a).exponents p := by
  unfold routedParameterRow
  rw [Fintype.sum_fiberwise (routedPowerOwner tags words label team a) (fun i => routedPower slot tags x words a i p)]
  simp only [PowerSlot,Fintype.sum_prod_type,routedPower,slotPower,Finsupp.single_apply,
    pathTally,PowerWords.localTally,Diagonal.Tally.exponents,Diagonal.batchExponent,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q = p
  · subst q; simp
  · simp [hq]

/-- ID of the selected scalar entry computed by the physical packet lookup, using
the actual selector, vertex, demand-end words and supply-edge assignment. -/
def pathPacketID (pv : Packet n d blocks × Vertex (n+1)) : Fin U :=
  pos pv.1 (Cube.Tally.packetEntry D b s (a.2.2.2.1 pv.1) pv.2 (a.2.2.1 pv.1) (a.2.2.2.2 pv.1))

omit [Fintype Cell] [DecidableEq Cell] in
/-- The packet contribution in a mathematical physical path uses exactly the ID
read by the native packet lookup, even when its field value is zero. -/
theorem pathExtra_eq_lookup (pv : Packet n d blocks × Vertex (n+1)) :
    pathExtra (Param := Fin H) pos a pv = gadget (pathPacketID pos a pv) := rfl

/-- Rewriting a sum over a routed owner fiber as a masked sum on the full
finite population preserves each occurrence, including ties in the owner map. -/
theorem sum_owner_fiber {A I : Type*} [Fintype A] [DecidableEq I]
    (owner : A → I) (t : I) (f : A → ℕ) :
    (∑ i : {i : A // owner i = t}, f i.val) = ∑ i, if owner i = t then f i else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => owner i = t)) (by simp) f,
    Finset.sum_filter]

/-- The owner of all original site factors placed in this actual host cell. -/
def pathCellOwner (c : Cell) : Fin T :=
  team (label c (chosen b s a.2.2.2.1))

/-- The original site-tag multiplicities in a single host cell, without the additional
cube factors. This is the count the cell macro verifies before the outer tally reads it. -/
noncomputable def pathCellCounts (c : Cell) (g : Fin U) : ℕ :=
  ∑ v : {v : N.Site // cell v = c},
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g

/-- The mathematical gadget row is the sum of the routed host-cell counts and one
actual lookup ID from each routed cube vertex. This formula includes field-zero entries. -/
theorem pathTally_counts_eq_cells_packets (t : Fin T) (g : Fin U) :
    (pathTally slot tags x pos words label team a).counts t g =
      (∑ c : {c : Cell // pathCellOwner label team a c = t}, pathCellCounts slot tags x a c.val g) +
      ∑ pv : {pv : Packet n d blocks × Vertex (n+1) // pathOwner label team a (.inr pv) = t},
        if pathPacketID pos a pv.val = g then 1 else 0 := by
  let siteCount (v : N.Site) := (counters (tags v (pathEdges slot a v) (fun p => x p.val))).2 g
  have sites : (∑ c : {c : Cell // pathCellOwner label team a c = t}, pathCellCounts slot tags x a c.val g) =
      ∑ v : N.Site, if pathCellOwner label team a (cell v) = t then siteCount v else 0 := by
    rw [sum_owner_fiber (pathCellOwner label team a) t (fun c => pathCellCounts slot tags x a c g),
      ←Fintype.sum_fiberwise cell (fun v => if pathCellOwner label team a (cell v) = t then siteCount v else 0)]
    apply Finset.sum_congr rfl
    intro c _
    have same (v : {v : N.Site // cell v = c}) : cell v.val = c := v.property
    by_cases hc : pathCellOwner label team a c = t
    · simp only [hc,ite_true,pathCellCounts,same,siteCount]
    · simp [hc,same]
  rw [sites,sum_owner_fiber (fun pv => pathOwner label team a (.inr pv)) t
    (fun pv => if pathPacketID pos a pv = g then 1 else 0)]
  simp only [pathTally,PowerWords.localTally]
  let W (v : N.Site ⊕ (Packet n d blocks × Vertex (n+1))) :=
    (counters (v.elim (fun z => tags z (pathEdges slot a z) (fun p => x p.val)) (pathExtra pos a))).2 g
  have forget (enum : Fintype {v // pathOwner label team a v = t}) :
      (∑ v ∈ @Finset.univ _ enum, W v.val) = ∑ v, if pathOwner label team a v = t then W v else 0 := by
    have eq := sum_owner_fiber (pathOwner label team a) t W
    exact (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim enum _)) (fun _ _ => rfl)).trans eq
  refine (forget _).trans ?_
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (·+·) rfl
  apply Finset.sum_congr rfl
  intro pv _
  simp [W,pathExtra_eq_lookup,gadget,Finsupp.single_apply]

/-- Natural rows used by the RAM subtotal broadcast: the original unary choices
grouped by their current owners, followed by all host and cube gadget counts. -/
noncomputable def physicalRow (t : Fin T) : Fin (H+U) → ℕ :=
  Fin.append (routedParameterRow slot tags x words label team a t)
    ((pathTally slot tags x pos words label team a).counts t)

omit [Fintype Cell] in
/-- The summed natural subtotal words from all physical teams are the parameter
exponents and scalar counts used by the residue entry computation. -/
theorem sum_physicalRow (j : Fin (H+U)) :
    (∑ t, physicalRow slot tags x pos words label team a t j) =
      ∑ t, DiagonalTallyRAM.tallyRow (pathTally slot tags x pos words label team a) t j := by
  refine Fin.addCases ?_ ?_ j
  · intro p
    simp only [physicalRow,Fin.append_left]
    exact (sum_routedParameterRow slot tags x pos words label team a p).trans
      (DiagonalTallyRAM.tallyRow_parameter _ _).symm
  · intro g
    simp only [physicalRow,Fin.append_right,DiagonalTallyRAM.tallyRow]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeNumbering.lean
section

/-! # Transport of the actual selected unary slots and scalar lookup positions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing
open scoped BigOperators Classical

variable {Team Param Gadget Team' Param' Gadget' : Type*}

/-- Number a passing pair of counter vectors. Failed local assignments keep
their rejection tag, even if the passing pair of counters would be zero. -/
noncomputable def numberEntry (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') :
    Entry Param Gadget → Entry Param' Gadget' :=
  WithZero.recZeroCoe 0 fun z => passed (z.toAdd.1.mapDomain param) (z.toAdd.2.mapDomain scalar)

theorem counters_numberEntry (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') (z : Entry Param Gadget) :
    counters (numberEntry param scalar z) =
      ((counters z).1.mapDomain param,(counters z).2.mapDomain scalar) := by
  induction z using WithZero.recZeroCoe with
  | zero => simp [numberEntry,counters]; rfl
  | coe z => rfl

theorem numberEntry_gadget (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') (g : Gadget) :
    numberEntry param scalar (gadget g) = gadget (scalar g) := by
  change passed (Finsupp.mapDomain param 0) (Finsupp.mapDomain scalar (Finsupp.single g 1)) = _
  rw [Finsupp.mapDomain_zero,Finsupp.mapDomain_single]
  rfl

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

/-- Original batch, grammar-label and binary-place numbering for the true
power occurrence. Its binary place is the one used by the native reader. -/
def numberSlot (team : Team ≃ Team') (param : Param ≃ Param') :
    PowerSlot Team Param b ≃ PowerSlot Team' Param' b :=
  team.prodCongr (param.prodCongr (Equiv.refl (Fin b)))

/-- Apply the grammar and scalar numberings independently to each stored site entry. -/
noncomputable def numberTables (param : Param ≃ Param') (scalar : Gadget ≃ Gadget')
    (tags : N.Tables (Entry Param Gadget)) : N.Tables (Entry Param' Gadget') :=
  fun v e x => numberEntry param scalar (tags v e x)

namespace PowerWords

variable [Fintype Team] [Fintype Team'] [Fintype Param] [Fintype Param']
    {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags)
    (team : Team ≃ Team') (param : Param ≃ Param') (scalar : Gadget ≃ Gadget')

/-- Read exactly the same original bits and hosting sites after replacing
their external names by the finite integers used by the team RAM. -/
noncomputable def number : PowerWords Team' Param' Gadget' b N (numberTables param scalar tags) where
  site j := words.site ((numberSlot team param).symm j)
  selected v e x j := words.selected v e x ((numberSlot team param).symm j)
  located v e x j := words.located v e x _
  exact v e x := by
    change (counters (numberEntry param scalar (tags v e x))).1 = _
    rw [counters_numberEntry,words.exact,Finsupp.mapDomain_finsetSum]
    apply Fintype.sum_equiv (numberSlot team param)
    intro j
    rw [Equiv.symm_apply_apply]
    simp [slotPower,numberSlot]

theorem number_localUse (e : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N)
    (t : Team') (p : Param') (j : Fin b) :
    (words.number team param scalar).localUse e x t p j =
      words.localUse e x (team.symm t) (param.symm p) j := rfl

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalNumberedRows.lean
section

/-! # Physical subtotal arrays in the native batch, grammar and scalar coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Tally

variable {Team Param Gadget Gadget' : Type*} {B : ℕ}

/-- Scalar positions occupy the dense table directory in their fixed order. -/
def numberScalars (t : Tally Team Param Gadget B) (scalar : Gadget ≃ Gadget') : Tally Team Param Gadget' B :=
  ⟨t.powers,fun j g => t.counts j (scalar.symm g)⟩

private theorem ext_arrays (a b : Tally Team Param Gadget B) (p : a.powers=b.powers) (c : a.counts=b.counts) : a=b := by
  cases a; cases b; simp_all

end Diagonal.Tally

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} {Team Param Gadget : Type*} [Fintype Cell] [DecidableEq Cell]
    [Fintype Team] [Fintype Param]
    {N : Network D P bits} {cell : N.Site → Cell}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (words : PowerWords Team Param Gadget B N tags)
    (label : Cell → Label (n+1) d) (owner : Fin d → Team)
    (a : Path N cell n d blocks b h K s) (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

omit [Fintype Cell] in
/-- The numbered path tally reads identical local power bits and identical
scalar entries. Each lookup is recorded at its actual routed owner. -/
theorem pathTally_number :
    pathTally slot (numberTables param scalar tags) x (fun p => scalar ∘ pos p) (words.number team param scalar)
      label (team ∘ owner) a =
    ((pathTally slot tags x pos words label owner a).renumber team param).numberScalars scalar := by
  apply Tally.ext_arrays
  · rfl
  · funext t g
    let e := Equiv.subtypeEquivRight (fun v : N.Site ⊕ (Packet n d blocks × Vertex (n+1)) =>
      show pathOwner label (team ∘ owner) a v = t ↔ pathOwner label owner a v = team.symm t from by
        cases v <;> exact team.eq_symm_apply.symm)
    simp only [pathTally,PowerWords.localTally,Tally.renumber,Tally.numberScalars]
    refine @Fintype.sum_equiv _ _ ℕ ?_ ?_ _ e _ _ ?_
    intro v
    have vals (w : N.Site ⊕ (Packet n d blocks × Vertex (n+1))) :
        w.elim (fun z => numberTables param scalar tags z (pathEdges slot a z) (fun p => x p.val))
          (pathExtra (fun p => scalar ∘ pos p) a) =
        numberEntry param scalar (w.elim (fun z => tags z (pathEdges slot a z) (fun p => x p.val)) (pathExtra pos a)) := by
      cases w with
      | inl v => rfl
      | inr pv => exact (numberEntry_gadget param scalar _).symm
    change (counters _).2 g = (counters ((e v).val.elim _ _)).2 (scalar.symm g)
    rw [vals,counters_numberEntry,Finsupp.mapDomain_equiv_apply]
    rfl

omit [Fintype Cell] in
/-- The original slot numbering and the present team assignment can differ
inside a row. Summation over all current processors recovers each numbered
exponent and each scalar multiplicity of this very same passing path. -/
theorem sum_numbered_physicalRow (j : Fin (H+U)) :
    (∑ t, physicalRow slot (numberTables param scalar tags) x (fun p => scalar ∘ pos p)
      (words.number team param scalar) label (team ∘ owner) a t j) =
    ∑ t, DiagonalTallyRAM.tallyRow
      (((pathTally slot tags x pos words label owner a).renumber team param).numberScalars scalar) t j := by
  rw [sum_physicalRow,pathTally_number]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeMeanPhysicalTables.lean
section

/-! # The sparse public cable and delivery tables return the physical packing labels

The chooser reads the source and destination cell words and the width from each cable
triple. Each delivery contributes its destination and width from the seven-word row.
Slot placement may leave holes or rows for cables absorbed into one cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open MeanChoice LabelIndex Crossing Finset

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Descriptor rows before public numbering and padding. Every live wire and
delivered datum represents its actual number of unit bits. -/
abbrev networkRows :=
  trafficRows (crossSrc N cell) (crossDst N cell) recv (crossWidth N cell) dataWidth

/-- A native label scan starts with the cache decoded from the original traffic tables. -/
def tableCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (z : ℕ) : Fin l.cells → Fin (z+1) :=
  scanNat (fromTables l m ep) (List.finRange l.cells) ∅ (fun _ => 0) (cache (fromTables l m ep) ∅ (fun _ => 0))

omit [Fintype Cell] [DecidableEq Cell] [Fintype A] in
/-- The row and column conditions on the actual input that suffice for transporting the
physical load calculation. Zero-width rows may name any valid dummy endpoints. -/
theorem placement_of_columns (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) (edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount) (dataOrd : A ↪ Fin l.deliveryCount)
    (hc : ∀ e, let t := cableAt l m (edgeOrd e)
      (t.src = (cells (crossSrc N cell e)).val ∧ t.dst = (cells (crossDst N cell e)).val ∧ t.width = crossWidth N cell e) ∨
      (liveWidth t = 0 ∧ crossWidth N cell e = 0))
    (ha : ∀ a, let t := deliveryAt l m (dataOrd a)
      (t.1 = (cells (recv a)).val ∧ t.2 = dataWidth a) ∨ (t.2 = 0 ∧ dataWidth a = 0))
    (ec : ∀ i ∉ Set.range edgeOrd, liveWidth (cableAt l m i) = 0)
    (dc : ∀ i ∉ Set.range dataOrd, (deliveryAt l m i).2 = 0) :
    RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd) := by
  constructor
  · rintro (e|a)
    · let t := cableAt l m (edgeOrd e)
      rcases hc e with ⟨hs,hd,hw⟩ | hz
      · left
        have hdiff : t.src ≠ t.dst := by
          intro h
          exact e.property (cells.injective (Fin.ext (hs.symm.trans (h.trans hd))))
        change Traffic.cable ⟨t.src,_⟩ ⟨t.dst,_⟩ (liveWidth t) =
          Traffic.cable (cells (crossSrc N cell e)) (cells (crossDst N cell e)) (crossWidth N cell e)
        rw [liveWidth,ite_eq_right hdiff,hw]
        exact congrArg₂ (fun a b => Traffic.cable a b (crossWidth N cell e)) (Fin.ext hs) (Fin.ext hd)
      · exact Or.inr hz
    · rcases ha a with ⟨hr,hw⟩ | hz
      · left
        change Traffic.delivery ⟨(deliveryAt l m (dataOrd a)).1,_⟩ (deliveryAt l m (dataOrd a)).2 =
          Traffic.delivery (cells (recv a)) (dataWidth a)
        exact congrArg₂ Traffic.delivery (Fin.ext hr) hw
      · exact Or.inr hz
  · rintro (i|j) h
    · exact ec i (fun ⟨e,he⟩ => h ⟨.inl e,congrArg Sum.inl he⟩)
    · exact dc j (fun ⟨a,ha⟩ => h ⟨.inr a,congrArg Sum.inr ha⟩)

/-- Visiting the actual cells in increasing public ordinal order yields their original
physical packing codes, including sparse arrays and absorbed edges. -/
theorem tableCodes_eq_meanPackedCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd)) (z : ℕ) :
    tableCodes l m ep z = meanPackedCodes N cell recv dataWidth ((List.finRange l.cells).map cells.symm) z ∘ cells.symm := by
  let cs := (List.finRange l.cells).map cells.symm
  have order : cs.map cells = List.finRange l.cells := by simp [cs,List.map_map,Function.comp_def]
  have h := p.scan cs ∅ (fun _ => (0 : Fin (z+1)))
  rw [order,map_empty] at h
  have hf := scanNat_eq_follow (crossSrc N cell) (crossDst N cell) recv (crossWidth N cell) dataWidth
    (fun e => e.property) cs ∅ (fun _ => (0 : Fin (z+1)))
  change tableCodes l m ep z = (scanNat (networkRows N cell recv dataWidth) cs ∅ (fun _ => 0)
    (cache (networkRows N cell recv dataWidth) ∅ (fun _ => 0))) ∘ cells.symm at h
  rw [hf] at h
  exact h

/-- Decoding an output symbol from the physical arrays produces the same product label
used for the directed packet bins. -/
theorem decoded_tableCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd))
    (n d : ℕ) (hd : 0 < d) (c : Cell) :
    decodeProduct n d hd (tableCodes l m ep (d^(n+1)-1) (cells c)) =
      meanPackedLabel N cell recv dataWidth ((List.finRange l.cells).map cells.symm) n d hd c := by
  rw [tableCodes_eq_meanPackedCodes N cell recv dataWidth l m ep cells p]
  simp [meanPackedLabel]

/-- The two simultaneous load bounds for the labels decoded directly from the original public
arrays, with zero slots and ascending public cell order. -/
theorem tableCodes_balanced (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd))
    (n d : ℕ) (hd : 0 < d) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := fun c => decodeProduct n d hd (tableCodes l m ep (d^(n+1)-1) (cells c))
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u) label ≤ 4*W/(d^(n+1) : ℕ) := by
  intro label
  let cs := (List.finRange l.cells).map cells.symm
  have eq : label = meanPackedLabel N cell recv dataWidth cs n d hd :=
    funext (decoded_tableCodes N cell recv dataWidth l m ep cells p n d hd)
  have hd' : cs.Nodup := List.Nodup.map cells.symm.injective (List.nodup_finRange l.cells)
  have hc' : cs.toFinset = univ := by
    ext c
    simp [cs,List.mem_map]
    exact cells.symm.surjective c
  rw [eq]
  exact meanPackedLoads N cell recv dataWidth cs hd' hc' n d hd h

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelStageScan.lean
section

/-! # The ascending RAM stages return the sparse scan's physical packing codes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice

variable {n : ℕ} {I : Type*} [Fintype I]

/-- The forward ordinal loop and the list-based recursive sparse scan have the same
result at their normal end, including the case of an empty set of cells. -/
theorem stage_eq_scanNat (rows : I → Traffic (Fin n)) (z : ℕ) :
    stage rows z n = scanNat rows (List.finRange n) ∅ (fun _ => 0) (cache rows ∅ (fun _ => 0)) := by
  let rest (k : ℕ) := scanNat rows ((List.finRange n).drop k) (cellsBefore n k)
    (stage rows z k) (cache rows (cellsBefore n k) (stage rows z k))
  have step (k : ℕ) (h : k < n) : rest k = rest (k+1) := by
    let c : Fin n := ⟨k,h⟩
    have split : (List.finRange n).drop k = c :: (List.finRange n).drop (k+1) := by
      have len : k < (List.finRange n).length := by simpa using h
      have front : (List.finRange n)[k] = c := List.getElem_finRange len
      exact (List.cons_getElem_drop_succ (h := len)).symm.trans
        (congrArg (fun a => a :: (List.finRange n).drop (k+1)) front)
    have fresh : c ∉ cellsBefore n k := by simp [c,cellsBefore]
    dsimp only [rest]
    rw [split,scanNat,ite_eq_right fresh,stage,dite_eq_left h,cellsBefore_succ h]
    simp only [scoreNat,commit_cache]
    rfl
  have all (k : ℕ) (h : k ≤ n) : rest 0 = rest k := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (step k (by omega))
  have h := all n le_rfl
  have done : (List.finRange n).drop n = [] := List.drop_eq_nil_iff.mpr (by simp)
  simpa [rest,done,cellsBefore,scanNat,stage] using h.symm

/-- Applied to the actual decoded traffic arrays, the last native ordinal stage is the
input used by the physical balanced-label calculation. -/
theorem stage_tables (l : Cube.LabelIndex.Layout) (m : ℕ → ℕ) (ep : Cube.LabelIndex.Endpoints l m) (z : ℕ) :
    stage (Cube.LabelIndex.fromTables l m ep) z l.cells = Cube.Physical.tableCodes l m ep z :=
  stage_eq_scanNat _ _

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeDirectedIntervalTables.lean
section

/-! # Constructing the ordered physical intervals from the chooser's real cable table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing MeanChoice

/-- Interval layout sharing the chooser's processed three-word table and alphabet. -/
def chooserLayout (t : LabelIndex.Layout) (frame labels widths ordinals : ℕ) : Layout :=
  ⟨frame,t.cables,t.cableCount,labels,t.labels,widths,ordinals⟩

/-- The product label's actual radix code in the public alphabet. -/
def productCode (n d z : ℕ) (h : d^(n+1) = z) : Label (n+1) d ↪ Fin z :=
  (finFunctionFinEquiv.trans (finCongr h)).toEmbedding

private theorem empty_iff (t : LabelIndex.Cable) : LabelIndex.liveWidth t = 0 ↔ t.src = t.dst ∨ t.width = 0 := by
  by_cases h : t.src = t.dst <;> simp [LabelIndex.liveWidth,h]

/-- Numbering the chooser's occupied cable rows in increasing address order
gives a physical interval directory for the actual mean-chosen labels. The
hypotheses describe the sparse traffic table and the resident chooser output. -/
theorem physicalRows_of_chooser {D n d : ℕ} {P : Type*} {bits : P → ℕ} {C : Type}
    [Fintype C] [DecidableEq C] {A : Type*} [Fintype A]
    (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (dataWidth : A → ℕ)
    (t : LabelIndex.Layout) (before : ℕ → ℕ) (ep : LabelIndex.Endpoints t before)
    (cells : C ≃ Fin t.cells) (edges : N.CrossingEdge cell ↪ Fin t.cableCount)
    (data : A ↪ Fin t.deliveryCount) (hd : 0 < d) (hz : d^(n+1) = t.labels)
    (placement : RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t before ep)
      cells (edges.sumMap data)) (frame labels widths ordinals : ℕ)
    (assigned : ∀ c, before (labels+(cells c).val) = (tableCodes t before ep (d^(n+1)-1) (cells c)).val) :
    let l := chooserLayout t frame labels widths ordinals
    let cs := (List.finRange t.cells).map cells.symm
    ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
      (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
      (∀ e, row (ord e) = edges e) ∧ PhysicalRows N cell l before ord row
        (cells.toEmbedding.trans Fin.valEmbedding) (meanPackedLabel N cell recv dataWidth cs n d hd)
        (productCode n d t.labels hz) := by
  classical
  obtain ⟨ord,row,loc⟩ := exists_ordered_rows edges
  refine ⟨ord,row,loc,?_,?_,?_⟩
  · intro i
    let e := ord.symm i
    have hi : row i = edges e := by simpa only [e,Equiv.apply_symm_apply] using loc e
    have hval : (row i).val = (edges e).val := congrArg Fin.val hi
    let r := LabelIndex.cableAt t before (edges e)
    have equiv := placement.live (.inl e)
    change rowEquivalent (.cable ⟨r.src,_⟩ ⟨r.dst,_⟩ (LabelIndex.liveWidth r))
      (.cable (cells (crossSrc N cell e)) (cells (crossDst N cell e)) (crossWidth N cell e)) at equiv
    change (before (t.cables+3*(row i).val) = _ ∧ before (t.cables+3*(row i).val+1) = _ ∧
      before (t.cables+3*(row i).val+2) = _) ∨
      ((before (t.cables+3*(row i).val) = before (t.cables+3*(row i).val+1) ∨
        before (t.cables+3*(row i).val+2) = 0) ∧ _)
    rw [hval,Nat.mul_comm 3]
    change (r.src = (cells (crossSrc N cell e)).val ∧ r.dst = (cells (crossDst N cell e)).val ∧
      r.width = crossWidth N cell e) ∨ ((r.src = r.dst ∨ r.width = 0) ∧ crossWidth N cell e = 0)
    rcases equiv with he | ⟨hr,hw⟩
    · obtain ⟨hs,ht,hw⟩ := Traffic.cable.inj he
      have a := congrArg (fun j : Fin t.cells => j.val) hs
      have b := congrArg (fun j : Fin t.cells => j.val) ht
      have distinct : r.src ≠ r.dst := by
        intro eq
        exact e.property (cells.injective (Fin.ext (a.symm.trans (eq.trans b))))
      exact Or.inl ⟨a,b,by simpa only [LabelIndex.liveWidth,ite_eq_right distinct] using hw⟩
    · exact Or.inr ⟨(empty_iff r).mp hr,hw⟩
  · intro c
    rw [← decoded_tableCodes N cell recv dataWidth t before ep cells placement n d hd c]
    change before (labels+(cells c).val) = (finFunctionFinEquiv (finFunctionFinEquiv.symm _)).val
    rw [Equiv.apply_symm_apply]
    exact assigned c
  · intro r hr
    have hx : Sum.inl r ∉ Set.range (edges.sumMap data) := by
      rintro ⟨e|a,he⟩
      · exact hr ⟨ord e,(loc e).trans (Sum.inl.inj he)⟩
      · cases he
    have hz := placement.unused (.inl r) hx
    change LabelIndex.liveWidth (LabelIndex.cableAt t before r) = 0 at hz
    simpa only [Layout.src,Layout.dst,Layout.width,chooserLayout,LabelIndex.cableAt,Nat.mul_comm 3]
      using (empty_iff _).mp hz

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterHostPins.lean
section

/-! # Owned packet banks and the original padded host ends

A team needs only the bits at its own endpoint labels. The directed interval
table marks the beginning of the unused suffix of each ordered label pair.
Consequently checking those suffix words in the actual owner banks gives the
two zero factors of the physical host contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostAddress

open Crossing Physical NativeIntervals Tally VPVNP.MotifBase

variable {n d blocks b h K s : ℕ} {Team : Type*}

/-- Physical owner of the original endpoint, at the chosen grouping coordinate. -/
def endOwner (i : Fin (n+1)) (team : Fin d → Team) (dst : Bool)
    (u : Label (n+1) d × Label (n+1) d) : Team := team (if dst then u.2 i else u.1 i)

/-- The actual words supplied by the singleton and owned packet scatters at both endpoint labels. -/
structure EndBanks (i : Fin (n+1)) (team : Fin d → Team) (pack singles : Team → ℕ)
    (mem : Team → ℕ → ℕ) (single : SingleSlot n d blocks (h*b) → Bool)
    (ends : Packet n d blocks → Ends n → Fin (h*b) → Bool) (K s : ℕ) : Prop where
  /-- A retained singleton is available to each of its endpoint owners. -/
  singleton : ∀ (q : SingleSlot n d blocks (h*b)) (side : Bool),
    let t := endOwner i team side q.1.val
    mem t (singles t + (code q.1.val.1*d^(n+1)+code q.1.val.2)*(blocks*(h*b))+q.2.val) = (single q).toNat
  /-- A packet's demand bit is available in the group owning its attached cube vertex. -/
  demand : ∀ (p : Packet n d blocks) (v : Vertex n) (side : Bool) (j : Fin (h*b)),
    let t := team (vertexLabel p (if side then stop v else start v) i)
    mem t (pack t + Owned.packetIndex p*bankWidth n b h K s + demandOffset n b h K (v,side) j) =
      (ends p (v,side) j).toNat

/-- The public three-field directory and native arithmetic access the actual source bit of an original endpoint. -/
theorem EndBanks.read {i : Fin (n+1)} {team : Fin d → Team} {pack singles : Team → ℕ}
    {mem : Team → ℕ → ℕ} {single : SingleSlot n d blocks (h*b) → Bool}
    {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
    (banks : EndBanks i team pack singles mem single ends K s)
    (u v : Label (n+1) d) (ord : Fin (blocks*(h*b))) (side : Bool) :
    let t := endOwner i team side (u,v)
    mem t (address d (n+1) blocks (h*b) (pack t) (bankWidth n b h K s) (selectorWidth n K h)
      (singles t) (code u) (code v) ord.val side) =
      (readEnd single ends side ((u,v),ord)).toNat := by
  intro t
  rw [address_eq_split,readEnd]
  cases hs : splitSlot n d blocks (h*b) ((u,v),ord) with
  | inr q =>
    have back := congrArg (splitSlot n d blocks (h*b)).symm hs
    rw [Equiv.symm_apply_apply] at back
    have hp : (u,v) = q.1.val := congrArg Prod.fst back
    simpa only [t,hp] using banks.singleton q side
  | inl z =>
    obtain ⟨p,v',j⟩ := z
    have back := congrArg (splitSlot n d blocks (h*b)).symm hs
    rw [Equiv.symm_apply_apply] at back
    have labels := (congrArg Prod.fst back).trans (inverseSlot_labels p v' j)
    change (u,v) = _ at labels
    have own : t = team (vertexLabel p (if side then stop v' else start v') i) := by
      change endOwner i team side (u,v) = _
      rw [labels]
      cases side <;> rfl
    rw [own]
    exact banks.demand p v' side j

/-- The native zero tests for all teams, on the actual shared-memory table of directed live widths. -/
def TailTests (i : Fin (n+1)) (team : Fin d → Team) (pack singles : Team → ℕ) (K s h b blocks : ℕ)
    (mem : Team → ℕ → ℕ) (used : ℕ → ℕ) : Prop :=
  ∀ t (u v : Label (n+1) d) (side : Bool), endOwner i team side (u,v) = t →
    ∀ j : Fin (blocks*(h*b)), used (code u*d^(n+1)+code v) ≤ j.val →
      mem t (address d (n+1) blocks (h*b) (pack t) (bankWidth n b h K s) (selectorWidth n K h)
        (singles t) (code u) (code v) j.val side) = 0

/-- Physical zero tests are exactly the host's two pins for every unoccupied padded slot.
The width readout is the result of the verified native interval pass. -/
theorem tailTests_iff {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {l : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin l.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = l.alphabet}
    (rows : PhysicalRows N cell l before ord row cells label (productCode n d l.alphabet hz))
    (image : l.Image before l.count dir) (cap)
    {i : Fin (n+1)} {team : Fin d → Team} {pack singles : Team → ℕ}
    {mem : Team → ℕ → ℕ} {single : SingleSlot n d blocks (h*b) → Bool}
    {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool} (banks : EndBanks i team pack singles mem single ends K s) :
    TailTests i team pack singles K s h b blocks mem (fun k => dir (l.widths+k)) ↔
      ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
        readEnd single ends false q = false ∧ readEnd single ends true q = false := by
  have missing (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) :
      ((u,v),j) ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap) ↔
        dir (l.widths + (code u*d^(n+1)+code v)) ≤ j.val := by
    rw [mem_range_packedSlot_iff,not_lt,← rows.image_load image (u,v)]
    have he : pairCode (productCode n d l.alphabet hz) (u,v) = code u*d^(n+1)+code v := by
      change (finFunctionFinEquiv u).val*l.alphabet+(finFunctionFinEquiv v).val = _
      rw [← hz]
      rfl
    rw [he]
  constructor
  · intro tests q hq
    obtain ⟨⟨u,v⟩,j⟩ := q
    have both (side : Bool) : readEnd single ends side ((u,v),j) = false := by
      have hz := (banks.read u v j side).symm.trans (tests _ u v side rfl j ((missing u v j).mp hq))
      simpa using hz
    exact ⟨both false,both true⟩
  · intro pins t u v side own j hj
    subst t
    rw [banks.read]
    obtain ⟨src,dst⟩ := pins ((u,v),j) ((missing u v j).mpr hj)
    cases side <;> simp [src,dst]

end Cube.HostAddress

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingTail.lean
section

/-! # The native suffix checks test every physical padding pin

The runtime cursor enumerates all pairs of product labels. Its two owner lookups
recover the two endpoints' group owners. At each owner the resident kind, first
packet, and vertex fields give the same singleton or demand-bit address as the
physical host contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress VPVNP.MotifBase Tally

variable {Team : Type*} {n d blocks b h K s : ℕ}

/-- Three actual directory words used at every product-label pair. -/
def TripleWords (n d blocks table : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ u v : Label (n+1) d,
    let a := table+3*(code u*d^(n+1)+code v)
    mem a = PairDirectory.kind d (code u) (code v) (n+1) ∧
      mem (a+1) = PairDirectory.firstPacketIndex d (code u) (code v) (n+1) blocks ∧
      mem (a+2) = PairDirectory.vertexNo d (code u) (code v) (n+1)

/-- Read the three fields directly from the verified image of the native directory pass. -/
theorem tripleWords_of_image {dir : PairDirectory.Layout} {orig mem : ℕ → ℕ}
    (image : PairDirectory.Image dir orig dir.count mem) (axes : dir.axes = n+1) :
    TripleWords n dir.d dir.blocks dir.table mem := by
  intro u v
  have z : dir.Z = dir.d^(n+1) := by simp [PairDirectory.Layout.Z,axes]
  have lt (x : Label (n+1) dir.d) : code x < dir.Z := z ▸ (finFunctionFinEquiv x).isLt
  simpa only [z,axes] using image.lookup (code u) (code v) (lt u) (lt v)

/-- Identification of a team's actual padding cache and memory tables with the
physical grouping, banks and occupied-width array. -/
structure TailHeader (i : Fin (n+1)) (group : Fin d → Team) (number : Team ↪ ℕ)
    (t : Team) (l : Layout) (mem used : ℕ → ℕ) (blocks b h K s : ℕ) : Prop where
  /-- Product alphabet size, radix, and selected coordinate place. -/
  alphabet : l.labels = d^(n+1) ∧ l.groups = d ∧ l.place = d^i.val
  /-- Native bin and packet bank shape. -/
  banks : l.blocks = blocks ∧ l.bc = h*b ∧ l.bankWidth = bankWidth n b h K s ∧
    l.selectorWidth = selectorWidth n K h
  /-- The physical site number stored in the public cache. -/
  site : l.team = number t
  /-- The owner table stores the physical team for every symbol of this coordinate. -/
  owners : ∀ g : Fin d, mem (l.owners+g.val) = number (group g)
  /-- The occupied-width words are those of the actual directed interval table. -/
  widths : ∀ key < l.count, mem (l.widths+key) = used key
  /-- Kind, first packet and vertex read from the actual native pair directory. -/
  triples : TripleWords n d blocks l.triples mem

private theorem key_lt (u v : Label (n+1) d) :
    code u*d^(n+1)+code v < d^(n+1)*d^(n+1) := by
  have hu := Nat.mul_le_mul_right (d^(n+1)) (finFunctionFinEquiv u).isLt
  rw [Nat.succ_mul] at hu
  exact (Nat.add_lt_add_left (finFunctionFinEquiv v).isLt _).trans_le hu

private theorem key_parts (u v : Label (n+1) d) :
    (code u*d^(n+1)+code v)/d^(n+1) = code u ∧ (code u*d^(n+1)+code v)%d^(n+1) = code v := by
  have hv : code v < d^(n+1) := (finFunctionFinEquiv v).isLt
  rw [Nat.mul_comm (code u),Nat.mul_add_div (Nat.zero_lt_of_lt hv),Nat.div_eq_of_lt hv,
    Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hv]
  exact ⟨rfl,rfl⟩

private theorem key_surj {k : ℕ} (hk : k < d^(n+1)*d^(n+1)) :
    ∃ u v : Label (n+1) d, code u*d^(n+1)+code v = k := by
  have pos : 0 < d^(n+1) := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at hk
  let u : Fin (d^(n+1)) := ⟨k/d^(n+1),(Nat.div_lt_iff_lt_mul pos).2 hk⟩
  let v : Fin (d^(n+1)) := ⟨k%d^(n+1),Nat.mod_lt _ pos⟩
  refine ⟨finFunctionFinEquiv.symm u,finFunctionFinEquiv.symm v,?_⟩
  simp only [code,Equiv.apply_symm_apply,u,v]
  exact Nat.div_add_mod' ..

private theorem kind_cases (d u v axes : ℕ) :
    PairDirectory.kind d u v axes = 0 ∨ PairDirectory.kind d u v axes = 1 := by
  induction axes with
  | zero => exact Or.inr rfl
  | succ a ih => rw [PairDirectory.kind]; split <;> simp_all

variable {i : Fin (n+1)} {group : Fin d → Team} {number : Team ↪ ℕ}
  {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- The integer digit read in register 33 belongs to the same owner as the native
endpoint of the original label pair. -/
theorem TailHeader.owner_eq (header : TailHeader i group number t l mem used blocks b h K s)
    (u v : Label (n+1) d) (side : Bool) :
    l.owner mem (code u*d^(n+1)+code v) side = number (endOwner i group side (u,v)) := by
  obtain ⟨hd,hg,hp⟩ := header.alphabet
  obtain ⟨hu,hv⟩ := key_parts u v
  cases side <;> simp only [Layout.owner,Layout.ownerAt,Layout.label,endOwner,Bool.false_eq_true,
    ↓reduceIte,hd,hg,hp,hu,hv]
  · exact (congrArg (fun k => mem (l.owners+k)) (code_digit u i)).trans (header.owners (u i))
  · exact (congrArg (fun k => mem (l.owners+k)) (code_digit v i)).trans (header.owners (v i))

/-- At the computed suffix index, the native cache reads the same bit address as the
singleton or antipodal packet of the physical host. -/
theorem TailHeader.source_eq (header : TailHeader i group number t l mem used blocks b h K s)
    (u v : Label (n+1) d) (side : Bool) (j : ℕ) :
    (l.fields mem (code u*d^(n+1)+code v) side).source j =
      address d (n+1) blocks (h*b) l.packets (bankWidth n b h K s) (selectorWidth n K h)
        l.singles (code u) (code v) (used (code u*d^(n+1)+code v)+j) side := by
  obtain ⟨hk,hf,hv⟩ := header.triples u v
  have lt := key_lt u v
  have hw := header.widths _ (show _ < l.count by simpa [Layout.count,header.alphabet.1] using lt)
  obtain ⟨hb,hbc,hbw,hs⟩ := header.banks
  rcases kind_cases d (code u) (code v) (n+1) with kind | kind <;>
    simp [Layout.fields,HostScatter.BitFields.source,address,hw,hk,hf,hv,hb,hbc,hbw,hs,kind]
  simp only [Nat.add_assoc]

/-- Across every actual team, passing the numeric directory scans is equivalent to
checking both owners of every unoccupied ordinal in the original product-label bins. -/
theorem valid_iff_tailTests {layout : Team → Layout} {memory : Team → ℕ → ℕ}
    (headers : ∀ t, TailHeader i group number t (layout t) (memory t) used blocks b h K s) :
    (∀ t, (layout t).Valid (memory t)) ↔ TailTests i group (fun t => (layout t).packets)
      (fun t => (layout t).singles) K s h b blocks memory used := by
  have width (t : Team) (k : ℕ) (hk : k < (layout t).count) (side : Bool) :
      ((layout t).fields (memory t) k side).width = blocks*(h*b)-used k := by
    simp [Layout.fields,Layout.stride,(headers t).banks.1,(headers t).banks.2.1,(headers t).widths k hk]
  constructor
  · intro tests t u v side own j hj
    let k := code u*d^(n+1)+code v
    change used k ≤ j.val at hj
    have hk : k < (layout t).count := by simpa [k,Layout.count,(headers t).alphabet.1] using key_lt u v
    have owner := ((headers t).owner_eq u v side).trans ((congrArg number own).trans (headers t).site.symm)
    have run := tests t k hk side owner (j.val-used k) (by rw [width t k hk side]; have := j.isLt; omega)
    rw [(headers t).source_eq u v side] at run
    simpa only [← show k = code u*d^(n+1)+code v from rfl,Nat.add_sub_of_le hj] using run
  · intro tests t k hk side owner j hj
    have bound : k < d^(n+1)*d^(n+1) := by simpa [Layout.count,(headers t).alphabet.1] using hk
    obtain ⟨u,v,rfl⟩ := key_surj bound
    rw [(headers t).source_eq u v side]
    refine tests t u v side ?_ ⟨_,?_⟩ ?_
    · apply number.injective
      exact ((headers t).owner_eq u v side).symm.trans (owner.trans (headers t).site)
    · rw [width _ _ hk side] at hj
      omega
    · exact Nat.le_add_right ..

open Crossing Physical NativeIntervals

/-- With the true directed interval image and scattered endpoint banks, the native
checks are precisely both zero pins outside the embedded live cable intervals. -/
theorem valid_iff_pins {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
    (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
    (image : interval.Image before interval.count dir) (cap)
    {layout : Team → Padding.Layout} {memory : Team → ℕ → ℕ}
    {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
    (banks : EndBanks i group (fun t => (layout t).packets) (fun t => (layout t).singles) memory single ends K s)
    (headers : ∀ t, TailHeader i group number t (layout t) (memory t)
      (fun k => dir (interval.widths+k)) blocks b h K s) :
    (∀ t, (layout t).Valid (memory t)) ↔
      ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
        readEnd single ends false q = false ∧ readEnd single ends true q = false :=
  (valid_iff_tailTests headers).trans (tailTests_iff rows image cap banks)

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingCost.lean
section

/-! # Charging the actual native padding tests to the owned groups

Each checked suffix is contained in its bin's fixed capacity. At most two
endpoint traversals can charge the same padded slot to the same coordinate group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress Finset RoutingISA

variable {Team : Type*} {n d blocks b h K s : ℕ} {i : Fin (n+1)} {group : Fin d → Team}
  {number : Team ↪ ℕ} {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- For a real team the sum of all native bit-loop lengths is bounded by twice
the raw group load assigned to that team, including pairs with colocated ends. -/
theorem TailHeader.assigned_le_raw (header : TailHeader i group number t l mem used blocks b h K s) :
    (∑ k ∈ range l.count, (l.assigned mem k false + l.assigned mem k true)) ≤
      2 * ∑ g : Fin d, if number (group g) = l.team then groupRaw (blocks*(h*b)) i g else 0 := by
  let P := Label (n+1) d × Label (n+1) d
  let key (p : P) := code p.1 * d^(n+1) + code p.2
  let S := blocks*(h*b)
  let charge (p : P) (g : Fin d) := if number (group g) = l.team ∧ (p.1 i = g ∨ p.2 i = g) then S else 0
  let eqv : P ≃ Fin l.count := ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by simp [Layout.count,header.alphabet.1]))
  have value (p : P) : (eqv p).val = key p := by
    change code p.2 + d^(n+1)*code p.1 = code p.1*d^(n+1)+code p.2
    ac_rfl
  have endpoint_le (p : P) (side : Bool) : l.assigned mem (key p) side ≤ ∑ g, charge p g := by
    by_cases own : l.owner mem (key p) side = l.team
    · have cap : (l.fields mem (key p) side).width ≤ S := by
        simp [Layout.fields,Layout.stride,header.banks.1,header.banks.2.1,S]
      let g := if side then p.2 i else p.1 i
      have hs : number (group g) = l.team := (header.owner_eq p.1 p.2 side).symm.trans own
      have hit : p.1 i = g ∨ p.2 i = g := by cases side <;> simp [g]
      rw [Layout.assigned,ite_eq_left own]
      have one := Finset.single_le_sum (f := charge p) (fun g _ => Nat.zero_le _) (mem_univ g)
      exact cap.trans (by simpa only [charge,hs,hit,and_self,ite_true] using one)
    · simp [Layout.assigned,own]
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ p : P, (l.assigned mem (key p) false + l.assigned mem (key p) true) :=
      (Fintype.sum_equiv eqv _ _ (fun p => by rw [value])).symm
    _ ≤ ∑ p : P, 2 * ∑ g, charge p g := by
      apply sum_le_sum
      intro p _
      exact (Nat.add_le_add (endpoint_le p false) (endpoint_le p true)).trans_eq (two_mul _).symm
    _ = _ := by
      rw [← mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro g _
      by_cases own : number (group g) = l.team
      · simp only [own,ite_true]
        rw [Fintype.sum_prod_type]
        simp [charge,own,groupRaw,S]
      · simp [charge,own]

/-- The complete native verification budget is linear in candidate pairs and the
physical raw load on this team. -/
theorem TailHeader.budget_le_raw (header : TailHeader i group number t l mem used blocks b h K s) :
    l.budget mem ≤ setup.slots+2+l.count*(2*overhead+2)+
      bitCost * (2 * ∑ g : Fin d, if number (group g) = l.team then groupRaw (blocks*(h*b)) i g else 0) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left bitCost header.assigned_le_raw) _

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingFit.lean
section

/-! # Word bounds for the true physical padding scan

The used-width cap and the two actual reserved bank extents bound every
executed address calculation. Packet divisors are needed only inside a
nonempty suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open Physical Physical.Owned HostAddress HostScatter Tally VPVNP.MotifBase


variable {Team : Type*} {n d blocks b h K s w : ℕ} {i : Fin (n+1)} {group : Fin d → Team}
  {number : Team ↪ ℕ} {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- Extents of the actual allocated arrays at word width w. -/
structure PhysicalRoom (l : Layout) (w n d blocks b h K s : ℕ) : Prop where
  /-- Unsigned terminal pair counter. -/
  pairs : l.count < 2^w
  /-- The entire common stride fits as one computed word. -/
  stride : blocks*(h*b) < 2^w
  /-- One owner word per alphabet symbol. -/
  owners : l.owners+d ≤ 2^w
  /-- One occupied width per product pair. -/
  widths : l.widths+l.count ≤ 2^w
  /-- Three packet-address fields per product pair. -/
  triples : l.triples+3*l.count ≤ 2^w
  /-- Full uniform singleton reservation. -/
  singles : l.singles+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ 2^w
  /-- Full globally indexed packet reservation. -/
  packets : l.packets+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ 2^w

private theorem physical_address_lt (room : PhysicalRoom l w n d blocks b h K s)
    (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) (side : Bool) :
    address d (n+1) blocks (h*b) l.packets (bankWidth n b h K s) (selectorWidth n K h)
      l.singles (code u) (code v) j.val side < 2^w := by
  rw [address_eq_split]
  cases e : splitSlot n d blocks (h*b) ((u,v),j) with
  | inr z =>
    have lim := Nat.mul_le_mul_right (blocks*(h*b)) (key_lt z.1.val.1 z.1.val.2)
    rw [Nat.succ_mul] at lim
    have jj := z.2.isLt
    have fit := room.singles
    simp only
    omega
  | inl z =>
    obtain ⟨p,x,k⟩ := z
    let sym := p.1.1 (0 : Fin (n+1))
    let trial := (packetRowEquiv 0 sym).symm ⟨p,rfl⟩
    have he : (packetRowEquiv 0 sym trial).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
    have hi := trialPacketIndex_lt 0 sym trial.val
    rw [trialPacketIndex_eq 0 sym trial,he] at hi
    have lim := Nat.mul_le_mul_right (bankWidth n b h K s) hi
    rw [Nat.succ_mul] at lim
    have slot := (demandOffset_range (K := K) (x,side) k).2
    have bound : demandOffset n b h K (x,side) k < bankWidth n b h K s := by unfold bankWidth; omega
    have fit := room.packets
    simp only
    omega

/-- Every actual native word and bit-source address fits, derived from the true
pair-directory readout, the occupied-width cap and the physical bank allocation. -/
theorem TailHeader.fits_of_room (header : TailHeader i group number t l mem used blocks b h K s)
    (hd : 0 < d) (room : PhysicalRoom l w n d blocks b h K s)
    (occupied : ∀ k < l.count, used k ≤ blocks*(h*b)) : l.Fits w mem := by
  have stride : l.stride = blocks*(h*b) := by simp [Layout.stride,header.banks.1,header.banks.2.1]
  have widths (k : ℕ) (hk : k < l.count) : mem (l.widths+k) ≤ l.stride := by
    rw [header.widths k hk,stride]
    exact occupied k hk
  refine ⟨header.alphabet.2.1 ▸ hd,header.alphabet.2.2 ▸ pow_pos hd _,header.alphabet.1 ▸ pow_pos hd _,
    room.pairs,stride ▸ room.stride,?_,?_,?_,widths,?_⟩
  · intro k _ side
    have modlt := Nat.mod_lt (l.label k side / l.place) (header.alphabet.2.1 ▸ hd : 0 < l.groups)
    exact (Nat.add_lt_add_left modlt _).trans_le (header.alphabet.2.1 ▸ room.owners)
  · intro k hk; exact (Nat.add_lt_add_left hk _).trans_le room.widths
  · intro k hk; have := room.triples; omega
  · intro k hk side _
    obtain ⟨u,v,rfl⟩ := key_surj (show k < d^(n+1)*d^(n+1) by simpa [Layout.count,header.alphabet.1] using hk)
    let key := code u*d^(n+1)+code v
    let f := l.fields mem key side
    have start : f.start = used key := header.widths key hk
    have width : f.width = blocks*(h*b)-used key := by
      simp [f,Layout.fields,header.widths key hk,stride]
    have cap := occupied key hk
    have src (j : ℕ) (hj : j < f.width) : f.source j < 2^w := by
      rw [width] at hj
      let ord : Fin (blocks*(h*b)) := ⟨used key+j,by omega⟩
      exact (header.source_eq u v side j).trans_lt (physical_address_lt room u v ord side)
    have bc : f.bc = h*b := header.banks.2.1
    have positive (hw : 0 < f.width) : 0 < f.bc := by
      rw [width] at hw; rw [bc]; by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hw
    change f.Fits w
    refine ⟨?_,?_,fun _ => ?_,fun _ hw => positive hw,?_,?_,src⟩
    · rw [start,width]; have := room.stride; omega
    · change 0+f.width ≤ 2^w; rw [width]; have := room.stride; omega
    · change l.stride < 2^w; rw [stride]; exact room.stride
    · intro j hj packet
      have bound := src j hj
      rw [BitFields.source,ite_eq_right packet] at bound
      have pos : 0 < bankWidth n b h K s := by
        have q := (demandOffset_range (K := K) ((0 : Vertex n),false) (⟨0,bc ▸ positive (Nat.zero_lt_of_lt hj)⟩ : Fin (h*b))).2
        unfold bankWidth; omega
      have bw : f.bankWidth = bankWidth n b h K s := header.banks.2.2.1
      have le := Nat.le_mul_of_pos_right (f.first+(f.start+j)/f.bc) (bw ▸ pos : 0 < f.bankWidth)
      omega
    · intro packet hw
      have bound := src 0 hw
      rw [BitFields.source,ite_eq_right packet] at bound
      have le := Nat.le_mul_of_pos_right (2*f.vertex+f.side) (positive hw)
      omega

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelNative.lean
section

/-! # Reading all §8.1 labels back from the initialized native directory

The fixed program receives only the original compressed cable and delivery tables
and their allocation frame. It reconstructs the sparse index, tries every legal label,
commits the least minimizer, and writes the same codes as the mathematical label scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA RoutingISA.LabelTrial VPVNP.BurstRAM

/-- The three quantities used by the physical bin pass are exactly the old mean
and old and new incident subtotals on the assigned prefix. -/
theorem indexed_means (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (al : Allocated l)
    (lab z : ℕ) (hz : l.labels = z+1) (sep : lab+l.cells ≤ l.heads) :
    IndexedBinMeans l m ep lab z (image l m).mem := by
  intro c v p rows t b traffic
  let s := cellsBefore l.cells c.val
  let x := stage traffic z c.val
  have view := image_view l m al ep
  have old := stage_cache l m ep al (image l m) view lab z hz sep c.val c.isLt.le
  have prior (o : Fin l.cells) : o ∈ s ↔ o < c := by
    change o ∈ cellsBefore l.cells c.val ↔ o.val < c.val
    simp only [cellsBefore,Finset.mem_filter,Finset.mem_univ,true_and]
  have demand : t (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l m i).1 = c.val then (deliveryAt l m i).2 else 0) l.deliveryCount := by
    have ah := al.heads
    have an := al.nodes
    have ad := al.data
    exact (old.inputs _ (show l.heads ≤ l.data+c.val by omega)
      (show l.data+c.val < l.cableMean by have := c.isLt; omega)).trans (view.data c.val c.isLt)
  have weights (j) := p.incident_tables l m ep t c s x v hz prior (fun o ho => old.labels o ho) demand j
  exact ⟨s,x,old.means,fun j => congrArg Prod.fst (weights j),fun j => congrArg Prod.snd (weights j)⟩

/-- Every native probe and arithmetic operation on the reachable tables is justified by
the initial public allocation and a single polynomial envelope on the input widths. -/
theorem fitted_tables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (al : Allocated l)
    (lab z w : ℕ) (hz : l.labels = z+1) (sep : lab+l.cells ≤ l.heads)
    (addresses : l.dataMean+l.labels ≤ 2^w) (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) :
    (l.trialFrame lab).Fitted w z (directoryRows l m) (image l m).mem := by
  obtain ⟨count,cab,dat,means,score⟩ := wordCaps l m ep w cap
  have ah := al.heads
  have an := al.nodes
  have ad := al.data
  have ac := al.cableMean
  have space : ChooserSpace l m lab w := ⟨addresses,by omega,cab,dat⟩
  rw [hz] at means score
  exact indexed_frame_fitted (image_view l m al ep) al ep (Or.inl sep) space hz count means score
    (indexed_means l m ep al lab z hz sep)

/-- Execute the deterministic public §8.1 chooser on the actual compressed arrays.
Every output word equals its least-minimizer code, including in empty or singleton
cell layouts. The trace bound includes index construction, every bin trial and commit,
and the cost of addressing each output. Words below both the heads and the label array
retain their original values. -/
theorem native_table_codes {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let l := layout base before
    let lab := before (base+48)
    ∀ (ep : Endpoints l before), Allocated l → l.labels = z+1 → lab+l.cells ≤ l.heads →
    base+56 < l.heads → l.dataMean+l.labels ≤ 2^w →
    wordEnvelope l.labels (inputWidth l before) < 2^w →
    ∃ tr t mt, Runs pub macros directoryProgram s m tr t mt ∧ traceCost tr ≤ directoryTicks l z before ∧
      (t 1).val = l.cells ∧
      (∀ c : Fin l.cells, (mt (lab+c.val)).val = (Physical.tableCodes l before ep z c).val) ∧
      ∀ addr < lab, mt addr = m addr := by
  intro before base l lab ep al hz sep frame addresses cap
  have fit := Fits.of_envelope l before ep w (hz ▸ Nat.zero_lt_succ _) addresses cap
  have chooser := fitted_tables l before ep al lab z w hz sep addresses cap
  have ah := al.heads
  have an := al.nodes
  have ad := al.data
  have ac := al.cableMean
  have hf : base+56 < 2^w := by omega
  obtain ⟨tr,t,mt,run,cost,done,mem,_⟩ := directoryProgram_run pub macros z s m frame hf al ep fit chooser
  let rows := directoryRows l before
  let p := l.trialFrame lab
  let init := (image l before).mem
  change readings mt = p.prefix z rows init l.cells at mem
  have view := image_view l before al ep
  have last := stage_cache l before ep al _ view lab z hz sep l.cells le_rfl
  refine ⟨_,_,_,run,cost,done,?_,?_⟩
  · intro c
    change readings mt (lab+c.val) = _
    rw [mem,← stage_tables l before ep z]
    exact last.labels c c.isLt
  · intro addr h
    apply Fin.ext
    change readings mt addr = before addr
    rw [mem]
    have sepCache : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using ac
    rw [p.prefix_off z rows init l.cells addr]
    · exact view.input _ (by omega)
    · intro i _ eq
      have low := p.cacheAddr_lower sepCache i
      change l.cableMean ≤ p.cacheAddr i at low
      omega
    · intro j _; change addr ≠ lab+j; omega

/-- The ordinary team dispatcher fetches precisely the events of the constructed run.
Each event consumes zero guess bits, has positive sign and costs one ordinary tick. -/
theorem directory_dispatch {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m tr t mt} (r : Runs pub macros directoryProgram s m tr t mt) :
    TeamRAM.execute (directoryProgram.program.fetch pub macros) ⟨0,s⟩ m (tr.map TeamRAM.Event.choices) = some tr ∧
    traceCost tr = tr.length ∧ ∀ e ∈ tr, e.choices = [] ∧ e.sign = .plus :=
  ⟨r.execute,r.deterministic_cost directoryProgram_deterministic,r.unsigned_events (by decide)⟩

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end
