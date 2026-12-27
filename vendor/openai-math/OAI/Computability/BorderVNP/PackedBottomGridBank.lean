-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.DiagonalTallySidecarDecode
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.CellGeneratorDepth
import OAI.Computability.BorderVNP.CubeISALengthScan
import OAI.Computability.BorderVNP.CellPacketEncodeRecord
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.DiagonalSpecializedFlatReplay
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.PackedGridPadding
import OAI.Computability.BorderVNP.PackedGridRoutedUse
import OAI.Computability.BorderVNP.PackedDirectoryEval

-- OAI/Computability/BorderVNP/PackedBottomReportSources.lean
section

/-! # Source names and physical bytes in the bottom report directory

A weighted verifier vertex carries a parameter and a binary exponent position.
These two immutable names are stored in the opaque site's sidecar. The private
truth factor uses only the selected wire and the relative report lane. Placement
determines the compact absolute use-bit addresses after the site is delivered.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- An original report label carrying two immutable source names. -/
def sourceTag (parameter place : ℕ) : Port := ⟨parameter,place,0⟩

/-- The private serialized sidecar, in the same order as the compact report records. -/
def positions (next : ℕ) (fs : List Factor) : List TallySidecar.Position :=
  (sidecar next fs).map (fun x => ⟨x.1.base,x.1.copyStride,x.2⟩)

/-- The actual packet stores one three-word sidecar position per designated unary row. -/
@[simp] theorem positions_length (next : ℕ) (fs : List Factor) :
    (positions next fs).length = count fs := by simp [positions]

/-- Ordered relative lane addresses of the real private sidecar. -/
theorem positions_ranks (next : ℕ) (fs : List Factor) :
    (positions next fs).map TallySidecar.Position.stagedReportRel = List.range' next (count fs) := by
  simpa only [positions,List.map_map,Function.comp_def] using sidecar_ranks next fs

/-- The names recovered from a physical private factor. -/
def factorTag : Factor → Option Port
  | .unary _ p => some p
  | _ => none

/-- Original labels survive the staging pass exactly in their stored source order. -/
theorem sidecar_tags (next : ℕ) (fs : List Factor) :
    (sidecar next fs).map Prod.fst = fs.filterMap factorTag := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,List.filterMap_cons,factorTag,ih]

/-- The source names actually serialized are those from the original unary entries. -/
theorem positions_labels (next : ℕ) (fs : List Factor) :
    (positions next fs).map (fun p => (p.parameter,p.place)) =
      (fs.filterMap factorTag).map (fun t => (t.base,t.copyStride)) := by
  rw [← sidecar_tags next]
  simp [positions,List.map_map,Function.comp_def]

/-- Word-level scan of the staged site's actual delivered bytes. -/
theorem received_position_words {description w : ℕ} (m : VPVNP.BurstRAM.Memory w)
    (slot H bodyCap orig : ℕ) (fs : List Factor)
    (hbox : (Packet.Source.boxBody (stage orig fs)).length ≤ bodyCap)
    (hsize : H+bodyCap+(TallySidecar.bits H (positions orig fs)).length ≤ description)
    (received : ∀ j : Fin description, (m (slot+j.val)).val =
      (Packet.Source.siteWithTally H bodyCap (stage orig fs) (TallySidecar.bits H (positions orig fs)) j).toNat) :
    DiagonalTallyBits.WordsAt m (slot+H+bodyCap) (TallySidecar.words H (positions orig fs)) :=
  TallySidecar.delivered_words m slot H bodyCap (stage orig fs) (positions orig fs) hbox hsize received

/-- Labels on the abstract local rule, before its incidence lanes are placed. -/
def ruleTag {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} {v : N.Site} :
    Rule N v → Option Port
  | .truth _ => none
  | .unary _ p => some p

/-- Encoding actual fine-site rules at a cell preserves all and only the weighted tags. -/
theorem factorTag_rule {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n : ℕ} (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (r : Rule N v.val) :
    factorTag (ruleFactor N cell c edges ports v order r) = ruleTag r := by cases r <;> rfl

/-- The staged private sidecar of a real grid cell enumerates its actual unary sources
in the original site directory order; ordinary Boolean checks do not add entries. -/
theorem grid_labels {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n s : ℕ} (sites : N.Site ↪ Fin s)
    (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n) (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)
    (next : ℕ) :
    (positions next (factors N cell c sites edges ports rules)).map (fun p => (p.parameter,p.place)) =
      ((siteList N cell c sites).filterMap (fun v => ruleTag (rules v))).map (fun p => (p.base,p.copyStride)) := by
  rw [positions_labels]
  simp [factors,List.filterMap_map,factorTag_rule]

open VPVNP VPVNP.BooleanTranscript ParseBatch ParseBatchTrees ParseBatchVerifier

/-- A designated source contributes the correct name and place for the *rewired*
physical verifier, independently of the truth table at all ordinary sites. -/
theorem verifier_tag_at {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
    {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W) (weight : J → Bool → R)
    (parameter place : J → ℕ) (j : J) :
    ruleTag (verifierRule c weighted weight (fun k => sourceTag (parameter k) (place k))
      (BooleanLayout.weightSite c weighted j)) = some (sourceTag (parameter j) (place j)) := by
  have h : ∃ k, BooleanLayout.weightSite c weighted k = BooleanLayout.weightSite c weighted j := ⟨j,rfl⟩
  have he := (BooleanLayout.weightSite c weighted).injective h.choose_spec
  simp only [verifierRule,dite_eq_left h,ruleTag,he]

/-- An ordinary rewired verifier site never generates a weighted sidecar row. -/
theorem verifier_tag_other {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
    {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W) (weight : J → Bool → R)
    (tag : J → Port) (v : (BooleanLayout.layout c weighted).Site)
    (h : ¬ ∃ k, BooleanLayout.weightSite c weighted k = v) :
    ruleTag (verifierRule c weighted weight tag v) = none := by
  simp only [verifierRule,dite_eq_right h,ruleTag]

/-- In the original parse batch, the emitted private metadata uses the actual
grammar parameter of this weighted vertex and the integer index of its exponent bit. -/
theorem query_tag_at {m g n r : ℕ} (d : Fin n) (trees : VerifierNetwork.Frame (BatchPins m g n r d) Unit)
    (code : GrammarLabel (Fin m × Bool) (Fin g) n → ℕ) (j : WeightSites m g r d) :
    ruleTag (queryRule d trees (fun p k => sourceTag (code p) k)
      (BooleanLayout.weightSite (verifier d trees) weightedPin j)) =
      some (sourceTag (code j.1) j.2.val) := by
  have h : ∃ k : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin k =
      BooleanLayout.weightSite (verifier d trees) weightedPin j := ⟨j,rfl⟩
  have he := (BooleanLayout.weightSite (verifier d trees) weightedPin).injective h.choose_spec
  simp only [queryRule,dite_eq_left h,ruleTag,he]

/-- Subdivision preserves each original sidecar tag; intermediate hop checks
never become listed sources. -/
theorem routed_tag {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)
    (original : ∀ v, Rule N v) (v : (N.subdivide routes).Site) :
    ruleTag (routedRule N routes original v) = v.elim (fun x => ruleTag (original x)) (fun _ => none) := by
  cases v with
  | inl v => cases h : original v <;> simp only [routedRule,h,ruleTag,Sum.elim_inl]
  | inr => rfl

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedReportWriter.lean
section

/-! # Native writer for a bottom box's report bindings

The delivered sidecar lists three words for each weighted source. The third
word is its relative report lane. The writer binds that lane for all copies
to a consecutive interval of use guesses and pins the unused lanes to zero.
Its only stores go to the supplied output cursor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM CellSparse

/-- Consecutive scalar stores, advancing the packet cursor in register 28. -/
def push : List Reg → Code
  | [] => .nop
  | r :: rs => .seq (.store 28 r) (.seq (.binary .add 28 28 42) (push rs))

/-- The count and the loop's small constants. -/
def setup : Code := .block [.constant 40 0, .load 41 20, .constant 42 1,
  .constant 43 0, .constant 44 3]

/-- Read the third word of the current sidecar position and rebase its report lane. -/
def readLane : Code := .block [.binary .add 45 40 42, .binary .mul 45 45 44,
  .binary .add 45 20 45, .load 46 45, .binary .add 46 25 46]

/-- A tagged equality record, with both three-word ports in packet order. -/
def equalRegs : List Reg := [42,21,42,46,26,42,24,42,42]

/-- Advance to the next source and its block of use guesses. -/
def advance : Code := .block [.binary .add 24 24 21, .binary .add 29 29 42,
  .binary .add 40 40 42]

/-- Emit one equality for the entire bundle of copies. -/
def body : Code := .block [readLane, push equalRegs, advance]

/-- Rebase the unused suffix and measure its length. -/
def tailLane : Code := .block [.binary .sub 47 27 41, .binary .add 46 19 41,
  .binary .add 46 25 46]

/-- A tagged zero record with its three-word port. -/
def zeroRegs : List Reg := [43,21,47,46,26,42]

/-- Emit a single zero record. A zero-length suffix has a valid empty check. -/
def finish : Code := .block [tailLane,push zeroRegs,.binary .add 29 29 42]

/-- Fixed native report writer. The input pointer and all other caller registers
below 40 except the three output cursors are preserved. -/
def program : Code := .block [setup,.whileLt 40 41 body,finish]

/-- Chronological effect of consecutive scalar stores. -/
def write (m : ℕ → ℕ) (a : ℕ) : List ℕ → ℕ → ℕ
  | [] => m
  | x :: xs => write (Function.update m a x) (a+1) xs

/-- Concatenation of packet fragments is chronological composition of their stores. -/
theorem write_append (m : ℕ → ℕ) (a : ℕ) (xs ys : List ℕ) :
    write m a (xs++ys) = write (write m a xs) (a+xs.length) ys := by
  induction xs generalizing m a with
  | nil => simp [write]
  | cons x xs ih => simp only [List.cons_append,List.length_cons,write,ih]; congr 1; omega

/-- Words before and after the emitted packet survive every store. -/
theorem write_outside (m : ℕ → ℕ) (a : ℕ) (xs : List ℕ) (j : ℕ)
    (outside : j < a ∨ a+xs.length ≤ j) : write m a xs j = m j := by
  induction xs generalizing a m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    rw [write, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ a)]

/-- Each output word equals the corresponding scalar in the packet. -/
theorem write_read (m : ℕ → ℕ) (a : ℕ) (xs : List ℕ) (i : Fin xs.length) :
    write m a xs (a+i) = xs[i] := by
  induction xs generalizing m a with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,Nat.add_zero,write]
      rw [write_outside _ _ _ _ (Or.inl (by omega)),Function.update_self]
      rfl
    · simpa [write,Nat.add_assoc,Nat.add_comm 1] using ih (Function.update m a x) (a+1) k

private theorem push_eval (pub : Arg → ℕ) (z : NatState) (rs : List Reg)
    (unit : z.reg 42 = 1) (fresh : 28 ∉ rs) :
    (push rs).fixedEval pub z =
      ⟨Function.update z.reg 28 (z.reg 28 + rs.length), write z.mem (z.reg 28) (rs.map z.reg)⟩ := by
  induction rs generalizing z with
  | nil => simp [push,Code.fixedEval,Code.evalNat,write,Function.update_eq_self]
  | cons r rs ih =>
    let u : NatState := ⟨Function.update z.reg 28 (z.reg 28+1),
      Function.update z.mem (z.reg 28) (z.reg r)⟩
    have htail : 28 ∉ rs := fun h => fresh (.tail _ h)
    have hu : u.reg 42 = 1 := by simpa [u] using unit
    have hmap : rs.map u.reg = rs.map z.reg := by
      apply List.map_congr_left
      intro v hv
      have hne : v ≠ (28 : Reg) := by rintro rfl; exact htail hv
      exact Function.update_of_ne hne ..
    have head : (push (r::rs)).fixedEval pub z = (push rs).fixedEval pub u := by
      simp [push,Code.fixedEval,Code.evalNat,addressOp,unit,u]
    rw [head,ih u hu htail,hmap]
    simp [u,write,Function.update_idem,Nat.add_assoc,Nat.add_comm 1]

private theorem push_safe (pub : Arg → ℕ) (w : ℕ) (z : NatState) (rs : List Reg)
    (unit : z.reg 42 = 1) (fit : z.reg 28 + rs.length < 2^w) :
    (push rs).fixedSafe w pub z := by
  induction rs generalizing z with
  | nil => trivial
  | cons r rs ih =>
    let u : NatState := ⟨Function.update z.reg 28 (z.reg 28+1),
      Function.update z.mem (z.reg 28) (z.reg r)⟩
    have hu : u.reg 42 = 1 := by simpa [u] using unit
    have hf : u.reg 28 + rs.length < 2^w := by simpa [u,Nat.add_assoc,Nat.add_comm 1] using fit
    have tail := ih u hu hf
    simp only [push,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      unit,true_and]
    exact ⟨by simp only [List.length_cons] at fit; omega,tail⟩

/-- Input register values, before reading the sidecar's count. -/
structure Frame where
  /-- First staging lane in a one-copy box. -/
  orig : ℕ
  /-- Base of the decoded sidecar words. -/
  side : ℕ
  /-- Number of copies in the bottom bundle. -/
  copies : ℕ
  /-- First externally guessed use lane. -/
  useStart : ℕ
  /-- Base of the box inside the assignment bank. -/
  base : ℕ
  /-- Physical copy stride, including the reserved suffix. -/
  stride : ℕ
  /-- Reserved staging lanes per copy. -/
  cap : ℕ
  /-- First free output word. -/
  dst : ℕ
  /-- Number of records previously emitted. -/
  previousRows : ℕ

/-- The static ABI inputs held through all loop iterations. -/
def Frame.static (f : Frame) (z : NatState) : Prop :=
  z.reg 19 = f.orig ∧ z.reg 20 = f.side ∧ z.reg 21 = f.copies ∧
  z.reg 25 = f.base ∧ z.reg 26 = f.stride ∧ z.reg 27 = f.cap

/-- The frozen register interface at the start of the fragment. -/
def Frame.loaded (f : Frame) (z : NatState) : Prop :=
  f.static z ∧ z.reg 24 = f.useStart ∧ z.reg 28 = f.dst ∧ z.reg 29 = f.previousRows

/-- Sidecar input and supplemental output are disjoint, and all reached indices fit. -/
structure Frame.Fits (f : Frame) (w n : ℕ) (rel : ℕ → ℕ) : Prop where
  /-- Enough staging lanes for this site's weighted sources. -/
  count_le : n ≤ f.cap
  /-- The last sidecar word can be addressed. -/
  side_end : f.side+3*n < 2^w
  /-- The one-past-end output cursor can be represented. -/
  dst_end : f.dst+9*n+6 < 2^w
  /-- The record count after emitting all bindings and the padding record fits. -/
  count_end : f.previousRows+n+1 < 2^w
  /-- The compact use cursor after the last copy fits. -/
  use_end : f.useStart+n*f.copies < 2^w
  /-- The unused suffix starts at an address representable even when it is empty. -/
  padding_base : f.base+(f.orig+n) < 2^w
  /-- Every listed relative lane translates to a bank address. -/
  row_base : ∀ i < n, f.base+rel i < 2^w
  /-- Writing output cannot overwrite an unread sidecar word. -/
  disjoint : f.side+3*n < f.dst ∨ f.dst+9*n+6 ≤ f.side

/-- Equality tying a staged lane to the external guesses for all copies. -/
def Frame.equalRow (f : Frame) (i rel : ℕ) : Record :=
  .equal f.copies 1 (stagedPort f.base f.stride rel) (usePort (f.useStart+i*f.copies))

/-- Exactly one row pins the whole unused suffix. -/
def Frame.zeroRow (f : Frame) (n : ℕ) : Record :=
  .zero f.copies (f.cap-n) (stagedPort f.base f.stride (f.orig+n))

/-- Prefix of rows already emitted by the source scan. -/
def Frame.rows (f : Frame) (rel : ℕ → ℕ) : ℕ → List Record
  | 0 => []
  | i+1 => f.rows rel i ++ [f.equalRow i (rel i)]

/-- The prefix occupies exactly nine words per source regardless of the bundle multiplicity. -/
theorem Frame.rows_words_length (f : Frame) (rel : ℕ → ℕ) (n : ℕ) :
    ((f.rows rel n).flatMap Packet.record).length = 9*n := by
  induction n with
  | zero => simp [rows]
  | succ n ih => simp [rows,ih,equalRow,Packet.record,Packet.port,Nat.mul_succ]

/-- The fragment never touches the other caller registers in any successful run. -/
theorem program_keeps {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (run : Runs pub mac program s m es t mt)
    (r : Reg) (hr : r.val < 40) (h24 : r ≠ 24) (h28 : r ≠ 28) (h29 : r ≠ 29) : t r = s r := by
  have h : ∀ i : Reg, i.val < 40 → i ≠ 24 → i ≠ 28 → i ≠ 29 → program.keeps i = true := by decide
  exact run.keepsReg (h r hr h24 h28 h29)

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedReportWriterRun.lean
section

/-! # Exact execution of the supplemental report-row writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM CellSparse


/-- The input count and relative lane words actually read from the decoded sidecar. -/
def Frame.input (f : Frame) (n : ℕ) (rel : ℕ → ℕ) (m : ℕ → ℕ) : Prop :=
  m f.side = n ∧ ∀ i < n, m (f.side+3*(i+1)) = rel i

private structure Scan (f : Frame) (m₀ : ℕ → ℕ) (rel : ℕ → ℕ) (n i : ℕ) (z : NatState) : Prop where
  fixed : f.static z
  useLane : z.reg 24 = f.useStart+i*f.copies
  output : z.reg 28 = f.dst+9*i
  recordCount : z.reg 29 = f.previousRows+i
  index : z.reg 40 = i
  bound : z.reg 41 = n
  one : z.reg 42 = 1
  zero : z.reg 43 = 0
  three : z.reg 44 = 3
  image : z.mem = write m₀ f.dst ((f.rows rel i).flatMap Packet.record)

private theorem initial (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (z : NatState) (loaded : f.loaded z) (supplied : f.input n rel z.mem) :
    setup.fixedSafe w pub z ∧ Scan f z.mem rel n 0 (setup.fixedEval pub z) := by
  obtain ⟨⟨h19,h20,h21,h25,h26,h27⟩,h24,h28,h29⟩ := loaded
  have hd := fit.dst_end
  have hn := supplied.1
  have hw : w ≠ 0 := by rintro rfl; simp at hd
  constructor
  · simp [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,hw]; omega
  · constructor <;>
      simp [Frame.static,setup,Code.block,Code.fixedEval,Code.evalNat,Function.update,
        h19,h20,h21,h25,h26,h27,h24,h28,h29,hn,Frame.rows,write]

private theorem iteration (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (m₀ rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (supplied : f.input n rel m₀) (i : ℕ) (hi : i < n)
    (z : NatState) (h : Scan f m₀ rel n i z) :
    body.fixedSafe w pub z ∧ Scan f m₀ rel n (i+1) (body.fixedEval pub z) := by
  obtain ⟨h19,h20,h21,h25,h26,h27⟩ := h.fixed
  have hsep : f.side+3*(i+1) < f.dst ∨
      f.dst+((f.rows rel i).flatMap Packet.record).length ≤ f.side+3*(i+1) := by
    rw [f.rows_words_length]
    rcases fit.disjoint with hdis | hdis <;> omega
  have hread : z.mem (f.side+3*(i+1)) = rel i := by
    rw [h.image,write_outside _ _ _ _ hsep]
    exact supplied.2 i hi
  have haddr := fit.side_end
  have hrow := fit.row_base i hi
  have hout := fit.dst_end
  have hcnt := fit.count_end
  have huse := fit.use_end
  have hmul : (i+1)*f.copies ≤ n*f.copies := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hmul
  let a := readLane.fixedEval pub z
  have ar : a.reg = Function.update (Function.update z.reg 45 (f.side+3*(i+1))) 46 (f.base+rel i) := by
    simp [a,readLane,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
      h.index,h.one,h.three,h20,h25,Nat.mul_comm (i+1) 3,hread]
  have am : a.mem = z.mem := rfl
  have au : a.reg 42 = 1 := by simp [ar,h.one]
  have ao : a.reg 28 = f.dst+9*i := by simp [ar,h.output]
  have aw : equalRegs.map a.reg = Packet.record (f.equalRow i (rel i)) := by
    simp [equalRegs,ar,h21,h26,h.one,h.useLane,Frame.equalRow,Packet.record,Packet.port,stagedPort,usePort]
  let b := (push equalRegs).fixedEval pub a
  have be : b = ⟨Function.update a.reg 28 (f.dst+9*i+9),
      write z.mem (f.dst+9*i) (Packet.record (f.equalRow i (rel i)))⟩ := by
    rw [show b = _ from push_eval pub a equalRegs au (by decide),aw,am,ao]
    rfl
  constructor
  · change readLane.fixedSafe w pub z ∧ (push equalRegs).fixedSafe w pub a ∧ advance.fixedSafe w pub b
    refine ⟨?_,push_safe pub w a equalRegs au (by rw [ao]; change _+9 < _; omega),?_⟩
    · simp [readLane,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,h.index,h.one,h.three,h20,h25,Nat.mul_comm (i+1) 3,hread]
      omega
    · simp [advance,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,be,ar,h.useLane,h21,h.recordCount,h.one,h.index]
      omega
  · change Scan f m₀ rel n (i+1) (advance.fixedEval pub b)
    constructor <;>
      simp [advance,Code.block,Code.fixedEval,Code.evalNat,addressOp,be,ar,Function.update,
        Frame.static,h19,h20,h21,h25,h26,h27,h.useLane,h.recordCount,h.index,h.bound,h.one,h.zero,
        h.three,Frame.rows,List.flatMap_append,write_append,f.rows_words_length,h.image,
        Nat.succ_mul,Nat.add_assoc]
    omega

/-- Observable registers and memory after writing the whole packet. -/
structure Frame.Result (f : Frame) (n : ℕ) (rel m₀ : ℕ → ℕ) (z : NatState) : Prop where
  /-- The use cursor advances by the number of sources times the bundle multiplicity. -/
  useLane : z.reg 24 = f.useStart+n*f.copies
  /-- Nine words per equality and six for the final zero record. -/
  output : z.reg 28 = f.dst+9*n+6
  /-- One binding for each listed position and one for the unused suffix. -/
  count : z.reg 29 = f.previousRows+n+1
  /-- The entire resulting word memory, including all addresses outside the packet. -/
  image : z.mem = write m₀ f.dst (((f.rows rel n)++[f.zeroRow n]).flatMap Packet.record)

private theorem finalStep (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (m₀ rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (z : NatState) (h : Scan f m₀ rel n n z) :
    finish.fixedSafe w pub z ∧ f.Result n rel m₀ (finish.fixedEval pub z) := by
  obtain ⟨h19,_,h21,h25,h26,h27⟩ := h.fixed
  let a := tailLane.fixedEval pub z
  have ar : a.reg = Function.update (Function.update z.reg 47 (f.cap-n)) 46 (f.base+(f.orig+n)) := by
    simp [a,tailLane,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
      h19,h25,h27,h.bound]
  have am : a.mem = z.mem := rfl
  have au : a.reg 42 = 1 := by simp [ar,h.one]
  have ao : a.reg 28 = f.dst+9*n := by simp [ar,h.output]
  have aw : zeroRegs.map a.reg = Packet.record (f.zeroRow n) := by
    simp [zeroRegs,ar,h21,h26,h.zero,h.one,Frame.zeroRow,Packet.record,Packet.port,stagedPort]
  let b := (push zeroRegs).fixedEval pub a
  have be : b = ⟨Function.update a.reg 28 (f.dst+9*n+6),write z.mem (f.dst+9*n) (Packet.record (f.zeroRow n))⟩ := by
    rw [show b = _ from push_eval pub a zeroRegs au (by decide),aw,am,ao]
    rfl
  constructor
  · change tailLane.fixedSafe w pub z ∧ (push zeroRegs).fixedSafe w pub a ∧
      (Code.binary .add 29 29 42).fixedSafe w pub b
    refine ⟨?_,push_safe pub w a zeroRegs au (by rw [ao]; exact fit.dst_end),?_⟩
    · have hpad := fit.padding_base
      simp [tailLane,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,h19,h25,h27,h.bound,fit.count_le]; omega
    · simpa [Code.fixedSafe,Code.safeReadOnly,addressOpFits,be,ar,h.recordCount,h.one] using fit.count_end
  · change f.Result n rel m₀ ((Code.binary .add 29 29 42).fixedEval pub b)
    constructor <;> simp [Code.fixedEval,Code.evalNat,addressOp,Function.update,be,ar,h.useLane,
      h.recordCount,h.one,h.image,write_append,f.rows_words_length]

/-- Real word-machine run of the fixed writer, including the exact memory image
and cursor changes. The cost includes all probes, loop guards and the empty-source case. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (n : ℕ) (rel : ℕ → ℕ)
    (loaded : f.loaded (.ofWords s m)) (fit : f.Fits w n rel) (supplied : f.input n rel (readings m)) :
    BoundedRun pub mac program s m (28*n+23) (f.Result n rel (readings m)) := by
  obtain ⟨hs,init⟩ := initial (readings pub) f w n rel fit (.ofWords s m) loaded supplied
  have run := (setup.runFixed pub mac s m hs).seq (fun u mu hu => by
    have h₀ : Scan f (readings m) rel n 0 (.ofWords u mu) := hu ▸ init
    have loop := run_counted_loop pub mac 40 41 body n body.slots (Scan f (readings m) rel n)
      (fun _ _ h => ⟨h.index,h.bound⟩) (fun i hi s' m' h => by
        obtain ⟨ha,hb⟩ := iteration (readings pub) f w n (readings m) rel fit supplied i hi (.ofWords s' m') h
        exact (body.runFixed pub mac s' m' ha).mono le_rfl (fun _ he => he ▸ hb))
      0 (Nat.zero_le _) u mu h₀
    exact loop.seq (fun v mv hv => by
      obtain ⟨ha,hb⟩ := finalStep (readings pub) f w n (readings m) rel fit (.ofWords v mv) hv
      exact (finish.runFixed pub mac v mv ha).mono le_rfl (fun _ he => he ▸ hb)))
  exact run.mono (by change 5+((n-0)*(27+1)+1+17) ≤ _; omega) (fun _ h => h)

/-- The native table has no private choices, signed corrections or burst charges. -/
theorem program_ordinary {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (h : Runs pub mac program s m es t mt) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 :=
  DiagonalTallyRAM.ordinary_run (by decide) h

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedReportWriterDecoded.lean
section

/-! # Report rows emitted from the physically decoded site sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.TapeWord TallySidecar DiagonalTallyBits

private theorem relative_field (ps : List Position) (i : ℕ) :
    (ps.flatMap Position.fields)[3*i+2]? = (ps[i]?).map Position.stagedReportRel := by
  induction ps generalizing i with
  | nil => simp
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa [Position.fields,Nat.mul_succ,Nat.add_assoc] using ih i

private theorem decoded_field {w : ℕ} (m : Memory w) (d H : ℕ) (ps : List Position)
    (hw : H ≤ w) (valid : TallySidecar.Fits H ps) (j : ℕ) (hj : j < (fields ps).length) :
    (outputMemory m d (words H ps) (d+j)).val = (fields ps)[j] := by
  have hi : j < (words H ps).length := by simpa [words] using hj
  have hs : (words H ps)[j].length ≤ w := by simpa [words] using hw
  rw [outputMemory_word_val _ _ _ j hi hs]
  have he := congrArg (fun (xs : List ℕ) => xs[j]?) (words_values H ps valid)
  simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.map_some,Option.some.injEq] using he

/-- The memory image returned by the native sidecar decoder supplies the header and
the third word of every position, including when the list is empty. -/
theorem Frame.input_decoded {w : ℕ} (f : Frame) (m : Memory w) (H : ℕ) (ps : List Position)
    (hw : H ≤ w) (valid : TallySidecar.Fits H ps) (rel : ℕ → ℕ)
    (rows : ∀ i (hi : i < ps.length), rel i = ps[i].stagedReportRel) :
    f.input ps.length rel (readings (outputMemory m f.side (words H ps))) := by
  constructor
  · have he := decoded_field m f.side H ps hw valid 0 (by simp [fields])
    simpa [readings,fields] using he
  · intro i hi
    have hj : 3*(i+1) < (fields ps).length := by rw [fields_length]; omega
    rw [readings,decoded_field m f.side H ps hw valid _ hj,rows i hi]
    have he := relative_field ps i
    have hfield : (fields ps)[3*(i+1)]? = some ps[i].stagedReportRel := by
      rw [show 3*(i+1) = (3*i+2)+1 by omega]
      simpa [fields,List.getElem?_eq_getElem hi] using he
    simpa [List.getElem?_eq_getElem hj] using hfield

/-- Decode the actual count and position triples, then append the corresponding
sparse equality and zero records. Only the two explicitly allocated output regions
change. Each step is a native probe, arithmetic instruction or loop guard. -/
theorem decode_write_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (p H : ℕ) (ps : List Position) (rel : ℕ → ℕ)
    (loaded : f.loaded (.ofWords s m)) (fit : f.Fits w ps.length rel)
    (hp : (s 16).val = p) (hh : (s 17).val = H) (hw : H ≤ w)
    (rawRoom : p+(1+3*ps.length)*H < 2^w) (sideRoom : f.side+(1+3*ps.length) < 2^w)
    (separate : p+(1+3*ps.length)*H ≤ f.side ∨ f.side+(1+3*ps.length) ≤ p)
    (valid : TallySidecar.Fits H ps) (raw : WordsAt m p (words H ps))
    (rows : ∀ i (hi : i < ps.length), rel i = ps[i].stagedReportRel) :
    BoundedRun pub mac (.seq decode program) s m
      (TallySidecar.headerSetup.slots + ticks 1 H + rowsSetup.slots + ticks (3*ps.length) H + (28*ps.length+23))
      (f.Result ps.length rel (readings (outputMemory m f.side (words H ps)))) := by
  have room := fit.dst_end
  obtain ⟨a,t,ra,ca,keep,_⟩ := decode_runs pub mac s m p f.side H ps hp hh loaded.1.2.1 hw
    (by omega) rawRoom sideRoom separate valid raw
  have ht : f.loaded (.ofWords t (outputMemory m f.side (words H ps))) := by
    simpa only [Frame.loaded,Frame.static,NatState.ofWords,readings,keep 19 (by decide),keep 20 (by decide),
      keep 21 (by decide),keep 25 (by decide),keep 26 (by decide),keep 27 (by decide),keep 24 (by decide),
      keep 28 (by decide),keep 29 (by decide)] using loaded
  obtain ⟨b,u,mu,rb,cb,h⟩ := program_runs pub mac t (outputMemory m f.side (words H ps)) f ps.length
    rel ht fit (f.input_decoded m H ps hw valid rel rows)
  exact ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ca cb),h⟩

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleCopy.lean
section

/-! # Native copying of scalar bundle-directory sections -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket
open BottomReports.Writer (write write_outside)

/-- Copy one scalar and advance both physical addresses. -/
def copyStep : Code := .block [.load 53 50,.store 52 53,.binary .add 50 50 63,.binary .add 52 52 63]

/-- Copy the half-open sorted section, omitting its markers. -/
def copySection : Code := .whileLt 50 51 copyStep

/-- Only the two cursors and the scalar temporary are changed by the copy loop. -/
theorem copy_keeps {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (h : Runs pub mac copySection s m es t mt)
    (r : Reg) (h50 : r ≠ 50) (h52 : r ≠ 52) (h53 : r ≠ 53) : t r = s r := by
  exact h.keepsReg (by simp [copySection,copyStep,Code.block,Code.keeps,h50,h52,h53])

/-- Exact chronological word copy, including the guard on an empty range and
both possible orders of the two disjoint allocations. -/
theorem copy_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a d : ℕ) (xs : List ℕ)
    (src : (s 50).val = a) (stop : (s 51).val = a+xs.length) (dst : (s 52).val = d)
    (one : (s 63).val = 1) (stored : WordsAt (readings m) a xs)
    (apart : a+xs.length ≤ d ∨ d+xs.length ≤ a) (fit : d+xs.length < 2^w) :
    BoundedRun pub mac copySection s m (5*xs.length+1) (fun z =>
      z.reg 50 = a+xs.length ∧ z.reg 52 = d+xs.length ∧ z.mem = write (readings m) d xs) := by
  induction xs generalizing a d s m with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at stop ⊢
    exact ⟨_,s,m,.whileDone (show ¬(s 50).val<(s 51).val by omega),le_rfl,src,dst,rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at stop apart fit
    have hstop := (s 51).isLt
    have val : readings m a = x := by simpa using stored ⟨0,by simp⟩
    have safe : copyStep.fixedSafe w (readings pub) (.ofWords s m) := by
      simp [copyStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        addressOpFits,NatState.ofWords,readings,Function.update,src,dst,one]; omega
    obtain ⟨es,t,mt,step,hc,hr⟩ := copyStep.runFixed pub mac s m safe
    have reg (i : Reg) := congrFun (congrArg NatState.reg hr) i
    have hm := congrArg NatState.mem hr
    have next : readings mt = Function.update (readings m) d x := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,NatState.ofWords,
        src,dst,readings,show (m a).val=x from val] using hm
    have ha : (t 50).val = a+1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,
        Function.update,readings,src,one] using reg 50
    have hd : (t 52).val = d+1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,
        Function.update,readings,dst,one] using reg 52
    have hn : (t 51).val = a+1+xs.length := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,Function.update,
        readings,stop,Nat.add_assoc,Nat.add_comm 1] using reg 51
    have hu : (t 63).val = 1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,Function.update,readings,one]
        using reg 63
    have ht : WordsAt (readings mt) (a+1) xs := by
      intro i
      have := i.isLt
      rw [next,Function.update_of_ne (by rcases apart with h | h <;> omega : a+1+i.val ≠ d)]
      simpa [Nat.add_assoc,Nat.add_comm 1] using stored i.succ
    obtain ⟨fs,u,mu,tail,hf,us,ud,um⟩ := ih t mt (a+1) (d+1) ha hn hd hu ht
      (by rcases apart with h | h <;> omega) (by omega)
    refine ⟨_,u,mu,.whileStep (show (s 50).val < (s 51).val by omega) step tail,?_,?_,?_,?_⟩
    · change 1+traceCost (es++fs) ≤ 5*(xs.length+1)+1
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      change traceCost es ≤ 4 at hc
      omega
    · simpa [Nat.add_assoc,Nat.add_comm 1] using us
    · simpa [Nat.add_assoc,Nat.add_comm 1] using ud
    · rw [write,←next]; exact um

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomBundleHeader.lean
section

/-! # Physical geometry operands for the bottom-bundle sidecar scanner

The delivered metadata address comes from the completed private placement and
the destination cell's receive-bank pointer. The work base comes from the
canonical allocation at the retained original vertex. These addresses have
different origins and both enter the weighted-source scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellAddresses RoutingISA Diagonal.ExternalSew

/-- The six public scalar fields consumed once per original site and bottom bundle. -/
structure BundleHeader where
  /-- Absolute RAM address of the delivered opaque private metadata. -/
  siteSlot : ℕ
  /-- Number of copies represented by this one-copy private description. -/
  copies : ℕ
  /-- Cell-local bank address of the first bit in the original box. -/
  boxBase : ℕ
  /-- Distance between the starts of consecutive copies. -/
  stride : ℕ
  /-- Reserved report lanes per copy. -/
  cap : ℕ
  /-- First report lane relative to the start of a copy. -/
  orig : ℕ
  deriving DecidableEq

/-- The actual six-word row, prior to stable grouping by its final owner. -/
def BundleHeader.words (r : BundleHeader) : List ℕ :=
  [r.siteSlot,r.copies,r.boxBase,r.stride,r.cap,r.orig]

/-- The native report writer's input frame for this bundle. Only the decoded
sidecar buffer and the current output cursors are supplied by the caller. -/
def BundleHeader.writer (r : BundleHeader) (side useStart dst previousRows : ℕ) : Writer.Frame :=
  ⟨r.orig,side,r.copies,useStart,r.boxBase,r.stride,r.cap,dst,previousRows⟩

/-- Fields obtained by loading the completed private placement table and receive-bank
directory. The original box starts at offset zero in its retained site's work prefix. -/
def rawHeader (mem : ℕ → ℕ) (raw receive j copies siteBase capFine incoming capReport : ℕ) : BundleHeader :=
  let owner := mem (raw+2*j)
  let recvBase := mem (receive+2*owner+1)
  let orig := capFine+incoming
  ⟨recvBase+mem (raw+2*j+1),copies,siteBase,bottomStride orig capReport,capReport,orig⟩

/-- The slot read by the outer program is the true byte address of this delivered
site, after all supplied bits, reserved report capacity, and preceding descriptions. -/
theorem raw_slot (l : PrivatePlacement.Layout) {w : ℕ} (before after : ℕ → ℕ)
    (img : l.Image before l.entries after) (fit : l.Fits w before) (receive : ℕ) (j : Fin l.entries)
    (b base capFine incoming capReport : ℕ) :
    (rawHeader after l.raw receive j.val b base capFine incoming capReport).siteSlot =
      after (receive+2*l.owner before j.val+1) +
        (before (l.supplied+l.owner before j.val)+l.gap+
          PrivatePlacement.prefixCounts (l.owner before) l.desc j.val (l.owner before j.val)) := by
  unfold rawHeader
  rw [img.owner_eq fit j.isLt,img.slots j.val j.isLt]

open ParseBatchSort CellAddressCircuit CellAddressPhysical CellAddressViews
variable {D s m n C d k w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {N M : Network D P bits} (retain : Retains N M)
variable (cell : M.Site → Fin C) (aux : M.Site → ℕ)
variable (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- Direct six-word source for an original host in a genuine retained-site history.
The source takes its staging base from the computed final allocation column. -/
noncomputable def geometryHeader (l : PrivatePlacement.Layout) (after : ℕ → ℕ) (receive : ℕ)
    (origin : Fin l.entries → N.Site) (j : Fin l.entries) (b capFine incoming capReport : ℕ) :
    BundleHeader :=
  rawHeader after l.raw receive j.val b
    (value fun k => (CellAddressViews.frame F).eval x (.inr (.inl (siteID (retain.site (origin j)))),k))
    capFine incoming capReport

/-- The geometry source binds the one-copy box to its precise retained site's
canonical local offset in the owning final cell. -/
theorem geometry_base (h : CellAddressPhysical.Represents M cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize M cell c + siteSize M cell c aux + suppliedSize M cell c < 2^w)
    (l : PrivatePlacement.Layout) (after : ℕ → ℕ) (receive : ℕ) (origin : Fin l.entries → N.Site)
    (j : Fin l.entries) (b capFine incoming capReport : ℕ) :
    (geometryHeader retain siteID F (x := x) l after receive origin j b capFine incoming capReport).boxBase =
      siteBase M cell (cell (retain.site (origin j))) siteID aux ⟨retain.site (origin j),rfl⟩ :=
  CellAddressViews.site_value M cell aux siteID edgeID portID F h fit _

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleDirectoryISA.lean
section

/-! # Compacting the live sorted six-word bundle directory

The stable geometry sort returns a payload array and an inverse-rank array.
Two ranks give the exact sorted interval for every global cell. This fixed
assembly fragment copies just those intervals, writes the first and past
bundle ordinals, and advances through empty cells as well.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Global frame and the four distinct directory allocations. -/
structure Layout where
  /-- Global ABI frame base. -/
  frame : ℕ
  /-- Address in global frame slot 92 of the 22-word tally-control table. -/
  control : ℕ
  /-- Number of final cells, in frame slot 15. -/
  cells : ℕ
  /-- Number of original retained bundles, in frame slot 66. -/
  bundles : ℕ
  /-- First/past ordinal output array in control word 18. -/
  ranges : ℕ
  /-- Compacted six-word rows in control word 19. -/
  output : ℕ
  /-- Sorted payload bank in control word 20. -/
  payload : ℕ
  /-- Inverse-rank bank in control word 21. -/
  rank : ℕ

/-- The stop markers occur after the start markers and all six-word input rows. -/
def Layout.stopRank (l : Layout) := l.rank+l.cells+6*l.bundles

/-- Absolute addresses of the first and one-past-last actual source words of a cell. -/
def Layout.start (l : Layout) (m : ℕ → ℕ) (c : ℕ) := l.payload+m (l.rank+c)+1

/-- Absolute address of the right marker. -/
def Layout.stop (l : Layout) (m : ℕ → ℕ) (c : ℕ) := l.payload+m (l.stopRank+c)

/-- Read one fixed field of the tally-control directory. -/
private def controlField (dst : Reg) (k : Word 8) : Code :=
  .block [.constant 63 k,.binary .add 62 60 63,.load dst 62]

/-- Load C, N, both input banks, both output banks, and the scalar constants. -/
def setup : Code := .block [readFrame 31 62 63 15,readFrame 34 62 63 66,
  readFrame 60 62 63 92,controlField 35 18,controlField 36 19,
  controlField 32 20,controlField 33 21,.constant 37 6,.binary .mul 34 37 34,
  .binary .add 34 31 34,.binary .add 34 33 34,.copy 52 36,.constant 38 0,.constant 39 0,
  .constant 63 1]

/-- Read the two ranks and skip the left marker to obtain a half-open copy range. -/
def openSection : Code := .block [.binary .add 40 33 38,.load 40 40,
  .binary .add 41 34 38,.load 41 41,.binary .add 50 32 40,.binary .add 50 50 63,
  .binary .add 51 32 41]

/-- Write bundle ordinals (one per six scalar words), then advance to the next cell. -/
def closeSection : Code := .block [.store 35 39,.binary .add 35 35 63,
  .binary .sub 39 52 36,.binary .div 39 39 37,.store 35 39,
  .binary .add 35 35 63,.binary .add 38 38 63]

/-- Both pointer words are written even if the selected range is empty. -/
def cellStep : Code := .block [openSection,copySection,closeSection]

/-- Length-independent native compaction after the marked sort's physical return. -/
def program : Code := .seq setup (.whileLt 38 31 cellStep)

/-- Header values read from the actual shared frame. -/
def Layout.loaded (l : Layout) (frameBase : ℕ) (m : ℕ → ℕ) : Prop :=
  frameBase = l.frame ∧ m (l.frame+15) = l.cells ∧ m (l.frame+66) = l.bundles ∧
  m (l.frame+92) = l.control ∧ m (l.control+18) = l.ranges ∧ m (l.control+19) = l.output ∧
  m (l.control+20) = l.payload ∧ m (l.control+21) = l.rank

/-- Half-open disjoint allocations; either physical address order is allowed. -/
def apart (a len b size : ℕ) : Prop := a+len ≤ b ∨ b+size ≤ a

/-- End pointers and all addresses used by the native fragment fit the hardware word width. -/
structure Layout.Fits (l : Layout) (w width : ℕ) : Prop where
  /-- The last scalar in the global frame header can be addressed. -/
  frameEnd : l.frame+92 < 2^w
  /-- The last control word can be addressed. -/
  controlEnd : l.control+21 < 2^w
  /-- Capacity of each of the two stable sort banks. -/
  markers : l.cells+6*l.bundles+l.cells ≤ width
  /-- The one-past pointer of the sorted payload bank fits. -/
  payloadEnd : l.payload+width < 2^w
  /-- The one-past pointer of the inverse-rank bank fits. -/
  rankEnd : l.rank+width < 2^w
  /-- The two-word cell range pointer fits, including at termination. -/
  rangesEnd : l.ranges+2*l.cells < 2^w
  /-- The six-word bundle pointer fits, including at termination. -/
  outputEnd : l.output+6*l.bundles < 2^w
  /-- Range words and bundle fields occupy separate banks. -/
  rangesOutput : apart l.ranges (2*l.cells) l.output (6*l.bundles)
  /-- Range writes preserve all live rank words. -/
  rangesRank : apart l.ranges (2*l.cells) l.rank width
  /-- Range writes preserve the sorted source words. -/
  rangesPayload : apart l.ranges (2*l.cells) l.payload width
  /-- Bundle writes preserve the inverse-rank bank. -/
  outputRank : apart l.output (6*l.bundles) l.rank width
  /-- Bundle writes preserve the sorted payload bank. -/
  outputPayload : apart l.output (6*l.bundles) l.payload width

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomReportCursors.lean
section

/-! # The weighted-source cursor across a cell's ordered bottom bundles

The cursor advances only by a bundle's actual weighted count times its copy
count. The native equality-row scan and the private evaluator consequently
use the same report bit for every source occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- Exactly one equality for each element of the private weighted list. -/
@[simp] theorem links_length (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    (links base stride copies cursor ps).length = ps.length := by
  induction ps generalizing cursor with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨p,r⟩; simp [links,ih]

/-- Address of the actual use flag at a row's implicit sidecar rank. -/
theorem links_at (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) (i : Fin ps.length) :
    (links base stride copies cursor ps)[i.val]'(by simp) =
      .equal copies 1 (stagedPort base stride ps[i.val].2) (usePort (cursor+i.val*copies)) := by
  induction ps generalizing cursor with
  | nil => exact i.elim0
  | cons p ps ih =>
    rcases p with ⟨p,r⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [links]
    · simp only [links,Fin.val_succ,List.getElem_cons_succ,ih (cursor+copies) j,Nat.succ_mul]
      congr 2
      omega

private theorem rows_range (f : Writer.Frame) (rel : ℕ → ℕ) (n : ℕ) :
    f.rows rel n = (List.range n).map (fun i => f.equalRow i (rel i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Writer.Frame.rows,List.range_succ,ih]

/-- Native scalar packet rows are exactly the typed constraints, with the
third field of each decoded immutable sidecar row used as a relative lane. -/
theorem writer_reportRows (f : Writer.Frame) (fs : List Factor) (rel : ℕ → ℕ)
    (hs : f.stride = bottomStride f.orig f.cap)
    (hrel : ∀ i : Fin (positions f.orig fs).length, rel i.val = (positions f.orig fs)[i.val].stagedReportRel) :
    f.rows rel (count fs) ++ [f.zeroRow (count fs)] = reportRows f.base f.orig f.cap f.copies f.useStart fs := by
  unfold reportRows
  congr 1
  · rw [rows_range]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i < (sidecar f.orig fs).length := by simpa using hj
      have hk : i < (positions f.orig fs).length := by simpa using hi'
      rw [links_at f.base (bottomStride f.orig f.cap) f.copies f.useStart (sidecar f.orig fs) ⟨i,hi'⟩]
      simp only [List.getElem_map,List.getElem_range,Writer.Frame.equalRow,hs,hrel ⟨i,hk⟩,
        positions,List.getElem_map]
  · simp only [Writer.Frame.zeroRow,padding,hs]

/-- One owned bundle, with its true private immutable source factor list. -/
structure Bundle where
  /-- Public geometry operands read from the six-word array. -/
  header : BundleHeader
  /-- Real one-copy fine factors before staging. -/
  factors : List Factor

/-- The actual report section consumes one bit per expanded weighted source. -/
def Bundle.useBits (s : Bundle) := count s.factors * s.header.copies

/-- Advance past the weighted positions of all preceding bundles in this cell. -/
def nextCursor (start : ℕ) (ss : List Bundle) : ℕ := start+(ss.map Bundle.useBits).sum

/-- Successive stable sublists use adjacent intervals in the use-guess suffix. -/
theorem nextCursor_append (start : ℕ) (xs ys : List Bundle) :
    nextCursor start (xs++ys) = nextCursor (nextCursor start xs) ys := by
  simp [nextCursor,Nat.add_assoc]

/-- A single box consumes precisely its true sidecar count times its multiplicity. -/
theorem nextCursor_cons (start : ℕ) (x : Bundle) (xs : List Bundle) :
    nextCursor start (x::xs) = nextCursor (start+x.useBits) xs := by simp [nextCursor,Nat.add_assoc]

/-- Supplemental records accumulated in the order of the cell's actual bottom sites. -/
def supplements : ℕ → List Bundle → List Record
  | _, [] => []
  | start, x :: xs =>
    reportRows x.header.boxBase x.header.orig x.header.cap x.header.copies start x.factors ++
      supplements (start+x.useBits) xs

/-- Every later bundle begins precisely after all previous expanded weighted uses. -/
theorem supplements_append (start : ℕ) (xs ys : List Bundle) :
    supplements start (xs++ys) = supplements start xs ++ supplements (nextCursor start xs) ys := by
  induction xs generalizing start with
  | nil => simp [supplements,nextCursor]
  | cons x xs ih => simp only [List.cons_append,supplements,ih,nextCursor_cons,List.append_assoc]

/-- The native row count charges one equality per weighted source and one zero suffix
per bottom description; the copy count stays inside a strided record. -/
theorem supplements_length (start : ℕ) (xs : List Bundle) :
    (supplements start xs).length = (xs.map (fun x => count x.factors)).sum+xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [supplements,reportRows,List.length_append,links_length,sidecar_length,
      List.length_cons,List.length_nil,List.map_cons,List.sum_cons,ih]
    omega

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomNamedReads.lean
section

/-! # Physical compact report bits and the original verifier's named uses

The sparse scanner orders reports by the private weighted list. Resolving that
list at a copy recovers the named use of the corresponding fine rule. A passing
rewired unary vertex therefore supplies exactly its original power-word bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing GridBoxes CellSparse
open scoped Classical

/-- A fine factor reads relative wires from its box. Unary source names are
resolved through the use-bit stream at this copy. -/
def namedRead (bank : ℕ → Bool) (off copy : ℕ) (use : Port → Bool) : Factor → Option (Bool × Option ℕ)
  | .unary wire tag => if bank (off+wire) = use tag then some (false,none) else none
  | f => f.observe bank off copy

/-- The kth source of the sidecar resolves to its own use bit in this copy. -/
def NamedAt (bank : ℕ → Bool) (use : Port → Bool) (copies copy : ℕ) :
    ℕ → List (Port × ℕ) → Prop
  | _, [] => True
  | cursor, (tag,_) :: ps => bank (cursor+copy) = use tag ∧ NamedAt bank use copies copy (cursor+copies) ps

/-- The list of expanded private reads at this copy is the genuine named source
calculation whenever the scanner's per-row use bits are the indicated values. -/
theorem compactReads_named (bank : ℕ → Bool) (use : Port → Bool) (off copies copy next cursor : ℕ)
    (fs : List Factor) (h : NamedAt bank use copies copy cursor (sidecar next fs)) :
    compactReads bank off copy copies cursor fs = fs.map (namedRead bank off copy use) := by
  induction fs generalizing next cursor with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp [compactReads,namedRead,ih next cursor (by simpa [sidecar] using h)]
    | unary wire tag =>
      simp only [sidecar,NamedAt] at h
      simp [compactReads,namedRead,h.1,ih _ _ h.2]

/-- At an actual original vertex this comparison is exactly the verifier's specified
local rule on its named incidence lanes. -/
theorem rule_read {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (r : Rule N v.val) (bank : ℕ → Bool) (off copy : ℕ) (use : Port → Bool) :
    namedRead bank off copy use (ruleFactor N cell c edgeID portID v order r) =
      if r.passes (fun l => bank (off+(lane N cell c edgeID portID v l).val)) use
      then some (false,none) else none := by
  cases r with
  | truth f =>
    change (ruleFactor N cell c edgeID portID v order (.truth f)).observe bank off copy = _
    rw [observe_rule,accepts_passes]
    rfl
  | unary l t => simp [namedRead,ruleFactor,Rule.passes]

/-- On the physical staged directory all fine vertices of the named cell read
exactly their original guard, including the chosen unary input. -/
theorem staged_grid_reads {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n s : ℕ} (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)
    (bank : ℕ → Bool) (boxes : List (List Factor)) (use : Port → Bool) (base stride copies copy next cursor : ℕ)
    (hi : copy < copies) :
    let fs := factors N cell c siteID edgeID portID rules
    (∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) →
    NamedAt bank use copies copy cursor (sidecar next fs) →
    (stage next fs).map (fun f => f.observe bank (base+copy*stride) copy) =
      (siteList N cell c siteID).map (fun v =>
        if (rules v).passes (fun l => bank ((base+copy*stride)+(lane N cell c edgeID portID v l).val)) use
        then some (false,none) else none) := by
  intro fs hl hn
  rw [stage_observe bank boxes base stride copies copy hi next cursor fs hl,
    compactReads_named bank use (base+copy*stride) copies copy next cursor fs hn]
  simp only [fs,factors,List.map_map,Function.comp_def,rule_read]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomReportFields.lean
section

/-! # Numeric and static bounds on the original-weight report supplement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

set_option maxRecDepth 12000

/-- Supplemental rows are exactly wiring tests, with no new table traversal. -/
def Wiring : Record → Prop
  | .zero .. | .equal .. => True
  | _ => False

private theorem links_wiring (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    ∀ r ∈ links base stride copies cursor ps, Wiring r := by
  induction ps generalizing cursor with
  | nil => simp [links]
  | cons a ps ih =>
    rcases a with ⟨p,rel⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · trivial
    · exact ih _ r hr

/-- Only equality and zero rows appear in the final appended list. -/
theorem supplements_wiring (start : ℕ) (bs : List Bundle) : ∀ r ∈ supplements start bs, Wiring r := by
  induction bs generalizing start with
  | nil => simp [supplements]
  | cons x bs ih =>
    intro r hr
    rcases List.mem_append.mp hr with hx | ht
    · rcases List.mem_append.mp hx with hl | hz
      · exact links_wiring _ _ _ _ _ r hl
      · rw [List.mem_singleton] at hz
        subst r
        trivial
    · exact ih _ r ht

/-- Each extra test contributes a fixed public record cost, regardless of its
copy count, local stride or original gadget position. -/
theorem wiring_nodes (rs : List Record) (h : ∀ r ∈ rs, Wiring r) :
    Directory.recordNodes rs = 1025*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hm : r.guardMassBound = 1024 := by
      have hw := h r List.mem_cons_self
      cases r <;> first | rfl | cases hw
    have t := ih (fun x hx => h x (.tail _ hx))
    simp only [Directory.recordNodes,List.length_cons,List.map_cons,List.sum_cons,hm] at t ⊢
    omega

/-- The largest supplemental record has nine scalar fields. -/
theorem wiring_words {r : Record} (h : Wiring r) : (Packet.record r).length ≤ 9 := by
  cases r with
  | zero => exact (by decide : 6 ≤ 9)
  | equal => exact le_refl 9
  | _ => cases h

theorem wiring_profile {r : Record} (h : Wiring r) : r.ProfileWidthOK := by
  cases r <;> trivial

private theorem links_fields (base stride copies cursor V : ℕ) (ps : List (Port × ℕ)) (h₁ : 1 ≤ V)
    (hstride : stride ≤ V) (hcopies : copies ≤ V) (hcursor : cursor+ps.length*copies ≤ V)
    (hrel : ∀ p ∈ ps, base+p.2 ≤ V) : ∀ r ∈ links base stride copies cursor ps, Packet.RecordFields r V := by
  induction ps generalizing cursor with
  | nil => simp [links]
  | cons p ps ih =>
    rcases p with ⟨p,rel⟩
    rw [List.length_cons,Nat.succ_mul] at hcursor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨⟨hcopies,h₁,⟨hrel _ List.mem_cons_self,hstride,h₁⟩,⟨show cursor ≤ V by omega,h₁,h₁⟩⟩,trivial⟩
    · exact ih (cursor+copies) (by omega) (fun p hp => hrel p (.tail _ hp)) _ hr

private theorem report_fields (x : Bundle) (start V : ℕ) (one : 1 ≤ V) (end_ : start+x.useBits ≤ V)
    (hc : count x.factors ≤ x.header.cap) (hcopies : x.header.copies ≤ V)
    (hbox : x.header.boxBase+x.header.orig+x.header.cap ≤ V) :
    ∀ r ∈ reportRows x.header.boxBase x.header.orig x.header.cap x.header.copies start x.factors,
      Packet.RecordFields r V := by
  intro r hr
  rcases List.mem_append.mp hr with hl | hz
  · apply links_fields _ _ _ _ _ _ one (by dsimp only [bottomStride]; omega) hcopies _ _ r hl
    · rw [sidecar_length]; exact end_
    · intro a ha
      have hmem : a.2 ∈ List.range' x.header.orig (count x.factors) := by
        rw [← sidecar_ranks]
        exact List.mem_map.mpr ⟨a,ha,rfl⟩
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp hmem
      simp only [Nat.one_mul] at he
      omega
  · rw [List.mem_singleton] at hz
    subst r
    exact ⟨⟨hcopies,by omega,⟨by dsimp only [stagedPort,padding]; omega,
      by dsimp only [stagedPort,padding,bottomStride]; omega,one⟩⟩,trivial⟩

/-- Every actual native supplemental scalar, including the unused suffix
address at a zero-width or zero-copy box, satisfies the local numeric bound.
The hypotheses separately bound the one-copy allocation and the true compact
external-use cursor. -/
theorem supplements_recordFields (start : ℕ) (bs : List Bundle) (V : ℕ) (one : 1 ≤ V)
    (end_ : nextCursor start bs ≤ V)
    (h : ∀ x ∈ bs, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ V ∧
      x.header.boxBase+x.header.orig+x.header.cap ≤ V) :
    ∀ r ∈ supplements start bs, Packet.RecordFields r V := by
  induction bs generalizing start with
  | nil => simp [supplements]
  | cons x bs ih =>
    obtain ⟨hc,hcopy,hbox⟩ := h x List.mem_cons_self
    rw [nextCursor_cons] at end_
    have hstart : start+x.useBits ≤ V := (Nat.le_add_right _ _).trans end_
    intro r hr
    rcases List.mem_append.mp hr with hrow|ht
    · exact report_fields x start V one hstart hc hcopy hbox _ hrow
    · exact ih _ end_ (fun y hy => h y (.tail _ hy)) _ ht

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSupplementResources.lean
section

/-! # Transport of complete cell resources through the weighted-source append -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- The typed payload reconstructed by the supplemental writer. -/
def appendRows (D : Directory) (extra : List Record) : Directory :=
  {D with records := D.records ++ extra}

private theorem append_blocks (D : Directory) (extra : List Record) (h : ∀ r ∈ extra, Wiring r) :
    (appendRows D extra).blocks = D.blocks := by
  unfold Directory.blocks appendRows
  rw [List.filterMap_append]
  have he : extra.filterMap (fun r => match r with
    | Record.box id base copies stride => some (⟨base,copies,stride,D.boxes.getD id []⟩ : BoxBlock)
    | _ => none) = [] := List.filterMap_eq_nil_iff.mpr (fun r hr => by
      have hw := h r hr
      cases r <;> first | rfl | cases hw)
  exact (congrArg (_ ++ ·) he).trans (List.append_nil _)

/-- Appending genuine wiring costs only its static record mass and leaves
every table traversal, subtotal width and original private factor unchanged. -/
theorem append_static {D : Directory} {M : ℕ} (hD : D.StaticBounds 1026 M)
    (extra : List Record) (h : ∀ r ∈ extra, Wiring r) (hlen : extra.length ≤ 2*(M+1)) :
    (appendRows D extra).StaticBounds 3076 M := by
  have sq : M+1 ≤ (M+1)^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right (M+1) (Nat.succ_pos _)
  have grow : (appendRows D extra).recordMass = D.recordMass+Directory.recordNodes extra := by
    simp only [appendRows,Directory.recordMass,Directory.recordNodes,List.length_append,List.map_append,List.sum_append]
    omega
  refine ⟨?_,?_,hD.3.trans (Nat.mul_le_mul_right _ (by decide)),hD.4.trans (Nat.mul_le_mul_right _ (by decide))⟩
  · rw [grow,wiring_nodes extra h]
    have he := Nat.mul_le_mul_left 1025 (hlen.trans (Nat.mul_le_mul_left _ sq))
    have hd := hD.1
    omega
  · change sweepMass _ (appendRows D extra).blocks ≤ _
    rw [append_blocks D extra h]
    exact hD.2.trans (Nat.mul_le_mul_right _ (by decide))

/-- Local generator fields and original packet fields obey their respective
limits for the post-supplement payload. -/
theorem append_fields {D : Directory} {p V U : ℕ} (hc : D.CompactFields p V) (hr : Packet.RawFields D p U)
    (hVU : V ≤ U) (extra : List Record) (h : ∀ r ∈ extra, Wiring r)
    (he : ∀ r ∈ extra, Packet.RecordFields r V) (hrows : D.records.length+extra.length ≤ U) :
    (appendRows D extra).CompactFields p V ∧ Packet.RawFields (appendRows D extra) p U := by
  have b := append_blocks D extra h
  refine ⟨⟨hc.privateWires,?_,?_,?_,hc.reports⟩,
    ⟨hr.privateWires,⟨hr.lengths.1,by simpa only [appendRows,List.length_append] using hrows,hr.lengths.2.2⟩,
      hr.boxes,?_,hr.reports⟩⟩
  · change ((appendRows D extra).blocks.map _).sum ≤ _
    rw [b]
    exact hc.visits
  · intro r hm
    rcases List.mem_append.mp hm with hd|hx
    · exact hc.records r hd
    · exact (he r hx).1
  · intro x hx
    rw [b] at hx
    exact hc.boxes x hx
  · intro r hm
    rcases List.mem_append.mp hm with hd|hx
    · exact hr.records r hd
    · exact (he r hx).mono hVU

theorem append_profile {D : Directory} (hd : D.ProfileWidths) (extra : List Record)
    (he : ∀ r ∈ extra, Wiring r) : (appendRows D extra).ProfileWidths := by
  intro r hr
  rcases List.mem_append.mp hr with ha | hb
  · exact hd r ha
  · exact wiring_profile (he r hb)

theorem append_format {D : Directory} {H : ℕ} (hH : 9 ≤ H)
    (hd : ∀ r ∈ D.records, (Packet.record r).length ≤ H) (extra : List Record)
    (he : ∀ r ∈ extra, Wiring r) : ∀ r ∈ (appendRows D extra).records, (Packet.record r).length ≤ H := by
  intro r hr
  rcases List.mem_append.mp hr with ha | hb
  · exact hd r ha
  · exact (wiring_words (he r hb)).trans hH

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomGridBank.lean
section

/-! # The private one-copy wiring of the padded bottom box

The private fine-circuit lanes retain their original order inside a fixed
capacity. The canonical public incidence words occupy the next interval.
Stored two-bit tables tie every fine supplied bit to its actual grouped
exterior lane or to its private lane of a public cable. Private zero tables
fix the unused part of the fine storage and all unused public cable lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

/-- The actual one-copy public host with its grouped exterior intervals. -/
noncomputable abbrev grouped : Network D A width := ((N.cellNetwork cell position).uniformGrid src dst H).packExternal width owner

/-- The actual fine supplied bit and its within-word index. -/
abbrev FineInput := Σ u : Supplied N cell v, Fin (suppliedWidth N cell v u)

/-- Read each fine supplied bit at its true channel lane or external slot. -/
noncomputable def publicLane :
    FineInput N cell v → InputLane (grouped (H := H) (src := src) (dst := dst) N cell position width owner) v
  | ⟨.inl e,k⟩ =>
    .inl ⟨⟨pack.channel e.val,e.property.imp ((pack.src_eq e.val).trans) ((pack.dst_eq e.val).trans)⟩,
      (pack.address ⟨e.val,k⟩).2⟩
  | ⟨.inr p,_⟩ => .inr ⟨⟨(lane p.val).1,(aligned p.val).trans p.property⟩,(lane p.val).2⟩

/-- Translate the compact fine supplied order to the actual public grouped order. -/
noncomputable def publicIndex (k : Fin (suppliedSize N cell v)) :
    Fin (incoming (grouped (H := H) (src := src) (dst := dst) N cell position width owner) v) :=
  sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner) channelID groupID v (publicLane N cell position pack width owner lane aligned v
    ((CellSlabs.ordinal (suppliedRow N cell v edgeID portID) (suppliedWidth N cell v)).symm k))

/-- At a named fine input, the relocation reads the actual packed lane. -/
theorem publicIndex_supplied (u : Supplied N cell v) (k : Fin (suppliedWidth N cell v u)) :
    publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
      (suppliedOrdinal N cell v edgeID portID u k) =
    sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner) channelID groupID v (publicLane N cell position pack width owner lane aligned v ⟨u,k⟩) := by
  simp only [publicIndex,suppliedOrdinal,Equiv.symm_apply_apply]

/-- Private fine-to-public copies are described only once, independently of the
number of copies in this bottom bundle. -/
noncomputable def fineTies (capFine : ℕ) : List Factor :=
  List.ofFn fun k : Fin (suppliedSize N cell v) =>
    compareUse (guessedSize N cell v+k.val)
      (capFine+(publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v k).val)

/-- The private address list realizes exactly the pullback from the public grouped
words to the compact fine input, at the current physical copy's offset. -/
theorem fineTies_pass (capFine off copy : ℕ) (bank : ℕ → Bool) :
    ((fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).all
      (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k : Fin (suppliedSize N cell v), bank (off+(guessedSize N cell v+k.val)) =
        bank (off+(capFine+(publicIndex N cell position pack width owner lane aligned
          edgeID portID channelID groupID v k).val)) := by
  simp only [fineTies,List.all_eq_true,List.forall_mem_ofFn_iff,
    compareUse_observe]
  constructor
  · intro h k
    by_contra! hn
    simpa [hn] using h k
  · intro h k
    simp [h k]

/-- Private one-bit truth factors for the unused fine-storage suffix. -/
def fineZeros (used capFine : ℕ) : List Factor :=
  (List.range (capFine-used)).map (fun k => GridPadding.zeroFactor (used+k))

/-- A padded fine-storage suffix has exactly one allowed bit at every address. -/
theorem fineZeros_pass (used capFine off copy : ℕ) (bank : ℕ → Bool) :
    ((fineZeros used capFine).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k < capFine-used, bank (off+(used+k)) = false := by
  simp only [fineZeros,List.all_eq_true,List.forall_mem_map,List.mem_range,
    GridPadding.observe_zero]
  constructor
  · intro h k hk
    cases he : bank (off+(used+k)) <;> simp_all
  · intro h k hk
    simp [h k hk]

/-- Local cable padding reads the same full grid word as the public repeat ties. -/
noncomputable def channelAddress (capFine : ℕ)
    (z : GridPadding.LocalLane (N := N.cellNetwork cell position) (H := H) (src := src) (dst := dst) v) : ℕ :=
  capFine + (sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner)
    channelID groupID v (.inl ⟨z.1,z.2⟩)).val

/-- The actual additional private rows: fine-to-public ties, storage zeroes and
unused channel bits. None of these checks receives a weighted source index. -/
noncomputable def wiring (capFine : ℕ) : List Factor :=
  fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine ++
    fineZeros (GridBoxes.stride N cell v) capFine ++
    GridPadding.factors pack v (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)

/-- Staging addresses assigned to weighted sources are independent of all private
copy and zero rows added to realize the physical padded grid. -/
theorem wiring_tags (capFine : ℕ) :
    (wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).filterMap
      factorTag = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro f hf
  simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at hf
  rcases hf with ((⟨k,rfl⟩ | ⟨k,_,rfl⟩) | ⟨k,_,rfl⟩) <;> rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end
