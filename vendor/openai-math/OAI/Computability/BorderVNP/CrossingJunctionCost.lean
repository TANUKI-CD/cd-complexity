-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.CrossingProfileValue
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import OAI.Computability.BorderVNP.ModelExtension
import Mathlib.Analysis.Real.Sqrt
import OAI.Computability.BorderVNP.DiagonalPostInputMap
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

-- OAI/Computability/BorderVNP/TransmissionJointLiteral.lean
section

/-! # Joint placement of self-reading program, wide advice and private site descriptions

The processor's existing startup parser fixes every bit through the distributed advice
position. The remaining space up to the reserved half-tail carries two public stripes.
The half-tail contains only the concatenated original private site descriptions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins
open Packing.Directory

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- The start of the free part of a complete processor literal, immediately following
the single fixed advice bit. -/
noncomputable def freeStart (r w n : ℕ) := adviceOffset P lib r w n+1

/-- The fixed processor's prefix (including its code) consumes this many physical
positions before the free bits are assigned. -/
theorem freeStart_eq (n : ℕ) :
    freeStart P lib r w n =
      entryLiteral (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1) := by
  simp only [freeStart,adviceOffset,entryLiteral,Nat.add_assoc]

variable (S : SiteData R r reg k w a)

/-- The complete physical row presents exactly the fixed startup fields followed by
all free bits. The split uses the machine's program encoding and actual parser widths. -/
theorem literal_split (link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∃ pref : List Bool, pref.length = freeStart P lib r w n ∧ F.literal j = pref ++ List.ofFn (S.free u j) := by
  intro G F
  let pr := TeamSite.Processor.machine P lib
  let stride := entryStride pr (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let control := sitePrefix (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
  let first := programPrefix pr ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let cap := prefixCapacity r k reg w n
  refine ⟨first ++ control ++ List.replicate (cap-control.length) false ++ [S.advice u j], ?_, ?_⟩
  · have hc : control.length ≤ cap := sitePrefix_length_le ..
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,first,
      TeamTapeInput.length_parameters,length_setupBits,freeStart,adviceOffset]
    dsimp only [cap,pr] at *
    unfold cutWidth
    omega
  · change programPrefix pr ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,control,cap,payload,List.append_assoc]

/-- An absolute offset within the free suffix is read back from exactly that bit
of the source function in the processor's wired literal. -/
theorem literal_free_get (link n e : ℕ) (fit : Fits P lib r w a R link n e)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ibase hbase starbase : ℕ) (z : Fin a) :
    let F := (wiring P lib S d link n e fit).processorFields u pin ext ibase hbase starbase
    (F.literal j)[freeStart P lib r w n+z.val]? = some (S.free u j z) := by
  intro F
  obtain ⟨pref,hl,eq⟩ := literal_split P lib S link n e fit u j pin ext ibase hbase starbase
  calc
    _ = (pref ++ List.ofFn (S.free u j))[freeStart P lib r w n+z.val]? :=
      congrArg (fun xs : List Bool => xs[freeStart P lib r w n+z.val]?) eq
    _ = _ := by
      rw [← hl, List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      simp

/-- Optional boot stripe before the shared geometry stripe. Its entries and the geometry
payload are serialized in row-major processor order. Each stripe is zero-padded. -/
def jointHead (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : List Bool)
    (proc addr : ℕ) : Bool :=
  let piece (s : GeometryAdvice.Stripe) (xs : List Bool) :=
    if s.offset ≤ addr ∧ addr < s.offset+s.width then xs[proc*s.width+(addr-s.offset)]?.getD false
    else false
  if addr < geom.offset then piece boot bootBits else piece geom geomBits

/-- Pin the two advice stripes, H*, and every original site description at once.
The supplied site control data fixes only the native startup arguments and registers.
The free and distributed advice bits of the result are determined by the packets. -/
def SiteData.joint (S : SiteData R r reg k w a) (D : Packing.Directory.Layout)
    (start : ℕ) (pack : Fin (R+1) → ReferencePacket w d) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool) :
    SiteData R r reg k w a :=
  { S.withPacket pack with
    free := fun u p z =>
      D.literalBit (fun _ => jointHead boot geom (bootBits u) (geomBits u)) strings u.val p.val (start+z.val) }

/-- Reads in the reserved tail do not depend on the head's public packet. -/
theorem literalBit_tail (D : Packing.Directory.Layout) (head other : ℕ → ℕ → ℕ → Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (team proc addr : ℕ)
    (h : D.literal-D.literal/2 ≤ addr) :
    D.literalBit head strings team proc addr = D.literalBit other strings team proc addr := by
  simp only [Layout.literalBit,ite_eq_right (not_lt_of_ge h)]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionJointReads.lean
section

/-! # Reads from the jointly installed physical processor input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins
open Packing.Directory

/-- The free suffix contains both public stripes and the private half-tail, in order. -/
structure JointRoom (D : Packing.Directory.Layout) (start a : ℕ) (boot geom : GeometryAdvice.Stripe) : Prop where
  /-- The actual padded literal has the directory width. -/
  literal : start+a = D.literal
  /-- Boot fields follow the parsed literal and its single distributed advice bit. -/
  bootStart : start ≤ boot.offset
  /-- The wider startup copy precedes the shared geometry description. -/
  bootEnd : boot.offset+boot.width ≤ geom.offset
  /-- All geometry bits precede the private half-tail. -/
  geomEnd : geom.offset+geom.width ≤ D.literal-D.literal/2

/-- The jointly assigned free bit in an arbitrary real processor-input layout.
Its hypotheses say how the chosen literal was constructed. They apply to both signed
and field-valued processor instruction tables. -/
structure JointImage (D : Packing.Directory.Layout) (start a : ℕ) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : List Bool) (strings : Fin D.entries → Fin D.description → Bool)
    (team : ℕ) {L : Pins.Layout} (F : Pins.ProcessorFields L) : Prop where
  /-- The ordered, disjoint physical regions. -/
  room : JointRoom D start a boot geom
  /-- All slots in the free suffix contain their constructed value. -/
  free (j : Fin L.processors) {addr : ℕ} (lo : start ≤ addr) (hi : addr < D.literal) :
    (F.literal j)[addr]? = some (D.literalBit (fun _ => jointHead boot geom bootBits geomBits)
      strings team j.val addr)

section Image
variable {D : Packing.Directory.Layout} {start a w team : ℕ} {boot geom : GeometryAdvice.Stripe}
    {bootBits geomBits : List Bool} {strings : Fin D.entries → Fin D.description → Bool}
    {L : Pins.Layout} {F : Pins.ProcessorFields L}

/-- The installed literal contains the serialized bit of either stripe at the true
processor index and remainder. This proof covers both copies using their actual
position relative to the two neighboring regions. -/
theorem JointImage.stripe_get (im : JointImage D start a boot geom bootBits geomBits strings team F) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) (i : Fin xs.length) :
    let p : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
    (F.literal p)[target.offset+i.val%target.width]? = some xs[i.val] := by
  intro p
  have hr := Nat.mod_lt i.val pos
  have idx : p.val*target.width+(target.offset+i.val%target.width-target.offset) = i.val := by
    dsimp only [p]
    rw [Nat.add_sub_cancel_left,Nat.mul_comm,Nat.div_add_mod]
  have inSlot := (show target.offset ≤ target.offset+i.val%target.width ∧
    target.offset+i.val%target.width < target.offset+target.width from ⟨by omega,by omega⟩)
  have bs := im.room.bootStart
  have be := im.room.bootEnd
  have ge := im.room.geomEnd
  have ranges : start ≤ target.offset ∧ target.offset+target.width ≤ D.literal-D.literal/2 := by
    cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true] at pick <;> rw [pick.1] <;> omega
  have inHead : target.offset+i.val%target.width < D.literal-D.literal/2 := by omega
  rw [im.free p
    (by omega) (by omega), D.literalBit_head _ _ _ _ _ inHead]
  cases first with
  | false =>
    change target = geom ∧ xs = geomBits at pick
    obtain ⟨rfl,rfl⟩ := pick
    simp only [jointHead,ite_eq_right (by omega : ¬target.offset+i.val%target.width < target.offset),
      ite_eq_left inSlot,idx,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  | true =>
    change target = boot ∧ xs = bootBits at pick
    obtain ⟨rfl,rfl⟩ := pick
    simp only [jointHead,ite_eq_left (by omega : target.offset+i.val%target.width < geom.offset),
      ite_eq_left inSlot,idx,List.getElem?_eq_getElem i.isLt,Option.getD_some]

/-- The bytecode's striped-source address returns the requested actual bit, before any
writes to scratch. This uses the physically wired processor inputs. -/
theorem JointImage.stripe_read (im : JointImage D start a boot geom bootBits geomBits strings team F) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) (i : Fin xs.length)
    (mem : Memory w) (input : F.ContainsInput mem) :
    mem (target.src L.stride i.val) = DiagonalResidueRAM.word w xs[i.val].toNat := by
  let p : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
  have bit := im.stripe_get first target xs pick pos cap i
  have existsBit : (F.literal p)[target.offset+i.val%target.width]? = some xs[i.val] := bit
  have hj : target.offset+i.val%target.width < L.literal := by
    rw [← F.literal_length p]
    exact List.getElem?_eq_some_iff.mp existsBit |>.choose
  have read := input.literal p ⟨_,hj⟩
  rw [GeometryAdvice.Stripe.src,Nat.add_assoc]
  exact read.trans (by simp only [TeamTapeInputEmit.headerWord,existsBit,Option.getD_some]; rfl)

end Image

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : Fits P lib r w a R link n e)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)

local notation "start" => freeStart P lib r w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "fields" => Wiring.processorFields (wiring P lib sites d link n e fit) u pin ext ib hb sb
local notation "region" => fun _ : ℕ => jointHead boot geom (bootBits u) (geomBits u)

/-- Every free physical word has the canonical bit, including the final zero-padded
processor in a stripe and the private half-tail. -/
theorem joint_free_at (room : JointRoom D start a boot geom) (j : Fin r) {addr : ℕ}
    (lo : start ≤ addr) (hi : addr < D.literal) :
    ((fields).literal j)[addr]? = some (D.literalBit region strings u.val j.val addr) := by
  have len := room.literal
  let z : Fin a := ⟨addr-start, by omega⟩
  have off : start+z.val = addr := by dsimp only [z]; omega
  have bit := literal_free_get P lib sites link n e fit u j pin ext ib hb sb z
  change ((fields).literal j)[start+z.val]? = some (D.literalBit region strings u.val j.val (start+z.val)) at bit
  rwa [off] at bit

/-- The actual installed signed processor has the joint image. -/
theorem signed_joint_image (room : JointRoom D start a boot geom) :
    JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val (fields) :=
  ⟨room, fun j _ lo hi => joint_free_at P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room j lo hi⟩

/-- The installed literal contains the serialized bit of either stripe at the true
processor index and remainder. This proof covers both copies using their actual
position relative to the two neighboring regions. -/
theorem joint_stripe_get (room : JointRoom D start a boot geom) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits u else target = geom ∧ xs = geomBits u)
    (pos : 0 < target.width) (cap : xs.length ≤ r*target.width) (i : Fin xs.length) :
    let p : Fin r := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
    ((fields).literal p)[target.offset+i.val%target.width]? = some xs[i.val] :=
  (signed_joint_image P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room).stripe_get
    first target xs pick pos cap i

/-- The bytecode's striped-source address returns the requested actual bit, before any
writes to scratch. This uses the physically wired processor inputs. -/
theorem joint_stripe_read (room : JointRoom D start a boot geom) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits u else target = geom ∧ xs = geomBits u)
    (pos : 0 < target.width) (cap : xs.length ≤ r*target.width) (i : Fin xs.length)
    (mem : Memory w) (input : (fields).ContainsInput mem) :
    let L := (wiring P lib sites d link n e fit).pinLayout u ib hb sb
    mem (target.src L.stride i.val) = DiagonalResidueRAM.word w xs[i.val].toNat :=
  (signed_joint_image P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room).stripe_read
    first target xs pick pos cap i mem input

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionJointInstall.lean
section

/-! # Compatibility of the joint physical input with each native striped reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open RoutingISA RoutingISA.Pins

variable {D : Packing.Directory.Layout} {start a team : ℕ} {boot geom : GeometryAdvice.Stripe}
    {bootBits geomBits : List Bool} {strings : Fin D.entries → Fin D.description → Bool}
    {L : Pins.Layout} {F : Pins.ProcessorFields L}

/-- Installing the requested serialized public payload over the jointly constructed
processor fields recovers exactly the existing physical fields, including the other
stripe, the common program prefix and all private tail words. -/
theorem JointImage.stripe_install_eq (im : JointImage D start a boot geom bootBits geomBits strings team F)
    (first : Bool) (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) :
    target.install F xs = F := by
  have keep (p : Fin L.processors) : target.literal xs p.val (F.literal p) = F.literal p := by
    apply List.ext_getElem
    · exact target.literal_length ..
    · intro j _ hj
      simp only [GeometryAdvice.Stripe.literal,List.getElem_ofFn]
      split
      next hit =>
        let t := j-target.offset
        have ht : t < target.width := by dsimp only [t]; omega
        let i : Fin xs.length := ⟨p.val*target.width+t, hit.2.2⟩
        have hp : i.val/target.width = p.val := by
          simp only [i,Nat.mul_comm p.val target.width,Nat.mul_add_div pos,Nat.div_eq_of_lt ht,Nat.add_zero]
        have hj' : target.offset+i.val%target.width = j := by
          dsimp only [i]
          rw [Nat.mul_comm p.val target.width,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ht]
          dsimp only [t]; omega
        let p' : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
        have eq : p' = p := Fin.ext hp
        have read := im.stripe_get first target xs pick pos cap i
        change (F.literal p')[target.offset+i.val%target.width]? = some xs[i.val] at read
        rw [eq,hj',List.getElem?_eq_getElem hj,Option.some_inj] at read
        exact read.symm
      next => rfl
  cases F
  unfold GeometryAdvice.Stripe.install
  congr 1
  exact funext keep

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionJointPrivate.lean
section

/-! # The private site strings read back from the same physical processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The programmed literal's actual bit at the given team, processor and offset.
This includes the common code, control parameters and every distributed advice bit. -/
def Wiring.literalHead {R r t d link inner n : ℕ} {E : Type} (G : Wiring R r t d link inner n E)
    (u j i : ℕ) : Bool :=
  if h : u < R+1 ∧ j < r then (G.program ++ List.ofFn (G.literal ⟨u,h.1⟩ ⟨j,h.2⟩))[i]?.getD false
  else false

private theorem literalRow_eq {R r t d link inner n : ℕ} {E : Type}
    (G : Wiring R r t d link inner n E) (D : Packing.Directory.Layout)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)
    (strings : Fin D.entries → Fin D.description → Bool) (F := G.processorFields u pin ext ib hb sb)
    (hf : F = G.processorFields u pin ext ib hb sb := by rfl) (len : (F.literal j).length = D.literal)
    (tail : ∀ i : Fin D.literal, D.literal-D.literal/2 ≤ i.val →
      (F.literal j)[i.val]? = some (D.literalBit G.literalHead strings u j i)) :
    F.literal j = List.ofFn (fun i : Fin D.literal => D.literalBit G.literalHead strings u j i) := by
  subst F
  let row := (G.processorFields u pin ext ib hb sb).literal j
  apply List.ext_getElem
  · exact len.trans List.length_ofFn.symm
  · intro i hi hj
    have inside : i < D.literal := len ▸ hi
    simp only [List.getElem_ofFn]
    by_cases head : i < D.literal-D.literal/2
    · rw [D.literalBit_head _ _ _ _ _ head]
      simp only [Wiring.literalHead,dite_eq_left (And.intro u.isLt j.isLt)]
      change row[i] = row[i]?.getD false
      rw [List.getElem?_eq_getElem hi,Option.getD_some]
    · have h := tail ⟨i,inside⟩ (Nat.le_of_not_gt head)
      simpa only [List.getElem?_eq_getElem hi,Option.some_inj] using h

namespace ProcessorSlots

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : Fits P lib r w a R link n e)
variable (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

local notation "start" => freeStart P lib r w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiring P lib sites d link n e fit

/-- Every word of the full self-reading literal coincides with the input expected by
the private-data directory. The head is the actual programmed literal, and every
reserved suffix bit is constructed from the original network's private descriptions. -/
theorem joint_literal_row (room : JointRoom D start a boot geom) (u : Fin (R+1)) (j : Fin r)
    (ib hb sb : ℕ) :
    ((wired).processorFields u pin ext ib hb sb).literal j =
      List.ofFn (fun i : Fin D.literal => D.literalBit (wired).literalHead strings u j i) := by
  let F := (wired).processorFields u pin ext ib hb sb
  obtain ⟨pref,len,eq⟩ := literal_split P lib sites link n e fit u j pin ext ib hb sb
  have lf : (F.literal j).length = D.literal := by
    change (((wired).processorFields u pin ext ib hb sb).literal j).length = _
    rw [eq,List.length_append,List.length_ofFn,len,room.literal]
  apply literalRow_eq (wired) D u j pin ext ib hb sb strings F rfl lf
  intro i before
  have hstart := room.bootStart
  have hboot := room.bootEnd
  have hgeo := room.geomEnd
  exact (joint_free_at P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb
    room j (by omega : start ≤ i.val) i.isLt).trans
      (congrArg some (literalBit_tail D _ _ _ _ _ _ before))

/-- Original site bits occupy genuine populated delivery records on real source teams,
and are read verbatim after the substituted index has been prepared. The literals
are constructed jointly with the same two advice stripes and distributed H*. -/
theorem joint_private_source (room : JointRoom D start a boot geom) (teams : D.teams = R+1)
    (procs : D.processors = r) (pos : 0 < r) (tail : 0 < D.literal/2)
    (short : D.description ≤ D.literal/2) (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (pp lp : ℕ → ℕ × ℕ) (entry : Fin D.entries) (b : Fin D.description)
    (ib hb sb : Fin (R+1) → ℕ) (guess : Fin (R+1) → ℕ → Bool) (mem : Fin (R+1) → Memory w)
    (loaded : ∀ u, ((wired).processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (mem u))
    (scratch : ∀ u, let L := (wired).pinLayout u (ib u) (hb u) (sb u)
      L.processors*L.stride ≤ L.ibase ∧ L.processors*L.stride ≤ L.hbase) :
    ∃ row ∈ D.directory pp lp, ∃ j < row.width, ∃ u : Fin (R+1),
      row.team = u.val ∧ row.cell = (pp entry).1 ∧ row.slot+j = (pp entry).2+b.val ∧
        let L := (wired).pinLayout u (ib u) (hb u) (sb u)
        preparedMemory L (guess u) (mem u) L.count (row.sourceBase L+j) = Fin.ofNat _ (strings entry b).toNat := by
  obtain ⟨row,hm,j,hj,field,hu,hp,ho,hcell,hslot,hbit⟩ := D.private_literal_row pp lp (wired).literalHead strings entry b
    (procs ▸ pos) tail short capacity
  let u : Fin (R+1) := ⟨row.team, teams ▸ hu⟩
  let L := (wired).pinLayout u (ib u) (hb u) (sb u)
  let F := (wired).processorFields u pin ext (ib u) (hb u) (sb u)
  let q : Fin r := ⟨row.processor, procs ▸ hp⟩
  refine ⟨row,hm,j,hj,u,rfl,hcell,hslot,?_⟩
  have programmed := joint_literal_row P lib S D pack boot geom bootBits geomBits strings fit pin ext room u q
    (ib u) (hb u) (sb u)
  change F.literal q = _ at programmed
  have length : L.literal = D.literal := (F.literal_length q).symm.trans
    ((congrArg List.length programmed).trans List.length_ofFn)
  have read := row.literal_source L F (guess u) (mem u) (loaded u) j field q.isLt (length ▸ ho)
    (scratch u).1 (scratch u).2
  change preparedMemory L (guess u) (mem u) L.count (row.sourceBase L+j) = _
  rw [read]
  change TeamTapeInputEmit.headerWord w (F.literal q) (row.offset+j) = _
  rw [programmed]
  simp [TeamTapeInputEmit.headerWord, ho, u, q, hbit]

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewBlockAddress.lean
section

/-! # Public addresses of occupied intervals in the actual skipped-partner fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

/-- Both named ends of a processor's physical direct link, in the local field order. -/
def physicalEnds (R r : ℕ) : Bool × (Routing.Block (R+1) × Fin r) ↪ Fin (R+1) × (Fin r × Fin R) where
  toFun x := (fieldTeam x.2.1 x.1, x.2.2, fieldRank x.2.1 x.1)
  inj' := by
    rintro ⟨s,b,i⟩ ⟨t,c,j⟩ h
    have hr := congrArg (fun x : Fin (R+1) × (Fin r × Fin R) => (x.1,x.2.2)) h
    have hp := congrArg (fun x : Fin (R+1) × (Fin r × Fin R) => x.2.1) h
    have hs : (s,b) = (t,c) := (endpointEquiv R).injective hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact congrArg (fun k => (s,b,k)) hp

variable {R r : ℕ}

/-- The address of offset zero of the field for the other team. -/
abbrev fieldStart (literal stride link : ℕ) :=
  endStart (physicalEnds R r) literal stride link

/-- The initial team and block hosting the indicated end of an occupied interval. -/
abbrev fieldBlock (literal stride link g : ℕ) :=
  endBlock (physicalEnds R r) literal stride link g

variable (literal stride link g : ℕ)

/-- Both original addresses use the same ordered offset within the physical field. -/
theorem fieldBlock_bit (c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link) (s : Bool)
    (j : Fin (pieceWidth _ _ c)) :
    fieldBlock literal stride link g c s =
      (fieldTeam c.1.1 s, (c.1.2.val*stride + literal + (fieldRank c.1.1 s).val*link +
        (pieceOffset _ _ c j).val)/g) := by
  have h := pieceOffset_blocks _ _ c j
  cases s
  · exact Prod.ext rfl (congrArg Prod.fst h).symm
  · exact Prod.ext rfl (congrArg Prod.snd h).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingSelector.lean
section

/-!
# Selector costs for the shortening from a border identity

In Lemma 3.3 the same fixed-width selector is sent from the center to each
of the `2 * D` terminals. A polynomial number of basis tensors, followed by
expansion of each tensor into at most `L ^ t` words, contributes only a
vanishing overhead per copy beyond the cost `2 * D * log₂ L`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped Topology

/-- The stars-and-bars bound for degree-`t` basis terms is polynomial in `t`
for fixed positive coordinate dimension. -/
theorem basisCount_le_polynomial (t v : ℕ) (hv : 0 < v) :
    (t + v - 1).choose (v - 1) ≤ (t + 1) ^ v := by
  calc
    _ ≤ (t + v - 1 + 1 - (v - 1)) ^ (v - 1) := Nat.choose_le_sub_pow _ _
    _ = (t + 1) ^ (v - 1) := by congr 1; omega
    _ ≤ (t + 1) ^ v := Nat.pow_le_pow_right (by omega) (by omega)

/-- The equivalent degree-first count supplied by the span of tensor powers. -/
theorem powersCount_le_polynomial (v t : ℕ) (hv : 0 < v) :
    (v + t - 1).choose t ≤ (t + 1) ^ v := by
  rw [← Nat.choose_symm (show t ≤ v + t - 1 by omega),
    show v + t - 1 - t = v - 1 by omega, Nat.add_comm v t]
  exact basisCount_le_polynomial t v hv

/-- Number of selector bits for the expanded words, including the final
rounding to an integral cable width. -/
theorem selectorWidth_le (t v L : ℕ) (hL : 0 < L) :
    (Nat.clog 2 ((t + 1) ^ v * L ^ t) : ℝ) ≤
      v * Real.logb 2 (t + 1) + t * Real.logb 2 L + 1 := by
  let A := (t + 1) ^ v * L ^ t
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by dsimp [A]; positivity)
  have hceil := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ))
    (show 1 ≤ (A : ℝ) by exact_mod_cast hA))).le
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.natCeil_logb_natCast] at hceil
  simpa [A, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.logb_mul
    (by positivity : (((t : ℝ) + 1) ^ v) ≠ 0) (by positivity : ((L : ℝ) ^ t) ≠ 0),
    Real.logb_pow] using hceil

/-- Per-copy logarithmic and rounding overhead tends to zero even with a
selector running separately to every terminal. -/
theorem selectorOverhead_tendsto (D v : ℕ) :
    Tendsto (fun t : ℕ => (2 * D * (v * Real.logb 2 ((t : ℝ) + 1) + 1)) / t)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun t : ℕ => Real.logb 2 t / t) atTop (𝓝 0) :=
    Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun t : ℕ => (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hshift := (Real.tendsto_logb_nat_add_one_sub_logb (b := 2)).mul hinv
  have hshifted : Tendsto (fun t : ℕ => Real.logb 2 ((t : ℝ) + 1) / t) atTop (𝓝 0) := by
    convert hshift.add hlog using 1
    · ext t
      ring
    · norm_num
  convert ((hshifted.const_mul (v : ℝ)).add hinv).const_mul (2 * (D : ℝ)) using 1
  · ext t
    ring
  · simp

/-- Inequality (3.1) pays for the data cables and all selector cables at
every sufficiently large tensor power, for any number of terms up to the
polynomial-times-exponential expansion bound. -/
theorem eventually_selector_strict_saving (D m L v : ℕ) (w : ℝ) (hL : 0 < L)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∀ᶠ t : ℕ in atTop, ∀ A ≤ (t + 1) ^ v * L ^ t,
      (t : ℝ) * w + 2 * D * (Nat.clog 2 A : ℝ) < t * (2 * D * m) := by
  have hgap : 0 < 2 * (D : ℝ) * m - (w + 2 * D * Real.logb 2 L) := sub_pos.mpr hsave
  filter_upwards [(selectorOverhead_tendsto D v).eventually_lt_const hgap,
    eventually_gt_atTop (0 : ℕ)] with t hbudget ht
  intro A hA
  have hwidth : (Nat.clog 2 A : ℝ) ≤
      v * Real.logb 2 (t + 1) + t * Real.logb 2 L + 1 := by
    apply le_trans _ (selectorWidth_le t v L hL)
    exact_mod_cast Nat.clog_mono_right 2 hA
  have hdata := mul_le_mul_of_nonneg_left hwidth (by positivity : 0 ≤ 2 * (D : ℝ))
  have hbudget' := (div_lt_iff₀ (Nat.cast_pos.mpr ht : 0 < (t : ℝ))).mp hbudget
  linarith only [hdata, hbudget']

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingShortening.lean
section

/-!
# Turning a border identity into an exact network identity

The interpolation terms in Lemma 3.3 are disjoint unions of genuine networks.
A scalar is inserted at one local tensor. All external terminals retain their
positions, and the strict length comparison includes the cost of broadcasting
one copy of the integral selector to each terminal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped BigOperators Classical
variable {D : ℕ} {P : Type} [Fintype P] [Nonempty P] {bits : P → ℕ} {K : Type*} [Field K]

/-- An exact sum of placed networks on the separate slots of a power of a tensor. -/
structure PowerNetworks (f : Ports bits → K) (place : P → EuclideanSpace ℝ (Fin D))
    (t : ℕ) where
  /-- Number of exact summands. -/
  count : ℕ
  /-- Topology, placement and widths of each summand. -/
  net : Fin count → Network D (Fin t × P) (fun ip => bits ip.2)
  /-- Field-valued local tables, including the interpolation scalars. -/
  table : ∀ a, (net a).Tables K
  placed : ∀ a, (net a).PlacedAt (fun ip => place ip.2)
  exact_sum : ∀ x : Ports (fun ip : Fin t × P => bits ip.2),
    (∏ i, f (fun p => x (i,p))) = ∑ a, (net a).value (table a) x

/-- The tensor-power expansion for fixed placed shapes can be implemented by
actual local networks. Every summand uses at most `t * w` wire length. -/
theorem network_power_interpolation {α : Type*} {L t : ℕ} (ht : 0 < t)
    (N : Fin L → Network D P bits) (T : ∀ _ : α, ∀ i, (N i).Tables K)
    {f : Ports bits → K} {place : P → EuclideanSpace ℝ (Fin D)} {w : ℝ}
    (hf : f ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt place) (hw : ∀ i, (N i).cost ≤ w) :
    ∃ e : PowerNetworks f place t, e.count ≤ (t+1) ^ Fintype.card (Ports bits) * L ^ t ∧
      ∀ a, (e.net a).cost ≤ t * w := by
  classical
  let term (z : α) (i : Fin L) := (N i).value (T z i)
  obtain ⟨b, hb, par, c, he⟩ := interpolate_network_sums term hf t
  let W := Fin b × (Fin t → Fin L)
  let idx := (Fintype.equivFin W).symm
  let net (a : W) := Network.parallel (fun j : Fin t => N (a.2 j))
  let T' (a : W) := Network.parallelTables (fun j : Fin t => N (a.2 j))
    (fun j => T (par a.1) (a.2 j))
  let first (a : W) : (net a).Site :=
    (net a).attach (⟨0, ht⟩, Classical.choice ‹Nonempty P›)
  let table (a : W) := (net a).scaleTable (first a) (c a.1) (T' a)
  have hterm (a : W) (x : Ports (fun ip : Fin t × P => bits ip.2)) :
      (net a).value (table a) x = c a.1 * ∏ j, term (par a.1) (a.2 j) (fun p => x (j,p)) := by
    rw [Network.value_scaleTable, Network.parallel_value]
  let e : PowerNetworks f place t := {
    count := Fintype.card W
    net := net ∘ idx
    table := fun a => table (idx a)
    placed := fun a => Network.parallel_placedAt _ (fun j => hp ((idx a).2 j))
    exact_sum := fun x => by
      change _ = ∑ a, (net (idx a)).value (table (idx a)) x
      rw [idx.sum_comp (fun a => (net a).value (table a) x)]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      exact he (fun j p => x (j,p)) }
  refine ⟨e, ?_, ?_⟩
  · change Fintype.card W ≤ _
    simp only [W, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    exact Nat.mul_le_mul_right _ (hb.trans (powersCount_le_polynomial _ _ Fintype.card_pos))
  · intro a
    change (Network.parallel _).cost ≤ _
    rw [Network.parallel_cost]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t)))
      (fun j _ => hw ((idx a).2 j))

/-- If the per-copy budget (3.1) is strict, one positive power of the limiting
tensor has an exact sum whose genuine networks and rounded selector cost fit
strictly below the `2 * D * t * m` direct-wire length. -/
theorem network_power_strict_saving {α : Type*} {m L : ℕ} (hL : 0 < L)
    (N : Fin L → Network D P bits) (T : ∀ _ : α, ∀ i, (N i).Tables K)
    {f : Ports bits → K} {place : P → EuclideanSpace ℝ (Fin D)} {w : ℝ}
    (hf : f ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt place) (hw : ∀ i, (N i).cost ≤ w)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∃ t : ℕ, 0 < t ∧ ∃ e : PowerNetworks f place t,
      (∀ a, (e.net a).cost ≤ t * w) ∧
        (t : ℝ) * w + 2 * D * (Nat.clog 2 e.count : ℝ) < t * (2 * D * m) := by
  classical
  obtain ⟨t, ht, hbudget⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (eventually_selector_strict_saving D m L (Fintype.card (Ports bits)) w hL hsave)).exists
  obtain ⟨e, hc, he⟩ := network_power_interpolation ht N T hf hp hw
  exact ⟨t, ht, e, he, hbudget e.count hc⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingBudget.lean
section

/-!
# Balanced cuts and the selector cost

In Section 4.4 the first crossing tensor has (D) terminal indices and (p)
bridge indices. A balanced cut splits these into two groups. Once (D ≥ 441),
the bound (p ≤ 1.05 √D) ensures that one group can pay for its bridge wires
after the junction moves. The final estimate also pays for broadcasting the
choice of a summand to all (2D) terminals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

private theorem bridge_le_twentieth {D p : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) : (p : ℝ) ≤ D / 20 := by
  have h : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hD)
  nlinarith only [hp, mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (D : ℝ)),
    Real.mul_self_sqrt (Nat.cast_nonneg D)]

/-- Both groups in a balanced cut contain between thirty and seventy percent of the terminals. -/
theorem balanced_terminal_range {D p s b : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) (hb : b ≤ p)
    (hlo : D + p ≤ 3 * (s + b)) (hhi : 3 * (s + b) ≤ 2 * (D + p)) :
    3 / 10 * (D : ℝ) ≤ s ∧ (s : ℝ) ≤ 7 / 10 * D := by
  have hlo' : (D : ℝ) + p ≤ 3 * (s + (b : ℝ)) := by exact_mod_cast hlo
  have hhi' : 3 * ((s : ℝ) + b) ≤ 2 * ((D : ℝ) + p) := by exact_mod_cast hhi
  have hb' : (b : ℝ) ≤ p := by exact_mod_cast hb
  have h := bridge_le_twentieth hD hp
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem balanced_sqrt_sum {D s r : ℝ} (hD : 0 < D) (h : s + r = D)
    (hs : 3 / 10 * D ≤ s) (hr : 3 / 10 * D ≤ r) :
    13 / 10 * Real.sqrt D < Real.sqrt s + Real.sqrt r := by
  have hs₀ : 0 ≤ s := by linarith
  have hr₀ : 0 ≤ r := by linarith
  have hprod : 2 / 5 * D ≤ Real.sqrt s * Real.sqrt r := by
    rw [← Real.sqrt_mul hs₀]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hr),
      congrArg (D * ·) h, sq_nonneg D]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [hD, h, hprod, Real.sq_sqrt hD.le, Real.sq_sqrt hs₀, Real.sq_sqrt hr₀]

/-- Either a balanced group or its complement satisfies the displacement margin (4.4). -/
theorem balanced_cut_side {D p s b : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) (hs : s ≤ D) (hb : b ≤ p)
    (hlo : D + p ≤ 3 * (s + b)) (hhi : 3 * (s + b) ≤ 2 * (D + p)) :
    1 / 10 * Real.sqrt D ≤ Real.sqrt s - b ∨
      1 / 10 * Real.sqrt D ≤ Real.sqrt (D - s : ℕ) - (p - b : ℕ) := by
  obtain ⟨hlo', hhi'⟩ := balanced_terminal_range hD hp hb hlo hhi
  rw [Nat.cast_sub hs, Nat.cast_sub hb]
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have h := balanced_sqrt_sum hd (show (s : ℝ) + (D - s) = D by ring) hlo' (by linarith)
  by_cases hside : 1 / 10 * Real.sqrt D ≤ Real.sqrt s - b
  · exact Or.inl hside
  · right
    linarith [Real.sqrt_nonneg (D : ℝ)]

/-- Rounding the rank index in (4.3) to an integral bit width costs at most one bit. -/
theorem rankBits_le {R m D : ℕ} (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    (Nat.clog 2 R : ℝ) ≤ 3 / 100 * m * Real.sqrt D := by
  rcases R with _ | R
  · simp
    positivity
  have hpos : 0 < ((R + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hrank
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  rw [← Real.natCeil_logb_natCast]
  have hr : 0 ≤ Real.logb 2 ((R + 1 : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le R))
  have hc := Nat.ceil_lt_add_one hr
  linarith

/-- The term word broadcast in (3.1) costs less than the displacement saves. The
bound on the number of terms counts both the crossing choices and the balanced cuts. -/
theorem strict_selector_budget {m D p L : ℕ} {c₀ w : ℝ} (hm : 0 < m) (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D)
    (hc : 6 * c₀ ^ 2 < 1 / 500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m)
    (hL : L ≤ 2 ^ (D + (D + p))) (hLpos : 0 < L)
    (hw : w ≤ 2 * D * m - m / 500) :
    w + 2 * D * Real.logb 2 L < 2 * D * m := by
  have hpm : p ≤ D := by
    have h : (p : ℝ) ≤ D := by linarith [bridge_le_twentieth hD hp, Nat.cast_nonneg (α := ℝ) D]
    exact_mod_cast h
  have hpow : (L : ℝ) ≤ (2 : ℝ) ^ (3 * D) := by
    exact_mod_cast hL.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show D + (D + p) ≤ 3 * D by omega))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < L by exact_mod_cast hLpos) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D) hdir 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
  have hbudget := mul_lt_mul_of_pos_right hc (show (0 : ℝ) < m by exact_mod_cast hm)
  nlinarith only [hw, hbudget, hsq, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) D)]

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingLayout.lean
section

/-!
# A shortening layout for each balanced summand

The side containing the selected junction is a subset of the disjoint union of the
terminal and bridge indices. The wire length below counts both antipodes separately,
the crossing bridges incident to the moved junction, and the rank cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Terminal on the first side of a crossing with the prescribed orientation. Its
partner on the opposite side is the negative vector. -/
noncomputable def crossingTerminal (negative : Fin D → Bool) (i : Fin D) :
    EuclideanSpace ℝ (Fin D) :=
  if negative i then -EuclideanSpace.single i 1 else EuclideanSpace.single i 1

private theorem norm_crossingTerminal (negative : Fin D → Bool) (i : Fin D) :
    ‖crossingTerminal negative i‖ = 1 := by
  exact (orthonormal_signed_terminals (Function.Embedding.refl (Fin D)) negative).1 i

/-- Wire cost for a junction displaced to `z`. All other junctions are at the origin. -/
noncomputable def layoutCost (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (z : EuclideanSpace ℝ (Fin D)) (m rankWidth : ℝ) : ℝ :=
  m * ((∑ i, dist (-crossingTerminal negative i) 0) +
    (∑ i ∈ I.toLeftᶜ, dist (crossingTerminal negative i) 0) +
    ∑ i ∈ I.toLeft, dist (crossingTerminal negative i) z) +
    m * (∑ _ ∈ I.toRight, dist z 0) + rankWidth * dist z 0

private theorem layout_favorable_side (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (hD : 0 < D) {m rankWidth : ℝ} (hm : 0 ≤ m)
    (hgap : 1/10 * Real.sqrt D ≤ Real.sqrt I.toLeft.card - I.toRight.card)
    (hrank : rankWidth ≤ 3/100 * m * Real.sqrt D) :
    ∃ z : EuclideanSpace ℝ (Fin D), ‖z‖ ≤ 1 ∧ layoutCost negative I z m rankWidth ≤ 2 * D * m - m/500 := by
  let e := I.toLeft.orderIsoOfFin rfl
  let axis := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  let u (i : Fin I.toLeft.card) := crossingTerminal negative (axis i)
  have hu : Orthonormal ℝ u := orthonormal_signed_terminals axis (negative ∘ axis)
  have hsD : I.toLeft.card ≤ D := by simpa using I.toLeft.card_le_univ
  have hs : 0 < I.toLeft.card := by
    by_contra! hn
    rw [show I.toLeft.card = 0 by omega, Nat.cast_zero, Real.sqrt_zero] at hgap
    have : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    linarith [Nat.cast_nonneg (α := ℝ) I.toRight.card]
  let t : ℝ := 1 / (25 * Real.sqrt D)
  let z := t • junctionDirection u
  refine ⟨z, ?_, ?_⟩
  · have hd : 1 ≤ Real.sqrt D := by
      exact (Real.sqrt_one ▸ Real.sqrt_le_sqrt (show (1 : ℝ) ≤ D by exact_mod_cast hD))
    rw [show z = t • junctionDirection u from rfl, norm_smul, norm_junctionDirection u hu hs,
      Real.norm_eq_abs, abs_of_nonneg (by dsimp [t]; positivity), mul_one]
    exact (div_le_one (by positivity : 0 < 25 * Real.sqrt D)).mpr (by linarith)
  have hsave := displacedCost_le u hu hs hsD (b := I.toRight.card) hm (show Real.sqrt D / 10 ≤ _ by linarith) hrank
  have hsum : ∑ i ∈ I.toLeft, dist (crossingTerminal negative i) z = ∑ i, dist (u i) z := by
    rw [← Finset.sum_coe_sort]
    exact (e.toEquiv.sum_comp fun i ↦ dist (crossingTerminal negative i) z).symm
  have hc : ((I.toLeftᶜ.card : ℕ) : ℝ) = (D : ℝ) - I.toLeft.card := by
    simp [Finset.card_compl, Nat.cast_sub hsD]
  calc
    _ = displacedCost D u m I.toRight.card rankWidth t := by
      unfold layoutCost displacedCost
      rw [hsum]
      simp only [dist_zero_right, norm_neg, norm_crossingTerminal, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hc]
      change _ = (2 * D - I.toLeft.card) * m + m * (∑ i, dist (u i) z) + _ * ‖z‖
      ring
    _ ≤ _ := hsave

/-- For every balanced group cut in a crossing summand, one of the two groups can be
moved so that the complete layout saves `m/500` in wire length. Its rank cable
uses the integer number of bits needed to encode `R` possible states. -/
theorem balanced_layout_saving (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    {m R : ℕ} (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlo : D + p ≤ 3 * I.card) (hhi : 3 * I.card ≤ 2 * (D + p))
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    ∃ S : Finset (Fin D ⊕ Fin p), (S = I ∨ S = Iᶜ) ∧
      ∃ z : EuclideanSpace ℝ (Fin D), ‖z‖ ≤ 1 ∧ layoutCost negative S z m (Nat.clog 2 R) ≤
        2 * D * m - m/500 := by
  have hs : I.toLeft.card ≤ D := by simpa using I.toLeft.card_le_univ
  have hb : I.toRight.card ≤ p := by simpa using I.toRight.card_le_univ
  have hnum := balanced_cut_side hD hp hs hb
    (I.card_toLeft_add_card_toRight ▸ hlo) (I.card_toLeft_add_card_toRight ▸ hhi)
  have hwidth := rankBits_le hlarge hrank
  rcases hnum with h | h
  · exact ⟨I, Or.inl rfl, layout_favorable_side negative I (by omega) (Nat.cast_nonneg m) h hwidth⟩
  · have hl : Iᶜ.toLeft = I.toLeftᶜ := by ext i; simp
    have hr : Iᶜ.toRight = I.toRightᶜ := by ext i; simp
    rw [← show Iᶜ.toLeft.card = D - I.toLeft.card by simp [hl, Finset.card_compl],
      ← show Iᶜ.toRight.card = p - I.toRight.card by simp [hr, Finset.card_compl]] at h
    exact ⟨Iᶜ, Or.inr rfl, layout_favorable_side negative Iᶜ (by omega) (Nat.cast_nonneg m) h hwidth⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingJunctionSites.lean
section

/-!
# Three-junction networks for the balanced crossing terms

There is one external site at each signed coordinate vector. The two factors
on the first side have separate junctions; the opposite side is a third
junction. The rank cable joins the first two and the padded state bridges
join their respective factors to the opposite side.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Physical position of an antipodal external port. The second coordinate records its sign. -/
noncomputable def antipodalPosition (port : Fin D × Bool) : EuclideanSpace ℝ (Fin D) :=
  if port.2 then -EuclideanSpace.single port.1 1 else EuclideanSpace.single port.1 1

private theorem norm_antipodalPosition (port : Fin D × Bool) : ‖antipodalPosition port‖ = 1 := by
  cases port with | mk i sign => cases sign <;> simp [antipodalPosition]

/-- The first cut factor is identified by `true`, its complement by `false`.
`moveLeft` selects which of the two is placed at `z`. The opposite junction is at the origin. -/
noncomputable def junctionNetwork (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    Network D (Fin D × Bool) (fun _ ↦ m) where
  Site := (Fin D × Bool) ⊕ (Unit ⊕ Bool)
  Edge := (Fin D × Bool) ⊕ (Fin p ⊕ Unit)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src
    | .inl port => .inl port
    | .inr (.inl _) => .inr (.inl ())
    | .inr (.inr ()) => .inr (.inr true)
  dst
    | .inl (i,sign) => if sign = negative i then .inr (.inr (decide (.inl i ∈ I))) else .inr (.inl ())
    | .inr (.inl j) => .inr (.inr (decide (.inr j ∈ I)))
    | .inr (.inr ()) => .inr (.inr false)
  width
    | .inl _ => m
    | .inr (.inl _) => m
    | .inr (.inr ()) => Nat.clog 2 R
  attach port := .inl port
  position
    | .inl port => antipodalPosition port
    | .inr (.inl ()) => 0
    | .inr (.inr side) => if side = moveLeft then z else 0
  in_ball site := by
    rcases site with port | ⟨⟨⟩ | side⟩
    · exact (norm_antipodalPosition port).le
    · simp
    · change ‖if side = moveLeft then z else 0‖ ≤ 1
      split <;> simp_all

/-- Each external port remains at its prescribed signed coordinate, independent of the split and move. -/
theorem junctionNetwork_placedAt (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    (junctionNetwork m R negative I moveLeft z hz).PlacedAt antipodalPosition := fun _ ↦ rfl

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingIdentity.lean
section

/-!
# The antipodal identity supplied by border interpolation

All power slots are gathered at their original terminals into a single cable
of width `t*m`. The resulting exact finite identity already pays for a selector
sent to every terminal, as required before using the histogram wiring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators
variable {D m t : ℕ} {K : Type*} [Field K]

/-- Equality of the antipodal words in every coordinate direction. -/
def antipodalTensor (K : Type*) [Field K] (D m : ℕ)
    (x : Ports (fun _ : Fin D × Bool => m)) : K :=
  if ∀ i : Fin D, x (i, false) = x (i, true) then 1 else 0

/-- The bundled antipodal tensor is the product of the equality tests on all its slots. -/
theorem antipodalTensor_bundle (x : Ports (fun _ : Fin D × Bool => t * m)) :
    antipodalTensor K D (t*m) x =
      ∏ j : Fin t, antipodalTensor K D m (fun p => Network.portSlices x (j,p)) := by
  classical
  have hslice : (∀ i : Fin D, x (i, false) = x (i, true)) ↔
      ∀ (j : Fin t) (i : Fin D),
        Network.portSlices x (j, (i,false)) = Network.portSlices x (j, (i,true)) := by
    constructor
    · intro h j i
      funext k
      exact congrFun (h i) _
    · intro h i
      funext k
      obtain ⟨⟨j,l⟩, rfl⟩ := finProdFinEquiv.surjective k
      exact congrFun (h j i) l
  unfold antipodalTensor
  by_cases h : ∀ i : Fin D, x (i,false) = x (i,true)
  · simp [h, hslice.mp h]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp (mt hslice.mpr h)
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

/-- A one-copy antipodal identity with the rounded selector cost charged separately.
The cap is common to all terms, so every histogram has the same strict budget. -/
structure PaidIdentity (K : Type*) [Field K] (D m : ℕ) where
  /-- Exact summands, each encoded by a selector word of fixed width. -/
  count : ℕ
  /-- Actual finite cable layouts of the summands. -/
  net : Fin count → Network D (Fin D × Bool) (fun _ => m)
  /-- All field entries needed to realize the exact identity. -/
  table : ∀ a, (net a).Tables K
  placed : ∀ a, (net a).PlacedAt antipodalPosition
  identity : ∀ x, antipodalTensor K D m x = ∑ a, (net a).value (table a) x
  /-- Uniform wire-length cap for an individual exact term. -/
  cap : ℝ
  cost_le : ∀ a, (net a).cost ≤ cap
  strict : cap + 2 * D * (Nat.clog 2 count : ℝ) < 2 * D * m

/-- Lemma 3.3, including the exact rebundled identity and the full control cost:
a finite list of fixed network topologies approximating the antipodal tensor below
the strict budget yields a paid identity at some positive multiple of the width. -/
theorem paidIdentity_of_border {α : Type*} {L : ℕ} (hD : 0 < D) (hL : 0 < L)
    (N : Fin L → Network D (Fin D × Bool) (fun _ => m))
    (T : ∀ _ : α, ∀ i, (N i).Tables K) {w : ℝ}
    (hf : antipodalTensor K D m ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt antipodalPosition) (hw : ∀ i, (N i).cost ≤ w)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) := by
  classical
  let : NeZero D := ⟨Nat.ne_of_gt hD⟩
  obtain ⟨t, ht, e, hcost, hstrict⟩ := network_power_strict_saving hL N T hf hp hw hsave
  let base : Fin t := ⟨0, ht⟩
  refine ⟨t, ht, ⟨{
    count := e.count
    net := fun a => Network.rebundle (bits := fun _ : Fin D × Bool => m) (e.net a) base
    table := fun a => Network.rebundleTables (bits := fun _ : Fin D × Bool => m) (e.net a) base (e.table a)
    placed := fun a => Network.rebundle_placedAt (bits := fun _ : Fin D × Bool => m) (place := antipodalPosition) (e.net a) base (e.placed a)
    identity := ?_
    cap := t * w
    cost_le := ?_
    strict := ?_ }⟩⟩
  · intro x
    rw [antipodalTensor_bundle]
    simp_rw [Network.rebundle_value (bits := fun _ : Fin D × Bool => m)]
    exact e.exact_sum (Network.portSlices x)
  · intro a
    rw [Network.rebundle_cost (bits := fun _ : Fin D × Bool => m) (e.net a) base (e.placed a)]
    exact hcost a
  · push_cast
    linarith only [hstrict]

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingDescent.lean
section

/-!
# Scalar fields of a finite shortening identity

The local arrays of a fixed shortening use only finitely many constants.
The network identity is a finite collection of integral polynomial relations
in these entries. Thus it descends to their field of definition, and good
reductions of a number-field tuple preserve its original widths and sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open MvPolynomial
open scoped Classical BigOperators

variable {D m : ℕ} {K : Type*} [Field K]

/-- A local table address, comprising a term, a site, and the visible bit words. -/
abbrev Entry (e : PaidIdentity K D m) :=
  Σ a : Fin e.count, Σ v : (e.net a).Site,
    (∀ c : {c : (e.net a).Edge // (e.net a).src c = v ∨ (e.net a).dst c = v},
      Fin ((e.net a).width c.val) → Bool) ×
    (∀ _ : {p : Fin D × Bool // (e.net a).attach p = v}, Fin m → Bool)

/-- Look up the old field entry at a local address. -/
def entry (e : PaidIdentity K D m) (i : e.Entry) : K :=
  e.table i.1 i.2.1 i.2.2.1 i.2.2.2

/-- Substitute indeterminates for all local table entries. -/
private noncomputable def symbols (e : PaidIdentity K D m) (a : Fin e.count) :
    (e.net a).Tables (MvPolynomial e.Entry ℤ) :=
  fun v y x => X ⟨a, v, y, x⟩

private theorem eval_symbols (e : PaidIdentity K D m) {L : Type*} [Field L]
    (y : e.Entry → L) (a : Fin e.count) (x : Ports (fun _ : Fin D × Bool => m)) :
    eval₂Hom (Int.castRingHom L) y ((e.net a).value (e.symbols a) x) =
      (e.net a).value (fun v c p => y ⟨a, v, c, p⟩) x := by
  simp only [Network.value, Network.read, symbols, map_sum, map_prod, eval₂Hom_X']

/-- Any tuple preserving the integral relations of the table entries gives an
exact shortening with the same placements, widths and selector cost. -/
noncomputable def specialize {L : Type*} [Field L] (e : PaidIdentity K D m) (y : e.Entry → L)
    (h : ∀ q : MvPolynomial e.Entry ℤ,
      eval₂Hom (Int.castRingHom K) e.entry q = 0 → eval₂Hom (Int.castRingHom L) y q = 0) :
    PaidIdentity L D m where
  count := e.count
  net := e.net
  table a v c p := y ⟨a, v, c, p⟩
  placed := e.placed
  cap := e.cap
  cost_le := e.cost_le
  strict := e.strict
  identity x := by
    let b : ℤ := if ∀ i : Fin D, x (i, false) = x (i, true) then 1 else 0
    have hbK : (Int.castRingHom K) b = antipodalTensor K D m x := by
      simp [b, antipodalTensor, apply_ite]
    have hbL : (Int.castRingHom L) b = antipodalTensor L D m x := by
      simp [b, antipodalTensor, apply_ite]
    let q := C b - ∑ a, (e.net a).value (e.symbols a) x
    have hq : eval₂Hom (Int.castRingHom K) e.entry q = 0 := by
      rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbK]
      simp_rw [e.eval_symbols]
      exact sub_eq_zero.mpr (e.identity x)
    have hr := h q hq
    rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbL] at hr
    simp_rw [e.eval_symbols] at hr
    exact sub_eq_zero.mp hr

/-- The field generated over the chosen base by the finitely many table entries. -/
noncomputable def entryField (k : Type*) [Field k] [Algebra k K] (e : PaidIdentity K D m) :
    IntermediateField k K := IntermediateField.adjoin k (Set.range e.entry)

/-- For an algebraic extension, the field of the local tables has finite degree. -/
theorem finite_entryField (k : Type*) [Field k] [Algebra k K] [Algebra.IsAlgebraic k K]
    (e : PaidIdentity K D m) : FiniteDimensional k (e.entryField k) :=
  IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral (R := k) z)

/-- The exact finite identity is already defined over its field of entries. -/
noncomputable def descend (k : Type*) [Field k] [Algebra k K] (e : PaidIdentity K D m) :
    PaidIdentity (e.entryField k) D m := by
  let y (i : e.Entry) : e.entryField k :=
    ⟨e.entry i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  refine e.specialize y fun q hq => ?_
  apply Subtype.val_injective
  let f := (e.entryField k).subtype
  change f (eval₂Hom (Int.castRingHom _) y q) = f 0
  rw [map_zero, map_eval₂Hom]
  exact hq

/-- In positive characteristic all the shortening entries lie in one finite field. -/
theorem finiteField_identity (k : Type*) [Field k] [Finite k] [Algebra k K]
    [Algebra.IsAlgebraic k K] (e : PaidIdentity K D m) :
    Finite (e.entryField k) ∧ Nonempty (PaidIdentity (e.entryField k) D m) := by
  let := e.finite_entryField k
  exact ⟨Module.finite_of_finite k, ⟨e.descend k⟩⟩

universe u

/-- For a fixed characteristic-zero shortening, all but finitely many rational
primes admit an exact shortening on the same terminal dimensions over a finite
field whose degree is bounded independently of the prime. -/
theorem goodReduction {K : Type u} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (e : PaidIdentity K D m) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ B : ℕ, ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E),
        Nat.card E ≤ p ^ B ∧ Nonempty (PaidIdentity E D m) := by
  let F := e.entryField ℚ
  let : FiniteDimensional ℚ F := e.finite_entryField ℚ
  let : NumberField F := {}
  let f := e.descend ℚ
  obtain ⟨d, hd, hr⟩ := Specialization.exists_good_reduction F f.entry ∅ (by simp)
  refine ⟨d, hd, Module.finrank ℚ F, ?_⟩
  intro p hp hpd
  obtain ⟨E, _, _, _, y, hcard, hrel, _⟩ := hr p hp hpd
  exact ⟨E, inferInstance, inferInstance, inferInstance, hcard, ⟨f.specialize y hrel⟩⟩

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingProfiles.lean
section

/-!
# The shortening rule at every multiplicity

The single finite identity in Lemma 3.3 generates every profile required in
Definition 3.1. All histograms share the same positive saving fraction. The
underlying site and cable sets are independent of the number of copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open scoped BigOperators
variable {D m : ℕ} {K : Type*} [Field K]

private theorem terminal_ball (port : Fin D × Bool) : ‖antipodalPosition port‖ ≤ 1 := by
  rcases port with ⟨i,b⟩
  cases b <;> simp [antipodalPosition]

/-- The concrete profile wiring rule of a paid identity. The topology has
one selector spoke per physical terminal, independent of the multiplicity. -/
noncomputable def profile (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    Network D (Fin D × Bool) (fun _ => j * m) :=
  Profile.network e.net antipodalPosition terminal_ball j p

/-- Local selector, routing, and original one-copy tables of the profile. -/
noncomputable def profileTables (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) : (e.profile j p).Tables K :=
  Profile.tables e.net antipodalPosition terminal_ball j p first e.table

/-- Every profile is a network on the same physical antipodal terminals. -/
theorem profile_placedAt (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).PlacedAt antipodalPosition := Profile.network_placedAt e.net antipodalPosition terminal_ball j p

/-- Only the widths vary across histograms and multiplicities. -/
theorem profile_shape (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).Site = (Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site) ∧
    (e.profile j p).Edge = ((Fin D × Bool) ⊕ (Fin e.count × (Fin D × Bool)) ⊕ Σ a, (e.net a).Edge) :=
  ⟨rfl, rfl⟩

/-- Each profile realizes the sum over all ordered words with that histogram. -/
theorem profile_value (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (e.profile j p).value (e.profileTables j p first) x =
      ∑ word : Fin j → Fin e.count with Profile.histogram word = p,
        ∏ i, (e.net (word i)).value (e.table (word i)) (Profile.externalBlock x i) :=
  Profile.network_value e.net antipodalPosition terminal_ball p first e.table x

/-- Summing the profile contractions gives exactly the widened antipodal tensor. -/
theorem profile_sum (e : PaidIdentity K D m) (j : ℕ) (first : Fin D × Bool)
    (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (∑ p ∈ Finset.univ.image (@Profile.histogram e.count j),
      (e.profile j p).value (e.profileTables j p first) x) = antipodalTensor K D (j*m) x := by
  classical
  simp_rw [e.profile_value]
  rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi)]
  rw [antipodalTensor_bundle]
  simp_rw [e.identity, Fintype.prod_sum]
  rfl

/-- Definition 3.1's strict saving fraction is fixed before selecting either the
number of copies or a histogram. All selector and feeder cables are counted. -/
theorem profile_uniform_saving (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ j (p : Fin e.count → ℕ), (∑ a, p a) = j →
      (e.profile j p).cost ≤ (1-ν) * (2*D*m*j) := by
  have hd : 0 < 2*(D:ℝ)*m := by positivity
  let ν := 1 - (e.cap + 2*D*(Nat.clog 2 e.count : ℝ)) / (2*D*m)
  refine ⟨ν, sub_pos.mpr ((div_lt_one hd).mpr e.strict), ?_⟩
  intro j p hp
  have h := Profile.network_cost_le e.net antipodalPosition terminal_ball e.placed j p hp e.cap e.cost_le
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat] at h
  calc
    _ ≤ j * (e.cap + (D:ℝ) * 2 * Nat.clog 2 e.count) := h
    _ = _ := by dsimp [ν]; field_simp; ring

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingGadgetReduction.lean
section

/-!
# Joint reduction of the shortening and auxiliary gadget tables

The diagonal uses one residue field for both the shortening and the cube
identities. A single tuple of their local entries ensures that every
integral relation involving any of those entries is preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open MvPolynomial
open scoped Classical
variable {D m : ℕ} {K : Type*} [Field K] {ι : Type} [Fintype ι]

/-- Transport the shortening when it occupies a block of a larger tuple whose
integral relations survive specialization. -/
noncomputable def specializeWith {L : Type*} [Field L] (e : PaidIdentity K D m)
    (aux : ι → K) (y : e.Entry ⊕ ι → L)
    (h : ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
      eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
      eval₂Hom (Int.castRingHom L) y q = 0) : PaidIdentity L D m := by
  apply e.specialize (y ∘ Sum.inl)
  intro q hq
  have haux := h (rename (Sum.inl : e.Entry → e.Entry ⊕ ι) q)
  simpa [eval₂Hom_rename, Function.comp_def, hq] using haux

/-- For a fixed prime characteristic all fixed auxiliary constants and the
actual shortening are realized together over a single finite field. -/
theorem finiteFieldWith (e : PaidIdentity K D m) (aux : ι → K)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : e.Entry ⊕ ι → E),
      Nonempty (PaidIdentity E D m) ∧ ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
        eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
          eval₂Hom (Int.castRingHom E) y q = 0 := by
  obtain ⟨E, _, _, _, y, hy, _⟩ := Specialization.exists_finiteField_realization K p (Fact.out : p.Prime)
    (Sum.elim e.entry aux) ∅ (by simp)
  exact ⟨E, inferInstance, inferInstance, inferInstance, y, ⟨e.specializeWith aux y hy⟩, hy⟩

/-- Outside a single finite set of rational primes, the shortening and all
fixed auxiliary gadgets admit a common good reduction of bounded extension degree. -/
theorem goodReductionWith [CharZero K] (e : PaidIdentity K D m) (aux : ι → K) :
    ∃ (d : ℤ) (B : ℕ), d ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d →
      ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : e.Entry ⊕ ι → E),
        Nat.card E ≤ p ^ B ∧ Nonempty (PaidIdentity E D m) ∧
          ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
            eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
              eval₂Hom (Int.castRingHom E) y q = 0 := by
  obtain ⟨d, B, hd, h⟩ := Specialization.exists_fixed_constants_reduction K (Sum.elim e.entry aux)
    ∅ (by simp)
  refine ⟨d, B, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, _, _, _, y, hcard, hy, _⟩ := h p hp hpd
  exact ⟨E, inferInstance, inferInstance, inferInstance, y, hcard, ⟨e.specializeWith aux y hy⟩, hy⟩

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingJunctionCost.lean
section

/-!
# Cost of a realized crossing network

The layout sum of Section 4.4 agrees with the edge-by-edge cost of the
network that implements its two cut factors and the opposite side tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

private noncomputable def edgeCost {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (e : N.Edge) : ℝ :=
  N.width e * dist (N.position (N.src e)) (N.position (N.dst e))

private theorem antipode_costs (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) (i : Fin D) :
    (∑ sign : Bool, edgeCost (junctionNetwork m R negative I moveLeft z hz) (.inl (i,sign))) =
      m * (dist (-crossingTerminal negative i) 0 +
        if i ∈ (if moveLeft then I else Iᶜ).toLeft then dist (crossingTerminal negative i) z
        else dist (crossingTerminal negative i) 0) := by
  rw [Fintype.sum_bool]
  by_cases hi : Sum.inl i ∈ I <;> cases hn : negative i <;> cases moveLeft <;>
    simp [edgeCost, junctionNetwork, antipodalPosition, crossingTerminal, hi, hn] <;> ring

private theorem bridge_cost (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) (j : Fin p) :
    edgeCost (junctionNetwork m R negative I moveLeft z hz) (.inr (.inl j)) =
      if j ∈ (if moveLeft then I else Iᶜ).toRight then m * dist z 0 else 0 := by
  by_cases hj : Sum.inr j ∈ I <;> cases moveLeft <;>
    simp [edgeCost, junctionNetwork, hj, dist_comm]

private theorem split_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f g : ι → ℝ) :
    (∑ i, if i ∈ S then f i else g i) = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, g i := by
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sdiff_eq_filter]
  rfl

/-- The three-junction network charges exactly the physical layout cost, including
all rank bits, for either direction of displacement. -/
theorem junctionNetwork_cost (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    (junctionNetwork m R negative I moveLeft z hz).cost =
      layoutCost negative (if moveLeft then I else Iᶜ) z m (Nat.clog 2 R) := by
  let N := junctionNetwork m R negative I moveLeft z hz
  let S := if moveLeft then I else Iᶜ
  let f (e : (Fin D × Bool) ⊕ (Fin p ⊕ Unit)) := edgeCost N e
  change (∑ e, f e) = layoutCost negative S z _ _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique (f := fun a : Unit ↦ f (.inr (.inr a)))]
  simp_rw [show ∀ i, (∑ sign : Bool, f (.inl (i,sign))) = _ from
    antipode_costs m R negative I moveLeft z hz]
  simp_rw [show ∀ j, f (.inr (.inl j)) = _ from bridge_cost m R negative I moveLeft z hz]
  have hr : f (.inr (.inr ())) = Nat.clog 2 R * dist z 0 := by
    cases moveLeft <;> simp [f, edgeCost, N, junctionNetwork, dist_comm]
  rw [hr, ← Finset.mul_sum, Finset.sum_add_distrib, split_sum, Finset.sum_ite_mem, Finset.univ_inter]
  unfold layoutCost
  simp only [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  dsimp only [S]
  ring

/-- A balanced cut yields a concrete network with the prescribed antipodal ports
and cost at most `2Dm − 0.002m`. The original cut stays fixed and only its moved
factor changes. -/
theorem exists_junctionNetwork_saving (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    {m R : ℕ} (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlo : D + p ≤ 3 * I.card) (hhi : 3 * I.card ≤ 2 * (D + p))
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    ∃ (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1),
      (junctionNetwork m R negative I moveLeft z hz).cost ≤ 2 * D * m - m/500 := by
  obtain ⟨S, hs, z, hz, hcost⟩ := balanced_layout_saving negative I hD hp hlo hhi hlarge hrank
  rcases hs with rfl | rfl
  · exact ⟨true, z, hz, (junctionNetwork_cost m R negative S true z hz).le.trans hcost⟩
  · exact ⟨false, z, hz, (junctionNetwork_cost m R negative I false z hz).le.trans hcost⟩

end Crossing

end BorderVNP
end Computability
end OAI

end
