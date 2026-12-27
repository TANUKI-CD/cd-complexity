-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.QuantumFactoring.BitStackListMapWith
import OAI.Computability.QuantumFactoring.BitStackIncrement
import OAI.Computability.BorderVNP.CellTypedRecordSize
import OAI.Computability.QuantumFactoring.NativeAIGModel
import OAI.Computability.BorderVNP.CellProfileWeaken
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import Mathlib.Data.List.DropRight
import OAI.Computability.BorderVNP.PackedCellAddressRead

-- OAI/Computability/BorderVNP/CellEmitRange.lean
section

/-! # Native iteration for concatenating compact descriptor fragments

The counter for tabulation is unary, so no loop here requests a number of visits
exponential in a binary input length. Each visit sees the original environment
and its actual binary index. The output concatenates the separately generated
binary fragments in the given order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Tabulate a word-valued function at all smaller indices and concatenate the results. -/
noncomputable def flatRange {n : α → ℕ} {f : α → ℕ → List Bool}
    (hn : Procedure ea unaryCode n) (hf : Procedure (prodCode ea Nat.bits) id (fun x => f x.1 x.2)) :
    Procedure ea id (fun x => (List.range (n x)).flatMap (f x)) := by
  let i := Procedure.first unaryCode ea
  let env := Procedure.second unaryCode ea
  let step := hf.comp (env.pair (Procedure.unaryToBits.comp i))
  let items := (Procedure.tabulate (f := f) [] step).comp (hn.pair (Procedure.identity ea))
  exact (Procedure.listJoinWords.comp items).congrFun (fun _ => List.flatMap_def.symm)

/-- Generate a word for each entry of a named data list, then concatenate. -/
noncomputable def flatMapList (b : β) {items : α → List β} {f : α → β → List Bool}
    (hl : Procedure ea (listCode eb) items)
    (hf : Procedure (prodCode ea eb) id (fun x => f x.1 x.2)) :
    Procedure ea id (fun x => (items x).flatMap (f x)) := by
  let q := (Procedure.listMapWith b [] hf).comp ((Procedure.identity ea).pair hl)
  exact (Procedure.listJoinWords.comp q).congrFun (fun _ => List.flatMap_def.symm)

/-- Use each entry's zero-based binary index together with the original list data. -/
noncomputable def flatMapIdxList (b : β) {items : α → List β} {f : α → ℕ → β → List Bool}
    (hl : Procedure ea (listCode eb) items)
    (hf : Procedure (prodCode ea (prodCode Nat.bits eb)) id (fun x => f x.1 x.2.1 x.2.2)) :
    Procedure ea id (fun x => ((items x).mapIdx (f x)).flatten) :=
  Procedure.listJoinWords.comp ((Procedure.listMapIdxWith b [] hf).comp ((Procedure.identity ea).pair hl))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellProfileEmitFields.lean
section

/-! # Decoding the typed payload of a profile record

The transport contains a binary selector width. Every crossing profile's selector
has width at most the length of its histogram. A finite procedure can therefore
recover a unary iteration bound from the histogram and clip the binary field to it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.ProfileData

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

/-- Typed payload of the fourth public record constructor. -/
abbrev Data := ℕ × Port × ℕ × List ℕ × List Route

/-- Native product/list encoding after the profile tags have been consumed. -/
def code : Data → List Bool :=
  prodCode Nat.bits (prodCode Typed.port (prodCode Nat.bits (prodCode Typed.naturals (listCode Typed.route))))

/-- Physical wire-port triple, read from its existing encoding. -/
noncomputable def portFields : Procedure Typed.port (prodCode Nat.bits (prodCode Nat.bits Nat.bits)) Typed.portFields :=
  (Procedure.identity _).precompose Typed.portFields

/-- Route identifier, width, and the two physical ports. -/
noncomputable def routeFields : Procedure Typed.route (prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port)))
    Typed.routeFields := (Procedure.identity _).precompose Typed.routeFields

variable {α : Type} {ea : α → List Bool} {d : α → Data}

/-- Number of original copies in the reported profile. -/
noncomputable def copies (p : Procedure ea code d) : Procedure ea Nat.bits (fun x => (d x).1) :=
  (Procedure.first ..).comp p

/-- Selector port. -/
noncomputable def selector (p : Procedure ea code d) : Procedure ea Typed.port (fun x => (d x).2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp p)

/-- Number of selector lanes, represented in binary. -/
noncomputable def width (p : Procedure ea code d) : Procedure ea Nat.bits (fun x => (d x).2.2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p))

/-- List of announced multiplicities in term order. -/
noncomputable def histogram (p : Procedure ea code d) : Procedure ea Typed.naturals (fun x => (d x).2.2.2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p)))

/-- Ordered physical route records. -/
noncomputable def routes (p : Procedure ea code d) : Procedure ea (listCode Typed.route) (fun x => (d x).2.2.2.2) :=
  (Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p)))

/-- Recover a unary term count from the explicit histogram. -/
noncomputable def terms (p : Procedure ea code d) : Procedure ea unaryCode (fun x => (d x).2.2.2.1.length) :=
  (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp (histogram p)

/-- Obtain the unary selector width bounded by the number of terms. -/
noncomputable def clippedWidth (p : Procedure ea code d) :
    Procedure ea unaryCode (fun x => min (d x).2.2.2.1.length (d x).2.2.1) :=
  Procedure.clippedUnary.comp ((terms p).pair (width p))

/-- For the binary width of the actual crossing profiles, clipping gives the original width. -/
theorem crossing_width (A : ℕ) : min A (Nat.clog 2 A) = Nat.clog 2 A :=
  min_eq_right (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le : A ≤ 2^A))

end CellSparse.Packet.Emit.ProfileData

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellProfileEmitAddress.lean
section

/-! # Native descriptors for physical profile ports and scratch rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Encode one port's affine address from the three supplied binary fields. -/
noncomputable def portAddr {p : α → Port} {i k : α → NatExpr}
    (hp : Procedure ea Typed.port p) (hi : Address ea i) (hk : Address ea k) :
    Address ea (fun x => (p x).expr (i x) (k x)) := by
  let z := ProfileData.portFields.comp hp
  let b := (Procedure.first ..).comp z
  let strides := (Procedure.second ..).comp z
  let c := (Procedure.first ..).comp strides
  let l := (Procedure.second ..).comp strides
  exact addAddr (addAddr (litAddr b) (mulAddr hi (litAddr c))) (mulAddr hk (litAddr l))

/-- Prefix the affine port address by the number of locally allocated private flags. -/
noncomputable def shiftedPortAddr {off : α → ℕ} {p : α → Port} {i k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hp : Procedure ea Typed.port p) (hi : Address ea i) (hk : Address ea k) :
    Address ea (fun x => Profile.portExpr (off x) (p x) (i x) (k x)) :=
  addAddr (litAddr ho) (portAddr hp hi hk)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellFactorEmitFields.lean
section

/-! # Typed factor fields for the one-copy private table printer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.FactorData

open ExactQuantumFactoring.BitStackProgram

private abbrev B := prodCode Typed.naturals Typed.booleans
private abbrev N := prodCode Typed.naturals Typed.naturals
private abbrev U := prodCode Nat.bits Typed.port

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → Factor}

/-- Four real binary-tag branches retrieve a payload field or return its caller-supplied
default. The computational branch is selected by the typed factor's actual constructor. -/
noncomputable def fold {ba bb : List ℕ × List Bool → β} {bc : List ℕ × List ℕ → β} {bd : ℕ × Port → β}
    (p : Procedure ea Typed.factor f)
    (a : Procedure B eb ba) (b : Procedure B eb bb) (c : Procedure N eb bc) (d : Procedure U eb bd) :
    Procedure ea eb (fun x => Sum.elim ba (Sum.elim bb (Sum.elim bc bd)) (Typed.factorFields (f x))) := by
  let z := (Procedure.casesSum a (Procedure.casesSum b (Procedure.casesSum c d))).precompose Typed.factorFields
  exact z.comp p

/-- Evaluate a truth table on the four constructor tags. -/
def tag (a b c d : Bool) : Factor → Bool
  | .truth .. => a
  | .sign .. => b
  | .gadget .. => c
  | .unary .. => d

/-- Compile a constructor-tag predicate. -/
noncomputable def tagP (a b c d : Bool) (p : Procedure ea Typed.factor f) :
    Procedure ea Procedure.boolCode (fun x => tag a b c d (f x)) :=
  (fold p (Procedure.constant B Procedure.boolCode a) (Procedure.constant B Procedure.boolCode b) (Procedure.constant N Procedure.boolCode c)
    (Procedure.constant U Procedure.boolCode d)).congrFun (fun x => by cases f x <;> rfl)

/-- Wire numbers in a one-copy truth, sign, or gadget table. -/
def wires : Factor → List ℕ
  | .truth ws _ | .sign ws _ | .gadget ws _ => ws
  | .unary .. => []

/-- Retrieve the literal list of wire offsets from the selected constructor. -/
noncomputable def wiresP (p : Procedure ea Typed.factor f) :
    Procedure ea Typed.naturals (fun x => wires (f x)) :=
  (fold p (Procedure.first ..) (Procedure.first ..) (Procedure.first ..) (Procedure.constant U Typed.naturals []))
    |>.congrFun (fun x => by cases f x <;> rfl)

/-- The Boolean rows of a truth or sign table. -/
def boolRows : Factor → List Bool
  | .truth _ bs | .sign _ bs => bs
  | _ => []

/-- Retrieve the Boolean table without converting any row to a field element. -/
noncomputable def boolRowsP (p : Procedure ea Typed.factor f) :
    Procedure ea Typed.booleans (fun x => boolRows (f x)) :=
  (fold p (Procedure.second ..) (Procedure.second ..) (Procedure.constant N Typed.booleans [])
    (Procedure.constant U Typed.booleans [])).congrFun (fun x => by cases f x <;> rfl)

/-- Natural-number identifiers of a gadget table. -/
def ids : Factor → List ℕ
  | .gadget _ is => is
  | _ => []

/-- Retrieve all gadget position identifiers in table order. -/
noncomputable def idsP (p : Procedure ea Typed.factor f) : Procedure ea Typed.naturals (fun x => ids (f x)) :=
  (fold p (Procedure.constant B Typed.naturals []) (Procedure.constant B Typed.naturals [])
    (Procedure.second ..) (Procedure.constant U Typed.naturals [])).congrFun (fun x => by cases f x <;> rfl)

/-- The unary wire offset and reported use-bit port. -/
def unaryFields : Factor → ℕ × Port
  | .unary n p => (n,p)
  | _ => (0,⟨0,0,0⟩)

/-- Retrieve the two fields of the unary-use constructor. -/
noncomputable def unaryP (p : Procedure ea Typed.factor f) : Procedure ea U (fun x => unaryFields (f x)) :=
  (fold p (Procedure.constant B U (0,⟨0,0,0⟩)) (Procedure.constant B U (0,⟨0,0,0⟩))
    (Procedure.constant N U (0,⟨0,0,0⟩)) (Procedure.identity U)).congrFun (fun x => by cases f x <;> rfl)

/-- Physically recompute a shifted literal port base and preserve its two encoded strides. -/
noncomputable def shiftPort {aux : α → ℕ} {p : α → Port}
    (ha : Procedure ea Nat.bits aux) (hp : Procedure ea Typed.port p) :
    Procedure ea Typed.port (fun x => (p x).shift (aux x)) := by
  let v := ProfileData.portFields.comp hp
  let first := (Procedure.first ..).comp v
  let rest := (Procedure.second ..).comp v
  exact ((Procedure.binaryAdd.comp (ha.pair first)).pair rest).result (fun _ => rfl)

end CellSparse.Packet.Emit.FactorData

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitLists.lean
section

/-! # Concatenating static record bodies into a compact command sequence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

/-- Serialized sequences concatenate their component streams, including the empty sequence. -/
theorem serialized_sequence_list (d : ℕ) (l : List Stmt) :
    serialized d (sequence l) = l.flatMap (serialized d) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.flatMap_cons,sequence,List.foldr_cons,serialized,wire,records_append] using
      congrArg (serialized d x ++ ·) ih

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Visit each metadata record and emit the corresponding stored command tree. -/
noncomputable def sequenceMap (b : β) {l : α → List β} {f : α → β → Stmt}
    (hl : Procedure ea (listCode eb) l) (hf : Statement (prodCode ea eb) (fun z => f z.1 z.2)) :
    Statement ea (fun x => sequence ((l x).map (f x))) :=
  (flatMapList (f := fun a i => serialized 8 (f a i)) b hl hf).congrFun (fun x => by rw [serialized_sequence_list,List.flatMap_def,List.flatMap_def,List.map_map]; rfl)

/-- Emit a command body for each explicitly stored row together with its zero-based index. -/
noncomputable def sequenceMapIdx (b : β) {l : α → List β} {f : α → ℕ → β → Stmt}
    (hl : Procedure ea (listCode eb) l)
    (hf : Statement (prodCode ea (prodCode Nat.bits eb)) (fun z => f z.1 z.2.1 z.2.2)) :
    Statement ea (fun x => sequence ((l x).zipIdx.map fun z => f x z.2 z.1)) :=
  (flatMapIdxList (f := fun a i b => serialized 8 (f a i b)) b hl hf).congrFun (fun x => by
    rw [serialized_sequence_list,List.mapIdx_eq_zipIdx_map,List.flatMap_def,List.map_map]
    rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellProfileTermEmit.lean
section

/-! # Uniform cell descriptor procedures for Boolean folds

The list count is supplied in unary. Each visit supplies its binary index and the
number of live temporary stack entries to the child emitter. The output is the
framed generator input, including the NAND and temporary-read fragments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

variable {α : Type} {ea : α → List Bool} {n : α → ℕ} {t : α → ℕ → Term}

/-- Form the indexed child input together with its live temporary-stack depth. -/
noncomputable def foldInput (ea : α → List Bool) :
    Procedure (prodCode (prodCode ea Nat.bits) Nat.bits) (prodCode (prodCode ea Nat.bits) Nat.bits)
      (fun x => ((x.1.1,x.2),x.1.2+x.2)) := by
  let env := Procedure.first (prodCode ea Nat.bits) Nat.bits
  let i := Procedure.second (prodCode ea Nat.bits) Nat.bits
  let tmp := (Procedure.second ea Nat.bits).comp env
  exact (((Procedure.first ea Nat.bits).comp env).pair i).pair (Procedure.binaryAdd.comp (tmp.pair i))

/-- Emit the left operand and the command fragment that precedes the right operand. -/
noncomputable def foldBefore (disj : Bool)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Word (prodCode (prodCode ea Nat.bits) Nat.bits) (fun x =>
      serialized 8 ((t x.1.1 x.2).emit (x.1.2+x.2)) ++ TermFold.between 8 disj) :=
  wordAppend (ht.comp (foldInput ea)) (constWord (TermFold.between 8 disj))

/-- Count visits on the source input, dropping the temporary-stack depth. -/
noncomputable def foldVisits (hn : Procedure ea unaryCode n) :
    Procedure (prodCode ea Nat.bits) unaryCode (fun x => n x.1) :=
  hn.comp (Procedure.first ea Nat.bits)

/-- Emit the terminal bit at the center of the two passes. -/
noncomputable def foldMiddle {terminal : α → Bool} (hz : Procedure ea boolCode terminal) :
    Word (prodCode ea Nat.bits) (fun x => serialized 8 (.fixed (.literal (terminal x.1)))) :=
  (Procedure.ofBool id (fun b => serialized 8 (.fixed (.literal b)))).comp
    (hz.comp (Procedure.first ea Nat.bits))

/-- A right fold may end with a data-dependent bit, as required for the upper
digits of a selector word. -/
noncomputable def foldRange (disj : Bool) {terminal : α → Bool}
    (hn : Procedure ea unaryCode n) (hz : Procedure ea boolCode terminal)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => ((List.range (n x)).map (t x)).foldr (TermFold.join disj)
      (.lit (terminal x))) := by
  let visits := foldVisits hn
  let left := flatRange (f := fun (x : α × ℕ) i => serialized 8 ((t x.1 i).emit (x.2+i)) ++
    TermFold.between 8 disj) visits (foldBefore disj ht)
  let right := flatRange (f := fun _ _ => TermFold.finish 8 disj) visits
    (constWord (TermFold.finish 8 disj))
  exact (wordAppend (wordAppend left (foldMiddle hz)) right).congrFun
    (fun x => (TermFold.emit_range 8 x.2 (n x.1) disj (terminal x.1) (t x.1)).symm)

/-- Compile the finite disjunction over all labels, carrying the exact scratch
offset for every operand. -/
noncomputable def anyRange (hn : Procedure ea unaryCode n)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => Term.any ((List.range (n x)).map (t x))) :=
  foldRange true hn (Procedure.constant ea boolCode false) ht

/-- Compile the finite conjunction in the same operand order. -/
noncomputable def allRange (hn : Procedure ea unaryCode n)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => Term.all ((List.range (n x)).map (t x))) :=
  foldRange false hn (Procedure.constant ea boolCode true) ht

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitBoxes.lean
section

/-! # Resolving private box references on actual bit stacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Stored field encodings for the three sections of a sparse directory. -/
abbrev boxesCode := listCode (listCode Typed.factor)
/-- Stored list of public records. -/
abbrev recordsCode := listCode Typed.record
/-- Stored reported subtotal bit addresses. -/
abbrev reportsCode := listCode Typed.naturals

/-- Recover the table directory from the complete typed packet. -/
noncomputable def getBoxes : Procedure Typed.directory boxesCode Directory.boxes :=
  (Procedure.first boxesCode (prodCode recordsCode reportsCode)).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Recover the public record list. -/
noncomputable def getRecords : Procedure Typed.directory recordsCode Directory.records :=
  ((Procedure.first recordsCode reportsCode).comp (Procedure.second boxesCode (prodCode recordsCode reportsCode))).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Recover the report vector. -/
noncomputable def getReports : Procedure Typed.directory reportsCode Directory.reportedCounts :=
  ((Procedure.second recordsCode reportsCode).comp (Procedure.second boxesCode (prodCode recordsCode reportsCode))).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Identifier, base, multiplicity and stride of a site-box reference. -/
abbrev Ref := ℕ × ℕ × ℕ × ℕ

/-- Encoding of a public box reference. -/
abbrev refCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits))

/-- A box reference or the empty list for another row kind. -/
def refOf : Record → List Ref
  | .box id base c stride => [(id,base,c,stride)]
  | _ => []

/-- A tagged native dispatcher extracts public box rows in order. -/
noncomputable def getRef : Procedure Typed.record (listCode refCode) refOf := by
  let once : Procedure refCode (listCode refCode) (fun x => [x]) :=
    (Procedure.listCons refCode).comp ((Procedure.identity refCode).pair (Procedure.constant _ _ []))
  let zero := prodCode Nat.bits (prodCode Nat.bits Typed.port)
  let equal := prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let profile := prodCode Nat.bits (prodCode Typed.port (prodCode Nat.bits (prodCode Typed.naturals (listCode Typed.route))))
  let get := Procedure.casesSum (Procedure.constant zero (listCode refCode) ([] : List Ref))
    (Procedure.casesSum (Procedure.constant equal (listCode refCode) [])
      (Procedure.casesSum once (Procedure.constant profile (listCode refCode) [])))
  exact (get.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

/-- Physical computation of the complete compact reference sequence. -/
noncomputable def getRefs : Procedure Typed.directory (listCode refCode) (fun D => D.records.flatMap refOf) :=
  ((Procedure.listFlatten refCode (0,0,0,0)).comp ((Procedure.listMap (.box 0 0 0 0) [] getRef).comp getRecords)).congrFun
    (fun _ => List.flatMap_def.symm)

/-- Internal encoding of one resolved box, preserving a single copy of its factor list. -/
def blockCode (b : BoxBlock) := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits (listCode Typed.factor)))
  (b.base,b.copies,b.stride,b.factors)

private def resolve (boxes : List (List Factor)) (r : Ref) : BoxBlock :=
  ⟨r.2.1,r.2.2.1,r.2.2.2,boxes.getD r.1 []⟩

private theorem drop_headD {α : Type} (xs : List α) (i : ℕ) (d : α) :
    (xs.drop i).headD d = xs.getD i d := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private noncomputable def resolveP :
    Procedure (prodCode boxesCode refCode) blockCode (fun x => resolve x.1 x.2) := by
  let boxes := Procedure.first boxesCode refCode
  let r := Procedure.second boxesCode refCode
  let id := (Procedure.first Nat.bits _).comp r
  let args := (Procedure.second Nat.bits _).comp r
  let base := (Procedure.first Nat.bits _).comp args
  let rest := (Procedure.second Nat.bits _).comp args
  let copies := (Procedure.first Nat.bits Nat.bits).comp rest
  let stride := (Procedure.second Nat.bits Nat.bits).comp rest
  let factors := (Procedure.listGet (listCode Typed.factor) []).comp (id.pair boxes)
  exact (base.pair (copies.pair (stride.pair factors))).result (by
    rintro ⟨tables,r⟩
    change prodCode _ _ (r.2.1,r.2.2.1,r.2.2.2,(tables.drop r.1).headD []) = _
    rw [drop_headD]
    rfl)

private theorem blocks_eq (D : Directory) :
    (D.records.flatMap refOf).map (resolve D.boxes) = D.blocks := by
  rcases D with ⟨boxes,rs,counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [Directory.blocks,refOf,resolve] at ih ⊢ <;> exact ih

/-- The real stack compiler performs every private table lookup needed for the
compact repeated-site scan, even when several public references name one site. -/
noncomputable def getBlocks : Procedure Typed.directory (listCode blockCode) Directory.blocks :=
  (((Procedure.listMapWith (0,0,0,0) ⟨0,0,0,[]⟩ resolveP).comp (getBoxes.pair getRefs))).congrFun blocks_eq

/-- Read each of the four encoded fields of a resolved box. -/
def blockFields (b : BoxBlock) := (b.base,b.copies,b.stride,b.factors)

/-- Native access to a resolved base address. -/
noncomputable def blockBase : Procedure blockCode Nat.bits BoxBlock.base :=
  (Procedure.first Nat.bits _).precompose blockFields

/-- Native access to the repeated box multiplicity. -/
noncomputable def blockCopies : Procedure blockCode Nat.bits BoxBlock.copies :=
  ((Procedure.first Nat.bits _).comp (Procedure.second Nat.bits _)).precompose blockFields

/-- Native access to the stride between copies. -/
noncomputable def blockStride : Procedure blockCode Nat.bits BoxBlock.stride :=
  ((Procedure.first Nat.bits _).comp ((Procedure.second Nat.bits _).comp (Procedure.second Nat.bits _))).precompose blockFields

/-- Access the actual one-copy table descriptions. -/
noncomputable def blockFactors : Procedure blockCode (listCode Typed.factor) BoxBlock.factors :=
  ((Procedure.second Nat.bits _).comp ((Procedure.second Nat.bits _).comp (Procedure.second Nat.bits _))).precompose blockFields

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitBoxCounts.lean
section

/-! # Physical visit counts and global offsets for the sparse box printer

The source packet contains multiplicities in binary. Each resolved reference contributes
its multiplicity times the number of factors in one copy. Prefix sums use those binary
products directly and do not enumerate the corresponding repeated occurrences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Number of original factor occurrences at one resolved box descriptor. -/
noncomputable def blockMultiplicity : Procedure blockCode Nat.bits (fun b => b.copies * b.factors.length) :=
  Procedure.binaryMul.comp (blockCopies.pair ((Procedure.listLength Typed.factor (.truth [] [])).comp blockFactors))

private noncomputable def oneWeight :
    Procedure (prodCode emptyCode blockCode) Nat.bits
      (fun x : Unit × BoxBlock => x.2.copies*x.2.factors.length) :=
  blockMultiplicity.comp (Procedure.second emptyCode blockCode)

private noncomputable def weights : Procedure Typed.directory Typed.naturals
    (fun d => d.blocks.map fun b => b.copies*b.factors.length) :=
  (Procedure.listMapWith (f := fun (_ : Unit) (b : BoxBlock) => b.copies*b.factors.length)
    (⟨0,0,0,[]⟩ : BoxBlock) 0 oneWeight).comp
    ((Procedure.constant Typed.directory emptyCode ()).pair getBlocks)

private theorem fold_sum (xs : List ℕ) (n : ℕ) :
    xs.foldl (fun acc x => x+acc) n = xs.sum+n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem sum_length (xs : List ℕ) (n : ℕ) :
    (xs.sum+n).bits.length ≤ (listCode Nat.bits xs).length+n.bits.length := by
  induction xs generalizing n with
  | nil => simp [listCode]
  | cons x xs ih =>
    have h := ih (x+n)
    have hx := bits_length_add x n
    rw [listCode_length_cons]
    simpa only [List.sum_cons, Nat.add_right_comm x xs.sum n, Nat.add_comm (x+n) xs.sum] using
      (show (xs.sum+(x+n)).bits.length ≤ 2*x.bits.length+2+(listCode Nat.bits xs).length+n.bits.length by omega)

private noncomputable def sumBinary : Procedure Typed.naturals Nat.bits List.sum := by
  let fold := Procedure.foldList 0 Procedure.binaryAdd Polynomial.X (by
    intro xs n i
    change ((xs.take i).foldl (fun acc x => x+acc) n).bits.length ≤ _
    rw [fold_sum,Polynomial.eval_X]
    exact (sum_length _ _).trans (Nat.add_le_add_right (listCode_length_take_le Nat.bits i xs) _))
  exact (fold.comp ((Procedure.identity Typed.naturals).pair (Procedure.constant _ Nat.bits 0))).congrFun
    (fun xs => by change xs.foldl _ 0 = _; rw [fold_sum,Nat.add_zero])

/-- The actual typed packet computes the total visit count without expanding any site copy. -/
noncomputable def getVisitCount : Procedure Typed.directory Nat.bits Directory.visitCount :=
  sumBinary.comp weights

private noncomputable def takeWeights : Procedure (prodCode Typed.naturals Nat.bits) Typed.naturals
    (fun x => x.1.take x.2) := by
  let xs := Procedure.first Typed.naturals Nat.bits
  let i := Procedure.second Typed.naturals Nat.bits
  let n := (Procedure.listLength Nat.bits 0).comp xs
  let left := Procedure.binarySub.comp (n.pair i)
  let rev := Procedure.listReverse Nat.bits 0
  let keep := (Procedure.listDrop Nat.bits).comp (left.pair (rev.comp xs))
  apply (rev.comp keep).congrFun
  rintro ⟨l,j⟩
  change (l.reverse.drop (l.length-j)).reverse = l.take j
  rw [← List.rdrop_eq_reverse_drop_reverse, List.rdrop]
  by_cases h : j ≤ l.length
  · rw [Nat.sub_sub_self h]
  · rw [Nat.sub_eq_zero_of_le (by omega : l.length ≤ j),Nat.sub_zero,
      List.take_length,List.take_of_length_le (by omega)]

/-- Original global row number of the first factor in the indexed box. The input box index
may exceed the number of descriptors, in which case the full prefix sum is returned. -/
noncomputable def getBlockStart : Procedure (prodCode Typed.directory Nat.bits) Nat.bits
    (fun x => ((x.1.blocks.take x.2).map (fun b => b.copies*b.factors.length)).sum) := by
  let w := weights.comp (Procedure.first Typed.directory Nat.bits)
  let i := Procedure.second Typed.directory Nat.bits
  exact (sumBinary.comp (takeWeights.comp (w.pair i))).congrFun (fun x => by
    change (((x.1.blocks.map _).take x.2).sum) = _
    rw [List.map_take])

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitBoolean.lean
section

/-! # Private construction of Boolean test fragments

Both the expression parameters and the number of temporary stack bits may be
computed from the packet. The resulting physical generator performs precisely
the sequence of reads and NAND instructions specified by `Term.emit`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
variable {f : β → α} {a b : α → Term} {v i : α → NatExpr}

/-- Change the typed input source while retaining the physical temporary depth. -/
noncomputable def preBool (p : Boolean ea a) (q : Procedure eb ea f) : Boolean eb (fun x => a (f x)) :=
  p.comp ((q.comp (Procedure.first eb Nat.bits)).pair (Procedure.second eb Nat.bits))

/-- Print a dynamic Boolean literal, independent of the number of temporary bits. -/
noncomputable def literalBool {b : α → Bool} (p : Procedure ea Procedure.boolCode b) :
    Boolean ea (fun x => .lit (b x)) :=
  (Procedure.ofBool id (fun bit => CellMacro.Generator.serialized 8 (.fixed (.literal bit)))).comp
    (p.comp (Procedure.first ea Nat.bits))

/-- Read a physical assignment bank bit below the current temporary stack. -/
noncomputable def wireBool (p : Address ea v) : Boolean ea (fun x => .wire (v x)) :=
  readStmt (addAddr (litAddr (Procedure.second ea Nat.bits)) (preAddr p (Procedure.first ea Nat.bits)))

/-- Compute one Boolean digit of a parameter from two dynamically generated addresses. -/
noncomputable def paramBool (p : Address ea v) (q : Address ea i) :
    Boolean ea (fun x => .paramBit (v x) (i x)) :=
  bitStmt (preAddr p (Procedure.first ea Nat.bits)) (preAddr q (Procedure.first ea Nat.bits))

/-- Emit a second operand after the first operand has pushed one value. -/
noncomputable def nextTemp (p : Boolean ea a) :
    Statement (prodCode ea Nat.bits) (fun x => (a x.1).emit (x.2+1)) :=
  p.comp ((Procedure.first ea Nat.bits).pair (Procedure.successor.comp (Procedure.second ea Nat.bits)))

/-- Private compiler for negation. -/
noncomputable def notBool (p : Boolean ea a) : Boolean ea (fun x => .not (a x)) :=
  seqStmt p (constStmt _ flip)

/-- Private compiler for conjunction, retaining the concrete stack offset of the right operand. -/
noncomputable def andBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => .and (a x) (b x)) :=
  seqStmt p (seqStmt (nextTemp q) (seqStmt (constStmt _ (.fixed .nand)) (seqStmt (constStmt _ flip) (constStmt _ .nil))))

/-- Private compiler for disjunction. -/
noncomputable def orBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => .or (a x) (b x)) :=
  seqStmt p (seqStmt (constStmt _ flip) (seqStmt (nextTemp q)
    (seqStmt (constStmt _ flip) (seqStmt (constStmt _ (.fixed .nand)) (constStmt _ .nil)))))

/-- Compile an arbitrary fixed Boolean formula at a dynamic scratch depth. -/
noncomputable def constBool (ea : α → List Bool) : (a : Term) → Boolean ea (fun _ => a)
  | .lit b => constStmt _ (.fixed (.literal b))
  | .wire w => wireBool (constAddr ea w)
  | .paramBit x k => paramBool (constAddr ea x) (constAddr ea k)
  | .not x => notBool (constBool ea x)
  | .and x y => andBool (constBool ea x) (constBool ea y)
  | .or x y => orBool (constBool ea x) (constBool ea y)

/-- Equality and implication reuse the exact source Boolean formulas. -/
noncomputable def equalBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => (a x).equal (b x)) :=
  orBool (andBool p q) (andBool (notBool p) (notBool q))

/-- Emit a conditional guard test on the same assignment bank. -/
noncomputable def impliesBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => (a x).implies (b x)) := orBool (notBool p) q

private noncomputable def startTerm (p : Boolean ea a) : Statement ea (fun x => (a x).emit 0) :=
  p.comp ((Procedure.identity ea).pair (Procedure.constant ea Nat.bits 0))

/-- Emit the complete Boolean test and consume its value with a guard. -/
noncomputable def guardBool (p : Boolean ea a) : Statement ea (fun x => (a x).guard) :=
  seqStmt (startTerm p) (constStmt _ (.fixed .guard))

/-- Emit the test and update the signed path parity with its value. -/
noncomputable def signBool (p : Boolean ea a) : Statement ea (fun x => (a x).sign) :=
  seqStmt (startTerm p) (constStmt _ (.fixed .sign))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellProfileWordEmit.lean
section

/-! # Uniform serialization of a little-endian selector equality

The public label has a canonical binary encoding. Reading its digit first clips
the index to the length of this encoding. The terminal test reads the bit length
of the whole label, so an out-of-width label fails the same high-bit check as
the source compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

/-- Count the digits in the canonical binary encoding. -/
noncomputable def digitCount : Procedure Nat.bits unaryCode Nat.size :=
  (Procedure.length.precompose Nat.bits).congrFun Nat.size_eq_bits_len

/-- Read a binary digit after clipping the index to the encoded length. -/
noncomputable def binaryDigit : Procedure (prodCode Nat.bits Nat.bits) boolCode
    (fun x => x.1.testBit x.2) := by
  let j := Procedure.first Nat.bits Nat.bits
  let i := Procedure.second Nat.bits Nat.bits
  let k := Procedure.clippedUnary.comp ((digitCount.comp j).pair i)
  refine (Procedure.testBit.comp (j.pair k)).congrFun ?_
  intro x
  change x.1.testBit (min x.1.size x.2) = x.1.testBit x.2
  by_cases hi : x.2 ≤ x.1.size
  · rw [min_eq_right hi]
  · rw [min_eq_left (by omega), Nat.testBit_lt_two_pow (Nat.size_le.mp (le_refl _)),
      Nat.testBit_lt_two_pow (Nat.size_le.mp (by omega))]

variable {α : Type} {ea : α → List Bool}

/-- Read the public digit at the current lane of the operand pass. -/
noncomputable def wordDigitFor {j : α → ℕ} (hj : Procedure ea Nat.bits j) :
    Procedure (prodCode ea Nat.bits) boolCode (fun x => (j x.1).testBit x.2) :=
  binaryDigit.comp ((hj.comp (Procedure.first ea Nat.bits)).pair (Procedure.second ea Nat.bits))

/-- Check the remaining high digits in one call after the operand pass. -/
noncomputable def wordTerminal {n j : α → ℕ} (hn : Procedure ea unaryCode n) (hj : Procedure ea Nat.bits j) :
    Procedure ea boolCode (fun x => decide ((j x).size ≤ n x)) :=
  Procedure.unaryLe.comp ((digitCount.comp hj).pair hn)

/-- Emit one wire comparison at the supplied temporary depth. -/
noncomputable def wordLaneTest {j : α → ℕ} {a : α → ℕ → NatExpr}
    (hj : Procedure ea Nat.bits j) (ha : Address (prodCode ea Nat.bits) (fun z => a z.1 z.2)) :
    Boolean (prodCode ea Nat.bits) (fun x => (Term.wire (a x.1 x.2)).equal (.lit ((j x.1).testBit x.2))) :=
  equalBool (wireBool ha) (literalBool (wordDigitFor hj))

/-- Print the word equality for a unary width, with a binary label and one
address supplied per original lane. -/
noncomputable def wordIsRange {n j : α → ℕ} {a : α → ℕ → NatExpr}
    (hn : Procedure ea unaryCode n) (hj : Procedure ea Nat.bits j)
    (ha : Address (prodCode ea Nat.bits) (fun z => a z.1 z.2)) :
    Boolean ea (fun x => wordIs ((List.range (n x)).map (a x)) (j x)) := by
  let code := foldRange (t := fun (x : α) i => (Term.wire (a x i)).equal (.lit ((j x).testBit i)))
    false hn (wordTerminal hn hj) (wordLaneTest hj ha)
  exact code.congrFun (fun x => congrArg (fun t : Term => CellMacro.Generator.serialized 8 (t.emit x.2))
    (TermFold.wordIs_range (n x.1) (j x.1) (a x.1)).symm)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTableTermEmit.lean
section

/-! # Printing Boolean lists and filtered one-copy tables

A table's selected row list carries the original binary row numbers. The
temporary depth in the Boolean disjunction instead counts already retained
operands. This distinction is observable in the exact descriptor bytes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

variable {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}

/-- Supply a binary ordinal and fetch the named entry from its original typed list. -/
private noncomputable def withEntry (b : β) {items : α → List β}
    (hl : Procedure ea (listCode eb) items) :
    Procedure (prodCode ea Nat.bits) (prodCode ea eb)
      (fun x => (x.1, ((items x.1).drop x.2).headD b)) := by
  let env := Procedure.first ea Nat.bits
  let i := Procedure.second ea Nat.bits
  exact env.pair ((Procedure.listGet eb b).comp (i.pair (hl.comp env)))

/-- Emit a conjunction over the entries of an explicitly supplied typed list. -/
noncomputable def allList (b : β) {items : α → List β} {t : α → β → Term}
    (hl : Procedure ea (listCode eb) items)
    (ht : Boolean (prodCode ea eb) (fun z => t z.1 z.2)) :
    Boolean ea (fun x => Term.all ((items x).map (t x))) := by
  let q := allRange (t := fun x i => t x (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) (preBool ht (withEntry b hl))
  exact q.congrFun (fun x => congrArg (fun l => CellMacro.Generator.serialized 8
    ((Term.all) l |>.emit x.2)) (map_range_getD (items x.1) b (t x.1)))

/-- Emit a disjunction over the entries of an explicitly supplied typed list. -/
noncomputable def anyList (b : β) {items : α → List β} {t : α → β → Term}
    (hl : Procedure ea (listCode eb) items)
    (ht : Boolean (prodCode ea eb) (fun z => t z.1 z.2)) :
    Boolean ea (fun x => Term.any ((items x).map (t x))) := by
  let q := anyRange (t := fun x i => t x (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) (preBool ht (withEntry b hl))
  exact q.congrFun (fun x => congrArg (fun l => CellMacro.Generator.serialized 8
    ((Term.any) l |>.emit x.2)) (map_range_getD (items x.1) b (t x.1)))

/-- Emit a test of a little-endian word whose addresses are given by explicit
wire entries, in their actual list order. -/
noncomputable def wordIsList (b : β) {items : α → List β} {a : α → β → NatExpr} {j : α → ℕ}
    (hl : Procedure ea (listCode eb) items) (hj : Procedure ea Nat.bits j)
    (ha : Address (prodCode ea eb) (fun z => a z.1 z.2)) :
    Boolean ea (fun x => wordIs ((items x).map (a x)) (j x)) := by
  let q := wordIsRange (a := fun x i => a x (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) hj (preAddr ha (withEntry b hl))
  exact q.congrFun (fun x => congrArg (fun l => CellMacro.Generator.serialized 8
    ((fun l => wordIs l (j x.1)) l |>.emit x.2)) (map_range_getD (items x.1) b (a x.1)))

private def selected {γ : Type} (test : γ → Bool) (rows : List γ) : List ℕ :=
  rows.zipIdx.filterMap fun r => if test r.1 then some r.2 else none

private theorem selected_eq (test : γ → Bool) (rows : List γ) :
    (rows.mapIdx (fun i v => if test v then [i] else [])).flatten = selected test rows := by
  rw [List.mapIdx_eq_zipIdx_map,selected,List.filterMap_eq_flatMap_toList,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  rintro ⟨v,i⟩ _
  change (if test v then [i] else []) = (if test v then some i else none).toList
  cases test v <;> rfl

private noncomputable def selectedRows (c : γ) {rows : α → List γ} {test : α → γ → Bool}
    (hr : Procedure ea (listCode ec) rows)
    (ht : Procedure (prodCode ea ec) boolCode (fun z => test z.1 z.2)) :
    Procedure ea (listCode Nat.bits) (fun x => selected (test x) (rows x)) := by
  let context := prodCode ea (prodCode Nat.bits ec)
  let arg := Procedure.first ea (prodCode Nat.bits ec)
  let entry := Procedure.second ea (prodCode Nat.bits ec)
  let i := (Procedure.first Nat.bits ec).comp entry
  let v := (Procedure.second Nat.bits ec).comp entry
  let nil := Procedure.constant context (listCode Nat.bits) []
  let one := (Procedure.listCons Nat.bits).comp (i.pair nil)
  let item := Procedure.conditional (ht.comp (arg.pair v)) one nil
  let chunks := (Procedure.listMapIdxWith (f := fun x i v => if test x v then [i] else [])
    c [] item).comp ((Procedure.identity ea).pair hr)
  exact ((Procedure.listFlatten Nat.bits 0).comp chunks).congrFun
    (fun x => selected_eq (test x) (rows x))

/-- Print the source's complete row test, including its original row numbers,
filter predicate, binary word comparison, and left-to-right retained order. -/
noncomputable def rowTestList (defaultWire : β) (defaultRow : γ)
    {ws : α → List β} {rs : α → List γ} {addr : α → β → NatExpr} {test : α → γ → Bool}
    (hw : Procedure ea (listCode eb) ws) (hr : Procedure ea (listCode ec) rs)
    (ha : Address (prodCode ea eb) (fun z => addr z.1 z.2))
    (ht : Procedure (prodCode ea ec) boolCode (fun z => test z.1 z.2)) :
    Boolean ea (fun x => rowTest ((ws x).map (addr x)) (test x) (rs x)) := by
  let env := Procedure.first ea Nat.bits
  let j := Procedure.second ea Nat.bits
  let data := Procedure.first (prodCode ea Nat.bits) eb
  let wire := Procedure.second (prodCode ea Nat.bits) eb
  let lanes := preAddr ha ((env.comp data).pair wire)
  let testRow := wordIsList (a := fun (x : α × ℕ) b => addr x.1 b) defaultWire (hw.comp env) j lanes
  let code := anyList (t := fun (x : α) j => wordIs ((ws x).map (addr x)) j)
    0 (selectedRows defaultRow hr ht) testRow
  refine code.congrFun ?_
  intro x
  apply congrArg (fun ts => CellMacro.Generator.serialized 8 ((Term.any ts).emit x.2))
  rw [selected, List.map_filterMap]
  apply congrArg (fun f => (rs x.1).zipIdx.filterMap f)
  funext r
  cases test x.1 r.1 <;> rfl

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPrefixEmit.lean
section

/-! # Native descriptor emission for one-hot prefix checks

Every output is the compact serialization of the original bounded-loop command.
The symbolic row index and selector are supplied at their actual lexical depth.
The candidate loop stores one transition body for all possible prefix counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

variable {α : Type} {ea : α → List Bool}

/-- Increment a native binary scalar while assembling the compact address tree. -/
noncomputable def prefixSucc {c : α → ℕ} (hc : Procedure ea Nat.bits c) :
    Procedure ea Nat.bits (fun x => c x+1) :=
  Procedure.binaryAdd.comp (hc.pair (Procedure.constant _ _ 1))

/-- Produce the physical row-major address expression of a single prefix flag. -/
noncomputable def prefixFlag {base cap : α → ℕ} {i k : α → NatExpr}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap) (hi : Address ea i) (hk : Address ea k) :
    Boolean ea (fun x => Prefix.flagTerm (base x) (cap x) (i x) (k x)) :=
  wireBool (addAddr (addAddr (litAddr hb) (mulAddr hi (litAddr (prefixSucc hc)))) hk)

/-- Serialize the bounded initialization loop for one flag rectangle. -/
noncomputable def prefixInit {base cap : α → ℕ} (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap) :
    Statement ea (fun x => Prefix.initGen (base x) (cap x)) := by
  let k := constAddr ea (.index 0)
  let z := constAddr ea (.lit 0)
  let flag := prefixFlag hb hc z k
  exact loopStmt (litAddr (prefixSucc hc)) (ifEqStmt k z (guardBool flag) (guardBool (notBool flag)))

/-- Emit the exact NAND implementation of a transition, with the previous flag
supplied by the zero or positive candidate branch. -/
noncomputable def prefixTest {base cap : α → ℕ} {i k : α → NatExpr} {m prior : α → Term}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap)
    (hi : Address ea i) (hk : Address ea k) (hm : Boolean ea m) (hp : Boolean ea prior) :
    Boolean ea (fun x => Prefix.rowTest (base x) (cap x) (i x) (k x) (m x) (prior x)) :=
  equalBool (prefixFlag hb hc (addAddr hi (constAddr ea (.lit 1))) hk)
    (orBool (andBool (notBool hm) (prefixFlag hb hc hi hk)) (andBool hm hp))

/-- Emit the two candidate branches and their common loop. Caller-supplied
addresses and match terms are embedded under this candidate counter. -/
noncomputable def prefixStep {base cap : α → ℕ} {i : α → NatExpr} {m : α → Term}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap)
    (hi : Address ea (fun x => (i x).weaken)) (hm : Boolean ea (fun x => (m x).weaken)) :
    Statement ea (fun x => Prefix.stepGen (base x) (cap x) (i x) (m x)) := by
  let k := constAddr ea (.index 0)
  let z := constAddr ea (.lit 0)
  let pred := prefixFlag hb hc hi (subAddr k (constAddr ea (.lit 1)))
  let zero := guardBool (prefixTest hb hc hi k hm (constBool ea (.lit false)))
  let positive := guardBool (prefixTest hb hc hi k hm pred)
  exact loopStmt (litAddr (prefixSucc hc)) (ifEqStmt k z zero positive)

/-- Serialize the full copy loop and candidate loop without expanding either trip count. -/
noncomputable def prefixGenerator {base copies cap : α → ℕ} {m : α → NatExpr → Term}
    (hb : Procedure ea Nat.bits base) (hj : Procedure ea Nat.bits copies) (hc : Procedure ea Nat.bits cap)
    (hm : Boolean ea (fun x => (m x (.index 0)).weaken)) :
    Statement ea (fun x => Prefix.generator (base x) (copies x) (cap x) (m x)) :=
  seqStmt (prefixInit hb hc) (loopStmt (litAddr hj)
    (prefixStep (i := fun _ => .index 0) hb hc (constAddr ea (.index 1)) hm))

/-- Locally allocated flags use two bounded-loop descriptors irrespective of their number. -/
noncomputable def scopedFlags {n : α → ℕ} {s : α → Stmt} (hn : Procedure ea Nat.bits n) (hs : Statement ea s) :
    Statement ea (fun x => localFlags (n x) (s x)) :=
  seqStmt (loopStmt (litAddr hn) (constStmt ea (.fixed .guess))) (seqStmt hs (loopStmt (litAddr hn)
    (constStmt ea (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard))))))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellReportedWordEmit.lean
section

/-! # Physical emission of a reported binary subtotal check

The bit at an ordinal is compared to that ordinal of the candidate count.
A unary field width already encodes the all-ones binary mask for that width,
including the empty encoding at width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Obtain the current ordinal and its original list element together with the source input. -/
noncomputable def withIndexedEntry (b : β) {items : α → List β} (hl : Procedure ea (listCode eb) items) :
    Procedure (prodCode ea Nat.bits) (prodCode ea (prodCode Nat.bits eb))
      (fun x => (x.1,x.2,((items x.1).drop x.2).headD b)) := by
  let arg := Procedure.first ea Nat.bits
  let i := Procedure.second ea Nat.bits
  let value := (Procedure.listGet eb b).comp (i.pair (hl.comp arg))
  exact arg.pair (i.pair value)

/-- Compile a conjunction whose operands read both the original list entry and
its binary position. -/
noncomputable def allIdxList (b : β) {items : α → List β} {t : α → ℕ → β → Term}
    (hl : Procedure ea (listCode eb) items)
    (ht : Boolean (prodCode ea (prodCode Nat.bits eb)) (fun z => t z.1 z.2.1 z.2.2)) :
    Boolean ea (fun x => Term.all ((items x).zipIdx.map fun z => t x z.2 z.1)) := by
  let step := preBool ht (withIndexedEntry b hl)
  let q := allRange (t := fun x i => t x i (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) step
  refine q.congrFun fun x => congrArg (fun ts => CellMacro.Generator.serialized 8 ((Term.all ts).emit x.2)) ?_
  refine (map_range_getD_index (items x.1) b (t x.1)).trans ?_
  rw [List.mapIdx_eq_zipIdx_map]

/-- Emit the equality between the addressed input bit and the indicated bit of the candidate. -/
noncomputable def subtotalLane {off : α → ℕ} {k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hk : Address ea k) :
    Boolean (prodCode ea (prodCode Nat.bits Nat.bits)) (fun z =>
      (Term.wire (.lit (off z.1+z.2.2))).equal (.paramBit (k z.1) (.lit z.2.1))) := by
  let env := Procedure.first ea (prodCode Nat.bits Nat.bits)
  let data := Procedure.second ea (prodCode Nat.bits Nat.bits)
  let i := (Procedure.first Nat.bits Nat.bits).comp data
  let bit := (Procedure.second Nat.bits Nat.bits).comp data
  let lhs := wireBool (litAddr (Procedure.binaryAdd.comp ((ho.comp env).pair bit)))
  let rhs := paramBool (preAddr hk env) (litAddr i)
  exact equalBool lhs rhs

/-- Print the exact generator that tests every supplied bit of a subtotal. -/
noncomputable def digitChecksBool {off : α → ℕ} {bits : α → List ℕ} {k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hs : Procedure ea (listCode Nat.bits) bits) (hk : Address ea k) :
    Boolean ea (fun x => digitChecks (off x) (bits x) (k x)) := by
  exact allIdxList (t := fun x i p => (Term.wire (.lit (off x+p))).equal (.paramBit (k x) (.lit i)))
    0 hs (subtotalLane ho hk)

private theorem mask_bits (n : ℕ) : (2^n-1).bits = unaryCode n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2^(n+1)-1 = Nat.bit true (2^n-1) := by
      have hp : 0 < 2^n := pow_pos (by decide) _
      rw [pow_succ, Nat.bit_true]
      dsimp only
      omega
    rw [h, Nat.bits_append_bit _ true (by simp), ih]
    rfl

private noncomputable def fieldLimit {cap : α → ℕ} {bits : α → List ℕ}
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea (listCode Nat.bits) bits) :
    Procedure ea Nat.bits (fun x => min (cap x) (2^(bits x).length-1)) := by
  let width := (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp hs
  let mask : Procedure ea Nat.bits (fun x => 2^(bits x).length-1) := width.result (fun x => (mask_bits _).symm)
  exact (Procedure.conditional (Procedure.binaryLe.comp (hc.pair mask)) hc mask).congrFun
    (fun x => by dsimp only [Function.comp_apply]; simp only [decide_eq_true_eq, min_def])

/-- Serialize the candidate loop, bounded binary subtotal guard, and the branch
rejecting an active flag for an out-of-range candidate. -/
noncomputable def finishCountStmt {base off cap : α → ℕ} {bits : α → List ℕ}
    (hBase : Procedure ea Nat.bits base) (hOff : Procedure ea Nat.bits off)
    (hCap : Procedure ea Nat.bits cap) (hBits : Procedure ea (listCode Nat.bits) bits) :
    Statement ea (fun x => finishCount (base x) (off x) (cap x) (bits x)) := by
  let k := constAddr ea (.index 0)
  let flag := prefixFlag hBase hCap (litAddr hCap) k
  let digits := digitChecksBool hOff hBits k
  let test := subAddr k (litAddr (fieldLimit hCap hBits))
  exact loopStmt (litAddr (prefixSucc hCap)) (ifEqStmt test (constAddr ea (.lit 0))
    (guardBool (impliesBool flag digits)) (guardBool (notBool flag)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellFactorEmit.lean
section

/-! # Native printing of private one-copy factor instructions

The typed constructor selects a concrete Boolean table, sign table, identifier table or unary
equality. Each emitted row is selected by its original index. The gadget count generator
retains its caller-supplied symbolic row and shifts the selector under the candidate loop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α γ : Type} {ea : α → List Bool} {ec : γ → List Bool}

private noncomputable def ifBool {test : α → Bool} {yes no : α → Term}
    (ht : Procedure ea Procedure.boolCode test) (hy : Boolean ea yes) (hn : Boolean ea no) :
    Boolean ea (fun x => if test x then yes x else no x) := by
  let c := ht.comp (Procedure.first ea Nat.bits)
  exact (Procedure.conditional c hy hn).congrFun (fun x => by
    cases h : test x.1 <;> simp [h])

private noncomputable def rowsBool (d : γ) {off : α → NatExpr} {ws : α → List ℕ}
    {rs : α → List γ} {test : α → γ → Bool}
    (ho : Address ea off) (hw : Procedure ea Typed.naturals ws) (hr : Procedure ea (listCode ec) rs)
    (ht : Procedure (prodCode ea ec) Procedure.boolCode (fun z => test z.1 z.2)) :
    Boolean ea (fun x => rowTest (tableWires (off x) (ws x)) (test x) (rs x)) := by
  let a := addAddr (preAddr ho (Procedure.first ea Nat.bits)) (litAddr (Procedure.second ea Nat.bits))
  exact rowTestList 0 d hw hr a ht

private noncomputable def unaryPass {aux : α → ℕ} {f : α → Factor} {off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f) (ho : Address ea off) (hc : Address ea copy) :
    Boolean ea (fun x =>
      (Term.wire (.add (off x) (.lit (FactorData.unaryFields (f x)).1))).equal
        (.wire (((FactorData.unaryFields (f x)).2.shift (aux x)).expr (copy x) (.lit 0)))) := by
  let u := FactorData.unaryP hf
  let n := (Procedure.first ..).comp u
  let p := FactorData.shiftPort ha ((Procedure.second ..).comp u)
  exact equalBool (wireBool (addAddr ho (litAddr n))) (wireBool (portAddr p hc (constAddr ea (.lit 0))))

/-- Print the presence/Boolean test of an actual table or shifted unary port. -/
noncomputable def factorPassBool {aux : α → ℕ} {f : α → Factor} {off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f)
    (ho : Address ea off) (hc : Address ea copy) :
    Boolean ea (fun x => factorPass (off x) (copy x) ((f x).shift (aux x))) := by
  let ws := FactorData.wiresP hf
  let bs := FactorData.boolRowsP hf
  let ids := FactorData.idsP hf
  let truth := rowsBool (test := fun _ => (id : Bool → Bool)) false ho ws bs (Procedure.second ..)
  let signed := rowsBool (test := fun _ _ => true) false ho ws bs (Procedure.constant _ _ true)
  let gadget := rowsBool (test := fun _ _ => true) 0 ho ws ids (Procedure.constant _ _ true)
  let p := ifBool (FactorData.tagP true false false false hf) truth
    (ifBool (FactorData.tagP false true false false hf) signed
      (ifBool (FactorData.tagP false false true false hf) gadget (unaryPass ha hf ho hc)))
  exact p.congrFun (fun x => by cases h : f x.1 <;>
    simp only [h,FactorData.tag,FactorData.wires,FactorData.boolRows,FactorData.ids,FactorData.unaryFields,
      Factor.shift,factorPass,ite_true,ite_false,Bool.false_eq_true])

/-- Print the sign-toggle expression of the actual selected factor constructor. -/
noncomputable def factorSignBool {aux : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Boolean ea (fun x => factorSign (off x) ((f x).shift (aux x))) := by
  let t := rowsBool (test := fun _ => (id : Bool → Bool)) false ho (FactorData.wiresP hf) (FactorData.boolRowsP hf)
    (Procedure.second ..)
  let p := ifBool (FactorData.tagP false true false false hf) t (constBool ea (.lit false))
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,
    FactorData.boolRows,Factor.shift,factorSign])

/-- Print the full signed table-factor instruction in its relocated private assignment bank. -/
noncomputable def factorBodyStmt {aux : α → ℕ} {f : α → Factor} {idx off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f)
    (ho : Address ea off) (hc : Address ea copy) :
    Statement ea (fun x => factorBody (aux x) (f x) (idx x) (off x) (copy x)) := by
  let physical := addAddr (litAddr ha) ho
  exact seqStmt (guardBool (factorPassBool ha hf physical hc)) (signBool (factorSignBool (aux := aux) hf physical))

/-- Physically emit the range guard including comparison of each selected ID against the report length. -/
noncomputable def rangeBodyStmt {limit : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hl : Procedure ea Nat.bits limit) (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Statement ea (fun x => (rangeTerm (limit x) (off x) (f x)).guard) := by
  let test := Procedure.binaryLe.comp ((hl.comp (Procedure.first ea Nat.bits)).pair (Procedure.second ea Nat.bits))
  let t := rowsBool (test := fun x v => decide (limit x ≤ v)) 0 ho (FactorData.wiresP hf) (FactorData.idsP hf) test
  let p := ifBool (FactorData.tagP false false true false hf) (notBool t) (constBool ea (.lit true))
  apply guardBool
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,FactorData.ids,rangeTerm])

/-- Print the gadget selection bit using the original row IDs and an independently computed query ID. -/
noncomputable def factorSelectBool {id aux : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hi : Procedure ea Nat.bits id) (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Boolean ea (fun x => factorSelect (off x) (id x) ((f x).shift (aux x))) := by
  let test := Procedure.binaryEq.comp ((Procedure.second ea Nat.bits).pair (hi.comp (Procedure.first ea Nat.bits)))
  let t := rowsBool (test := fun x v => decide (v = id x)) 0 ho (FactorData.wiresP hf) (FactorData.idsP hf) test
  let p := ifBool (FactorData.tagP false false true false hf) t (constBool ea (.lit false))
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,FactorData.ids,Factor.shift,factorSelect])

private theorem weaken_rows {β : Type} (off : NatExpr) (ws : List ℕ) (test : β → Bool) (rs : List β) :
    (rowTest (tableWires off ws) test rs).weaken = rowTest (tableWires off.weaken ws) test rs := by
  unfold rowTest
  generalize rs.zipIdx = zs
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have hw : (tableWires off ws).map NatExpr.weaken = tableWires off.weaken ws := by
      simp [tableWires,List.map_map,Function.comp_def,NatExpr.weaken]
    simp only [Term.any] at ih ⊢
    cases ht : test z.1 <;> simp [ht,Term.weaken,ih,weaken_wordIs,hw]

private theorem weaken_select (off : NatExpr) (id : ℕ) (f : Factor) :
    (factorSelect off id f).weaken = factorSelect off.weaken id f := by
  cases f with
  | gadget w r => exact weaken_rows off w (fun x => decide (x = id)) r
  | _ => rfl

/-- Emit the actual prefix transition for a repeated table occurrence. The row index and the
physical offset are supplied under the fresh candidate counter. -/
noncomputable def gadgetStepStmt {cap aux id : α → ℕ} {f : α → Factor} {idx off copy : α → NatExpr}
    (hc : Procedure ea Nat.bits cap) (ha : Procedure ea Nat.bits aux) (hi : Procedure ea Nat.bits id)
    (hf : Procedure ea Typed.factor f) (hj : Address ea (fun x => (idx x).weaken))
    (ho : Address ea (fun x => (off x).weaken)) :
    Statement ea (fun x => Gadget.stepBody (cap x) (aux x) (id x) (f x) (idx x) (off x) (copy x)) := by
  let a := addAddr (litAddr ha) ho
  let sel := factorSelectBool (aux := aux) hi hf a
  apply prefixStep (Procedure.constant _ _ 0) hc hj
  exact sel.congrFun (fun x => by dsimp only; rw [weaken_select]; rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitSweep.lean
section

/-! # Native construction of repeated-site scan templates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- A physical per-factor printer, with both the enclosing and the weakened
addresses available. The weakened addresses are used by a prefix-table body
under its one additional lexical counter. -/
abbrev Body {α : Type} (ea : α → List Bool) (body : α → FactorBody) :=
  ∀ {β : Type} (eb : β → List Bool) {source : β → α} {f : β → Factor} {j off i : β → NatExpr},
    Procedure eb ea source → Procedure eb Typed.factor f → Address eb j → Address eb off →
    Address eb i → Address eb (fun x => (j x).weaken) → Address eb (fun x => (off x).weaken) →
    Statement eb (fun x => body (source x) (f x) (j x) (off x) (i x))

private theorem sweep_eq_sequence (body : FactorBody) (bs : List BoxBlock) (start : ℕ) :
    sweep body bs start = sequence (bs.mapIdx (fun i b => b.fragment
      (start + ((bs.take i).map fun z => z.copies*z.factors.length).sum) body)) := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    rw [sweep, List.mapIdx_cons, ih]
    simp [sequence, Nat.add_assoc]

/-- Compile one sparse block by printing a single parameterized template per
stored private factor. Copy multiplicity is a binary loop bound. -/
noncomputable def fragmentStmt {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {body : α → FactorBody} {src : β → α} {blk : β → BoxBlock} {start : β → ℕ}
    (origin : Procedure eb ea src) (box : Procedure eb blockCode blk) (hs : Procedure eb Nat.bits start)
    (emit : Body ea body) : Statement eb (fun x => (blk x).fragment (start x) (body (src x))) := by
  let factors := blockFactors.comp box
  let nf := (Procedure.listLength Typed.factor (.truth [] [])).comp factors
  let base := blockBase.comp box
  let stride := blockStride.comp box
  let copies := blockCopies.comp box
  let R := prodCode eb (prodCode Nat.bits Typed.factor)
  let owner := Procedure.first eb (prodCode Nat.bits Typed.factor)
  let fj := Procedure.second eb (prodCode Nat.bits Typed.factor)
  let ord := (Procedure.first Nat.bits Typed.factor).comp fj
  let fac := (Procedure.second Nat.bits Typed.factor).comp fj
  let ix := constAddr R (.index 0)
  let wk := constAddr R (.index 1)
  let lo := litAddr (base.comp owner)
  let strideAddr := litAddr (stride.comp owner)
  let firstRow := litAddr (hs.comp owner)
  let factorCount := litAddr (nf.comp owner)
  let ordinal := litAddr ord
  let step := emit R (origin.comp owner) fac
    (addAddr (addAddr firstRow (mulAddr ix factorCount)) ordinal)
    (addAddr lo (mulAddr ix strideAddr)) ix
    (addAddr (addAddr firstRow (mulAddr wk factorCount)) ordinal)
    (addAddr lo (mulAddr wk strideAddr))
  exact loopStmt (litAddr copies) (sequenceMapIdx (f := fun x j f => body (src x) f
    (.add (.add (.lit (start x)) (.mul (.index 0) (.lit (blk x).factors.length))) (.lit j))
    (.add (.lit (blk x).base) (.mul (.index 0) (.lit (blk x).stride))) (.index 0)) (.truth [] []) factors step)

/-- Real fixed stack code that serializes all compact box blocks in directory
order. Each starting ordinal is computed from the sizes of the preceding
blocks, with no advice about the current scan position. -/
noncomputable def sweepStmt {α : Type} {ea : α → List Bool} {dir : α → Directory} {body : α → FactorBody}
    (hd : Procedure ea Typed.directory dir) (emit : Body ea body) :
    Statement ea (fun x => sweep (body x) (dir x).blocks 0) := by
  let src := Procedure.first ea (prodCode Nat.bits blockCode)
  let bj := Procedure.second ea (prodCode Nat.bits blockCode)
  let j := (Procedure.first Nat.bits blockCode).comp bj
  let b := (Procedure.second Nat.bits blockCode).comp bj
  let start := getBlockStart.comp ((hd.comp src).pair j)
  let out := sequenceMapIdx (f := fun (x : α) i (block : BoxBlock) =>
    block.fragment ((((dir x).blocks.take i).map (fun z : BoxBlock => z.copies*z.factors.length)).sum) (body x))
    (⟨0,0,0,[]⟩ : BoxBlock) (getBlocks.comp hd) (fragmentStmt src b start emit)
  exact out.congrFun (fun x => by
    simp only []
    rw [sweep_eq_sequence,List.mapIdx_eq_zipIdx_map]
    simp)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellProfileEmitRows.lean
section

/-! # Private serializers for selector, histogram, and route checks

These procedures build the original compact command descriptors, including the
lexical copy/candidate/lane addresses. Binary copy counts and route widths are
stored as loop bounds in the generated program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Compute the size of all profile flag tables from binary copy and term counts. -/
noncomputable def profileAux {c n : α → ℕ} (hc : Procedure ea Nat.bits c) (hn : Procedure ea Nat.bits n) :
    Procedure ea Nat.bits (fun x => Profile.auxSize (c x) (n x)) :=
  Procedure.binaryMul.comp (hn.pair (Procedure.binaryMul.comp ((prefixSucc hc).pair (prefixSucc hc))))

/-- Compute the physical first slot of the table for one selected term. -/
noncomputable def profileTermBase {base c t : α → ℕ}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits c) (ht : Procedure ea Nat.bits t) :
    Procedure ea Nat.bits (fun x => Profile.termBase (base x) (c x) (t x)) :=
  Procedure.binaryAdd.comp (hb.pair (profileAux hc ht))

/-- Print the comparison between a dynamically supplied term and all selector bits of one copy. -/
noncomputable def profileSelect {off w t : α → ℕ} {p : α → Port} {i : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (ht : Procedure ea Nat.bits t) (hi : Address ea i) :
    Boolean ea (fun x => Profile.selectTerm (off x) (p x) (w x) (t x) (i x)) := by
  let pull := Procedure.first ea Nat.bits
  exact wordIsRange (a := fun x k => Profile.portExpr (off x) (p x) (i x) (.lit k)) hw ht
    (shiftedPortAddr (ho.comp pull) (hp.comp pull) (preAddr hi pull) (litAddr (Procedure.second ea Nat.bits)))

/-- Serialize the single bounded-loop body checking each copy's selector range. -/
noncomputable def profileRange {off c w n : α → ℕ} {p : α → Port}
    (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c) (hp : Procedure ea Typed.port p)
    (hw : Procedure ea unaryCode w) (hn : Procedure ea unaryCode n) :
    Statement ea (fun x => Profile.rangeGen (off x) (c x) (p x) (w x) (n x)) := by
  let pull := Procedure.first ea Nat.bits
  let ht := Procedure.second ea Nat.bits
  let body := profileSelect (ho.comp pull) (hp.comp pull) (hw.comp pull) ht (constAddr (prodCode ea Nat.bits) (.index 0))
  exact loopStmt (litAddr hc) (guardBool (anyRange (t := fun x t => Profile.selectTerm (off x) (p x) (w x) t (.index 0)) hn body))

/-- Generate one term's prefix table and its final advertised-count check, including
the failing branch for an advertised count larger than the number of copies. -/
noncomputable def profileTerm {base off c w t adv : α → ℕ} {p : α → Port}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c)
    (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (ht : Procedure ea Nat.bits t) (hadv : Procedure ea Nat.bits adv) :
    Statement ea (fun x => Profile.termGen (base x) (off x) (c x) (p x) (w x) (t x) (adv x)) := by
  let origin := profileTermBase hb hc ht
  let matched := profileSelect ho hp hw ht (constAddr ea (.index 1))
  have hm : Boolean ea (fun x => (Profile.selectTerm (off x) (p x) (w x) (t x) (.index 0)).weaken) :=
    matched.congrFun (fun x => congrArg (fun a : Term => CellMacro.Generator.serialized 8 (a.emit x.2))
      (Profile.weaken_selectTerm (off x.1) (p x.1) (w x.1) (t x.1) (.index 0)).symm)
  let table := prefixGenerator (m := fun x => Profile.selectTerm (off x) (p x) (w x) (t x)) origin hc hc hm
  let test := Procedure.binaryLe.comp (hadv.pair hc)
  let yes := guardBool (prefixFlag origin hc (litAddr hc) (litAddr hadv))
  let no := constStmt ea (Term.lit false).guard
  let finish := Procedure.conditional test yes no
  apply seqStmt table
  apply finish.congrFun
  intro x
  by_cases h : adv x ≤ c x <;> simp [h]

/-- Emit the triple-loop routing check for one supplied destination, preserving
the rank from the strictly earlier prefix and both original port strides. -/
noncomputable def profileRoute {base off c w n : α → ℕ} {p : α → Port} {r : α → Route}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c)
    (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (hn : Procedure ea Nat.bits n) (hr : Procedure ea Typed.route r) :
    Statement ea (fun x => Profile.routeGen (base x) (off x) (c x) (p x) (w x) (n x) (r x)) := by
  let fields := ProfileData.routeFields.comp hr
  let term := (Procedure.first ..).comp fields
  let rest := (Procedure.second ..).comp fields
  let lanes := (Procedure.first ..).comp rest
  let ports := (Procedure.second ..).comp rest
  let original := (Procedure.first ..).comp ports
  let compact := (Procedure.second ..).comp ports
  let i := constAddr ea (.index 2)
  let k := constAddr ea (.index 1)
  let lane := constAddr ea (.index 0)
  let enabled := andBool (profileSelect ho hp hw term i) (prefixFlag (profileTermBase hb hc term) hc i k)
  let same := equalBool (wireBool (shiftedPortAddr ho original i lane)) (wireBool (shiftedPortAddr ho compact k lane))
  let oneLane := guardBool (orBool (notBool enabled) same)
  let range := guardBool (literalBool (Procedure.binaryLt.comp (term.pair hn)))
  exact seqStmt range (loopStmt (litAddr hc) (loopStmt (litAddr (prefixSucc hc)) (loopStmt (litAddr lanes) oneLane)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end
