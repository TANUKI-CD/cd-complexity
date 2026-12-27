-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellProfileEmitRows
import OAI.Computability.BorderVNP.CellCQFPolynomialDegree
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.CellTypedRecordSize
import OAI.Computability.BorderVNP.CellPacketPhysical
import OAI.Computability.BorderVNP.CellScanCost
import OAI.Computability.BorderVNP.PackedCellAddressRead
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.BranchCurveComponentField
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.PackedBankBoxOrdinal

-- OAI/Computability/BorderVNP/CellLocalFactor.lean
section

/-! # Printing a factor from its short local packet

One factor call receives three sweep parameters, the block's starting occurrence, base,
stride, and number of factors, the factor ordinal, and the actual factor table. It has no
pointer to the rest of the cell directory. The fixed local procedure recreates the compact
address expressions under the current loop counter and its weakened version.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- Fixed scalar arguments to one of the three site-factor passes. -/
abbrev Params := ℕ × ℕ × ℕ

/-- Starting occurrence, wire base, copy stride, and one-copy factor count. -/
abbrev BlockFields := ℕ × ℕ × ℕ × ℕ

/-- Local information supplied once to an actual one-factor call. -/
abbrev Input := (Params × BlockFields) × (ℕ × Factor)

/-- Three binary sweep parameters. -/
abbrev paramsCode := prodCode Nat.bits (prodCode Nat.bits Nat.bits)

/-- Binary scalar fields of a block. -/
abbrev fieldsCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits))

/-- The actual tuple encoding on the private procedure's input port. -/
abbrev code := prodCode (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)

/-- Signed evaluation, gadget range validation, and gadget multiplicity prefix checking. -/
inductive Pass where
  | signed | range | gadget
  deriving DecidableEq

/-- Exact factor statement required by the original repeated-site scan. -/
def body : Pass → Params → FactorBody
  | .signed, _ => factorBody 0
  | .range, p => fun f _ off _ => (rangeTerm p.1 off f).guard
  | .gadget, p => Gadget.stepBody p.1 p.2.1 p.2.2

/-- Symbolic occurrence index with its counter at lexical index `k`. -/
def index (x : Input) (k : ℕ) : NatExpr :=
  .add (.add (.lit x.1.2.1) (.mul (.index k) (.lit x.1.2.2.2.2))) (.lit x.2.1)

/-- Symbolic block wire offset under the same loop counter. -/
def offset (x : Input) (k : ℕ) : NatExpr :=
  .add (.lit x.1.2.2.1) (.mul (.index k) (.lit x.1.2.2.2.1))

/-- One fully fixed table-printing procedure for each pass. It reads only the local input. -/
noncomputable def printer (mode : Pass) : Statement code (fun x =>
    body mode x.1.1 x.2.2 (index x 0) (offset x 0) (.index 0)) := by
  let ctx := Procedure.first (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)
  let params := (Procedure.first paramsCode fieldsCode).comp ctx
  let p₁ := (Procedure.first Nat.bits _).comp params
  let p₂₃ := (Procedure.second Nat.bits _).comp params
  let p₂ := (Procedure.first Nat.bits Nat.bits).comp p₂₃
  let p₃ := (Procedure.second Nat.bits Nat.bits).comp p₂₃
  let bf := (Procedure.second paramsCode fieldsCode).comp ctx
  let start := (Procedure.first Nat.bits _).comp bf
  let tail := (Procedure.second Nat.bits _).comp bf
  let base := (Procedure.first Nat.bits _).comp tail
  let sc := (Procedure.second Nat.bits _).comp tail
  let stride := (Procedure.first Nat.bits Nat.bits).comp sc
  let count := (Procedure.second Nat.bits Nat.bits).comp sc
  let item := Procedure.second (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)
  let ord := (Procedure.first Nat.bits Typed.factor).comp item
  let fac := (Procedure.second Nat.bits Typed.factor).comp item
  let loopIndex k := constAddr code (.index k)
  let i k := addAddr (addAddr (litAddr start) (mulAddr (loopIndex k) (litAddr count))) (litAddr ord)
  let o k := addAddr (litAddr base) (mulAddr (loopIndex k) (litAddr stride))
  cases mode with
  | signed => exact factorBodyStmt (idx := fun x => index x 0) (Procedure.constant code Nat.bits 0) fac (o 0) (loopIndex 0)
  | range => exact rangeBodyStmt p₁ fac (o 0)
  | gadget =>
    exact gadgetStepStmt (idx := fun x => index x 0) (off := fun x => offset x 0)
      (copy := fun _ => .index 0) p₁ p₂ p₃ fac (i 1) (o 1)

/-- A uniform bound on the actual native cost and both local port words. Its degree is a
constant of the fixed finite procedure, independent of the directory, wire bank and input order. -/
theorem printer_meter (mode : Pass) : ∃ C j : ℕ, ∀ x : Input,
    (printer mode).meter x ≤ C*((code x).length+1)^j := by
  let p := printer mode
  refine ⟨4*(p.bound.eval 1+1),p.bound.natDegree+1,?_⟩
  intro x
  have hc := p.cost_pow x (Nat.le_refl _)
  have hout := p.output_length_le x
  have hb := Procedure.clock_eval_pow p.bound (code x).length
  have h1 : (code x).length+1 ≤ ((code x).length+1)^(p.bound.natDegree+1) :=
    Nat.le_self_pow (by omega) _
  have h2 : ((code x).length+1)^p.bound.natDegree ≤ ((code x).length+1)^(p.bound.natDegree+1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := Nat.mul_le_mul_left (p.bound.eval 1) h2
  change p.cost x+(code x).length+_+1 ≤ _
  change _ ≤ (code x).length+p.bound.eval (code x).length at hout
  nlinarith only [hc,hout,hb,h1,h3,Nat.zero_le (p.bound.eval 1 * ((code x).length+1)^(p.bound.natDegree+1))]

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLocalSweep.lean
section

/-! # Preparing short per-factor packets during the private site scan

The sweep parameters are computed before its box traversal. Each box materializes its
start, base, stride, factor count and copy count, and retains its one-copy factor list.
A factor invocation then receives only the block header, its own ordinal and its own table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram
open private sweep_eq_sequence from OAI.Computability.BorderVNP.CellProfileEmitRows

/-- Sweep parameters, starting occurrence and a single resolved box. -/
abbrev BlockArg := Params × ℕ × BoxBlock

/-- Materialized block header, copy count and its one-copy list of factors. -/
abbrev BlockData := (Params × BlockFields) × (ℕ × List Factor)

/-- Encode the sweep parameters, starting occurrence and box for a single visit. -/
abbrev blockArgCode := prodCode paramsCode (prodCode Nat.bits blockCode)
/-- Encode the parameters and materialized block fields together with the copy count and
the factor list for one copy. -/
abbrev blockDataCode := prodCode (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))

/-- Compute the fields shared across the factors of one repeated box. -/
def prepare (b : BlockArg) : BlockData :=
  ((b.1,b.2.1,b.2.2.base,b.2.2.stride,b.2.2.factors.length),b.2.2.copies,b.2.2.factors)

/-- Actual procedure reading a box and computing its factor count once before the factor loop. -/
noncomputable def prepareBlock : Procedure blockArgCode blockDataCode prepare := by
  let p := Procedure.first paramsCode (prodCode Nat.bits blockCode)
  let tail := Procedure.second paramsCode (prodCode Nat.bits blockCode)
  let start := (Procedure.first Nat.bits blockCode).comp tail
  let box := (Procedure.second Nat.bits blockCode).comp tail
  let fs := blockFactors.comp box
  let count := (Procedure.listLength Typed.factor (.truth [] [])).comp fs
  let fields := start.pair ((blockBase.comp box).pair ((blockStride.comp box).pair count))
  exact (p.pair fields).pair ((blockCopies.comp box).pair fs)

/-- Project one short factor packet from an indexed traversal of the stored one-copy list. -/
noncomputable def itemPacket : Procedure (prodCode blockDataCode (prodCode Nat.bits Typed.factor)) code
    (fun x => (x.1.1,x.2)) := by
  let owner := Procedure.first blockDataCode (prodCode Nat.bits Typed.factor)
  let ctx := (Procedure.first (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))).comp owner
  exact ctx.pair (Procedure.second blockDataCode (prodCode Nat.bits Typed.factor))

/-- The precise command tree printed from prepared scalar fields and the list of factors. -/
def blockTree (mode : Pass) (b : BlockData) : Stmt :=
  .loop (.lit b.2.1) (sequence (b.2.2.zipIdx.map (fun fj =>
    body mode b.1.1 fj.1 (index (b.1,fj.2,fj.1) 0) (offset (b.1,fj.2,fj.1) 0) (.index 0))))

/-- Print one loop header and each stored factor's one-copy body. -/
noncomputable def blockPrinter (mode : Pass) : Statement blockDataCode (blockTree mode) := by
  let t := Procedure.second (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))
  let copies := (Procedure.first Nat.bits (listCode Typed.factor)).comp t
  let fs := (Procedure.second Nat.bits (listCode Typed.factor)).comp t
  let row := (printer mode).comp itemPacket
  let cmds := sequenceMapIdx (f := fun (b : BlockData) j f => body mode b.1.1 f
    (index (b.1,j,f) 0) (offset (b.1,j,f) 0) (.index 0)) (.truth [] []) fs row
  exact loopStmt (litAddr copies) cmds

/-- The prepared box printer emits precisely its original sparse fragment. -/
noncomputable def fragment (mode : Pass) : Statement blockArgCode (fun b =>
    b.2.2.fragment b.2.1 (body mode b.1)) := by
  have eq (b : BlockArg) : blockTree mode (prepare b) = b.2.2.fragment b.2.1 (body mode b.1) := rfl
  exact ((blockPrinter mode).comp prepareBlock).congrFun (fun x => congrArg (CellMacro.Generator.serialized 8) (eq x))

/-- Native box visit input. Its first part is the already prepared sweep parameter tuple. -/
abbrev SweepInput := Params × Directory

/-- Encode the fixed sweep parameters and the directory to traverse. -/
abbrev sweepCode := prodCode paramsCode Typed.directory
/-- Extend a sweep input with the index and contents of the box being visited. -/
abbrev visitCode := prodCode sweepCode (prodCode Nat.bits blockCode)

/-- Find the globally correct start of this particular block and transfer its local tuple. -/
noncomputable def visitPacket : Procedure visitCode blockArgCode (fun x =>
    (x.1.1,(((x.1.2.blocks).take x.2.1).map fun b => b.copies*b.factors.length).sum,x.2.2)) := by
  let owner := Procedure.first sweepCode (prodCode Nat.bits blockCode)
  let item := Procedure.second sweepCode (prodCode Nat.bits blockCode)
  let p := (Procedure.first paramsCode Typed.directory).comp owner
  let d := (Procedure.second paramsCode Typed.directory).comp owner
  let i := (Procedure.first Nat.bits blockCode).comp item
  let b := (Procedure.second Nat.bits blockCode).comp item
  let start := getBlockStart.comp (d.pair i)
  exact p.pair (start.pair b)

/-- Mathematical visit addressed by an indexed box row. -/
def visitTree (mode : Pass) (x : SweepInput) (j : ℕ) (b : BoxBlock) : Stmt :=
  b.fragment (((x.2.blocks.take j).map fun t => t.copies*t.factors.length).sum) (body mode x.1)

/-- Prepare and run this particular visited box. -/
noncomputable def visitStmt (mode : Pass) : Statement visitCode (fun x => visitTree mode x.1 x.2.1 x.2.2) :=
  ((fragment mode).comp visitPacket).congrFun (fun _ => rfl)

private theorem visit_sequence (mode : Pass) (x : SweepInput) :
    sequence (x.2.blocks.zipIdx.map (fun bj => visitTree mode x bj.2 bj.1)) =
      sweep (body mode x.1) x.2.blocks 0 := by
  rw [sweep_eq_sequence,List.mapIdx_eq_zipIdx_map]
  simp only [Nat.zero_add,visitTree]

/-- Sweep the boxes in public order, with fixed precomputed sweep parameters. -/
noncomputable def sweepPrinter (mode : Pass) : Statement sweepCode (fun x => sweep (body mode x.1) x.2.blocks 0) := by
  let blocks := getBlocks.comp (Procedure.second paramsCode Typed.directory)
  let out := sequenceMapIdx (f := visitTree mode) (⟨0,0,0,[]⟩ : BoxBlock) blocks (visitStmt mode)
  exact out.congrFun (fun x => congrArg (CellMacro.Generator.serialized 8) (visit_sequence mode x))

/-- Prepare parameters once from the caller and run the fixed local-packet sweep. -/
noncomputable def sweepStmt {α : Type} {ea : α → List Bool} {dir : α → Directory} {ps : α → Params}
    (mode : Pass) (hd : Procedure ea Typed.directory dir) (hp : Procedure ea paramsCode ps) :
    Statement ea (fun x => sweep (body mode (ps x)) (dir x).blocks 0) :=
  (sweepPrinter mode).comp (hp.pair hd)

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLocalFactorLength.lean
section

/-! # Binary input length and native clock for a single private factor

The local factor call quotes the sweep parameters, the four block fields, the ordinal,
and the actual factor. Its input length is linear in the scalar count and the largest
binary width, including the stored gadget identifiers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

open private list_length_le port_length_le from OAI.Computability.BorderVNP.CellTypedRecordSize
open private factor_length_le from OAI.Computability.BorderVNP.CellPacketPhysical

private theorem naturals_width (xs : List ℕ) {U : ℕ} (h : ∀ x ∈ xs, x ≤ U) :
    (Typed.naturals xs).length ≤ xs.length*(2*U.size+2)+1 :=
  list_length_le Nat.bits xs U.size fun x hx => by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (h x hx)

private theorem booleans_width (xs : List Bool) :
    (Typed.booleans xs).length ≤ xs.length*4+1 :=
  list_length_le Procedure.boolCode xs 1 (fun _ _ => le_rfl)

/-- The typed encoding of a factor scales with its transported scalar count,
including every stored gadget ID. -/
theorem typed_factor_length (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 32*(factor f).length*(U.size+1) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨_,hw⟩,_⟩ := hf
    have w := naturals_width ws hw
    have r := booleans_width rs
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil,List.length_map]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | gadget ws rs =>
    obtain ⟨⟨_,hw⟩,hr⟩ := hf
    have w := naturals_width ws hw
    have r := naturals_width rs hr
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | unary i p =>
    obtain ⟨⟨_,hi,hp⟩,_⟩ := hf
    have h := Nat.size_le_size hi
    have hp' := port_length_le p hp
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      Nat.size_eq_bits_len]
    change _ ≤ 32*5*(U.size+1)
    omega

/-- The same typed factor size charged to its one-copy table mass. -/
theorem typed_factor_length_of_mass (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 160*f.staticMass*(U.size+1) := by
  exact (typed_factor_length f hf).trans (by
    calc 32*(factor f).length*(U.size+1) ≤ 32*(5*f.staticMass)*(U.size+1) :=
           Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (factor_length_le f))
         _ = _ := by ring)

/-- A fixed bound for both matrix dimensions bounds the raw one-factor packet. -/
theorem factor_words_of_tableBound (f : Factor) {A : ℕ} (ht : f.TableBound A) :
    (factor f).length ≤ 5*(A+1) := by
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs =>
    obtain ⟨hw,hr⟩ := ht
    simp only [factor,vector,List.length_cons,List.length_append,List.length_nil,List.length_map]
    omega
  | unary i p => change 5 ≤ 5*(A+1); omega

namespace Emit.Local

/-- The three sweep parameters, four block fields and factor ordinal fit in the numeric bound. -/
def ScalarFields (x : Input) (U : ℕ) : Prop :=
  x.1.1.1 ≤ U ∧ x.1.1.2.1 ≤ U ∧ x.1.1.2.2 ≤ U ∧
  x.1.2.1 ≤ U ∧ x.1.2.2.1 ≤ U ∧ x.1.2.2.2.1 ≤ U ∧ x.1.2.2.2.2 ≤ U ∧ x.2.1 ≤ U

/-- Exact local tuple length, with a separator allowance, is bounded by the table
dimension and maximum binary scalar width. -/
theorem code_length (x : Input) {A U : ℕ} (hs : ScalarFields x U)
    (hf : FactorFields x.2.2 U) (ht : x.2.2.TableBound A) :
    (code x).length+1 ≤ 512*(A+1)*(U.size+1) := by
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈⟩ := hs
  have h := (typed_factor_length x.2.2 hf).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 32 (factor_words_of_tableBound x.2.2 ht)))
  simp only [code,paramsCode,fieldsCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  nlinarith only [h,Nat.size_le_size s₁,Nat.size_le_size s₂,Nat.size_le_size s₃,
    Nat.size_le_size s₄,Nat.size_le_size s₅,Nat.size_le_size s₆,Nat.size_le_size s₇,
    Nat.size_le_size s₈,Nat.zero_le (A*U.size),Nat.zero_le A,Nat.zero_le U.size]

/-- The native printer depends polynomially on the actual binary scalar width.
This applies also to marker IDs whose numerical values exceed a polynomial
in the input order. -/
theorem printer_meter_fields_width (mode : Pass) (A : ℕ) :
    ∃ C j : ℕ, ∀ (x : Input) (U : ℕ),
      ScalarFields x U → FactorFields x.2.2 U → x.2.2.TableBound A →
      (printer mode).meter x ≤ C*(U.size+1)^j := by
  obtain ⟨C,j,hm⟩ := printer_meter mode
  refine ⟨C*(512*(A+1))^j,j,fun x U hs hf ht => ?_⟩
  exact (hm x).trans (by
    calc C*((code x).length+1)^j ≤ C*(512*(A+1)*(U.size+1))^j :=
           Nat.mul_le_mul_left C (Nat.pow_le_pow_left (code_length x hs hf ht) j)
         _ = _ := by rw [mul_pow,Nat.mul_assoc])

/-- A polynomial bound on field widths suffices for one native local factor,
irrespective of the numerical values represented by the marker words. -/
theorem printer_meter_width_scale (mode : Pass) (A B k : ℕ) :
    ∃ C j : ℕ, ∀ (x : Input) (U L : ℕ), U.size+1 ≤ B*(L+1)^k →
      ScalarFields x U → FactorFields x.2.2 U → x.2.2.TableBound A →
      (printer mode).meter x ≤ C*(L+1)^j := by
  obtain ⟨C,j,h⟩ := printer_meter_fields_width mode A
  refine ⟨C*B^j,k*j,fun x U L hscale hs hf ht => ?_⟩
  exact (h x U hs hf ht).trans (by
    calc C*(U.size+1)^j ≤ C*(B*(L+1)^k)^j :=
           Nat.mul_le_mul_left C (Nat.pow_le_pow_left hscale j)
         _ = _ := by rw [mul_pow,pow_mul,Nat.mul_assoc])

/-- A fixed-dimensional local table with polynomially bounded scalar values
takes only polynomial time in the binary size of the order to print on its
actual native stack program. -/
theorem printer_meter_polynomial_fields (mode : Pass) (A B k : ℕ) :
    ∃ C j : ℕ, ∀ (n U : ℕ) (x : Input), U ≤ B*(n+2)^k →
      ScalarFields x U → FactorFields x.2.2 U → x.2.2.TableBound A →
      (printer mode).meter x ≤ C*(n.size+1)^j := by
  obtain ⟨C,j,h⟩ := printer_meter_width_scale mode A (B.size+k+1) 1
  refine ⟨C,j,fun n U x hu hs hf ht => h x U n.size ?_ hs hf ht⟩
  have hwidth := CellMacro.Generator.size_of_polynomial_field hu
  simp only [pow_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hwidth ⊢
  omega

end Emit.Local
end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTypedDirectorySize.lean
section

/-! # Physical size of the private compiler's typed directory

Each nested list quotes its elements and contributes one empty-list tag.
The scalar transport has one count field per list. Charging those tags against
the transported fields controls the real compiler input even for empty boxes
and empty reported words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

private theorem list_charge {α : Type} (raw : α → List ℕ) (enc : α → List Bool) (xs : List α)
    {C W : ℕ} (hW : 0 < W) (hr : ∀ x ∈ xs, 0 < (raw x).length)
    (he : ∀ x ∈ xs, (enc x).length ≤ C*(raw x).length*W) :
    (listCode enc xs).length ≤ (2*C+2)*(fieldList raw xs).length*W := by
  induction xs with
  | nil =>
    change 1 ≤ (2*C+2)*1*W
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | cons x xs ih =>
    have hx := he x List.mem_cons_self
    have hpos := hr x List.mem_cons_self
    have htail := ih (fun z hz => hr z (.tail _ hz)) (fun z hz => he z (.tail _ hz))
    have hlen : (fieldList raw (x::xs)).length = (raw x).length + (fieldList raw xs).length := by
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,Nat.add_assoc]
    rw [listCode_length_cons,hlen,Nat.mul_add,Nat.add_mul]
    apply Nat.add_le_add _ htail
    calc 2*(enc x).length+2 ≤ 2*(C*(raw x).length*W)+2*((raw x).length*W) := by
           have h := Nat.mul_pos hpos hW
           omega
         _ = _ := by ring

private theorem typed_vector (bs : List ℕ) {U : ℕ} (h : ∀ i ∈ bs, i ≤ U) :
    (Typed.naturals bs).length ≤ 4*(vector bs).length*(U.size+1) := by
  have hh := list_charge (fun i : ℕ => [i]) Nat.bits bs (C := 1) (W := U.size+1)
    (by omega) (fun _ _ => by simp)
    (fun i hi => by simp only [List.length_singleton,Nat.size_eq_bits_len,Nat.one_mul]; have := Nat.size_le_size (h i hi); omega)
  have hv : fieldList (fun i : ℕ => [i]) bs = vector bs := by simp [fieldList,vector]
  simpa only [hv] using hh

/-- The complete typed CQF directory has length linear in its scalar count and largest
field width. Every stored factor is charged, including factors in unreferenced boxes. -/
theorem typed_directory_length (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (Typed.directory D).length ≤ 300*(words D p).length*(U.size+1) := by
  let W := U.size+1
  have hW : 0 < W := by dsimp [W]; omega
  have hf (f : Factor) : 0 < (factor f).length := by cases f <;> simp [factor,port,vector]
  have hr (r : Record) : 0 < (record r).length := by cases r <;> simp [record,port,vector,fieldList]
  have hbox (fs : List Factor) (hm : fs ∈ D.boxes) :
      (listCode Typed.factor fs).length ≤ 66*(fieldList factor fs).length*W :=
    list_charge factor Typed.factor fs (C := 32) hW (fun f _ => hf f)
      (fun f hf' => typed_factor_length f ((h.boxes fs hm).2 f hf'))
  have hb := list_charge (fieldList factor) (listCode Typed.factor) D.boxes (C := 66) hW
    (fun fs _ => by simp [fieldList]) hbox
  have hrec := list_charge record Typed.record D.records (C := 64) hW (fun r _ => hr r)
    (fun r hm => typed_record_length r (h.records r hm))
  have hrep := list_charge vector Typed.naturals D.reportedCounts (C := 4) hW
    (fun bs _ => by simp [vector]) (fun bs hm => typed_vector bs ((h.reports bs hm).2))
  simp only [Typed.directory,prodCode,pairBits_length,words,List.length_append,List.length_singleton]
  change _ ≤ 300*(1+_+_+_)*W
  rw [show 300*(1+(fieldList (fieldList factor) D.boxes).length+(fieldList record D.records).length+
      (fieldList vector D.reportedCounts).length)*W =
      300*W+300*((fieldList (fieldList factor) D.boxes).length*W)+300*((fieldList record D.records).length*W)+
      300*((fieldList vector D.reportedCounts).length*W) by ring]
  rw [Nat.mul_assoc] at hb hrec hrep
  omega

/-- The private-wire count precedes the directory as one canonical quoted scalar. -/
theorem typed_input_length (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (Typed.input (p,D)).length ≤ 320*(words D p).length*(U.size+1) := by
  have hd := typed_directory_length D p h
  have hp := Nat.size_le_size h.privateWires
  have hw : 0 < (words D p).length := by simp [words]
  have hW := Nat.le_mul_of_pos_left (U.size+1) hw
  simp only [Typed.input,prodCode,pairBits_length,Nat.size_eq_bits_len]
  rw [Nat.mul_assoc] at hd ⊢
  omega

private theorem static_size (D : Directory) (p : ℕ) {A M U B j n C T : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (hu : U ≤ B*(n+2)^j)
    (hT : T ≤ C*(words D p).length*(U.size+1)) :
    T ≤ C*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1) := by
  have h₁ := words_length_from_static D p hs hstore
  have h₂ := CellMacro.Generator.size_of_polynomial_field hu
  have hw : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  calc T ≤ C*(words D p).length*(U.size+1) := hT
       _ ≤ C*((8*A+4)*(M+1)^2)*((B.size+j+1)*(n.size+1)) :=
         Nat.mul_le_mul (Nat.mul_le_mul_left C h₁) hw
       _ = _ := by ring

/-- The complete typed directory occupies quadratic local-load space times one binary-width factor. -/
theorem typed_directory_length_static (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) :
    (Typed.directory D).length ≤ 300*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1) :=
  static_size D p hs hstore hu (typed_directory_length D p h)

/-- The same static scale bounds the complete typed input to the finite compiler. -/
theorem typed_input_length_static (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) :
    (Typed.input (p,D)).length ≤ 320*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1) :=
  static_size D p hs hstore hu (typed_input_length D p h)

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellProfileEmit.lean
section

/-! # Complete native profile-record descriptor emission

The public record is represented by the five typed fields after its three tag
bits. Each static histogram entry and route is visited exactly once while
constructing the compact private generator input. Iterations over copies,
candidate counts and lanes belong to the emitted commands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Emit the complete locally scoped profile checker from its dynamic physical fields. -/
noncomputable def profileProgram {c w : α → ℕ} {p : α → Port} {h : α → List ℕ} {rs : α → List Route}
    (hc : Procedure ea Nat.bits c) (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (hh : Procedure ea Typed.naturals h) (hr : Procedure ea (listCode Typed.route) rs) :
    Statement ea (fun x => profileRow (c x) (p x) (w x) (h x) (rs x)) := by
  let n := (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp hh
  let nbin := Procedure.unaryToBits.comp n
  let size := profileAux hc nbin
  let range := profileRange size hc hp hw n
  let zero := Procedure.constant ea Nat.bits 0
  let ctx := Procedure.first ea (prodCode Nat.bits Nat.bits)
  let pair := Procedure.second ea (prodCode Nat.bits Nat.bits)
  let idx := (Procedure.first ..).comp pair
  let adv := (Procedure.second ..).comp pair
  let term := profileTerm (zero.comp ctx) (size.comp ctx) (hc.comp ctx) (hp.comp ctx) (hw.comp ctx) idx adv
  let terms := sequenceMapIdx (f := fun x t a => Profile.termGen 0 (Profile.auxSize (c x) (h x).length)
    (c x) (p x) (w x) t a) 0 hh term
  let ctx' := Procedure.first ea Typed.route
  let route := profileRoute (zero.comp ctx') (size.comp ctx') (hc.comp ctx') (hp.comp ctx')
    (hw.comp ctx') (nbin.comp ctx') (Procedure.second ea Typed.route)
  let routes := sequenceMap (f := fun x r => Profile.routeGen 0 (Profile.auxSize (c x) (h x).length)
    (c x) (p x) (w x) (h x).length r) (⟨0,0,⟨0,0,0⟩,⟨0,0,0⟩⟩ : Route) hr route
  exact scopedFlags size (seqStmt range (seqStmt terms routes))

/-- On the ordinary binary packet encoding the emitted width is clipped to the available
histogram length; all genuine crossing profiles satisfy this bound. -/
noncomputable def profilePacket : Statement ProfileData.code (fun x =>
    profileRow x.1 x.2.1 (min x.2.2.2.1.length x.2.2.1) x.2.2.2.1 x.2.2.2.2) := by
  let p := Procedure.identity ProfileData.code
  exact profileProgram (ProfileData.copies p) (ProfileData.selector p) (ProfileData.clippedWidth p)
    (ProfileData.histogram p) (ProfileData.routes p)

/-- For all well-formed source widths, the output is the exact serialization of the
original public profile record guard. No further public padding bits are required. -/
noncomputable def profileRecord {d : α → ProfileData.Data} (hd : Procedure ea ProfileData.code d)
    (boxes : α → List (List Factor)) (hw : ∀ x, (d x).2.2.1 ≤ (d x).2.2.2.1.length) :
    Statement ea (fun x => recordGuard (boxes x)
      (.profile (d x).1 (d x).2.1 (d x).2.2.1 (d x).2.2.2.1 (d x).2.2.2.2)) :=
  (profilePacket.comp hd).congrFun (fun x => by
    change CellMacro.Generator.serialized 8 (profileRow _ _ (min _ _) _ _) = _
    rw [min_eq_right (hw x)]
    rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellRecordEmit.lean
section

/-! # The complete native serializer of public cell wiring guards

The public directory supplies four tagged record payloads. Box references compare
their ID with the real number of stored private box descriptions. Profiles use
their finite histogram to bound the iteration needed to print selector tests.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

/-- Source encoding for zero pinning. -/
abbrev zeroCode := prodCode Nat.bits (prodCode Nat.bits Typed.port)

/-- Source encoding for range equality. -/
abbrev equalCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))

private noncomputable def zeroPayload : Statement zeroCode (fun x => zeroRow x.1 x.2.1 x.2.2) := by
  let copies := Procedure.first Nat.bits (prodCode Nat.bits Typed.port)
  let rest := Procedure.second Nat.bits (prodCode Nat.bits Typed.port)
  let lanes := (Procedure.first ..).comp rest
  let port := (Procedure.second ..).comp rest
  let addr := portAddr port (constAddr zeroCode (.index 1)) (constAddr zeroCode (.index 0))
  exact loopStmt (litAddr copies) (loopStmt (litAddr lanes) (guardBool (notBool (wireBool addr))))

private noncomputable def equalPayload : Statement equalCode (fun x => equalRow x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let copies := Procedure.first Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let rest := Procedure.second Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let lanes := (Procedure.first ..).comp rest
  let ports := (Procedure.second ..).comp rest
  let a := (Procedure.first ..).comp ports
  let b := (Procedure.second ..).comp ports
  let i := constAddr equalCode (.index 1)
  let k := constAddr equalCode (.index 0)
  let guard := guardBool (equalBool (wireBool (portAddr a i k)) (wireBool (portAddr b i k)))
  exact loopStmt (litAddr copies) (loopStmt (litAddr lanes) guard)

private def isBox : Record → Bool
  | .box .. => true
  | _ => false

private def boxId : Record → ℕ
  | .box i .. => i
  | _ => 0

private noncomputable def getIsBox : Procedure Typed.record boolCode isBox := by
  let tag := Procedure.casesSum (Procedure.constant zeroCode boolCode false)
    (Procedure.casesSum (Procedure.constant equalCode boolCode false)
      (Procedure.casesSum (Procedure.constant refCode boolCode true) (Procedure.constant ProfileData.code boolCode false)))
  exact (tag.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

private noncomputable def getBoxId : Procedure Typed.record Nat.bits boxId := by
  let get := Procedure.casesSum (Procedure.constant zeroCode Nat.bits 0) (Procedure.casesSum
    (Procedure.constant equalCode Nat.bits 0) (Procedure.casesSum (Procedure.first Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits)))
      (Procedure.constant ProfileData.code Nat.bits 0)))
  exact (get.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

private def fieldGuard (r : Record) : Stmt :=
  match r with
  | .box .. => .nil
  | _ => recordGuard [] r.clipProfile

private noncomputable def fieldGuardP : Statement Typed.record fieldGuard := by
  let select := Procedure.casesSum zeroPayload (Procedure.casesSum equalPayload
    (Procedure.casesSum (constStmt refCode .nil) profilePacket))
  exact (select.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

/-- The guard of one record needs only the scalar number of available boxes. -/
def countedGuard (n : ℕ) (r : Record) : Stmt :=
  match r with
  | .box i .. => (Term.lit (decide (i<n))).guard
  | _ => fieldGuard r

/-- The leaf serializer receives only a box count and one physical record. -/
noncomputable def smallGuard : Statement (prodCode Nat.bits Typed.record) (fun x => countedGuard x.1 x.2) := by
  let n := Procedure.first Nat.bits Typed.record
  let row := Procedure.second Nat.bits Typed.record
  let box := guardBool (literalBool (Procedure.binaryLt.comp ((getBoxId.comp row).pair n)))
  let fields := fieldGuardP.comp row
  let pick := Procedure.conditional (getIsBox.comp row) box fields
  exact pick.congrFun (by intro ⟨i,r⟩; cases r <;> rfl)

/-- The isolated leaf uses exactly the same box-presence condition as the original checker. -/
theorem countedGuard_eq (boxes : List (List Factor)) (r : Record) :
    countedGuard boxes.length r = recordGuard boxes r.clipProfile := by cases r <;> rfl

/-- Count the actual stored boxes once before traversing any public record. -/
noncomputable def getBoxCount : Procedure Typed.directory Nat.bits (fun d => d.boxes.length) :=
  (Procedure.listLength (listCode Typed.factor) []).comp getBoxes

/-- Print one physical wiring guard, looking up the directory extent for the box-ID case. -/
noncomputable def getRecordGuard : Statement (prodCode Typed.directory Typed.record)
    (fun x => recordGuard x.1.boxes x.2.clipProfile) :=
  (smallGuard.comp ((getBoxCount.comp (Procedure.first Typed.directory Typed.record)).pair
    (Procedure.second Typed.directory Typed.record))).congrFun (fun x => congrArg (CellMacro.Generator.serialized 8)
      (countedGuard_eq x.1.boxes x.2))

/-- The fixed, deterministic record translator traverses the public list in its
actual order. It forwards one binary scalar and the current record to each leaf. -/
noncomputable def getRecordGuards : Statement Typed.directory (fun D => D.clipProfiles.recordGuards) := by
  let gather := getBoxCount.pair getRecords
  let rows := (Procedure.listMapWith (f := fun n r => CellMacro.Generator.serialized 8 (countedGuard n r))
    (.box 0 0 0 0) [] smallGuard).comp gather
  exact (Procedure.listJoinWords.comp rows).congrFun (fun x => by
    change (x.records.map (fun r => CellMacro.Generator.serialized 8 (countedGuard x.boxes.length r))).flatten = _
    simp only [countedGuard_eq,Directory.recordGuards,Directory.clipProfiles,serialized_sequence_list,
      List.flatMap_def,List.map_map]
    rfl)

/-- On directories whose profiles come from the crossing construction, the emitted word
is exactly the serialization of the original unmodified record sequence. -/
noncomputable def getValidRecordGuards : Statement (fun D : {d : Directory // d.ProfileWidths} => Typed.directory D.val)
    (fun D => D.val.recordGuards) :=
  (getRecordGuards.precompose Subtype.val).congrFun (fun x => by
    change CellMacro.Generator.serialized 8 x.val.clipProfiles.recordGuards = _
    rw [x.val.clipProfiles_eq x.property])

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLocalFinish.lean
section

/-! # The finite checker for a single local subtotal word

The checker receives the prefix-table base, physical offset, occurrence cap, and
addresses of the bits of one reported count. It does not read the rest of the
cell directory. This makes its full polynomial clock depend only on these fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Finish

open ExactQuantumFactoring.BitStackProgram

/-- Prefix base, relocated-data offset, total occurrence count, and the original
little-endian wires of one binary subtotal. -/
abbrev Input := ℕ × ℕ × ℕ × List ℕ

/-- The actual four-field stack encoding of one terminal check. -/
abbrev code := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))

/-- Fixed deterministic printer of the compact native subtotal statement. -/
noncomputable def printer : Statement code (fun x => finishCount x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let base := Procedure.first Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))
  let rest := Procedure.second Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))
  let off := (Procedure.first Nat.bits _).comp rest
  let pair := (Procedure.second Nat.bits (prodCode Nat.bits Typed.naturals)).comp rest
  let cap := (Procedure.first Nat.bits Typed.naturals).comp pair
  let bits := (Procedure.second Nat.bits Typed.naturals).comp pair
  exact finishCountStmt base off cap bits

/-- Gathering the local arguments and invoking the fixed printer emits exactly
the source check, including empty words and every candidate above the bit mask. -/
noncomputable def localStmt {A : Type} {ea : A → List Bool} {base off cap : A → ℕ} {bits : A → List ℕ}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off)
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => finishCount (base x) (off x) (cap x) (bits x)) :=
  (printer.comp (hb.pair (ho.pair (hc.pair hs)))).congrFun (fun _ => rfl)

/-- The word's encoded length is linear in the number of addresses times
their maximum binary length. -/
theorem code_length_le (x : Input) {W B : ℕ} (hw : x.2.2.2.length ≤ W)
    (hb : x.1.bits.length ≤ B) (ho : x.2.1.bits.length ≤ B) (hc : x.2.2.1.bits.length ≤ B)
    (hbits : ∀ i ∈ x.2.2.2, i.bits.length ≤ B) :
    (code x).length+1 ≤ 10*(W+1)*(B+1) := by
  have h := listCode_length_map_bound Nat.bits id x.2.2.2 B hbits
  simp only [List.map_id_fun,id_eq] at h
  have hm := Nat.mul_le_mul_right (2*B+2) hw
  simp only [code,prodCode,pairBits_length,Typed.naturals]
  rw [show 10*(W+1)*(B+1) = 10*(W*(B+1))+10*(B+1) by ring]
  rw [show 2*B+2 = 2*(B+1) by ring,Nat.mul_left_comm _ 2,Nat.mul_left_comm W 2] at hm
  rw [show 2*B+2 = 2*(B+1) by ring,Nat.mul_left_comm _ 2] at h
  omega

/-- Any polynomial bound on the number and binary lengths of one report's
fields yields a polynomial in that same logarithmic scale for the actual local
printer. The constants do not depend on the larger directory. -/
theorem printer_polylog (C j : ℕ) : ∃ A k : ℕ, ∀ (x : Input) (L : ℕ),
    x.2.2.2.length ≤ C*(L+1)^j → x.1.bits.length ≤ C*(L+1)^j →
    x.2.1.bits.length ≤ C*(L+1)^j → x.2.2.1.bits.length ≤ C*(L+1)^j →
    (∀ i ∈ x.2.2.2, i.bits.length ≤ C*(L+1)^j) → printer.meter x ≤ A*(L+1)^k := by
  let d := printer.bound.natDegree+1
  let A := 10*(C+1)^2
  refine ⟨(2*printer.bound.eval 1+2)*A^d, (2*j)*d, fun x L hw hb ho hc hs => ?_⟩
  let R := (L+1)^j
  have hR : 1 ≤ R := Nat.one_le_pow j _ (Nat.succ_pos _)
  have hlen := code_length_le x hw hb ho hc hs
  change _ ≤ 10*(C*R+1)*(C*R+1) at hlen
  have hbnd : C*R+1 ≤ (C+1)*R := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hscale : (code x).length+1 ≤ A*(L+1)^(2*j) := by
    apply hlen.trans
    calc 10*(C*R+1)*(C*R+1) ≤ 10*((C+1)*R)*((C+1)*R) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hbnd) hbnd
         _ = A*(L+1)^(2*j) := by dsimp [A,R]; rw [two_mul,pow_add]; ring
  have h1 : (code x).length+1 ≤ ((code x).length+1)^d := Nat.le_self_pow (by dsimp [d]; omega) _
  have hcost := printer.cost_pow x (show printer.bound.natDegree ≤ d by dsimp [d]; omega)
  have hout := printer.output_length_le_cost x
  simp only [id_eq] at hout
  have htop : printer.meter x ≤ (2*printer.bound.eval 1+2)*((code x).length+1)^d := by
    rw [Nat.add_mul,Nat.mul_assoc]; simp only [Procedure.meter,id_eq]; omega
  apply htop.trans
  have hh := Nat.pow_le_pow_left hscale d
  rw [Nat.mul_pow,← Nat.pow_mul] at hh
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hh

/-- The outer invocation pays only the four source routines and the actual
clock of the fixed printer on the gathered fields. -/
theorem local_meter {A : Type} {ea : A → List Bool} {base off cap : A → ℕ} {bits : A → List ℕ}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off)
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea Typed.naturals bits) (x : A) :
    (localStmt hb ho hc hs).meter x ≤ 10^32*(hb.meter x+ho.meter x+hc.meter x+hs.meter x+
      printer.meter (base x,off x,cap x,bits x)) := by
  have h₁ := Procedure.meter_pair hc hs x
  have h₂ := Procedure.meter_pair ho (hc.pair hs) x
  have h₃ := Procedure.meter_pair hb (ho.pair (hc.pair hs)) x
  apply (Procedure.meter_comp printer (hb.pair (ho.pair (hc.pair hs))) x).trans
  change 6*((hb.pair (ho.pair (hc.pair hs))).meter x+printer.meter (base x,off x,cap x,bits x)) ≤ _
  omega

end CellSparse.Packet.Emit.Finish

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellGadgetEmit.lean
section

/-! # Compiling all reported gadget subtotals on the private bit stacks

Each report visits all box factors in their physical order, checks the resulting
prefix-count rectangle, and consumes the rectangle before the next report.
The finite compiler only materializes a single body per repeated copy loop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}
variable {dir : α → Directory} {label : α → ℕ} {bits : α → List ℕ}

/-- Fixed binary scalar procedure for the local prefix rectangle size. -/
noncomputable def gadgetRectangle : Procedure Nat.bits Nat.bits (fun n => (n+1)*(n+1)) :=
  Procedure.binaryMul.comp ((prefixSucc (Procedure.identity Nat.bits)).pair
    (prefixSucc (Procedure.identity Nat.bits)))

/-- Fixed initialization printer on the binary cap alone. -/
noncomputable def gadgetInit : Statement Nat.bits (fun n => Prefix.initGen 0 n) :=
  prefixInit (Procedure.constant Nat.bits Nat.bits 0) (Procedure.identity Nat.bits)

private noncomputable def rectangle {cap : α → ℕ} (hc : Procedure ea Nat.bits cap) :
    Procedure ea Nat.bits (fun x => (cap x+1)*(cap x+1)) :=
  gadgetRectangle.comp hc

/-- Emit the initialization, all globally indexed transitions, and the terminal
candidate test for one original reported subtotal. -/
noncomputable def gadgetCheckerStmt (hd : Procedure ea Typed.directory dir)
    (hi : Procedure ea Nat.bits label) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => Gadget.checker (dir x) (label x) (bits x)) := by
  let cap := getVisitCount.comp hd
  let aux := rectangle cap
  let zero := Procedure.constant ea Nat.bits 0
  let sweep := Local.sweepStmt .gadget hd (cap.pair (aux.pair hi))
  exact seqStmt (gadgetInit.comp cap) (seqStmt sweep (Finish.localStmt zero aux cap hs))

/-- Emit one subtotal check inside its unique local flag rectangle. -/
noncomputable def gadgetRowStmt (hd : Procedure ea Typed.directory dir)
    (hi : Procedure ea Nat.bits label) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => Gadget.row (dir x) (label x) (bits x)) :=
  scopedFlags (rectangle (getVisitCount.comp hd)) (gadgetCheckerStmt hd hi hs)

/-- Emit each report in the original list order, using its zero-based position
as the gadget identifier and its actual binary count wires. -/
noncomputable def subtotalGuardsStmt (hd : Procedure ea Typed.directory dir) :
    Statement ea (fun x => (dir x).subtotalGuards) := by
  let env := Procedure.first ea (prodCode Nat.bits Typed.naturals)
  let entry := Procedure.second ea (prodCode Nat.bits Typed.naturals)
  let i := (Procedure.first Nat.bits Typed.naturals).comp entry
  let wires := (Procedure.second Nat.bits Typed.naturals).comp entry
  let row := gadgetRowStmt (hd.comp env) i wires
  exact sequenceMapIdx (f := fun x i bs => Gadget.row (dir x) i bs) [] (getReports.comp hd) row

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSubtotalInputs.lean
section

/-! # Inputs and compact output lengths of individual reported subtotal rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

/-- The actual native child invoked by the subtotal pass at one indexed report. -/
noncomputable def reportRow :
    Statement (prodCode Typed.directory (prodCode Nat.bits Typed.naturals))
      (fun x => Gadget.row x.1 x.2.1 x.2.2) := by
  let env := Procedure.first Typed.directory (prodCode Nat.bits Typed.naturals)
  let entry := Procedure.second Typed.directory (prodCode Nat.bits Typed.naturals)
  exact gadgetRowStmt ((Procedure.identity Typed.directory).comp env)
    ((Procedure.first Nat.bits Typed.naturals).comp entry) ((Procedure.second Nat.bits Typed.naturals).comp entry)

private theorem piece_length {T : Type} (f : T → List Bool) (xs : List T) (x : T) (hx : x ∈ xs) :
    (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at hx
  | cons t ts ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Nat.le_add_right ..
    · exact (ih hm).trans (Nat.le_add_left ..)

/-- The serialization of each report row is a contiguous component of the full
private directory serialization. Consequently a size bound on the whole directory
also bounds every true output retained during indexed report compilation. -/
theorem reportRow_output_length (D : Directory) (p : ℕ) (i : Fin D.reportedCounts.length) :
    (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ (serialized 8 (D.program p)).length := by
  have hr : Gadget.row D i D.reportedCounts[i] ∈ D.reportedCounts.zipIdx.map (fun z => Gadget.row D z.2 z.1) :=
    List.mem_map.mpr ⟨(D.reportedCounts[i],i.val),List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt),rfl⟩
  have hs : (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ (serialized 8 D.subtotalGuards).length := by
    rw [Directory.subtotalGuards,serialized_sequence_list]
    exact piece_length _ _ _ hr
  apply hs.trans
  simp only [Directory.program,Directory.checkAssignment,Directory.countGuards,serialized,wire,records_append,List.length_append]
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellGadgetRowCost.lean
section

/-! # The physical charge of one reported subtotal row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure


variable {A : Type} {ea : A → List Bool} {dir : A → Directory} {label : A → ℕ} {bits : A → List ℕ}

-- Keep the closed serialization out of kernel normalization on Lean 4.35.
private opaque scopedGlueSpec : {n : ℕ // n = layoutSize (.lit 0) + (serialized 8 (.fixed .guess)).length +
  (serialized 8 (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))).length+1} := ⟨_, rfl⟩

/-- Total size of the fixed generator templates used to allocate and consume one
local prefix-count rectangle. -/
def scopedGlue : ℕ := scopedGlueSpec.val

private theorem scoped_nat {a b c d e f g m n u i j k t : ℕ} (ht : t = i+j+k+1)
    (ha : a ≤ 10^19*(m+i+1)) (hb : b ≤ 3*(u+j+1)) (hc : c ≤ 3*(u+k+1))
    (hd : d ≤ 10^20*(a+b+1)) (he : e ≤ 10^20*(a+c+1))
    (hf : f ≤ 10^12*(n+e)) (hg : g ≤ 10^12*(d+f)) :
    g ≤ 10^70*(m+n+u+t+1) := by omega

/-- Scoping local flags has affine overhead in the actual scalar and statement
calls. Both fixed loop bodies are printed once, regardless of flag count. -/
theorem meter_scopedFlags {n : A → ℕ} {s : A → Stmt} (hn : Procedure ea Nat.bits n)
    (hs : Statement ea s) (x : A) :
    (scopedFlags hn hs).meter x ≤ 10^70*(hn.meter x+hs.meter x+(ea x).length+scopedGlue+1) := by
  let bound := litAddr hn
  let begin := constStmt ea (.fixed .guess)
  let finish := constStmt ea (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))
  let firstLoop := loopStmt bound begin
  let finalLoop := loopStmt bound finish
  let rest := seqStmt hs finalLoop
  -- Bound the three template lengths symbolically, without normalizing their encodings.
  have cost := scoped_nat (t := scopedGlue) scopedGlueSpec.property
    (meter_litAddr hn x) (meter_constStmt ea (.fixed .guess) x)
    (meter_constStmt ea (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard))) x)
    (meter_loopStmt bound begin x) (meter_loopStmt bound finish x)
    (meter_seqStmt hs finalLoop x) (meter_seqStmt firstLoop rest x)
  exact cost

/-- All genuine child invocations of a reported row, measured on their actual
words. The count and rectangular-scratch routines are charged on one binary
number. The factor sweep and terminal printer each use their own localized input. -/
noncomputable def rowCharge (D : Directory) (i : ℕ) (bs : List ℕ) : ℕ :=
  let cap := D.visitCount
  let aux := (cap+1)*(cap+1)
  getVisitCount.meter D + gadgetRectangle.meter cap + gadgetInit.meter cap +
  (Local.sweepPrinter .gadget).meter ((cap,aux,i),D) + Finish.printer.meter (0,aux,cap,bs)

private theorem row_nat {G R I S F A B C N W Z V K P T Q U Y H : ℕ}
    (hA : A ≤ 6*(N+G)) (hB : B ≤ 6*(A+R)) (hC : C ≤ 3*(Z+1))
    (hP : P ≤ 2*10^9*(B+V)) (hT : T ≤ 2*10^9*(A+P))
    (hQ : Q ≤ 2*10^9*(T+N)) (hU : U ≤ 6*(Q+S))
    (hY : Y ≤ 10^32*(C+B+A+K+F)) (hH : H ≤ 6*(A+I)) :
    10^70*(B+10^12*(H+10^12*(U+Y))+Z+W+1) ≤
      10^140*(N+V+K+Z+W+(G+R+I+S+F)+1) := by omega

/-- The actual full row printer has affine overhead in its genuine local
subcalls, with no polynomial evaluated on the ambient directory by the
constant-size scalar or local finish printers. -/
theorem gadgetRow_meter_le (hd : Procedure ea Typed.directory dir) (hi : Procedure ea Nat.bits label)
    (hs : Procedure ea Typed.naturals bits) (x : A) :
    (gadgetRowStmt hd hi hs).meter x ≤ 10^140*(hd.meter x+hi.meter x+hs.meter x+
      (ea x).length+scopedGlue+rowCharge (dir x) (label x) (bits x)+1) := by
  let D := dir x
  let c := D.visitCount
  let a := (c+1)*(c+1)
  let i := label x
  let bs := bits x
  let cp := getVisitCount.comp hd
  let ax := rectangle cp
  let zero := constant ea Nat.bits 0
  let ai := ax.pair hi
  let ps := cp.pair ai
  let args := ps.pair hd
  let sweep := Local.sweepStmt .gadget hd ps
  let term := Finish.localStmt zero ax cp hs
  let init := gadgetInit.comp cp
  let tail := seqStmt sweep term
  let check := seqStmt init tail
  have h₁ : cp.meter x ≤ 6*(hd.meter x+getVisitCount.meter D) := meter_comp ..
  have h₂ : ax.meter x ≤ 6*(cp.meter x+gadgetRectangle.meter c) := meter_comp ..
  have hz : zero.meter x ≤ 3*((ea x).length+1) := by
    simpa only [show (0 : ℕ).bits = [] by rfl,List.length_nil,Nat.add_zero] using meter_constant ea Nat.bits 0 x
  have hf : term.meter x ≤ 10^32*(zero.meter x+ax.meter x+cp.meter x+hs.meter x+
    Finish.printer.meter (0,a,c,bs)) := Finish.local_meter ..
  have hi' : init.meter x ≤ 6*(cp.meter x+gadgetInit.meter c) := meter_comp ..
  have hs' : sweep.meter x ≤ 6*(args.meter x+(Local.sweepPrinter .gadget).meter ((c,a,i),D)) :=
    meter_comp ..
  have htail := meter_seqStmt sweep term x
  have hcheck := meter_seqStmt init tail x
  have hscope := meter_scopedFlags ax check x
  apply hscope.trans
  have htail' : tail.meter x ≤ _ := htail
  have hcheck' : check.meter x ≤ 10^12*(init.meter x+10^12*(sweep.meter x+term.meter x)) :=
    hcheck.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left htail' _))
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left hcheck' _) _) _) _)).trans
  exact row_nat h₁ h₂ hz (meter_pair ax hi x) (meter_pair cp ai x) (meter_pair ps hd x) hs' hf hi'

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPrivateTranslate.lean
section

/-! # Fixed private translation from sparse typed packets to the cell evaluator

The initial packet holds one copy of each original site table and contains
no generator program. The deterministic private machine resolves the public
box references, constructs the repeated-site and profile checks, and prints
the specialized compact validator. Its input and output registers are
separate from the external wire bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The compiler bounds a profile's selector width by the number of stored
terms. Every profile generated from a crossing decomposition satisfies this bound. -/
def checkedProgram (D : Directory) (k : ℕ) : Stmt :=
  .seq (.loop (.lit k) (.fixed .guess))
    (.seq D.clipProfiles.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards))

/-- On the paper's profile encodings, the checked program equals the full signed validator. -/
theorem checkedProgram_eq (D : Directory) (k : ℕ) (h : D.ProfileWidths) :
    checkedProgram D k = D.program k := by
  rw [checkedProgram,D.clipProfiles_eq h]
  rfl

/-- Real procedure constructing every signed site-box fragment in scan order. -/
noncomputable def factorSweep : Statement Typed.directory (fun D => sweep (factorBody 0) D.blocks 0) :=
  Local.sweepStmt .signed (Procedure.identity Typed.directory)
    (Procedure.constant Typed.directory Local.paramsCode (0,0,0))

/-- Real procedure that prints the gadget-identifier range check with the actual
number of reported positions. -/
noncomputable def rangeSweep : Statement Typed.directory Directory.rangeGuard := by
  let count := (Procedure.listLength Typed.naturals []).comp getReports
  exact Local.sweepStmt .range (Procedure.identity Typed.directory)
    (count.pair (Procedure.constant Typed.directory (prodCode Nat.bits Nat.bits) (0,0)))

/-- The private guessing prefix depends only on the binary wire-count field. -/
noncomputable def guessPrefix : Statement Nat.bits (fun k => .loop (.lit k) (.fixed .guess)) :=
  loopStmt (litAddr (Procedure.identity Nat.bits)) (constStmt Nat.bits (.fixed .guess))

/-- All physical validity and sign checks on the isolated typed directory. -/
noncomputable def checkStmt : Statement Typed.directory (fun D =>
    .seq D.clipProfiles.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards)) :=
  seqStmt getRecordGuards (seqStmt factorSweep
    (seqStmt rangeSweep (subtotalGuardsStmt (Procedure.identity Typed.directory))))

/-- Native deterministic code constructs the complete compact validator on
the actual typed registers. All loop bounds and offsets depend on the data. -/
noncomputable def programStmt : Statement Typed.input (fun x => checkedProgram x.2 x.1) :=
  seqStmt (guessPrefix.comp (Procedure.first Nat.bits Typed.directory))
    (checkStmt.comp (Procedure.second Nat.bits Typed.directory))

/-- Full physical procedure, starting on the sparse wire packet itself. -/
noncomputable def compiler : Procedure (fun x : ℕ × Directory => bits x.2 x.1) id
    (fun x => CellMacro.Generator.serialized 8 (checkedProgram x.2 x.1)) :=
  programStmt.comp Native.decoder

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open VPVNP.RAMTape

/-- One fixed finite stack procedure consumes the packet and returns the
chronological serialized program on the output register. -/
noncomputable def translate : Fragment IO :=
  (PrivateProcedure.call Packet.Emit.compiler IO.row).seq (Fragment.moveWord .row .out)

/-- Actual per-input private time, including both moves between clean stack banks. -/
noncomputable def translateClock (D : Directory) (k : ℕ) : ℕ :=
  Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length +
    16*(serialized 8 (Packet.Emit.checkedProgram D k)).length + 18

/-- Starting from a well-formed sparse cell packet, the actual finite translator
returns the complete requested program and retains all external wire values. -/
theorem translate_run (D : Directory) (k : ℕ) (ext : List Bool) (widths : D.ProfileWidths) :
    ∃ t ≤ translateClock D k, translate.Runs t (io (Packet.bits D k) ext [])
      (io [] ext (serialized 8 (D.program k))) := by
  let out := serialized 8 (Packet.Emit.checkedProgram D k)
  let s := io (Packet.bits D k) ext []
  have hc := Packet.Emit.compiler.ticks_cost (k,D)
  obtain ⟨t,ht,hr⟩ := PrivateProcedure.call_runs Packet.Emit.compiler IO.row hc s rfl
  have hrow : Function.update s IO.row out = io out ext [] := by
    funext p
    cases p <;> rfl
  change (PrivateProcedure.call Packet.Emit.compiler IO.row).Runs t s (Function.update s IO.row out) at hr
  rw [hrow] at hr
  obtain ⟨u,hu,hm⟩ := Fragment.moveWord_run (src:=IO.row) (dst:=IO.out) (by decide) (io out ext []) rfl
  have hout : Function.update (Function.update (io out ext []) IO.row []) IO.out out = io [] ext out := by
    funext p
    cases p <;> rfl
  change (Fragment.moveWord IO.row IO.out).Runs u (io out ext [])
    (Function.update (Function.update (io out ext []) IO.row []) IO.out out) at hm
  rw [hout] at hm
  refine ⟨t+u, ?_, ?_⟩
  · change t ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length+8*out.length+12 at ht
    change u ≤ 2*(4*out.length+3) at hu
    change t+u ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length + 16*out.length + 18
    omega
  · have h := Fragment.runs_seq _ _ hr hm
    simpa only [translate,s,out,Packet.Emit.checkedProgram_eq D k widths] using h

end CellPrivate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPrivateTranslateBudget.lean
section

/-! # Operational cost decomposition for the fixed private packet translator

This decomposition charges the true finite-stack runs on the actual input. It
does not substitute a composed worst-case polynomial for the costs of its
individual small local tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The four data-dependent private passes, each on the isolated typed directory. -/
noncomputable def passMeters (D : Directory) : ℕ :=
  getRecordGuards.meter D + factorSweep.meter D + rangeSweep.meter D +
    (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D

/-- The three sequencing operations between the four directory passes add only
a fixed linear factor. -/
theorem meter_checkStmt (D : Directory) : checkStmt.meter D ≤ 10^36*passMeters D := by
  let totals := subtotalGuardsStmt (Procedure.identity Typed.directory)
  let count := seqStmt rangeSweep totals
  let signed := seqStmt factorSweep count
  have h₁ := meter_seqStmt rangeSweep totals D
  have h₂ := meter_seqStmt factorSweep count D
  have h₃ := meter_seqStmt getRecordGuards signed D
  change count.meter D ≤ _ at h₁
  change signed.meter D ≤ _ at h₂
  change checkStmt.meter D ≤ _ at h₃
  change _ ≤ 10^36*(getRecordGuards.meter D+factorSweep.meter D+rangeSweep.meter D+totals.meter D)
  omega

/-- The guessed wire count is a single binary word. Both the source and the
fixed address-layout padding are included in the actual printer cost. -/
theorem meter_guessPrefix (k : ℕ) :
    guessPrefix.meter k ≤ 10^41*(k.bits.length+layoutSize (.lit 0)+(CellMacro.Generator.serialized 8 (.fixed .guess)).length+1) := by
  have h := meter_loopStmt (litAddr (Procedure.identity Nat.bits)) (constStmt Nat.bits (.fixed .guess)) k
  have hl := meter_litAddr (Procedure.identity Nat.bits) k
  have hi := Procedure.meter_identity Nat.bits k
  have hc := meter_constStmt Nat.bits (.fixed .guess) k
  exact h.trans (by omega)

/-- Printing the top-level program adds the binary guessing prefix and projects
the typed directory once. -/
theorem meter_programStmt (D : Directory) (k : ℕ) :
    programStmt.meter (k,D) ≤ 10^51*(passMeters D + guessPrefix.meter k + (Typed.input (k,D)).length+1) := by
  let p := Procedure.first Nat.bits Typed.directory
  let q := Procedure.second Nat.bits Typed.directory
  have hs := meter_seqStmt (guessPrefix.comp p) (checkStmt.comp q) (k,D)
  have hp := Procedure.meter_comp guessPrefix p (k,D)
  have hq := Procedure.meter_comp checkStmt q (k,D)
  have h₁ := Procedure.meter_first Nat.bits Typed.directory (k,D)
  have h₂ := Procedure.meter_second Nat.bits Typed.directory (k,D)
  have h₃ := meter_checkStmt D
  change p.meter (k,D) ≤ _ at h₁
  change q.meter (k,D) ≤ _ at h₂
  change (guessPrefix.comp p).meter (k,D) ≤ 6*(p.meter (k,D)+guessPrefix.meter k) at hp
  change (checkStmt.comp q).meter (k,D) ≤ 6*(q.meter (k,D)+checkStmt.meter D) at hq
  change _ ≤ 10^51*(passMeters D + guessPrefix.meter k + (prodCode Nat.bits Typed.directory (k,D)).length+1)
  exact hs.trans (by omega)

/-- The typed decoder's actual charge is uniformly quadratic in the literal
wire packet length, including the complete decoded tuple. -/
theorem meter_decoder : ∃ C : ℕ, ∀ (D : Directory) (k : ℕ),
    Native.decoder.meter (k,D) ≤ C*((bits D k).length+1)^2 := by
  obtain ⟨C,hC⟩ := Native.decoder_quadratic
  refine ⟨2*C+3,fun D k => ?_⟩
  have hc := Native.decoder.cost_le_bound (k,D)
  have hl := Native.decoder.output_length_le (k,D)
  change _ ≤ Native.decoder.bound.eval (bits D k).length at hc
  change (Typed.input (k,D)).length ≤ (bits D k).length + Native.decoder.bound.eval (bits D k).length at hl
  rw [hC] at hc hl
  change Native.decoder.cost (k,D)+(bits D k).length+(Typed.input (k,D)).length+1 ≤ _
  have h : (bits D k).length+1 ≤ ((bits D k).length+1)^2 := by nlinarith
  nlinarith

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse ExactQuantumFactoring.BitStackProgram

/-- All remaining compiler charges are the four explicit sparse passes. Packet
decoding is quadratic and the guessing-prefix fields contribute linearly. -/
theorem translateClock_le_passes : ∃ C : ℕ, ∀ D k,
    translateClock D k ≤ C*(Packet.Emit.passMeters D + ((Packet.bits D k).length+1)^2 + k.bits.length+1) := by
  obtain ⟨A,hA⟩ := Packet.Emit.meter_decoder
  let pad := Packet.Emit.layoutSize (.lit 0) + (CellMacro.Generator.serialized 8 (.fixed .guess)).length
  refine ⟨10^96*(A+pad+2),fun D k => ?_⟩
  have ht : translateClock D k ≤ 32*Packet.Emit.compiler.meter (k,D) := by
    simp only [translateClock,Procedure.meter,id_eq]
    omega
  have h := Procedure.meter_comp Packet.Emit.programStmt Packet.Native.decoder (k,D)
  have hp := Packet.Emit.meter_programStmt D k
  have hg := Packet.Emit.meter_guessPrefix k
  have hd := hA D k
  have hz := Packet.Native.decoder.words_le_meter (k,D)
  change _ ≤ 6*(Packet.Native.decoder.meter (k,D)+Packet.Emit.programStmt.meter (k,D)) at h
  change (Packet.bits D k).length + (Packet.Typed.input (k,D)).length + 1 ≤ Packet.Native.decoder.meter (k,D) at hz
  change Packet.Emit.guessPrefix.meter k ≤ 10^41*(k.bits.length+Packet.Emit.layoutSize (.lit 0)+
    (CellMacro.Generator.serialized 8 (.fixed .guess)).length+1) at hg
  have hg' : Packet.Emit.guessPrefix.meter k ≤ 10^41*(k.bits.length+pad+1) := by simpa [pad,Nat.add_assoc] using hg
  let s := Packet.Emit.passMeters D + ((Packet.bits D k).length+1)^2 + k.bits.length+1
  have hs : ((Packet.bits D k).length+1)^2 ≤ s := by dsimp [s]; omega
  have hs' : 1 ≤ s := by dsimp [s]; omega
  have hA' := Nat.mul_le_mul_left A hs
  have hpad := Nat.mul_le_mul_left pad hs'
  change translateClock D k ≤ 10^96*(A+pad+2)*s
  change _ ≤ 6*(Packet.Native.decoder.meter (k,D)+Packet.Emit.programStmt.meter (k,D)) at h
  change Packet.Emit.compiler.meter (k,D) ≤ _ at h
  have hp' : Packet.Emit.passMeters D + k.bits.length+1 ≤ s := by dsimp [s]; omega
  nlinarith only [ht,h,hp,hg',hd,hz,hs,hs',hA',hpad,hp']

end CellPrivate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPrivateTranslateScale.lean
section

/-! # Combining source-scale bounds for the private translator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- The first packet field contains the entire private wire count in binary. -/
theorem privateBits_le_packet (D : Directory) (k : ℕ) : k.bits.length ≤ (bits D k).length := by
  obtain ⟨tail,ht⟩ : ∃ tail : List Bool, bits D k = true :: (RationalHitting.StackLanguage.codeWord k.bits ++ tail) :=
    ⟨_,rfl⟩
  rw [ht,List.length_cons,List.length_append,RationalHitting.StackLanguage.codeWord_length]
  omega

/-- A bound for the packed burst also bounds the separately extracted sparse packet. -/
theorem packet_le_input (D : Directory) (k : ℕ) (external : List Bool) :
    (bits D k).length ≤ (input D k external).length := by
  simp only [input,List.length_append,RationalHitting.StackLanguage.codeWord_length]
  omega

open private scalar_records_le from OAI.Computability.BorderVNP.CellPacketPhysical

/-- A common load and numerical bit bound control both the public transport
packet and the internal typed directory on which the four private passes run. -/
theorem compiler_input_sizes (A B j : ℕ) : ∃ C : ℕ, ∀ (D : Directory) k M E U L,
    1 ≤ L → D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D k U →
    U.size+1 ≤ B*L^j →
    (bits D k).length ≤ C*(M+E+1)^2*L^j ∧
    (Typed.directory D).length ≤ C*(M+E+1)^2*L^j := by
  refine ⟨320*(8*A+4)*(B+3),fun D k M E U L hL hs hm hr hu => ?_⟩
  have hw := words_length_from_static D k hs hm
  have ht := typed_directory_length D k hr
  have hp := scalar_records_le (words D k) (L:=(max 3 U).size)
    (fun x hx => Nat.size_le_size (words_bounded D k hr x hx))
  have hwidth : (max 3 U).size ≤ U.size+2 := by
    by_cases h : 3 ≤ U
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega)]
      have h3 : (3:ℕ).size = 2 := by decide
      omega
  have h1 := Nat.one_le_pow j L hL
  have hfield : 2*(max 3 U).size+2 ≤ 2*(B+3)*L^j := by nlinarith
  have hwords : (words D k).length ≤ (8*A+4)*(M+E+1)^2 :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  let core := (8*A+4)*(B+3)*(M+E+1)^2*L^j
  constructor
  · calc
      (bits D k).length ≤ _ := hp
      _ ≤ ((8*A+4)*(M+E+1)^2)*(2*(B+3)*L^j) := Nat.mul_le_mul hwords hfield
      _ = 2*core := by dsimp [core]; ring
      _ ≤ 320*core := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by dsimp [core]; ring
  · calc
      (Typed.directory D).length ≤ _ := ht
      _ ≤ 300*((8*A+4)*(M+E+1)^2)*((B+3)*L^j) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hwords) (hu.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = 300*core := by dsimp [core]; ring
      _ ≤ 320*core := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by dsimp [core]; ring

end CellSparse.Packet

namespace CellPrivate

open CellSparse

/-- With one common expanded-size bound `W` and a separate field bit length
`L`, the four actual sparse passes and a quadratic-size packet give the stated
full translator clock. The exponent of `W` is preserved. -/
theorem translateClock_of_degree (d : ℕ) (hd : 4 ≤ d) : ∃ C : ℕ, ∀ (D : Directory) k B W L j,
    1 ≤ W → 1 ≤ L →
    Packet.Emit.passMeters D ≤ B*W^d*L^j →
    (Packet.bits D k).length ≤ B*W^2*L^j →
    translateClock D k ≤ C*(B+1)^2*W^d*L^(j+j+2) := by
  obtain ⟨C,hC⟩ := translateClock_le_passes
  refine ⟨3*C,fun D k B W L j hW hL hpasses hpacket => ?_⟩
  let T := (B+1)^2*W^d*L^(j+j+2)
  have hB : B ≤ (B+1)^2 := by nlinarith
  have hp : Packet.Emit.passMeters D ≤ T := hpasses.trans (by
    dsimp [T]
    gcongr; omega)
  have hW2 : 1 ≤ W^2 := Nat.one_le_pow _ _ hW
  have hLj := Nat.one_le_pow j L hL
  have hl : (Packet.bits D k).length+1 ≤ (B+1)*W^2*L^j := by
    have := Nat.mul_le_mul hW2 hLj
    nlinarith
  have hlen : ((Packet.bits D k).length+1)^2 ≤ T := calc
    _ ≤ ((B+1)*W^2*L^j)^2 := Nat.pow_le_pow_left hl 2
    _ = (B+1)^2*W^4*L^(j+j) := by rw [pow_add]; ring
    _ ≤ T := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left ((B+1)^2)
        (Nat.pow_le_pow_right hW hd)) (Nat.pow_le_pow_right hL (show j+j ≤ j+j+2 by omega))
  have hpriv := Packet.privateBits_le_packet D k
  have hlin : (Packet.bits D k).length+1 ≤ ((Packet.bits D k).length+1)^2 := by nlinarith
  have hsum : Packet.Emit.passMeters D+((Packet.bits D k).length+1)^2+k.bits.length+1 ≤ 3*T := by omega
  calc
    translateClock D k ≤ _ := hC D k
    _ ≤ C*(3*T) := Nat.mul_le_mul_left C hsum
    _ = _ := by dsimp [T]; ring

/-- The exponent accepted by the complete private multitape clock. -/
theorem translateClock_of_passBounds : ∃ C : ℕ, ∀ (D : Directory) k B W L j,
    1 ≤ W → 1 ≤ L →
    Packet.Emit.passMeters D ≤ B*W^96*L^j →
    (Packet.bits D k).length ≤ B*W^2*L^j →
    translateClock D k ≤ C*(B+1)^2*W^96*L^(j+j+2) := translateClock_of_degree 96 (by decide)

end CellPrivate

end BorderVNP
end Computability
end OAI

end
