-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPrivateTranslateScale
import OAI.Computability.BorderVNP.CellBoxSpanWidth
import OAI.Computability.BorderVNP.CellCQFListMapCost
import OAI.Computability.BorderVNP.CellPacketPhysical
import OAI.Computability.BorderVNP.CellTypedRecordSize

-- OAI/Computability/BorderVNP/CellLocalVisitMeter.lean
section

/-! # Preparing a resolved box with its original global ordinal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram
open private sum_length from OAI.Computability.BorderVNP.CellProfileEmitRows
open private weights_le from OAI.Computability.BorderVNP.CellBoxSpanWidth

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- Physical size of the prepared sweep parameters and its compact directory. -/
def sweepSpan (x : SweepInput) := (paramsCode x.1).length+blockSpan x.2

/-- The additional input of a particular indexed visit contains one ordinal and block. -/
def visitSpan (x : SweepInput × ℕ × BoxBlock) :=
  sweepSpan x.1+x.2.1.bits.length+(blockCode x.2.2).length

/-- The actual local packet used by the indexed visit. -/
def visit (x : SweepInput) (i : ℕ) (b : BoxBlock) : BlockArg :=
  (x.1,((x.2.blocks.take i).map fun z => z.copies*z.factors.length).sum,b)

private theorem visit_code_size (x : SweepInput × ℕ × BoxBlock) :
    (visitCode x).length+1 ≤ 8*(visitSpan x+1) := by
  have hd : (Typed.directory x.1.2).length ≤ blockSpan x.1.2 := Nat.le_add_right ..
  change (prodCode (prodCode paramsCode Typed.directory) (prodCode Nat.bits blockCode) x).length+1 ≤ _
  rw [prodCode,pairBits_length,prodCode,pairBits_length,prodCode,pairBits_length]
  simp only [visitSpan,sweepSpan]
  omega

/-- The binary starting ordinal has length bounded by the encoded list of compact
block multiplicities, including when a block's repeat count is extremely large. -/
theorem start_bits_le (D : Directory) (i : ℕ) :
    ((D.blocks.take i).map fun b : BoxBlock => b.copies*b.factors.length).sum.bits.length ≤ blockSpan D := by
  let ws := D.blocks.map fun b => b.copies*b.factors.length
  have h := sum_length (ws.take i) 0
  have hc := (listCode_length_take_le Nat.bits i ws).trans (weights_le D.blocks)
  rw [List.map_take]
  change (ws.take i).sum.bits.length ≤ blockSpan D
  change ((ws.take i).sum+0).bits.length ≤ (listCode Nat.bits (ws.take i)).length+0 at h
  simp only [blockSpan,Nat.add_zero] at h ⊢
  omega

/-- The visited local argument contains no copy of the full private directory. -/
theorem visit_arg_size (x : SweepInput) (i : ℕ) (b : BoxBlock) (hb : b ∈ x.2.blocks) :
    (blockArgCode (visit x i b)).length+1 ≤ 5*(sweepSpan x+1) := by
  have h := start_bits_le x.2 i
  have hh := code_le_of_mem blockCode hb
  have hw : (listCode blockCode x.2.blocks).length ≤ blockSpan x.2 := Nat.le_add_left ..
  change (prodCode paramsCode (prodCode Nat.bits blockCode) (visit x i b)).length+1 ≤ _
  rw [prodCode,pairBits_length,prodCode,pairBits_length]
  simp only [visit,sweepSpan]
  omega

/-- Project the sweep directory once and recover the resolved one-copy list. -/
theorem measured_sweepBlocks : Procedure.Measured sweepSpan 30
    (getBlocks.comp (Procedure.second paramsCode Typed.directory)) id := by
  apply Procedure.Measured.comp
  · apply Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H:=3)
    intro x
    simp only [id_eq,prodCode,pairBits_length,sweepSpan,blockSpan]
    omega
  · apply Procedure.Measured.reparam measured_getBlocks _ (H:=1)
    simp [sweepSpan]

/-- The physical subroutine computing the globally correct block start costs at most
degree thirty in the true directory, sweep parameters, block and index. -/
theorem measured_visitPacket : Procedure.Measured visitSpan 30 visitPacket id := by
  let owner := Procedure.first sweepCode (prodCode Nat.bits blockCode)
  let item := Procedure.second sweepCode (prodCode Nat.bits blockCode)
  let p := (Procedure.first paramsCode Typed.directory).comp owner
  let d := (Procedure.second paramsCode Typed.directory).comp owner
  let i := (Procedure.first Nat.bits blockCode).comp item
  let b := (Procedure.second Nat.bits blockCode).comp item
  have hp : Procedure.Measured visitSpan 30 p id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  have hd : Procedure.Measured visitSpan 30 d id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  have hi : Procedure.Measured visitSpan 30 i id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  have hb : Procedure.Measured visitSpan 30 b id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  unfold visitPacket
  apply Procedure.Measured.pair _ _ _ hp
  apply Procedure.Measured.pair _ _ _ _ hb
  apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hd hi)
  apply Procedure.Measured.reparam measured_getBlockStart _ (H:=1)
  intro x
  simp only [visitSpan,sweepSpan,Nat.one_mul,id_eq,Function.comp_apply]
  omega

/-- An actual visit to an indexed block fits the entire sweep size within a fixed factor. -/
theorem visitSpan_le (x : SweepInput) (i : Fin x.2.blocks.length) :
    visitSpan (x,i.val,x.2.blocks[i])+1 ≤ 3*(sweepSpan x+1) := by
  have hi : i.val.bits.length ≤ i.val := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hn := list_length_le_code blockCode x.2.blocks
  have hb := code_le_of_mem blockCode (List.getElem_mem i.isLt)
  change (blockCode x.2.blocks[i]).length ≤ _ at hb
  have hh := i.isLt
  simp only [visitSpan,sweepSpan,blockSpan]
  omega

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLocalSweepMeter.lean
section

/-! # Operational clock for traversing resolved private boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/-- One actual box traversal, including index preparation, global prefix computation,
the chosen fragment printer, storage of compact output prefixes and concatenation.
A degree-fourteen per-fragment charge is sufficient, even when used as the bound
on the emitted fragment's own bit length. -/
theorem sweepPrinter_meter (mode : Pass) :
    ∃ K : ℕ, ∀ (x : SweepInput) (P : ℕ),
      (∀ i : Fin x.2.blocks.length, (fragment mode).meter (visit x i x.2.blocks[i]) ≤
        P*(sweepSpan x+1)^14) →
      (sweepPrinter mode).meter x ≤ K*(P+1)^2*(sweepSpan x+1)^31 := by
  let dir := Procedure.second paramsCode Typed.directory
  let rows := getBlocks.comp dir
  let step := (fragment mode).comp visitPacket
  let emit := fun (x : SweepInput) (i : ℕ) (b : BoxBlock) =>
    b.fragment (((x.2.blocks.take i).map fun z => z.copies*z.factors.length).sum) (body mode x.1)
  obtain ⟨G,hG⟩ := measured_sweepBlocks
  obtain ⟨V,hV⟩ := measured_visitPacket
  obtain ⟨Q,hQ⟩ := meter_sequenceMapIdx sweepCode blockCode (⟨0,0,0,[]⟩ : BoxBlock)
  let J := 6*(V*3^30+1)
  refine ⟨Q*(G+J+4^9+64+1),?_⟩
  intro x P hP
  let t := sweepSpan x+1
  let n := x.2.blocks.length
  let a := (prodCode sweepCode (listCode blockCode) (x,x.2.blocks)).length
  let z := (P+1)^2*t^30
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hm (i j : ℕ) (h : i ≤ j) : t^i ≤ t^j := Nat.pow_le_pow_right ht h
  have hz : t^30 ≤ z := by
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hpt : P*t^14 ≤ z := Nat.mul_le_mul (by nlinarith only [Nat.zero_le (P*P)]) (hm 14 30 (by decide))
  have hn : n+1 ≤ t := by
    have h := list_length_le_code blockCode x.2.blocks
    dsimp only [n,t,sweepSpan,blockSpan]
    omega
  have ha : a+1 ≤ 4*t := by
    change (prodCode (prodCode paramsCode Typed.directory) (listCode blockCode) (x,x.2.blocks)).length+1 ≤ _
    rw [prodCode,pairBits_length,prodCode,pairBits_length]
    dsimp only [t,sweepSpan,blockSpan]
    omega
  have hstep (i : Fin x.2.blocks.length) : step.cost (x,i.val,(x.2.blocks[i.val]'i.isLt)) ≤ J*z := by
    let arg := (x,i.val,(x.2.blocks[i.val]'i.isLt))
    have h₁ := Procedure.meter_comp (fragment mode) visitPacket arg
    have hv := (hV arg).trans (Nat.mul_le_mul_left V (Nat.pow_le_pow_left (visitSpan_le x i) 30))
    rw [Nat.mul_pow,←Nat.mul_assoc] at hv
    change visitPacket.meter arg ≤ V*3^30*t^30 at hv
    have hv' := hv.trans (Nat.mul_le_mul_left (V*3^30) hz)
    have hf := (hP i).trans hpt
    change (fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt)) ≤ z at hf
    change step.meter arg ≤ 6*(visitPacket.meter arg+(fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt))) at h₁
    exact (Procedure.cost_le_meter step arg).trans (h₁.trans (by
      change _ ≤ 6*(V*3^30+1)*z
      rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add hv' hf)))
  have hword (i : Fin x.2.blocks.length) :
      (CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length ≤ P*t^14 := by
    have h := (fragment mode).words_le_meter (visit x i (x.2.blocks[i.val]'i.isLt))
    have hf := hP i
    change _+(CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length+1 ≤ _ at h
    exact (show (CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length ≤
      (fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt)) by omega).trans hf
  have hseq := hQ (f:=emit) rows step x hword hstep
  let span := Procedure.tabSpan (prodCode sweepCode (listCode blockCode)) n (x,x.2.blocks) (P*t^14)
  have ht₁ : t ≤ t^15 := by simpa only [pow_one] using hm 1 15 (by decide)
  have hspan : span ≤ 8*(P+1)*t^15 := by
    change a+n+(n+1)*(P*t^14+1)+1 ≤ _
    calc
      _ ≤ 4*t+t+t*(P*t^14+1)+1 := by
        have hp := Nat.mul_le_mul_right (P*t^14+1) hn
        omega
      _ = 6*t+P*t^15+1 := by ring
      _ ≤ 7*t^15+P*t^15 := by omega
      _ ≤ 8*(P+1)*t^15 := by nlinarith only [Nat.zero_le (P*t^15),Nat.zero_le (t^15)]
  have hspan₂ := Nat.pow_le_pow_left hspan 2
  rw [show (8*(P+1)*t^15)^2 = 64*z by dsimp [z]; ring] at hspan₂
  have ha₉ := Nat.pow_le_pow_left ha 9
  rw [Nat.mul_pow] at ha₉
  have ha' := ha₉.trans (Nat.mul_le_mul_left (4^9) ((hm 9 30 (by decide)).trans hz))
  have hone : 1 ≤ z := (Nat.one_le_pow _ _ ht).trans hz
  have hrow := (hG x).trans (Nat.mul_le_mul_left G hz)
  change rows.meter x ≤ G*z at hrow
  have hwork : J*z+(a+1)^9+span^2+1 ≤ (J+4^9+64+1)*z := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hscaled := Nat.mul_le_mul hn hwork
  have hbase := Nat.le_mul_of_pos_left z (show 0 < t from ht)
  have htotal : rows.meter x+(n+1)*(J*z+(a+1)^9+span^2+1) ≤
      (G+J+4^9+64+1)*(t*z) := by
    have hR := hrow.trans (Nat.mul_le_mul_left G hbase)
    rw [Nat.mul_left_comm t (J+4^9+64+1)] at hscaled
    rw [show G+J+4^9+64+1=G+(J+4^9+64+1) by omega,Nat.add_mul G]
    exact Nat.add_le_add hR hscaled
  unfold sweepPrinter
  rw [Procedure.meter_congrFun]
  apply hseq.trans
  change Q*(rows.meter x+(n+1)*(J*z+(a+1)^9+span^2+1)) ≤ Q*(G+J+4^9+64+1)*(P+1)^2*t^31
  rw [← show Q*((G+J+4^9+64+1)*(t*z)) = Q*(G+J+4^9+64+1)*(P+1)^2*t^31 by dsimp only [z]; ring]
  exact Nat.mul_le_mul_left Q htotal

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLocalSweepFields.lean
section

/-! # Scalar fields on the actual resolved box visits

Resolution chooses an original stored factor list or the empty default.
Its prefix ordinal is bounded by the number of records times the largest
copy count times the largest stored factor count. The three independently
computed sweep parameters may be larger than any raw directory field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

/-- A resolved box contains an original stored factor list, or the default empty list. -/
theorem resolved_factors_source (D : Directory) (b : BoxBlock) (hb : b ∈ D.blocks) :
    b.factors = [] ∨ b.factors ∈ D.boxes := by
  obtain ⟨r,_,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    by_cases hi : id < D.boxes.length
    · right
      simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using List.getElem_mem hi
    · left
      simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]

/-- Fixed dimensions of all stored factor tables transfer to every actual private visit. -/
theorem resolved_tableBound (D : Directory) {T : ℕ}
    (ht : ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) (b : BoxBlock) (hb : b ∈ D.blocks)
    (f : Factor) (hf : f ∈ b.factors) : f.TableBound T := by
  rcases resolved_factors_source D b hb with he|hs
  · simp [he] at hf
  · exact ht _ hs _ hf

/-- Every resolved one-copy list retains its bounded original count. -/
theorem resolved_factor_count (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.factors.length ≤ U := by
  rcases resolved_factors_source D b hb with he|hs
  · simp [he]
  · exact (h.boxes _ hs).1

/-- The cumulative start of any prefix uses at most the cube of the raw scalar bound. -/
theorem resolved_prefix_le (D : Directory) {p U : ℕ} (h : RawFields D p U) (i : ℕ) :
    ((D.blocks.take i).map fun b => b.copies*b.factors.length).sum ≤ U^3 := by
  have len : (D.blocks.take i).length ≤ U := calc
    _ ≤ D.blocks.length := by simp only [List.length_take]; exact min_le_right ..
    _ ≤ D.records.length := List.length_filterMap_le ..
    _ ≤ U := h.lengths.2.1
  have hsum := List.sum_le_sum (l := D.blocks.take i) (g := Function.const _ (U*U)) (fun b hb =>
    Nat.mul_le_mul (resolved_fields D h b (List.mem_of_mem_take hb)).2.1
      (resolved_factor_count D h b (List.mem_of_mem_take hb)))
  simp only [List.map_const,List.sum_replicate,nsmul_eq_mul] at hsum
  exact hsum.trans ((Nat.mul_le_mul_right (U*U) len).trans_eq (by ring))

private theorem factorFields_mono {f : Factor} {U V : ℕ} (h : FactorFields f U) (hu : U ≤ V) : FactorFields f V := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,ha⟩,_⟩ := h
    exact ⟨⟨⟨hw.trans hu,hr.trans hu⟩,fun w hm => (ha w hm).trans hu⟩,trivial⟩
  | gadget ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,ha⟩,hi⟩ := h
    exact ⟨⟨⟨hw.trans hu,hr.trans hu⟩,fun w hm => (ha w hm).trans hu⟩,fun r hm => (hi r hm).trans hu⟩
  | unary w q =>
    obtain ⟨⟨_,hw,hb,hc,hl⟩,_⟩ := h
    exact ⟨⟨trivial,hw.trans hu,hb.trans hu,hc.trans hu,hl.trans hu⟩,trivial⟩

namespace Local

/-- Numeric bounds for the three precomputed arguments of a sweep. -/
def ParamsBound (x : Params) (V : ℕ) : Prop := x.1 ≤ V ∧ x.2.1 ≤ V ∧ x.2.2 ≤ V

/-- Scalar and table fields of each actual local row. The raw fields and computed
sweep parameters share a polynomial upper bound `V`, but can have different maxima. -/
theorem visit_fields (D : Directory) (params : Params) {p U V : ℕ} (h : RawFields D p U)
    (hu : U ≤ V) (hp : ParamsBound params V) (i : Fin D.blocks.length)
    (k : Fin D.blocks[i].factors.length) :
    let b := visit (params,D) i D.blocks[i]
    let x : Input := ((prepare b).1,k.val,D.blocks[i].factors[k])
    ScalarFields x ((V+1)^3) ∧ FactorFields x.2.2 ((V+1)^3) := by
  have hb : D.blocks[i] ∈ D.blocks := List.getElem_mem ..
  have hw := resolved_fields D h D.blocks[i] hb
  have hn := resolved_factor_count D h D.blocks[i] hb
  have hstart := (resolved_prefix_le D h i).trans (Nat.pow_le_pow_left (hu.trans (Nat.le_succ _)) 3)
  have hV : V ≤ (V+1)^3 := (Nat.le_succ V).trans (Nat.le_self_pow (by decide) _)
  have hU := hu.trans hV
  obtain ⟨h₁,h₂,h₃⟩ := hp
  exact ⟨⟨h₁.trans hV,h₂.trans hV,h₃.trans hV,hstart,hw.1.trans hU,hw.2.2.1.trans hU,
      hn.trans hU,k.isLt.le.trans (hn.trans hU)⟩,
    factorFields_mono (hw.2.2.2 _ (List.getElem_mem ..)) hU⟩

/-- Three scalar parameters add one binary-width term to the combined box span. -/
theorem sweepSpan_static_le (D : Directory) (p : ℕ) (params : Params) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) (hp : ParamsBound params (B*(n+2)^j)) :
    sweepSpan (params,D)+1 ≤ (300*(8*A+4)+8*A+8)*(B.size+j+1)*(M+1)^2*(n.size+1) := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  let V := (B.size+j+1)*(n.size+1)
  have bound (x : ℕ) (hx : x ≤ B*(n+2)^j) : x.size+1 ≤ V := by
    have hb := CellMacro.Generator.size_of_polynomial_field hx
    dsimp [V]
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  have hP : (paramsCode params).length+1 ≤ 8*V := by
    have ha := bound _ h₁
    have hb := bound _ h₂
    have hc := bound _ h₃
    simp only [paramsCode,ExactQuantumFactoring.BitStackProgram.prodCode,
      ExactQuantumFactoring.BitStackProgram.pairBits_length,Nat.size_eq_bits_len]
    omega
  have hspan := blockSpan_static_le D p hs hstore h hu
  have hv : V ≤ V*(M+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  change (paramsCode params).length+blockSpan D+1 ≤ _
  calc _ ≤ 8*V+(300*(8*A+4)+8*A)*(B.size+j+1)*(M+1)^2*(n.size+1) := by omega
       _ ≤ 8*(V*(M+1)^2)+(300*(8*A+4)+8*A)*(B.size+j+1)*(M+1)^2*(n.size+1) := by gcongr
       _ = _ := by dsimp [V]; ring

end Local
end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLocalSweepWidth.lean
section

/-! # Width of the real scalar fields passed to each compact box visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

/-- Bounds on the actual binary fields of the three prepared sweep parameters. -/
def ParamsWidth (x : Params) (W : ℕ) : Prop :=
  x.1.size+1 ≤ W ∧ x.2.1.size+1 ≤ W ∧ x.2.2.size+1 ≤ W

/-- Joint maximum of the raw scalar values and the three prepared parameters. -/
def visitMax (U : ℕ) (x : Params) : ℕ := max U (max x.1 (max x.2.1 x.2.2))

/-- The independently prepared parameters and the raw field bound are covered by the joint maximum. -/
theorem visitMax_bounds (U : ℕ) (x : Params) : U ≤ visitMax U x ∧ ParamsBound x (visitMax U x) := by
  unfold visitMax ParamsBound
  omega

/-- Cubing the joint field maximum to cover every cumulative occurrence ordinal
still requires only linearly many binary digits. -/
theorem visitMax_cube_width {U W : ℕ} {x : Params} (hu : U.size+1 ≤ W) (hp : ParamsWidth x W) :
    ((visitMax U x+1)^3).size+1 ≤ 3*W+2 := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hmax : visitMax U x < 2^W := max_lt (Nat.size_le.mp (by omega)) (max_lt
    (Nat.size_le.mp (by omega)) (max_lt (Nat.size_le.mp (by omega)) (Nat.size_le.mp (by omega))))
  have hpow := Nat.size_le_size (Nat.pow_le_pow_left (show visitMax U x+1 ≤ 2^W by omega) 3)
  rw [← pow_mul,Nat.size_pow] at hpow
  omega

/-- The complete source and resolved sweep span only depend on the widths of the
prepared parameters and of the raw fields. -/
theorem sweepSpan_static_width (D : Directory) (p : ℕ) (params : Params) {A M U W : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U.size+1 ≤ W) (hp : ParamsWidth params W) :
    sweepSpan (params,D)+1 ≤ (300*(8*A+4)+8*A+8)*(M+1)^2*W := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hP : (paramsCode params).length+1 ≤ 8*W := by
    simp only [paramsCode,ExactQuantumFactoring.BitStackProgram.prodCode,
      ExactQuantumFactoring.BitStackProgram.pairBits_length,Nat.size_eq_bits_len]
    omega
  have hb := (blockSpan_static_width D p hs hstore h).trans (Nat.mul_le_mul_left _ hu)
  have hw : W ≤ (M+1)^2*W := Nat.le_mul_of_pos_left _ (by positivity)
  change (paramsCode params).length+blockSpan D+1 ≤ _
  calc _ ≤ 8*W+(300*(8*A+4)+8*A)*(M+1)^2*W := by omega
       _ ≤ 8*((M+1)^2*W)+(300*(8*A+4)+8*A)*(M+1)^2*W := by gcongr
       _ = _ := by ring

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLocalSweepRows.lean
section

/-! # Charging a whole native sweep by its actual factor-printer invocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/-- The uniform native clock for the complete compact sweep requires only a bound on
its individual fixed site-printer calls. No field or copied occurrence is expanded by
the compiler's directory traversal. -/
theorem sweepPrinter_rows_meter (mode : Pass) :
    ∃ K : ℕ, ∀ (x : SweepInput) (P : ℕ),
      (∀ (i : Fin x.2.blocks.length) (k : Fin x.2.blocks[i].factors.length),
        (printer mode).meter (factorAt (visit x i x.2.blocks[i]) k) ≤ P) →
      (sweepPrinter mode).meter x ≤ K*(P+1)^4*(sweepSpan x+1)^31 := by
  obtain ⟨F,frag⟩ := fragment_meter mode
  obtain ⟨S,sweep⟩ := sweepPrinter_meter mode
  let V := F*5^9
  refine ⟨S*(V+1)^2,fun x P hp => ?_⟩
  let t := sweepSpan x+1
  let H := V*(P+1)^2
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have child (i : Fin x.2.blocks.length) :
      (fragment mode).meter (visit x i x.2.blocks[i]) ≤ H*t^14 := by
    let b := x.2.blocks[i]
    have hb : b ∈ x.2.blocks := List.getElem_mem ..
    have hi := list_length_le_code Typed.factor b.factors
    have hw := code_le_of_mem blockCode hb
    have hn : b.factors.length+1 ≤ t := by
      dsimp only [t,sweepSpan,blockSpan]
      simp only [blockCode,prodCode,pairBits_length] at hw
      omega
    have ha := visit_arg_size x i b hb
    have hc := frag (visit x i b) P (hp i)
    change (fragment mode).meter (visit x i b) ≤
      F*(b.factors.length+1)*((blockArgCode (visit x i b)).length+1)^9*(P+1)^2 at hc
    calc (fragment mode).meter (visit x i b) ≤ _ := hc
      _ ≤ F*t*(5*t)^9*(P+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left F hn) (Nat.pow_le_pow_left ha 9))
      _ = H*t^10 := by dsimp only [H,V]; ring
      _ ≤ H*t^14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide))
  have hb := sweep x H child
  have hz : 1 ≤ (P+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hbig : H+1 ≤ (V+1)*(P+1)^2 := by
    rw [Nat.add_mul,Nat.one_mul]
    dsimp only [H]
    omega
  have hm := Nat.mul_le_mul_right (t^31) (Nat.mul_le_mul_left S (Nat.pow_le_pow_left hbig 2))
  calc (sweepPrinter mode).meter x ≤ S*(H+1)^2*t^31 := hb
    _ ≤ S*((V+1)*(P+1)^2)^2*t^31 := hm
    _ = _ := by simp only [Nat.mul_pow,← pow_mul,Nat.mul_assoc,t]

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLocalSweepStatic.lean
section

/-! # Mixed local-load and global-width clock for an entire private box sweep

Each visited factor receives only a fixed-size table and polynomially bounded
scalar fields. The actual table traversal pays degree thirty-one in the size
of the complete one-copy input and output directories. The resulting degree
in the local load is sixty-two, independent of the scalar printer's degree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

set_option maxHeartbeats 1200000 in
private theorem sweep_product (a b s x L j d : ℕ) :
    a*(b*L^(j*d))^4*(s*x^2*L^j)^31 = a*b^4*s^31*x^62*L^(j*d*4+j*31) := by
  rw [mul_pow,mul_pow,mul_pow,pow_add]
  simp only [← pow_mul,Nat.reduceMul]
  ring

set_option maxHeartbeats 1200000 in
/-- The complete physical sweep handles arbitrary global identifier values when their
binary widths fit the supplied scale. All constants precede the directory and the order. -/
theorem sweepPrinter_meter_static_width (mode : Pass) (A T B j : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (params : Params) (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      ParamsWidth params (B*L^j) → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (sweepPrinter mode).meter (params,D) ≤ C*(M+1)^62*L^e := by
  obtain ⟨F,d,hF⟩ := printer_meter_fields_width mode T
  obtain ⟨K,hK⟩ := sweepPrinter_rows_meter mode
  let Q := F*(3*B+2)^d
  let S := (300*(8*A+4)+8*A+8)*(B+1)
  refine ⟨(K+1)*(Q+1)^4*S^31,j*d*4+j*31+1,by dsimp [S]; positivity,by omega,?_⟩
  intro params D p M U L hL hs hstore hraw hu hp ht
  let V := visitMax U params
  let X := M+1
  have hOne : 1 ≤ L^j := Nat.one_le_pow _ _ hL
  have hwidth := visitMax_cube_width hu hp
  have hw : ((V+1)^3).size+1 ≤ (3*B+2)*L^j := by
    change ((V+1)^3).size+1 ≤ 3*(B*L^j)+2 at hwidth
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have row (i : Fin D.blocks.length) (k : Fin (D.blocks[i.val]'i.isLt).factors.length) :
      (printer mode).meter (factorAt (visit (params,D) i (D.blocks[i.val]'i.isLt)) k) ≤ Q*L^(j*d) := by
    let x := factorAt (visit (params,D) i (D.blocks[i.val]'i.isLt)) k
    have hh := visitMax_bounds U params
    have hfields := visit_fields D params hraw hh.1 hh.2 i k
    have hm := hF x ((V+1)^3) hfields.1 hfields.2
      (resolved_tableBound D ht _ (List.getElem_mem ..) _ (List.getElem_mem ..))
    apply hm.trans ((Nat.mul_le_mul_left F (Nat.pow_le_pow_left hw d)).trans_eq ?_)
    simp only [Q,Nat.mul_pow,← pow_mul,Nat.mul_assoc]
  have hrun := hK (params,D) (Q*L^(j*d)) row
  have hsize := sweepSpan_static_width D p params hs hstore hraw hu hp
  have hspan : sweepSpan (params,D)+1 ≤ S*X^2*L^j := by
    apply hsize.trans
    calc (300*(8*A+4)+8*A+8)*(M+1)^2*(B*L^j) =
           (300*(8*A+4)+8*A+8)*B*X^2*L^j := by dsimp [X]; ring
         _ ≤ S*X^2*L^j := by dsimp only [S]; gcongr; omega
  have hR : 1 ≤ L^(j*d) := Nat.one_le_pow _ _ hL
  have hchild : Q*L^(j*d)+1 ≤ (Q+1)*L^(j*d) := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_left hchild 4))
    (Nat.pow_le_pow_left hspan 31)
  calc (sweepPrinter mode).meter (params,D) ≤ _ := hrun
       _ ≤ _ := h
       _ = (K+1)*(Q+1)^4*S^31*(M+1)^62*L^(j*d*4+j*31) := sweep_product ..
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by omega))

/-- Specialization to polynomial numerical field values, including larger computed
parameters, gives a bound in the binary length of the global input order. -/
theorem sweepPrinter_meter_static (mode : Pass) (A T B j : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (params : Params) (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      ParamsBound params (B*(n+2)^j) → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (sweepPrinter mode).meter (params,D) ≤ C*(M+1)^62*(n.size+1)^e := by
  obtain ⟨C,e,hC,he,run⟩ := sweepPrinter_meter_static_width mode A T (B.size+j+1) 1
  refine ⟨C,e,hC,he,?_⟩
  intro params D p M U n hs hstore hraw hu hp ht
  have width (v : ℕ) (hv : v ≤ B*(n+2)^j) : v.size+1 ≤ (B.size+j+1)*(n.size+1)^1 := by
    have hb := CellMacro.Generator.size_of_polynomial_field hv
    rw [pow_one,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  exact run params D p M U (n.size+1) (by omega) hs hstore hraw (width _ hu)
    ⟨width _ hp.1,width _ hp.2.1,width _ hp.2.2⟩ ht

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellReportRowSource.lean
section

/-! # Physical fields for one original indexed gadget subtotal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- The stored bit vector of an actual subtotal and its ordinal already fit in
the complete typed directory. -/
theorem report_argument_length (D : Directory) (i : Fin D.reportedCounts.length) :
    (prodCode Typed.directory (prodCode Nat.bits Typed.naturals) (D,i.val,D.reportedCounts[i])).length+1 ≤
      6*((Typed.directory D).length+1) := by
  let reports := listCode Typed.naturals D.reportedCounts
  have hi : i.val.bits.length ≤ i.val := by rw [Nat.size_eq_bits_len,Nat.size_le]; exact Nat.lt_two_pow_self
  have hn := list_length_le_code Typed.naturals D.reportedCounts
  have hb := code_le_of_mem Typed.naturals (List.getElem_mem (l := D.reportedCounts) i.isLt)
  have hh : reports.length ≤ (Typed.directory D).length := by
    simp only [reports,Typed.directory,prodCode,pairBits_length]
    omega
  change (Typed.naturals D.reportedCounts[i]).length ≤ reports.length at hb
  change _ ≤ reports.length at hn
  have ht := i.isLt
  simp only [prodCode,pairBits_length]
  omega

/-- Specialize the complete row printer to the directory, binary index, and
named wire list supplied by the native indexed report traversal. -/
theorem reportRow_meter_components (D : Directory) (i : Fin D.reportedCounts.length) :
    reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ 10^149*((Typed.directory D).length+
      scopedGlue+rowCharge D i D.reportedCounts[i]+1) := by
  let enc := prodCode Nat.bits Typed.naturals
  let x := (D,i.val,D.reportedCounts[i])
  let env := first Typed.directory enc
  let rest := second Typed.directory enc
  let hd := (identity Typed.directory).comp env
  let hi := (first Nat.bits Typed.naturals).comp rest
  let hs := (second Nat.bits Typed.naturals).comp rest
  have hx := report_argument_length D i
  have he := meter_first Typed.directory enc x
  have hr := meter_second Typed.directory enc x
  have hdir := meter_comp (identity Typed.directory) env x
  have hid := meter_identity Typed.directory D
  have hidx := meter_comp (first Nat.bits Typed.naturals) rest x
  have hlist := meter_comp (second Nat.bits Typed.naturals) rest x
  have hf := meter_first Nat.bits Typed.naturals x.2
  have hsnd := meter_second Nat.bits Typed.naturals x.2
  have hpair : (enc x.2).length ≤ (prodCode Typed.directory enc x).length := by
    rw [prodCode,pairBits_length]; omega
  change env.meter x ≤ _ at he
  change rest.meter x ≤ _ at hr
  change hd.meter x ≤ 6*(env.meter x+(identity Typed.directory).meter D) at hdir
  change hi.meter x ≤ 6*(rest.meter x+(first Nat.bits Typed.naturals).meter x.2) at hidx
  change hs.meter x ≤ 6*(rest.meter x+(second Nat.bits Typed.naturals).meter x.2) at hlist
  change (prodCode Typed.directory enc x).length+1 ≤ _ at hx
  change (first Nat.bits Typed.naturals).meter x.2 ≤ 10*((enc x.2).length+1) at hf
  change (second Nat.bits Typed.naturals).meter x.2 ≤ 300*((enc x.2).length+1) at hsnd
  apply (gadgetRow_meter_le hd hi hs x).trans
  change 10^140*(hd.meter x+hi.meter x+hs.meter x+(prodCode Typed.directory enc x).length+scopedGlue+
    rowCharge D i D.reportedCounts[i]+1) ≤ _
  omega

/-- A bound on raw fields gives a polynomial bound on every scalar entering
the local report printer and its factor sweep. -/
theorem report_params_bound (D : Directory) (i : Fin D.reportedCounts.length) {p U B j n : ℕ}
    (hraw : RawFields D p U) (hU : U ≤ B*(n+2)^j) :
    Local.ParamsBound (D.visitCount,(D.visitCount+1)*(D.visitCount+1),i.val)
      ((B+2)^6*(n+2)^(6*j)) ∧ U ≤ (B+2)^6*(n+2)^(6*j) := by
  let Z := (n+2)^j
  have hZ : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have hbase : U+2 ≤ (B+2)*Z := by rw [Nat.add_mul]; change U ≤ B*Z at hU; omega
  have htop : (U+2)^6 ≤ (B+2)^6*(n+2)^(6*j) := by
    simpa only [Nat.mul_pow,Z,← Nat.pow_mul,Nat.mul_comm j 6] using Nat.pow_le_pow_left hbase 6
  have hvc := resolved_prefix_le D hraw D.blocks.length
  simp only [List.take_length] at hvc
  change D.visitCount ≤ U^3 at hvc
  have hplus : D.visitCount+1 ≤ (U+2)^3 := by
    apply (Nat.add_le_add_right hvc 1).trans
    nlinarith only [Nat.zero_le (U^2),Nat.zero_le U]
  have haux := Nat.pow_le_pow_left hplus 2
  rw [← pow_mul] at haux
  have hval : U ≤ (U+2)^6 := (show U ≤ U+2 by omega).trans (Nat.le_self_pow (by decide) _)
  have hv : D.visitCount ≤ (U+2)^6 := (Nat.le_succ _).trans (hplus.trans
    (Nat.pow_le_pow_right (by omega) (by decide)))
  have hi : i.val ≤ U := i.isLt.le.trans hraw.lengths.2.2
  exact ⟨⟨hv.trans htop,(by simpa only [pow_two] using haux.trans htop),hi.trans (hval.trans htop)⟩,
    hval.trans htop⟩

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellReportRowWidths.lean
section

/-! # Binary sizes of the local procedures used by one indexed subtotal row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- The prefix cap, its scratch rectangle and the binary gadget index have
at most a constant times the largest raw field's bit length. -/
theorem report_params_width (D : Directory) (i : Fin D.reportedCounts.length) {p U : ℕ}
    (raw : RawFields D p U) :
    Local.ParamsWidth (D.visitCount,(D.visitCount+1)*(D.visitCount+1),i.val) (17*(U.size+1)) := by
  obtain ⟨h,_⟩ := report_params_bound D i (B := 1) (j := 1) (n := U) raw (by simp)
  have small (x : ℕ) (hx : x ≤ 3^6*(U+2)^6) : x.size+1 ≤ 17*(U.size+1) := by
    have h := size_of_polynomial_field hx
    rw [show (3^6 : ℕ).size = 10 by decide] at h
    omega
  exact ⟨small _ h.1,small _ h.2.1,small _ h.2.2⟩

private theorem scalar_meter {T : Type} {enc : T → List Bool} {f : ℕ → T} (p : Procedure Nat.bits enc f) :
    ∃ C d : ℕ, ∀ n, p.meter n ≤ C*(n.size+1)^d := by
  let d := p.bound.natDegree+1
  obtain ⟨C,h⟩ := Measured.of_degree Nat.size d (Nat.succ_pos _) p id
    (Nat.le_succ _) (H := 1) (by intro n; simp [Nat.size_eq_bits_len])
  exact ⟨C,d,h⟩

/-- After the true visit count is computed, the scalar initialization and
rectangle computation each run on its canonical binary encoding. -/
theorem scalarRow_polylog (B j : ℕ) : ∃ C k : ℕ, ∀ cap L : ℕ, 0 < L →
    cap.size+1 ≤ B*L^j → gadgetRectangle.meter cap + gadgetInit.meter cap ≤ C*L^k := by
  obtain ⟨P,d,hp⟩ := scalar_meter gadgetRectangle
  obtain ⟨Q,e,hq⟩ := scalar_meter gadgetInit
  refine ⟨P*B^d+Q*B^e,j*(d+e),fun cap L hL hc => ?_⟩
  have grow (a i : ℕ) (h : a ≤ i) : L^(j*a) ≤ L^(j*i) :=
    Nat.pow_le_pow_right hL (Nat.mul_le_mul_left _ h)
  have h₁ := (hp cap).trans (Nat.mul_le_mul_left P (Nat.pow_le_pow_left hc d))
  have h₂ := (hq cap).trans (Nat.mul_le_mul_left Q (Nat.pow_le_pow_left hc e))
  rw [Nat.mul_pow,← pow_mul,← Nat.mul_assoc] at h₁ h₂
  rw [Nat.add_mul]
  exact Nat.add_le_add (h₁.trans (Nat.mul_le_mul_left _ (grow d (d+e) (by omega))))
    (h₂.trans (Nat.mul_le_mul_left _ (grow e (d+e) (by omega))))

/-- The localized terminal printer is polynomial in the global logarithmic
width, for every original report whose address count has that scale. -/
theorem terminalRow_polylog (B j R k : ℕ) : ∃ C e : ℕ, ∀ (D : Directory) (p U L : ℕ)
    (i : Fin D.reportedCounts.length), 0 < L → RawFields D p U → U.size+1 ≤ B*L^j →
    D.reportedCounts[i].length ≤ R*L^k →
    Finish.printer.meter (0,(D.visitCount+1)*(D.visitCount+1),D.visitCount,D.reportedCounts[i]) ≤ C*L^e := by
  obtain ⟨C,e,h⟩ := Finish.printer_polylog (17*B+R+1) (j+k)
  refine ⟨C,e,fun D p U L i hL raw hu hr => ?_⟩
  have plus : L-1+1 = L := by omega
  have hj := Nat.pow_le_pow_right hL (Nat.le_add_right j k)
  have hk := Nat.pow_le_pow_right hL (Nat.le_add_left k j)
  have hwidth := report_params_width D i raw
  have hnum : 17*(U.size+1) ≤ (17*B+R+1)*L^(j+k) := by
    calc _ ≤ 17*(B*L^j) := Nat.mul_le_mul_left _ hu
         _ = 17*B*L^j := (Nat.mul_assoc ..).symm
         _ ≤ _ := Nat.mul_le_mul (by omega) hj
  have he := h (0,(D.visitCount+1)*(D.visitCount+1),D.visitCount,D.reportedCounts[i]) (L-1)
  rw [plus] at he
  apply he
  · exact hr.trans (Nat.mul_le_mul (by omega) hk)
  · exact Nat.zero_le _
  · rw [Nat.size_eq_bits_len]; exact (Nat.le_succ _).trans (hwidth.2.1.trans hnum)
  · rw [Nat.size_eq_bits_len]; exact (Nat.le_succ _).trans (hwidth.1.trans hnum)
  · intro a ha
    have hu' := Nat.size_le_size ((raw.reports _ (List.getElem_mem i.isLt)).2 _ ha)
    rw [Nat.size_eq_bits_len]
    exact hu'.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellReportRowScale.lean
section

/-! # Mixed local-load and global-bit-width clock for every actual subtotal row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram

/-- The true installed child of the native subtotal traversal has degree at most
62 in the local incidence load. The widths of the scalar identifiers and of each
announced subtotal enter only in a fixed polynomial in the separate bit scale. -/
theorem reportRow_meter_static_width (A T B j R k : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (D : Directory) (p M U L : ℕ) (i : Fin D.reportedCounts.length),
      0 < L → D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      U.size+1 ≤ B*L^j → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ C*(M+1)^62*L^e := by
  obtain ⟨G,_,hg⟩ := getVisitCount_meter_static_width A B j
  obtain ⟨S,s,_,_,hs⟩ := Local.sweepPrinter_meter_static_width .gadget A T (17*B) j
  obtain ⟨Q,q,hq⟩ := scalarRow_polylog (17*B) j
  obtain ⟨F,t,hf⟩ := terminalRow_polylog B j R k
  let P := (300*(8*A+4)+8*A)*B
  let C := P+G+Q+S+F+scopedGlue+1
  let e := j+j*30+s+q+t+1
  refine ⟨10^149*C,e,Nat.mul_pos (by norm_num) (Nat.succ_pos _),Nat.succ_pos _,?_⟩
  intro D p M U L i hL st store raw hu tables width
  let X := M+1
  let bs := D.reportedCounts[i]
  let c := D.visitCount
  let aux := (c+1)*(c+1)
  let params : Local.Params := (c,aux,i.val)
  let Z := X^62*L^e
  have hx : 1 ≤ X := Nat.succ_pos M
  have grow (b a : ℕ) (hb : b ≤ 62) (ha : a ≤ e) : X^b*L^a ≤ Z :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hx hb) (Nat.pow_le_pow_right hL ha)
  have pure (a : ℕ) (ha : a ≤ e) : L^a ≤ Z := by simpa only [pow_zero,one_mul] using grow 0 a (by decide) ha
  have one : 1 ≤ Z := by simpa only [pow_zero] using pure 0 (Nat.zero_le _)
  have hc := report_params_width D i raw
  have enlarge : 17*(U.size+1) ≤ (17*B)*L^j := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hu
  have hh : Local.ParamsWidth params ((17*B)*L^j) :=
    ⟨hc.1.trans enlarge,hc.2.1.trans enlarge,hc.2.2.trans enlarge⟩
  have hr : U.size+1 ≤ (17*B)*L^j := hu.trans (Nat.mul_le_mul_right _ (by omega))
  have heG := hg D p M U L hL st store raw hu
  have heS := hs params D p M U L hL st store raw hr hh tables
  have heQ := hq c L hL hh.1
  have heF := hf D p U L i hL raw hu (width _ (List.getElem_mem i.isLt))
  have heP : (Typed.directory D).length ≤ P*Z := by
    have hdir : (Typed.directory D).length ≤ blockSpan D := Nat.le_add_right ..
    apply hdir.trans ((blockSpan_static_width D p st store raw).trans ?_)
    calc (300*(8*A+4)+8*A)*(M+1)^2*(U.size+1) ≤ (300*(8*A+4)+8*A)*X^2*(B*L^j) := Nat.mul_le_mul_left _ hu
         _ = P*(X^2*L^j) := by dsimp only [P]; ring
         _ ≤ P*Z := Nat.mul_le_mul_left _ (grow 2 j (by decide) (by dsimp [e]; omega))
  have g : getVisitCount.meter D ≤ G*Z := heG.trans (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (grow 60 (j*30) (by decide) (by dsimp [e]; omega)))
  have sw : (Local.sweepPrinter .gadget).meter (params,D) ≤ S*Z := heS.trans (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (grow 62 s (by decide) (by dsimp [e]; omega)))
  have scalar : gadgetRectangle.meter c+gadgetInit.meter c ≤ Q*Z := heQ.trans
    (Nat.mul_le_mul_left _ (pure q (by dsimp [e]; omega)))
  have term : Finish.printer.meter (0,aux,c,bs) ≤ F*Z := heF.trans
    (Nat.mul_le_mul_left _ (pure t (by dsimp [e]; omega)))
  have glue : scopedGlue ≤ scopedGlue*Z := Nat.le_mul_of_pos_right _ one
  have charge : (Typed.directory D).length+scopedGlue+rowCharge D i bs+1 ≤ C*Z := by
    change (Typed.directory D).length+scopedGlue+
      (getVisitCount.meter D+gadgetRectangle.meter c+gadgetInit.meter c+
        (Local.sweepPrinter .gadget).meter (params,D)+Finish.printer.meter (0,aux,c,bs))+1 ≤ _
    dsimp only [C]; simp only [Nat.add_mul,Nat.one_mul]
    omega
  apply (reportRow_meter_components D i).trans
  rw [show (10^149*C)*(M+1)^62*L^e = 10^149*(C*Z) by dsimp [Z,X]; ring]
  exact Nat.mul_le_mul_left _ charge

/-- If every raw scalar is polynomial in a numeric size parameter, its binary
width condition follows from the size of that parameter. -/
theorem reportRow_meter_static (A T B j R k : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (D : Directory) (p M U n L : ℕ) (i : Fin D.reportedCounts.length),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      U ≤ B*(n+2)^j → n.size+1 ≤ L → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ C*(M+1)^62*L^e := by
  obtain ⟨C,e,hC,he,h⟩ := reportRow_meter_static_width A T (B.size+j+1) 1 R k
  refine ⟨C,e,hC,he,fun D p M U n L i st store raw hu hL tables widths =>
    h D p M U L i (by omega) st store raw ?_ tables widths⟩
  have hh := size_of_polynomial_field hu
  rw [pow_one,Nat.add_mul,Nat.one_mul,Nat.add_mul]
  have h₁ := Nat.le_mul_of_pos_right B.size (by omega : 0 < L)
  have h₂ := Nat.mul_le_mul_left j hL
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSignedRangeSweepCost.lean
section

/-! # Physical clocks for the signed and range passes on the isolated directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

private theorem prepared_sweep_width {ps : Directory → Local.Params} (mode : Local.Pass)
    (hp : Procedure Typed.directory Local.paramsCode ps)
    (measured : Procedure.Measured blockSpan 30 (hp.pair (Procedure.identity Typed.directory)) id)
    (hw : ∀ (D : Directory) {p U : ℕ}, RawFields D p U → Local.ParamsWidth (ps D) (U.size+1))
    (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (Local.sweepStmt mode (Procedure.identity Typed.directory) hp).meter D ≤ C*(M+1)^62*L^k := by
  obtain ⟨P,hP,prep⟩ := meter_width_of_blockSpan measured A B j
  obtain ⟨S,k,hS,hk,sweep⟩ := Local.sweepPrinter_meter_static_width mode A T B j
  refine ⟨6*(P+S),max (j*30) k,by positivity,lt_max_of_lt_right hk,?_⟩
  intro D p M U L hL hs hstore hraw hu ht
  have hp' := prep D p M U L hL hs hstore hraw hu
  have hd := hw D hraw
  have hw' : Local.ParamsWidth (ps D) (B*L^j) :=
    ⟨hd.1.trans hu,hd.2.1.trans hu,hd.2.2.trans hu⟩
  have hs' := sweep (ps D) D p M U L hL hs hstore hraw hu hw' ht
  let t := (M+1)^62*L^(max (j*30) k)
  have h₁ : (hp.pair (Procedure.identity Typed.directory)).meter D ≤ P*t := by
    calc _ ≤ P*(M+1)^(2*30)*L^(j*30) := hp'
      _ ≤ P*(M+1)^62*L^(max (j*30) k) := Nat.mul_le_mul
        (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega) (by decide)))
        (Nat.pow_le_pow_right hL (le_max_left ..))
      _ = P*t := Nat.mul_assoc ..
  have h₂ : (Local.sweepPrinter mode).meter (ps D,D) ≤ S*t := by
    calc _ ≤ S*(M+1)^62*L^k := hs'
      _ ≤ S*(M+1)^62*L^(max (j*30) k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_right ..))
      _ = S*t := Nat.mul_assoc ..
  have hcomp := Procedure.meter_comp (Local.sweepPrinter mode) (hp.pair (Procedure.identity Typed.directory)) D
  change (Local.sweepStmt mode (Procedure.identity Typed.directory) hp).meter D ≤
    6*((hp.pair (Procedure.identity Typed.directory)).meter D+(Local.sweepPrinter mode).meter (ps D,D)) at hcomp
  exact hcomp.trans (by
    calc 6*((hp.pair (Procedure.identity Typed.directory)).meter D+(Local.sweepPrinter mode).meter (ps D,D))
        ≤ 6*(P*t+S*t) := Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)
      _ = _ := by dsimp only [t]; ring)

/-- The real signed-factor pass prepares the zero parameter tuple, retains the typed
directory, and prints every original signed factor with a uniform physical clock. -/
theorem factorSweep_meter_width (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      factorSweep.meter D ≤ C*(M+1)^62*L^k := by
  unfold factorSweep
  apply prepared_sweep_width
  · exact Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=1) (by simp [blockSpan])
  · intro D p U _
    change Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1
    simp

/-- The real range pass computes the length of the reported-count list in binary
before printing the identifier checks. Its scalar arguments obey the same clock
regardless of the numerical magnitudes of the global identifiers. -/
theorem rangeSweep_meter_width (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      rangeSweep.meter D ≤ C*(M+1)^62*L^k := by
  unfold rangeSweep
  apply prepared_sweep_width
  · exact Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=1) (by simp [blockSpan])
  · intro D p U h
    change D.reportedCounts.length.size+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1
    simpa using Nat.size_le_size h.lengths.2.2

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSubtotalPhysicalCost.lean
section

/-! # Physical running time for all subtotal descriptors

The native procedure resolves the cell's box tables and emits the prefix
and digit guards for each supplied report. Static one-copy mass bounds its
input and output lengths. Binary field widths and the fixed size of each
factor table control the local computations independently of the cell load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

/-- Quadratic output length using only the bit width of the fields. This also
covers global addresses that grow with the stretching parameter. -/
theorem program_output_width (D : Directory) (p : ℕ) {A M V G g L : ℕ}
    (hs : D.StaticBounds A M) (hc : D.CompactFields p V) (hw : V.size+1 ≤ G*L^g) :
    (serialized 8 (D.program p)).length ≤
      (16^4*64^9 * directoryMassCoefficient A * ((10000*3^3 : ℕ).size+6)*G)*(M+1)^2*L^g := by
  have hv : V ≤ 1*(V+2)^1 := by simp
  have h := D.program_serialized_length_le p hs hc hv
  apply h.trans
  calc _ ≤ _*(G*L^g) := Nat.mul_le_mul_left _ hw
       _ = _ := by simp only [Nat.one_add]; ring

private theorem collect_rows (A B j G g C e : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g →
      (∀ i : Fin D.reportedCounts.length, reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ C*(M+1)^62*L^e) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  let J := max (max j g) e + 1
  let Cin := 300*(8*A+4)*B
  let Cout := 16^4*64^9*directoryMassCoefficient A*((10000*3^3 : ℕ).size+6)*G
  let Q := A+Cin+Cout+C
  obtain ⟨K,hK⟩ := subtotalGuards_meter_of_rows Q 62 J (by decide)
  refine ⟨K+1,J*9,by omega,by dsimp [J]; omega,?_⟩
  intro D p M E U V L hs hm hr hc hL hU hV hrows
  let X := M+E+1
  have hM : M+1 ≤ X := by dsimp [X]; omega
  have hj : j ≤ J := by dsimp [J]; omega
  have hg : g ≤ J := by dsimp [J]; omega
  have he : e ≤ J := by dsimp [J]; omega
  have widen {b d t : ℕ} (hb : b ≤ Q) (ht : t ≤ J) :
      b*(M+1)^d*L^t ≤ Q*X^d*L^J :=
    Nat.mul_le_mul (Nat.mul_le_mul hb (Nat.pow_le_pow_left hM _)) (Nat.pow_le_pow_right hL ht)
  apply (hK D p X L (by omega) hL ?_ ?_ ?_ ?_).trans
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · exact hs.reports.trans (Nat.mul_le_mul (by dsimp [Q]; omega) hM)
  · apply (typed_directory_length D p hr).trans
    have hp := words_length_from_static D p hs hm
    calc _ ≤ 300*((8*A+4)*(M+1)^2)*(B*L^j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hU
         _ = Cin*(M+1)^2*L^j := by dsimp [Cin]; ring
         _ ≤ _ := widen (by dsimp [Q]; omega) hj
  · exact (program_output_width D p hs hc hV).trans (widen (by change Cout ≤ Q; dsimp [Q]; omega) hg)
  · exact fun i => (hrows i).trans (widen (by dsimp [Q]; omega) he)

/-- The complete native subtotal pass has degree sixty-three in the local
load. The global identifiers and each individual report enter only through
their binary widths. The constants precede every directory and every order. -/
theorem subtotalGuards_meter_static_width (A T B j G g R k : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) → (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  obtain ⟨C,e,_,_,hr⟩ := reportRow_meter_static_width A T B j R k
  obtain ⟨K,t,hK,ht,h⟩ := collect_rows A B j G g C e
  refine ⟨K,t,hK,ht,fun D p M E U V L hs hm raw hc hL hu hv tables digits =>
    h D p M E U V L hs hm raw hc hL hu hv (fun i => hr D p M U L i hL hs hm raw hu tables digits)⟩

/-- For the contiguous little-endian count bank, the numerical count cap's
bit length gives the report width uniformly, including the zero-width case. -/
theorem subtotalGuards_meter_countFields (A T B j G g R k : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L base gadgets cap : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      D.reportedCounts = DiagonalTallyCellReports.countFields base gadgets (Nat.clog 2 (cap+1)) →
      cap.size ≤ R*L^k →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  obtain ⟨K,t,hK,ht,h⟩ := subtotalGuards_meter_static_width A T B j G g R k
  refine ⟨K,t,hK,ht,fun D p M E U V L base gadgets cap hs hm hr hc hL hu hv tables layout width =>
    h D p M E U V L hs hm hr hc hL hu hv tables ?_⟩
  intro bs hb
  rw [layout] at hb
  rwa [DiagonalTallyCellReports.countField_length _ _ _ hb, Finish.countWidth_eq]

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPrivateCompilePhysical.lean
section

/-! # Resource bound for the real sparse private packet compiler

The coefficients and binary-width exponent depend on the fixed table alphabet
and public record formats. The expanded-load exponent is at most 63 for every
compiled cell. This theorem bounds the finite program that actually receives
the original typed packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPrivate

set_option maxHeartbeats 1200000

open CellSparse
open CellSparse.Packet.Emit

private theorem enlarge {x C W W' L a b d e : ℕ} (h : x ≤ C*W^a*L^b)
    (hW : W ≤ W') (hp : 1 ≤ W') (hL : 1 ≤ L) (ha : a ≤ d) (hb : b ≤ e) :
    x ≤ C*(W'^d*L^e) := by
  rw [← Nat.mul_assoc]
  exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hW a).trans
    (Nat.pow_le_pow_right hp ha))) (Nat.pow_le_pow_right hL hb))

/-- Uniform true-clock bound for original typed data, including all four
data-dependent passes, binary packet decoding, and clean transfers. Large
global identifiers are charged by their bit length. -/
theorem translateClock_physical (A T B j G g H R k : ℕ) :
    ∃ K e : ℕ, 0 < K ∧ 0 < e ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      1 ≤ L → D.StaticBounds A M → Packet.storedMass D ≤ A*(M+1)^2 →
      Packet.RawFields D p U → U.size+1 ≤ B*L^j →
      D.CompactFields p V → V.size+1 ≤ G*L^g →
      (∀ r ∈ D.records, (Packet.record r).length ≤ H) →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      translateClock D p ≤ K*(M+E+1)^63*L^e := by
  obtain ⟨C,hC⟩ := translateClock_of_degree 63 (by decide)
  obtain ⟨Cp,hp⟩ := Packet.compiler_input_sizes A B j
  obtain ⟨Cw,jw,_,_,hw⟩ := getRecordGuards_meter_of_width A B j H
  obtain ⟨Cf,jf,_,_,hf⟩ := factorSweep_meter_width A T B j
  obtain ⟨Cr,jr,_,_,hr⟩ := rangeSweep_meter_width A T B j
  obtain ⟨Ct,jt,_,_,ht⟩ := subtotalGuards_meter_static_width A T B j G g R k
  let J := jw+jf+jr+jt+j+1
  let coeff := Cw+Cf+Cr+Ct+Cp
  refine ⟨(C+1)*(coeff+1)^2,J+J+2,by positivity,by omega,?_⟩
  intro D p M E U V L hL hstatic hstore hraw hu hcompact hv hrecords hfactors hreports
  let W := M+E+1
  have hW : 1 ≤ W := by dsimp [W]; omega
  have hm : M+1 ≤ W := by dsimp [W]; omega
  let T₀ := W^63*L^J
  have w : getRecordGuards.meter D ≤ Cw*T₀ :=
    enlarge (hw D p M E U L hstatic hstore hraw hL hu hrecords) (le_refl _) hW hL (by decide) (by dsimp [J]; omega)
  have f : factorSweep.meter D ≤ Cf*T₀ :=
    enlarge (hf D p M U L hL hstatic hstore hraw hu hfactors) hm hW hL (by decide) (by dsimp [J]; omega)
  have r : rangeSweep.meter D ≤ Cr*T₀ :=
    enlarge (hr D p M U L hL hstatic hstore hraw hu hfactors) hm hW hL (by decide) (by dsimp [J]; omega)
  have t : (subtotalGuardsStmt (ExactQuantumFactoring.BitStackProgram.Procedure.identity Packet.Typed.directory)).meter D ≤ Ct*T₀ :=
    enlarge (ht D p M E U V L hstatic hstore hraw hcompact hL hu hv hfactors hreports) (le_refl _)
      hW hL (le_refl _) (by dsimp [J]; omega)
  have hpass : passMeters D ≤ coeff*W^63*L^J := calc
    _ ≤ Cw*T₀+Cf*T₀+Cr*T₀+Ct*T₀ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add w f) r) t
    _ = (Cw+Cf+Cr+Ct)*T₀ := by simp only [Nat.add_mul]
    _ ≤ coeff*T₀ := Nat.mul_le_mul_right _ (by dsimp [coeff]; omega)
    _ = _ := (Nat.mul_assoc ..).symm
  have hb : (Packet.bits D p).length ≤ coeff*W^2*L^J :=
    (hp D p M E U L hL hstatic hstore hraw hu).1.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (show Cp ≤ coeff by dsimp [coeff]; omega))
      (Nat.pow_le_pow_right hL (by dsimp [J]; omega)))
  exact (hC D p coeff W L J hW hL hpass hb).trans (by gcongr; omega)

end CellPrivate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedPrivateClock.lean
section

/-! # Uniform clock of the concrete private machine on genuine sparse cells

The typed compiler, private generator and bytecode execution all use their
measured finite-code bounds. A threshold and stretching exponent are chosen
before the batch, the public directory, the exterior bits and the field values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open Filter TeamScales CellMacro CellMacro.Generator CellSparse CompactMachine VPVNP.BurstRAM

private theorem small_width {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx : x ≤ 1) : width n x ≤ n := by
  have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by exact_mod_cast hn) hx)
  simpa only [width,Real.rpow_one,Nat.floor_natCast] using h

private theorem compact_digits {n r M E : ℕ} (hr : 1 ≤ r) (hM : M ≤ n) (hE : E ≤ n) :
    (4*(M+E+1)^3).size+1 ≤ 10*(logWidth r n+1) := by
  have le : 4*(M+E+1)^3 ≤ 32*(n+2)^3 := by
    have a := Nat.pow_le_pow_left (show M+E+1 ≤ 2*(n+2) by omega) 3
    rw [mul_pow] at a
    omega
  have h := size_of_polynomial_field le
  have d := size_le_logWidth n r hr
  norm_num [show (32:ℕ).size=6 by decide] at h
  omega

/-- The real typed routine fits both private limits, and its exact path sum equals
the cell contraction, solely from the public format, raw field width and actual
cell size constraints. No execution-clock or compiler-run premise is needed. -/
theorem eventually_private_cell (A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w U : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ c : CellInput, c.external.length ≤ E →
      c.directory.StaticBounds A M → c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
      c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass c.directory ≤ A*(M+1)^2 →
      Packet.RawFields c.directory c.privateWires U → U.size+1 ≤ B*(logWidth r n+1)^j →
      (∀ rec ∈ c.directory.records, (Packet.record rec).length ≤ H) →
      (∀ fs ∈ c.directory.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ c.directory.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
      c.directory.ProfileWidths →
      (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ width n (1/2) ∧
        cellClock w c ≤ n^25 ∧
        ∑ o ∈ choices cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
          o.2.value = c.weight := by
  obtain ⟨K,e,_,_,compile⟩ := CellPrivate.translateClock_physical A T B j 10 1 H R k
  let coeff := K+B+2
  let degree := max j e
  obtain ⟨ω,hω,physical⟩ := eventually_cell_resources A coeff degree
  refine ⟨ω,hω,?_⟩
  filter_upwards [physical,eventually_ge_atTop 1] with n bound hn
  intro r M E w U hr hrω hM hE hw hwn c hext hs hc hrec hrep hmass hraw hU hformat htable hbits hwidth
  let L := logWidth r n+1
  let X := M+E+1
  have hL : 1 ≤ L := by dsimp only [L]; omega
  have hX : 1 ≤ X := by dsimp only [X]; omega
  have bigJ := Nat.pow_le_pow_right hL (show j ≤ degree from le_max_left ..)
  have bigE := Nat.pow_le_pow_right hL (show e ≤ degree from le_max_right ..)
  have cubic := compact_digits hr (hM.trans (small_width hn _ (by norm_num))) (hE.trans (small_width hn _ (by norm_num)))
  have time := compile c.directory c.privateWires M E U (4*X^3) L hL hs hmass hraw hU hc
    (by simpa only [pow_one,X,L] using cubic) hformat htable hbits
  have boundTime : CellPrivate.translateClock c.directory c.privateWires ≤ coeff*X^96*L^degree :=
    time.trans (Nat.mul_le_mul (Nat.mul_le_mul (by dsimp [coeff]; omega)
      (Nat.pow_le_pow_right hX (show 63 ≤ 96 by decide))) bigE)
  have rawWords (v : ℕ) (hv : v ∈ Packet.words c.directory c.privateWires) : v.size ≤ coeff*L^degree := by
    have val := Packet.words_bounded _ _ hraw v hv
    rcases (max_choice 3 U) with eq|eq
    · rw [eq] at val
      have s := Nat.size_le_size val
      have hp : 1 ≤ L^degree := Nat.one_le_pow _ _ hL
      have cmin : 2 ≤ coeff := by dsimp [coeff]; omega
      exact s.trans ((show (3:ℕ).size ≤ coeff by exact cmin).trans (Nat.le_mul_of_pos_right _ hp))
    · rw [eq] at val
      have u : U.size ≤ B*L^j := (Nat.le_succ _).trans hU
      exact (Nat.size_le_size val).trans (u.trans (Nat.mul_le_mul (by dsimp [coeff]; omega) bigJ))
  obtain ⟨q,clock⟩ := bound r M E w hr hrω hM hE hw hwn c hext hs hc hrec hrep hmass rawWords boundTime
  exact ⟨q,clock,cell_value c hw hwidth clock⟩

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorDriver.lean
section

/-! # Actual private path sum for an RLE cell burst on the original dense logical bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellMacro CellMacro.Generator CellSparse CompactMachine CellDispatch

/-- The true, relatively addressed external slices of one prepared cell. -/
structure Field where
  /-- Number of supplied logical wire bits before the reports. -/
  width : ℕ
  /-- Ordered occupied intervals of that logical bank. -/
  spans : List Span
  /-- Raw reported counts and any source-use bits. -/
  tail : List Bool

/-- Bytes actually staged and fetched at the shared external interface. -/
def Field.bytes (e : Field) := encode e.width e.tail 0 e.spans

/-- The logical values presented to all original sparse directory operations. -/
def Field.values (e : Field) := expand e.width e.tail 0 e.spans

/-- The complete fixed private machine first restores the dense external slots, then
invokes the actual typed compiler, sparse generator and signed bytecode. -/
noncomputable def driver := CompactPacket.driver (Private.restore.seq CellPrivate.translate) 8 3

/-- The private work spent on restoring and reversing the logical bank. -/
def Field.restoreCost (e : Field) := Private.cost e.width e.tail 0 e.spans+2*e.values.length+1

/-- All true private work plus the actual sized burst reads. -/
noncomputable def clock (w : ℕ) (D : Directory) (k : ℕ) (e : Field) :=
  let payload := Packet.input D k e.bytes
  let ops := (withExternal e.values (D.program k)).expand []
  2*(3*((CompactFrame.pack w payload).length*w) +
    CompactPacket.generationCost 8 (Packet.bits D k) e.values (D.program k) (e.restoreCost+CellPrivate.translateClock D k) +
    (2*(stream ops).length+1)+budget ops)

/-- Real execution on the sparse supplied payload returns the original logical
external directory's code, including its signed terms and all private choices. -/
theorem driver_run (D : Directory) (k : ℕ) (e : Field) (widths : D.ProfileWidths) :
    ∃ t ≤ CompactPacket.generationCost 8 (Packet.bits D k) e.values (D.program k)
        (e.restoreCost+CellPrivate.translateClock D k),
      driver.Runs t (io (Packet.input D k e.bytes) [] [])
        (io [] [] (stream ((withExternal e.values (D.program k)).expand [])).reverse) := by
  obtain ⟨s,hs,restore⟩ := Private.restore_run e.width 0 e.tail e.spans (Packet.bits D k) []
  obtain ⟨t,ht,translated⟩ := CellPrivate.translate_run D k e.values widths
  have full := Fragment.runs_seq _ _ restore translated
  obtain ⟨u,hu,run⟩ := CompactPacket.driver_run_external (Private.restore.seq CellPrivate.translate) 8 3
    (Packet.bits D k) e.bytes e.values (D.program k) (D.program_fitsDepth _) full
  change s ≤ e.restoreCost at hs
  refine ⟨u,?_,run⟩
  dsimp only [CompactPacket.generationCost] at hu ⊢
  omega

/-- The signed sum on the actual fetched burst is the true directory value on the
zero-restored external assignment. -/
theorem cell_value {w n : ℕ} (D : Directory) (k : ℕ) (e : Field) (hw : 0<w) (widths : D.ProfileWidths)
    (room : clock w D k e ≤ n^25) :
    ∑ o ∈ choices driver n (CompactFrame.pack w (Packet.input D k e.bytes)), o.2.value =
      ∑ x : Fin k → Bool, D.weight (lookup (List.ofFn x++e.values)) := by
  obtain ⟨t,ht,run⟩ := driver_run D k e widths
  apply Eq.trans (sum_choices_packed driver n hw (Packet.input D k e.bytes) _ run ?_)
    (value_external_directory ..)
  dsimp only [clock] at room
  omega

/-- Physical packed-row certification for the prepared RLE driver and the logical
cells consumed by the signed continuation. The actual seven-word task postimage
supplies the compact bytes, while each bytecode reads the restored logical values. -/
theorem packedRows {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → TypedBatch.Task} (D : ℕ → Directory) (k : ℕ → ℕ) (ext : ℕ → Field) (hw : 0 < w)
    (placed : TypedBatch.PlacedRows pub m tasks count n (fun i => ⟨D i,k i,(ext i).bytes⟩))
    (layout : TypedBatch.Allocated w table count tasks) (room : ∀ j < count, (tasks j).cell.Room w)
    (control : TypedBatch.ControlLayout pub m tasks count)
    (data : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (D i).ProfileWidths ∧ clock w (D i) (k i) (ext i) ≤ n^25) :
    PackedRows (Frame.ofMemory pub m) (TypedBatch.written m tasks count) driver n
      (fun i => Packet.input (D i) (k i) (ext i).bytes)
      (fun i => (withExternal (ext i).values ((D i).program (k i))).expand []) := by
  have args := placed.arguments layout room control
  refine ⟨hw,fun i hi ho => (args i hi ho).1,fun i hi ho => (args i hi ho).2.1,
    fun i hi ho => (args i hi ho).2.2,?_⟩
  intro i hi ho
  obtain ⟨widths,bound⟩ := data i hi (by rw [←control.survives.2 i hi]; exact ho)
  obtain ⟨t,ht,run⟩ := driver_run (D i) (k i) (ext i) widths
  refine ⟨t,run,?_⟩
  dsimp only [clock] at bound
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCellCodec.lean
section

/-! # Physical and logical cell arguments for the finite-field evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA TypedBatch CellDispatch CompactMachine CellMacro.Generator CellSparse

/-- The library has a fixed decoder for its argument representation. For
sparse inputs, the per-cell fields describe the real bytes and the logical
values in the proof of that fixed decoder's execution. -/
inductive Codec where
  /-- Input bytes are exactly the supplied logical values. -/
  | dense
  /-- The logical values are restored from true intervals and the raw report suffix. -/
  | sparse (fields : ℕ → SparseExterior.Field)

/-- The decoder is fixed for each physical input format. -/
noncomputable def Codec.driver : Codec → Fragment IO
  | .dense => cellDriver
  | .sparse _ => SparseExterior.driver

/-- Original directory with the exterior bytes actually present in the fetched argument. -/
def Codec.physical : Codec → (ℕ → CellInput) → ℕ → CellInput
  | .dense, cells => cells
  | .sparse fields, cells => fun i => {cells i with external := (fields i).bytes}

/-- The private clock and the identification of the logical assignment on a real owned row. -/
def Codec.Valid (codec : Codec) (w n : ℕ) (c : CellInput) (i : ℕ) : Prop :=
  c.directory.ProfileWidths ∧ match codec with
  | .dense => cellClock w c ≤ n^25
  | .sparse fields => SparseExterior.clock w c.directory c.privateWires (fields i) ≤ n^25 ∧ (fields i).values=c.external

/-- Executed bytecode, using the field restored by the chosen native decoder. -/
private noncomputable def Codec.ops : Codec → CellInput → ℕ → List CellMacro.Op
  | .dense, c, _ => c.stmt.expand []
  | .sparse fields, c, i => (withExternal (fields i).values (c.directory.program c.privateWires)).expand []

private theorem Codec.packed {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} (codec : Codec) (cells : ℕ → CellInput) (hw : 0 < w)
    (placed : PlacedRows pub m tasks count n (codec.physical cells)) (alloc : Allocated w table count tasks)
    (room : ∀ i < count, (tasks i).cell.Room w) (ctrl : ControlLayout pub m tasks count)
    (valid : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      codec.Valid w n (cells i) i) :
    PackedRows (Frame.ofMemory pub m) (written m tasks count) codec.driver n
      (fun i => Packet.input (cells i).directory (cells i).privateWires ((codec.physical cells i).external))
      (fun i => codec.ops (cells i) i) := by
  cases codec with
  | dense => exact concretePackedRows hw placed alloc room ctrl valid
  | sparse fields =>
    exact SparseExterior.packedRows (fun i => (cells i).directory) (fun i => (cells i).privateWires) fields
      hw placed alloc room ctrl (fun i hi own => ⟨(valid i hi own).1,(valid i hi own).2.1⟩)

private theorem Codec.logical {w n : ℕ} (codec : Codec) (c : CellInput) (i : ℕ) (valid : codec.Valid w n c i) :
    CellMacro.value (codec.ops c i) ⟨true,false⟩ [] = c.weight := by
  cases codec with
  | dense => exact value_external_directory ..
  | sparse fields =>
    change CellMacro.value ((withExternal (fields i).values (c.directory.program c.privateWires)).expand []) _ [] = _
    rw [valid.2.2]
    exact value_external_directory ..

/-- True paths and clock of the finite team's physical packet preparation and
signed private calls, with values taken on the restored logical exterior. -/
theorem Codec.team_value (codec : Codec) {w table count n : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (tasks : ℕ → Task) (cells : ℕ → CellInput) (routines : TeamOpcode.Macros w 8)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count)
    (space : table+7*count ≤ 2^w) (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) (placed : PlacedRows pub m tasks count n (codec.physical cells))
    (directory : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (privateData : ∀ i < (Frame.ofMemory pub m).count,
      (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      codec.Valid w n (cells i) i) :
    let mac := install codec.driver n routines
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∃ pre t, Runs pub mac entry s m pre t mt ∧
      traceCost pre ≤ loadDirectory.slots+TypedBatch.setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      let paths := CompactBatch.preparedHistories pre f pub mt (choices codec.driver n)
      (∀ bits es, TeamRAM.execute (runCells.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ paths ∧ es.map TeamRAM.Event.choices = bits) ∧
      (∀ es ∈ paths, TeamContraction.Within (traceCost pre + (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length)) (TeamScales.width n (1/2)) (n^25) es) ∧
      ∑ es ∈ paths, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  intro mac f mt
  obtain ⟨pre,t,prep,cost,_⟩ := entry_run pub mac s m tasks frame width base len space layout source room
  obtain ⟨ff,owners⟩ := control.survives
  change Frame.ofMemory pub mt=f at ff
  change ∀ i < f.count, mt (f.address i)=m (f.address i) at owners
  have hw : 0<w := by cases w with
    | zero => simp at frame
    | succ => omega
  have packed := codec.packed cells hw placed layout (fun i hi => (room i hi).2) control privateData
  refine ⟨pre,t,prep,cost,?_,prepared_within codec.driver routines placed layout (fun i hi => (room i hi).2) control prep,?_⟩
  · intro bits es
    have endRoom : (Frame.ofMemory pub mt).base + 3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ directory
    rw [←ff]
    exact CompactBatch.mem_prepared_iff_of (by decide : entry.deterministic=true)
      (by decide : entry.withoutAccept=true) prep (mem_choices codec.driver n routines) (by omega) endRoom
  · rw [CompactBatch.sum_prepared_of (by decide : entry.unsigned=true) prep,CompactMachine.sum_directory pub _ n packed]
    have same : f.ownedRows mt 0 f.count = f.ownedRows m 0 f.count := by
      apply List.filter_congr
      intro i hi
      rw [owners i (by simpa using hi)]
    rw [same]
    congr 1
    apply List.map_congr_left
    intro i hi
    have mem := List.mem_filter.mp hi
    exact codec.logical (cells i) i (privateData i (by simpa using mem.1) (of_decide_eq_true mem.2))

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI

end
