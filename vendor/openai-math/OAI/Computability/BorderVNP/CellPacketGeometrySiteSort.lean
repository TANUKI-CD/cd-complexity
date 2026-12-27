-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.CoverDeckPackRunData
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.PackedBankProfiles
import OAI.Computability.BorderVNP.LabelIndexAllocation
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.PrivatePlacementProof
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.CrossingProfileValue
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.CubeLabelNetworkRun
import OAI.Computability.BorderVNP.FragmentRows
import OAI.Computability.BorderVNP.DiagonalExternalSewVolume
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse

-- OAI/Computability/BorderVNP/PackedInheritedHookCode.lean
section

/-! # Word template for a terminal-side clipped-hook record

One arithmetic record takes the looked-up matched count, a live interval's
ordinal and span, and its canonical virtual wire start. It is exactly the
compressed equality of the terminal's immutable sparse program. Empty spans
retain their encoded ordinal, while no bit is read at that ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open scoped Classical

/-- The four live numeric operands of one hook equality. -/
inductive Arg where | matched | span | ordinal | wire
  deriving DecidableEq

instance : Fintype Arg := ⟨{.matched,.span,.ordinal,.wire},by intro i; cases i <;> simp⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The terminal original row's start per matched block. -/
noncomputable def originalScale := (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin e.count) (.inr (.inl ()))).val *
  (Nat.clog 2 e.count+2*m)

/-- The generated record word tape for one candidate, with exact copy and lane strides. -/
noncomputable def code : RecordCode Arg :=
  let stage := WidthExpr.binary .add (PoolCircuit.scaleExpr .matched (originalScale e)) (.field .ordinal)
  let work := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)
  let cable := WidthExpr.binary .add (PoolCircuit.scaleExpr .matched work) (.field .wire)
  .equal (.const 1) (.field .span) ⟨stage,.const 0,.const 1⟩ ⟨cable,.const 0,.const 1⟩

/-- The compressed tag, copy and span fields and the two three-word ports occupy nine words. -/
theorem code_length : (code e).words.length = 9 := rfl

/-- Fixed straight-line node count for the nine payload fields. -/
noncomputable def nodes := ∑ j : Fin 9, ((code e).words[j.val]'(j.isLt.trans_eq (code_length e).symm)).nodes

/-- The two address additions are the only arithmetic which needs headroom beyond the four inputs. -/
theorem words_fit (w : ℕ) (x : Arg → ℕ) (h : ∀ i,x i < 2^w) (hone : 1 < 2^w)
    (hstage : originalScale e*x .matched+x .ordinal < 2^w)
    (hwire : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*x .matched+x .wire < 2^w) :
    ∀ expr ∈ (code e).words,expr.Fits w x := by
  have hs := PoolCircuit.scale_fits w x .matched (originalScale e) (h _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hstage)
  have hc := PoolCircuit.scale_fits w x .matched (Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m))
    (h _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hwire)
  change ∀ expr ∈ ([WidthExpr.const 1,.const 1,.field .span,
    .binary .add (PoolCircuit.scaleExpr .matched (originalScale e)) (.field .ordinal),.const 0,.const 1,
    .binary .add (PoolCircuit.scaleExpr .matched (Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)))
      (.field .wire),.const 0,.const 1] : List (WidthExpr Arg)),expr.Fits w x
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    WidthExpr.Fits,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply]
  exact ⟨hone,hone,h _,⟨hs,h _,hstage⟩,Nat.two_pow_pos _,hone,⟨hc,h _,hwire⟩,Nat.two_pow_pos _,hone⟩

/-- The mathematical four-field row for a clipped hook whose physical destination owns the terminal. -/
def fields (j span ordinal wire : ℕ) : Arg → ℕ
  | .matched => j | .span => span | .ordinal => ordinal | .wire => wire

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S) {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (binName : S → ℕ) (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) (src : Bool)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "edge₀" => seedHook e p bin perm a d z src

/-- At the actual live matched cable this word template decodes to the physical
terminal-side hook equality, including its original row ordinal and the true
incident word start. -/
theorem read_record :
    let desc := descriptor p.layout bin perm m binName z (some (d,true))
    let v := (G₀).dst edge₀
    let wire := wireStart G₀ edgeID portID v ⟨edge₀,.inr rfl⟩
    (code e).read (fields j₀ desc.span desc.ordinal wire) =
      terminalHook e p bin perm positive first q a id work₀ siteID edgeID portID binName d z src := by
  intro desc v wire
  let t := (d,if src then positive z.val else !(positive z.val))
  let node := seedSite e p bin perm positive first q a (.inr (.inl t))
  have hv : v = node := (hook_fields e p bin perm positive first q binName a d z src).2.1
  have off : CellAddresses.siteBase G₀ id v siteID work₀ ⟨v,rfl⟩ = 0 :=
    (congrArg (fun u => CellAddresses.siteBase G₀ id u siteID work₀ ⟨u,rfl⟩) hv).trans
      (profile_start e p bin perm positive first q a siteID (.inr t))
  have hn : ∀ u : Incident G₀ v, (G₀).src u.val ≠ (G₀).dst u.val :=
    hv.symm ▸ profile_noLoop e p bin perm positive first q a (.inr t)
  have hwire := singleton_wire G₀ v work₀ edgeID portID hn ⟨edge₀,.inr rfl⟩
  let L := terminalLayout j₀ m (q a).val
  have stride := terminalStride j₀ m (q a).val (profileCounts_total e _ q a)
  have base : (L.port (.inr (.inl ()))).base = originalScale e*j₀ := by
    simp only [L,BankLayout.port,stride,originalScale]
    ac_rfl
  have work : work₀ v = Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀ := by
    rw [hv]
    change BankCharges.volume e j₀ (q a).val (.inr (.inl t)) = _
    simp only [BankCharges.volume,stride]
    ac_rfl
  simp only [code,RecordCode.read,PortCode.read,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply,fields]
  change _ = Record.equal 1 desc.span
    (desc.terminalPort ⟨CellAddresses.siteBase G₀ id v siteID work₀ ⟨v,rfl⟩+(L.port (.inr (.inl ()))).base,0,1⟩)
    ⟨CellAddresses.wireBase G₀ id v edgeID portID work₀ ⟨v,rfl⟩ ⟨edge₀,.inr rfl⟩,0,1⟩
  rw [off,zero_add,base,hwire,work]
  simp [CutDescriptor.terminalPort,CutDescriptor.slice,wire]

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedHookFrame.lean
section

/-! # Executing the full rectangular immutable hook packet

The matched-count join, the clipped interval words, and the destination wire
view are shared across all scalar operands. The public output includes the
successor occupancy bit, destination site address, and all nine words of the
actual sparse equality command.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

/-- Shared numeric input vector of every potential clipped-hook packet. -/
noncomputable def operands : Frame σ (Row old D × Arg × Fin w) :=
  let joined := parallelFrame (matched e seed F counts) (parallelFrame cut (Views.frame F))
  joined.select fun (t : Row old D × Arg × Fin w) =>
    let r := t.1
    let j := t.2.2
    let b : Band D := some (r.2.1,true)
    match t.2.1 with
    | .matched => .inl (r,j)
    | .span => .inr (.inl ((r.1,b),.span,j))
    | .ordinal => .inr (.inl ((r.1,b),.ordinal,j))
    | .wire => .inr (.inr (.inl (.inl (.inr (candidate e (n := n) r))),j))

omit [NeZero D] in
/-- The live cut and virtual address passes occur once in the hook operand frame. -/
theorem operands_size : (operands e seed F counts cut).size =
    (matched e seed F counts).size+cut.size+(Views.frame F).size := by
  simp [operands,parallelFrame_size,Nat.add_assoc]

/-- One scalar expression in the nine-word native payload. -/
noncomputable def wordExpr (j : Fin 9) : WidthExpr Arg :=
  (code e).words[j.val]'(j.isLt.trans_eq (code_length e).symm)

omit [NeZero D] in
/-- Reading the nine expression values produces the native serialized equality in order. -/
theorem wordExpr_value (x : Arg → ℕ) (j : Fin 9) :
    (wordExpr e j).eval x = (Packet.record ((code e).read x))[j.val]?.getD 0 := by
  rw [← RecordCode.words_eval]
  simp [wordExpr,j.isLt.trans_eq (code_length e).symm]

/-- The enable bit, destination site pointer, and nine words of one live hook packet. -/
abbrev Column (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Fin 9 × Fin w))

variable (occupied : Fin (edgeCapacity e old n) → σ)

omit [NeZero D] in
/-- Emit all hook packets for all live branches using one gate list chosen only
from the static input pins. Disabled candidates retain an explicit zero enable. -/
theorem exists_frame :
    ∃ f : Frame σ (Row old D × Column d w), f.size ≤ (operands e seed F counts cut).size+1+
      Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) ∧
    ∀ x r, f.eval x (r,.inl ()) = x (occupied (candidate e (n := n) r)) ∧
      (∀ j, f.eval x (r,.inr (.inl j)) = x (F.ptr (.inl (.inr (candidate e (n := n) r))) j)) ∧
      ∀ j : Fin 9, let input := fun i => value (fun l => (operands e seed F counts cut).eval x (r,i,l))
        (wordExpr e j).Fits w input →
          value (fun l => f.eval x (r,.inr (.inr (j,l)))) = (Packet.record ((code e).read input))[j.val]?.getD 0 := by
  let source := operands e seed F counts cut
  let leaf (t : Row old D × Fin 9) := ((wordExpr e t.2).frame w).subst
    (Frame.initial (fun i : Arg × Fin w => (t.1,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let payload := joint.subst source
  let flags : Frame σ (Row old D × (Unit ⊕ Fin d)) := Frame.initial fun t => t.2.elim
    (fun _ => occupied (candidate e (n := n) t.1)) (fun j => F.ptr (.inl (.inr (candidate e (n := n) t.1))) j)
  let pins (t : Row old D × Column d w) : (Row old D × (Unit ⊕ Fin d)) ⊕ (Σ _ : Row old D × Fin 9, Fin w) :=
    match t.2 with
    | .inl u => .inl (t.1,.inl u)
    | .inr (.inl j) => .inl (t.1,.inr j)
    | .inr (.inr (k,j)) => .inr ⟨(t.1,k),j⟩
  let out := (parallelFrame flags payload).select pins
  refine ⟨out,?_,fun x r => ⟨?_,?_,?_⟩⟩
  · have hl (t : Row old D × Fin 9) : (leaf t).size ≤ (wordExpr e t.2).nodes*(100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (wordExpr e t.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ => hl t
    have hn : (∑ t : Row old D × Fin 9,(wordExpr e t.2).nodes*(100*(w+1)^2)) =
        Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Row old D, ∑ j : Fin 9,(wordExpr e j).nodes*(100*(w+1)^2)) = _
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul]
      rfl
    rw [hn] at hsum
    simp only [out,Frame.select_size,parallelFrame_size,flags,Frame.initial_size,payload,Frame.subst_size,zero_add,source]
    omega
  · simp [out,pins,flags]
  · intro j
    simp [out,pins,flags]
  · intro j input hfit
    let localBits := fun i : Arg × Fin w => source.eval x (r,i)
    have hv : (fun l => out.eval x (r,.inr (.inr (j,l)))) = ((wordExpr e j).frame w).eval localBits := by
      funext l
      simp [out,pins,payload,he,leaf,localBits]
      congr 1
      funext i
      simp
    rw [hv]
    exact ((wordExpr e j).frame_value w localBits hfit).trans (wordExpr_value e input j)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCableTriples.lean
section

/-! # Exporting the three cable words for the cube chooser

The source and destination cells come from the batched lookup of the actual site
pointers. The last word is the compressed width. Empty and cell-internal cables
produce the canonical zero triple. Thus neither can add nodes to a cell's incidence
list, and surviving edges retain their stable physical edge order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord eqWord_eval eqWord_size from OAI.Computability.BorderVNP.GeometryFrameEncoding
open private extend extend_value extend_map from OAI.Computability.BorderVNP.PackedBankProfiles
open scoped Classical

variable {s m n C d k w b : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private abbrev Work (σ : Type*) (m n k : ℕ) := σ ⊕ (End m n × Fin k)
private def label (e : Fin m) (left : Bool) (j : Fin k) : Expr (Work σ m n k) :=
  .input (.inr (.inl (if left then .inl e else .inr e),j))
private def width (e : Fin m) (j : Fin w) : Expr (Work σ m n k) := .input (.inl (F.edgeWidth e j))

private def live (e : Fin m) : Expr (Work σ m n k) :=
  ((eqWord (label e true) (label e false)).not).and ((eqWord (width F e) (fun _ => .const false)).not)

private def pad {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι) : Fin b → Expr ι :=
  fun j => extend (.const false) xs (b-a) (Fin.cast (by omega) j)

private theorem pad_value {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι) (x : ι → Bool) :
    wordValue x (pad h xs) = wordValue x xs := by
  have castValue (v : ℕ) (eq : b = a+v) :
      wordValue x (fun j : Fin b => extend (.const false) xs v (Fin.cast eq j)) = wordValue x xs := by
    subst b
    have eq := extend_map (fun e : Expr ι => e.eval x) (.const false) xs v
    change value ((fun e : Expr ι => e.eval x) ∘ extend (.const false) xs v) = _
    rw [eq]
    exact extend_value _ _
  exact castValue (b-a) (by omega)

private theorem pad_size {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι)
    (hs : ∀ j, (xs j).size = 1) (j : Fin b) : (pad h xs j).size = 1 := by
  have eq := extend_map (fun e : Expr ι => e.size) (.const false) xs (b-a)
  have one : (fun e : Expr ι => e.size) ∘ xs = fun _ => 1 := funext hs
  rw [one] at eq
  have all (v : ℕ) (j : Fin (a+v)) : extend 1 (fun _ : Fin a => (1 : ℕ)) v j = 1 := by
    induction v with
    | zero => rfl
    | succ v ih => exact Fin.cases rfl ih j
  exact (congrFun eq _).trans (all ..)

private def column (hk : k ≤ b) (hw : w ≤ b) (i : Fin m) (c : Fin 3) : Fin b → Expr (Work σ m n k) :=
  if c = 0 then pad hk (label i true) else if c = 1 then pad hk (label i false) else pad hw (width F i)

private def masked (hk : k ≤ b) (hw : w ≤ b) (p : (Fin m × Fin 3) × Fin b) : Expr (Work σ m n k) :=
  (live F p.1.1).and (column F hk hw p.1.1 p.1.2 p.2)

/-- The exported rows form a contiguous, row-major array of triples. -/
noncomputable def frame (hk : k ≤ b) (hw : w ≤ b) : Frame σ (Fin (m*3) × Fin b) :=
  ((labels F).withInput.step (masked F hk hw)).select fun ij => (finProdFinEquiv.symm ij.1,ij.2)

/-- Word offset in the flat cable array. -/
def index (i : Fin m) (c : Fin 3) : Fin (m*3) := finProdFinEquiv (i,c)

/-- Cable word offset is three times the stable row plus its column. -/
theorem index_val (i : Fin m) (c : Fin 3) : (index i c).val = i.val*3+c.val := by
  change c.val+3*i.val = _
  omega

/-- Decode the numerical triple from the genuine physical cell lookup and width column. -/
noncomputable def row (x : σ → Bool) (i : Fin m) : Cube.LabelIndex.Cable :=
  let a := data F x
  let l := a.loc (.inl (.inl i))
  let r := a.loc (.inl (.inr i))
  if l = r ∨ a.edge i = 0 then ⟨0,0,0⟩ else ⟨l,r,a.edge i⟩

/-- Interpret each of the three output words in the native ABI. -/
def get (r : Cube.LabelIndex.Cable) (c : Fin 3) := if c=0 then r.src else if c=1 then r.dst else r.width

private theorem zero_value : ∀ a, value (fun _ : Fin a => false) = 0
  | 0 => rfl
  | a+1 => by simp [value,zero_value a]

/-- Every output word has the value specified by the original cable directory. -/
theorem frame_value (hk : k ≤ b) (hw : w ≤ b) (x : σ → Bool) (i : Fin m) (c : Fin 3) :
    value (fun j => (frame F hk hw).eval x (index i c,j)) = get (row F x i) c := by
  let y := (labels F).withInput.eval x
  let a := data F x
  have hl : wordValue y (label i true) = a.loc (.inl (.inl i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have hr : wordValue y (label i false) = a.loc (.inl (.inr i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have he : wordValue y (width F i) = a.edge i := by
    simp [y,a,wordValue,width,StatementCircuit.Expr.eval,data,Function.comp_def]
  have hz : wordValue y (fun _ : Fin w => .const false) = 0 := zero_value w
  have flag : (live F i).eval y = true ↔ ¬ (a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0) := by
    simp only [live,StatementCircuit.Expr.eval,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      eqWord_eval,hl,hr,he,hz,not_or]
  simp only [frame,Frame.select_eval,index,Equiv.symm_apply_apply,Frame.step_eval,masked,
    StatementCircuit.Expr.eval]
  change value (fun j => (live F i).eval y && (column F hk hw i c j).eval y) = get (row F x i) c
  by_cases h : a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0
  · have hfalse := Bool.eq_false_iff.mpr (fun ht => flag.mp ht h)
    simp only [hfalse,Bool.false_and,zero_value]
    have rowEq : row F x i = ⟨0,0,0⟩ := ite_eq_left h
    simp [rowEq,get]
  · rw [show (live F i).eval y = true from flag.mpr h]
    have rowEq : row F x i = ⟨a.loc (.inl (.inl i)),a.loc (.inl (.inr i)),a.edge i⟩ := ite_eq_right h
    simp only [Bool.true_and,rowEq]
    change wordValue y (column F hk hw i c) = _
    fin_cases c <;> simp [column,get,pad_value,hl,hr,he]

/-- The export is linear in the number of sparse rows, times the word arithmetic
widths. The only nonlocal step is the shared batched endpoint lookup. -/
theorem frame_size (hk : k ≤ b) (hw : w ≤ b) :
    (frame F hk hw).size ≤ labelBound s m n d k + (m*3)*b*(30*k+30*w+11) := by
  have hs (i : Fin m) : (live F i).size ≤ 30*k+30*w+9 := by
    have a := eqWord_size (label (σ:=σ) (k:=k) (n:=n) i true) (label i false) (fun _ => le_rfl) (fun _ => le_rfl)
    have b := eqWord_size (width F i) (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [live,StatementCircuit.Expr.size]; omega
  have bound (p : (Fin m × Fin 3) × Fin b) : (masked F hk hw p).size ≤ 30*k+30*w+11 := by
    have hcol : (column F hk hw p.1.1 p.1.2 p.2).size = 1 := by
      unfold column
      split <;> first | apply pad_size _ _ (fun _ => rfl) | (split <;> apply pad_size _ _ (fun _ => rfl))
    simp only [masked,StatementCircuit.Expr.size,hcol]
    have := hs p.1.1
    omega
  have hh := Frame.step_size_le (labels F).withInput (masked F hk hw) _ bound
  simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hh
  exact hh.trans (Nat.add_le_add_right (labels_size F) _)

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCablePhysical.lean
section

/-! # Cable triples on the final adaptive network

Each surviving nonlocal cable uses the physical ordinal of its edge in the
public sparse layout. Every other slot is exactly the zero triple, including
same-cell edges and unoccupied ordinals. Cell numbers in these tables are the
public ordinals consumed by the native cube chooser.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex Function
open private srcKey dstKey from OAI.Computability.BorderVNP.PackedCellAddressScatter
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- The embedding keeps each surviving cable in the original physical edge order. -/
def wireOrd : N.CrossingEdge cell ↪ Fin m := (Embedding.subtype _).trans edgeID

/-- All three words for an occupied sparse slot on the actual network. -/
theorem row_edge (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.Edge) :
    row F x (edgeID e) = if cell (N.src e) = cell (N.dst e) ∨ N.width e = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e)).val,(cell (N.dst e)).val,N.width e⟩ := by
  have he : (data F x).edge (edgeID e) = N.width e := h.edge e
  simp only [row,srcKey N cell aux siteID edgeID portID F h,dstKey N cell aux siteID edgeID portID F h,
    he,code,Fin.val_inj]

/-- A positive-width crossing row supplies the true endpoints and compressed width. -/
theorem row_crossing (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.CrossingEdge cell) :
    row F x (wireOrd N cell edgeID e) = if N.width e.val = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e.val)).val,(cell (N.dst e.val)).val,N.width e.val⟩ := by
  simpa only [wireOrd,Embedding.trans_apply,Embedding.subtype_apply,e.property,false_or] using
    row_edge N cell aux siteID edgeID portID F h code e.val

/-- Vacant slots have zero width irrespective of the unresolved site pointer. -/
theorem row_hole (h : Represents N cell aux siteID edgeID portID F x)
    (i : Fin m) (hi : i ∉ Set.range edgeID) : row F x i = ⟨0,0,0⟩ := by
  exact ite_eq_left (Or.inr (h.edgeHole i hi))

/-- Every slot outside the crossing-edge embedding has three zero words. -/
theorem row_unused (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (i : Fin m) (hi : i ∉ Set.range (wireOrd N cell edgeID)) :
    row F x i = ⟨0,0,0⟩ := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    have same : cell (N.src e) = cell (N.dst e) := by
      by_contra ne
      exact hi ⟨⟨e,ne⟩,rfl⟩
    rw [row_edge N cell aux siteID edgeID portID F h code,ite_eq_left (Or.inl same)]
  · exact row_hole N cell aux siteID edgeID portID F h i occupied

/-- Every sparse cable row names legal cells, including the zero sentinel. -/
theorem row_endpoints (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (pos : 0 < C) (i : Fin m) :
    (row F x i).src < C ∧ (row F x i).dst < C := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    rw [row_edge N cell aux siteID edgeID portID F h code]
    split
    · exact ⟨pos,pos⟩
    · exact ⟨(cell _).isLt,(cell _).isLt⟩
  · rw [row_hole N cell aux siteID edgeID portID F h i occupied]
    exact ⟨pos,pos⟩

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelProducerVolumes.lean
section

/-! # Exact traffic volumes of the sparse cable and delivery producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex
open scoped BigOperators Classical

/-- Even the *raw* width sum of all reserved slots counts only physical cables
between distinct final cells. Holes and absorbed rows have actual width word zero. -/
theorem raw_width_sum {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val) :
    (∑ i, (row F x i).width) = ∑ e : N.CrossingEdge cell, N.width e.val := by
  let E := wireOrd N cell edgeID
  symm
  apply Fintype.sum_of_injective E E.injective
  · intro i hi
    rw [row_unused N cell aux siteID edgeID portID F h code i hi]
  · intro e
    rw [row_crossing N cell aux siteID edgeID portID F h code e]
    split <;> simp_all

end Packing.CableTriples

namespace Packing.Directory

open scoped BigOperators

/-- Every nonempty candidate is sourced at an actual team. In the private region
this follows from intersection with the allocated concatenation of processor tails. -/
theorem Layout.populated_team (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {r : Row} (mem : r ∈ d.directory pp lp) : r.team < d.teams := by
  obtain ⟨i,hi,rfl,positive⟩ := (d.mem_directory_iff pp lp r).mp mem
  by_cases priv : i < 2*d.entries
  · simp only [Layout.row,ite_eq_left priv] at positive ⊢
    let j := i/2
    let tail := d.literal/2
    let start := j*d.description
    let k := i%2
    let p := slice start d.description tail k
    change 0 < p.2 at positive
    have hit := (mem_slice_iff start d.description tail k p.1).mp
      ⟨le_rfl,Nat.lt_add_of_pos_right positive⟩
    change _ ∧ p.1 < start+d.description ∧ _ ≤ p.1 ∧ _ at hit
    have a : j < d.entries := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    have h := (Nat.mul_le_mul_right d.description a).trans fits
    have upto : start+d.description ≤ d.teams*d.processors*tail := by
      simpa only [start,tail,Nat.succ_mul] using h
    have mul : (start/tail+k)*tail < (d.teams*d.processors)*tail := hit.2.2.1.trans_lt (hit.2.1.trans_le upto)
    exact (Nat.div_lt_iff_lt_mul hp).mpr (Nat.lt_of_mul_lt_mul_right mul)
  · simp only [Layout.row,ite_eq_right priv,Layout.liveRow]
    let pieces := d.literal/d.block+2
    have pos : 0 < pieces := Nat.zero_lt_succ _
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    apply (Nat.div_lt_iff_lt_mul hf).mpr
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold candidates at hi
    dsimp [pieces]
    omega

private theorem list_get_sum {α : Type*} (xs : List α) (f : α → ℕ) :
    (xs.map f).sum = ∑ i, f (xs.get i) := by
  conv_lhs => rw [← List.ofFn_get xs,List.map_ofFn,List.sum_ofFn]
  rfl

/-- All delivered widths, summed across both optional fields and every compact
row, are bounded by the manuscript's total source volume. -/
theorem Layout.populated_width (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2)) :
    ((d.directory pp lp).map Row.width).sum ≤ d.teams*((d.fields+1)*(d.processors*d.literal)) := by
  let rows := d.directory pp lp
  have splitRow (i : Fin rows.length) :
      (∑ t : Fin d.teams, if (rows.get i).team = t.val then (rows.get i).width else 0) = (rows.get i).width := by
    let t : Fin d.teams := ⟨(rows.get i).team,d.populated_team pp lp hp hf fits (List.get_mem ..)⟩
    change (∑ u : Fin d.teams, if t.val = u.val then (rows.get i).width else 0) = _
    simp only [Fin.val_inj,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have team (t : Fin d.teams) :
      (∑ i : Fin rows.length, if (rows.get i).team = t.val then (rows.get i).width else 0) ≤
        (d.fields+1)*(d.processors*d.literal) := by
    simpa only [list_get_sum] using d.populated_outgoing pp lp t.val hp hf hb
  rw [list_get_sum]
  change (∑ i : Fin rows.length, (rows.get i).width) ≤ _
  calc
    _ = ∑ i : Fin rows.length, ∑ t : Fin d.teams, if (rows.get i).team = t.val then (rows.get i).width else 0 :=
      Finset.sum_congr rfl (fun i _ => (splitRow i).symm)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _t : Fin d.teams, (d.fields+1)*(d.processors*d.literal) := Finset.sum_le_sum (fun t _ => team t)
    _ = _ := by simp

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryRowFields.lean
section

/-! # Word range of the seven fields of every populated delivery row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The fitted ends of the source arrays and the occupied receiving intervals
bound every word actually emitted in the compact directory. -/
theorem Layout.populated_words_fit_of_slabs (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W : ℕ} (teamsFit : d.teams ≤ 2^W) (procFit : d.processors ≤ 2^W)
    (fieldFit : d.fields ≤ 2^W) (literalFit : d.literal < 2^W)
    (cellFit : ∀ key, (d.keyPlacement pp lp key).1 < 2^W)
    (endFit : ∀ key, (d.keyPlacement pp lp key).2 + d.keyWidth key ≤ 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W := by
  let r := (d.directory pp lp)[i.val]
  have mem : r ∈ d.directory pp lp := List.getElem_mem i.isLt
  obtain ⟨j,hj,row,pos⟩ := (d.mem_directory_iff pp lp r).mp mem
  have team := (d.populated_team pp lp bounds.processors fields tails mem).trans_le teamsFit
  have ⟨proc,last⟩ := d.populated_source_bounds pp lp mem bounds.processors
    (e := r.width-1) (by omega)
  have procWord := proc.trans_le procFit
  have field : r.field < d.fields := by
    rw [← row]
    by_cases p : j < 2*d.entries
    · simpa only [Layout.row,p,ite_true,Layout.privateRow] using fields
    · simp only [Layout.row,p,ite_false,Layout.liveRow]
      exact Nat.mod_lt _ fields
  have fieldWord := field.trans_le fieldFit
  let b : d.CandidateBit pp lp := ⟨⟨j,hj⟩,⟨0,by change 0 < (d.row pp lp j).width; rwa [row]⟩⟩
  let x := d.destinationKey pp lp bounds b
  obtain ⟨hc,hs⟩ := d.destinationKey_placement pp lp bounds b
  change (d.row pp lp j).cell = (d.keyPlacement pp lp x.1).1 at hc
  change (d.row pp lp j).slot + 0 = (d.keyPlacement pp lp x.1).2 + x.2.val at hs
  rw [row] at hc hs
  have cellWord := hc ▸ cellFit x.1
  have slotWord := (Nat.add_lt_add_left x.2.isLt (d.keyPlacement pp lp x.1).2).trans_le (endFit x.1)
  change ∀ a ∈ r.words, a < 2^W
  intro a ha
  simp only [Row.words,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h|h <;> omega

/-- The polynomial room used by the native candidate loop also bounds the compact
output words. Placement offsets are inspected only at true private and live entries. -/
private theorem polynomial_fit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W cells pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (legal : ∀ key, (d.keyPlacement pp lp key).1 < cells)
    (occupied : ∀ k, (d.keyPlacement pp lp k).2 ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W := by
  let B := ISA.placementBound d pb lb extent
  have scalar : B < 2^W := by
    apply lt_of_le_of_lt _ room
    change B ≤ 32*(B+1)^4
    nlinarith [Nat.zero_le (B^4), Nat.zero_le (B^3), Nat.zero_le (B^2)]
  have teamsPos : 0 < d.teams := Nat.zero_lt_of_lt
    (d.populated_team pp lp bounds.processors fields tails (List.getElem_mem i.isLt))
  have tp : d.teams ≤ d.teams*d.processors :=
    Nat.le_mul_of_pos_right d.teams bounds.processors
  have pt : d.processors ≤ d.teams*d.processors :=
    Nat.le_mul_of_pos_left d.processors teamsPos
  have both : d.teams*d.processors ≤ d.teams*d.processors*d.fields :=
    Nat.le_mul_of_pos_right _ fields
  have allFields : d.fields ≤ d.teams*d.processors*d.fields :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos teamsPos bounds.processors)
  have pieces : d.teams*d.processors*d.fields ≤ d.candidates :=
    (Nat.le_mul_of_pos_right _ (show 0 < d.literal/d.block+2 from Nat.zero_lt_succ _)).trans (Nat.le_add_left ..)
  have candidates : d.candidates ≤ B := by dsimp [B,ISA.placementBound]; omega
  have literal : d.literal ≤ B := by dsimp [B,ISA.placementBound]; omega
  apply d.populated_words_fit_of_slabs pp lp bounds fields tails
    (tp.trans (both.trans (pieces.trans (candidates.trans scalar.le))))
    (pt.trans (both.trans (pieces.trans (candidates.trans scalar.le))))
    (allFields.trans (pieces.trans (candidates.trans scalar.le))) (literal.trans_lt scalar)
    (fun k => (legal k).trans_le cellsFit) _ i
  intro k
  apply le_trans _ scalar.le
  have offset := occupied k
  cases k <;> dsimp only [Layout.keyWidth] <;> dsimp only [B,ISA.placementBound] <;> omega

/-- The polynomial room used by the native candidate loop also bounds the compact
output words. Placement offsets are inspected only at true private and live entries. -/
theorem Layout.populated_words_fit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W cells pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (legal : ∀ key, (d.keyPlacement pp lp key).1 < cells)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W :=
  polynomial_fit d pp lp bounds fields tails cellsFit legal (fun key => by
    cases key with
    | inl j => exact privateRoom j.val j.isLt
    | inr pair =>
      obtain ⟨t,s⟩ := pair
      have lim := Nat.mul_le_mul_right d.sites t.isLt
      rw [Nat.succ_mul] at lim
      have hsite := s.isLt
      exact liveRoom (t.val*d.sites+s.val) (by omega)) room i

/-- In the physical bank image, both the row owner and its occupied offset follow
from the placement certificate and the actual per-cell size of the supplied data. -/
theorem BankPlacement.populated_words_fit {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (size : ∀ c, DataSlabs.size cell width c ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W :=
  polynomial_fit d pp lp bounds fields tails cellsFit
    (fun k => by rw [place.entry k]; exact (cell (place.key k)).isLt)
    (fun k => by
      rw [place.entry k]
      exact (Nat.le_add_right ..).trans ((DataSlabs.base_end_le cell id width (place.key k)).trans (size _)))
    room i

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCableColumns.lean
section

/-! # Native public cable and delivery columns

Geometry emits three consecutive words per sparse cable. The subsequent
compacting writer installs seven consecutive words per nonempty delivery.
The cable array survives the disjoint delivery stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex CellAddressCircuit ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

variable {s m n C d k w b W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Decoding the native geometry outputs yields the same triple as the endpoint lookup. -/
theorem cableAt_outputs (hk : k ≤ b) (hw : w ≤ b) (outFit : b ≤ W) (x : σ → Bool)
    (l : Cube.LabelIndex.Layout) (mz : Memory W)
    (outputs : ∀ a : Fin (m*3), mz (l.cables+a.val) = word W (value fun j => (frame F hk hw).eval x (a,j)))
    (i : Fin m) : cableAt l (readings mz) i = row F x i := by
  have col (c : Fin 3) : readings mz (l.cables+i.val*3+c.val) = get (row F x i) c := by
    have raw := outputs (index i c)
    rw [index_val,frame_value] at raw
    have hfit := (value_lt (fun j => (frame F hk hw).eval x (index i c,j))).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) outFit)
    rw [frame_value] at hfit
    change (mz (l.cables+i.val*3+c.val)).val = _
    rw [← Nat.add_assoc] at raw
    exact (congrArg Fin.val raw).trans (word_val _ _ hfit)
  have a := col 0
  have b := col 1
  have c := col 2
  cases r : row F x i with
  | mk v u t =>
    rw [r] at a b c
    change Cube.LabelIndex.Cable.mk _ _ _ = _
    congr 1

/-- The complete geometry output is unchanged at an address outside the compact data writes. -/
theorem published_outside (mz : Memory W) (head base : ℕ) (rows : List Directory.Row)
    (a : ℕ) (different : a ≠ head+9) (outside : a < base ∨ base+7*rows.length ≤ a) :
    Directory.ISA.publish mz head base rows a = mz a := by
  rw [Directory.ISA.publish,Function.update_of_ne different,Directory.ISA.putWords_outside]
  simpa only [Directory.ISA.encodeRows_length] using outside

/-- Cable columns are immutable during publication of the separate delivery directory. -/
theorem cableAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (header : head+9 < l.cables)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*rows.length ≤ l.cables)
    (i : Fin l.cableCount) :
    cableAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i = cableAt l (readings mz) i := by
  have col (j : Fin 3) : Directory.ISA.publish mz head l.deliveries rows (l.cables+i.val*3+j.val) =
      mz (l.cables+i.val*3+j.val) := by
    have := i.isLt
    have := j.isLt
    exact published_outside mz head l.deliveries rows _ (by omega) (by omega)
  change Cube.LabelIndex.Cable.mk _ _ _ = Cube.LabelIndex.Cable.mk _ _ _
  have hs := congrArg Fin.val (col 0)
  have hd := congrArg Fin.val (col 1)
  have hw := congrArg Fin.val (col 2)
  congr 1

/-- The chooser reads exactly the receiving cell and width of each nonempty delivery. -/
theorem deliveryAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (before : head+9 < l.deliveries) (i : Fin rows.length) (fits : ∀ a ∈ rows[i.val].words, a < 2^W) :
    deliveryAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i =
      (rows[i.val].cell,rows[i.val].width) :=
  congrArg (fun r : Directory.Row => (r.cell,r.width)) (Transmission.DataWriter.demandAt_published mz head l.deliveries rows before i fits)

/-- For a nonempty data row, its destination lies in the finite cell table because
a real lane recovers a private description or an original team/site key. -/
theorem delivery_cell_lt (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : D.DestinationBounds)
    (legal : ∀ key, (D.keyPlacement pp lp key).1 < C) (i : Fin (D.directory pp lp).length) :
    (D.directory pp lp)[i.val].cell < C := by
  have pos : 0 < (D.directory pp lp)[i.val].width := ((D.mem_directory_iff pp lp _).mp
    (List.getElem_mem i.isLt)).choose_spec.2.2
  let bit : D.PopulatedBit pp lp := ⟨i,⟨0,pos⟩⟩
  let raw := D.rawBit pp lp bit
  have eq := (D.destinationKey_placement pp lp bound raw).1
  have actual := congrArg Directory.Row.cell (D.populatedRow pp lp i)
  exact (actual.trans eq) ▸ legal _

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCableMeans.lean
section

/-! # Packing labels computed from the produced native arrays

The router's complete traffic array consists of one original edge ordinal per
sparse cable and exactly the positive delivery intervals. Native publication
preserves the geometry words. Hence the chooser on the resulting memory uses
the directed cable and data loads of the actual final network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing BorderVNP.Cube Cube.Physical Cube.LabelIndex CellAddressCircuit CellAddressPhysical
open ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Function

variable {D s n d k w b W : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (l : LabelIndex.Layout) (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s l.cableCount n l.cells d k w σ) {x : σ → Bool}

/-- For the real geometry and compact directory outputs, the native sparse arrays
supply legal endpoints and the exact row placement for the physical chooser. -/
theorem published_placement (hk : k ≤ b) (hw : w ≤ b) (wordFit : b ≤ W)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (cells : 0 < l.cells) (mz : Memory W) (head : ℕ)
    (geom : ∀ i : Fin (l.cableCount*3), mz (l.cables+i.val) = word W (value fun j => (frame F hk hw).eval x (i,j)))
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : dir.DestinationBounds)
    (legal : ∀ key, (dir.keyPlacement pp lp key).1 < l.cells) (count : (dir.directory pp lp).length = l.deliveryCount)
    (header : head+9 < l.cables) (before : head+9 < l.deliveries)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables)
    (fits : ∀ i : Fin (dir.directory pp lp).length, ∀ a ∈ (dir.directory pp lp)[i.val].words, a < 2^W) :
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    let recv (i : Fin rows.length) := (⟨rows[i.val].cell,delivery_cell_lt dir pp lp bound legal i⟩ : Fin l.cells)
    let size (i : Fin rows.length) := rows[i.val].width
    ∃ ep : Endpoints l mem,
      MeanChoice.RowPlacement (networkRows N cell recv size) (fromTables l mem ep) (Equiv.refl _)
        ((wireOrd N cell edgeID).sumMap (finCongr count).toEmbedding) := by
  intro rows mem recv size
  have hc (i : Fin l.cableCount) : cableAt l mem i = row F x i :=
    (cableAt_publish mz head l rows header (by simpa only [rows,count] using separate) i).trans
      (cableAt_outputs F hk hw wordFit x l mz geom i)
  have hd (i : Fin rows.length) : deliveryAt l mem i = (rows[i.val].cell,rows[i.val].width) :=
    deliveryAt_publish mz head l rows before i (fits i)
  have ep : Endpoints l mem := by
    constructor
    · intro i hi
      rw [hc ⟨i,hi⟩]
      exact row_endpoints N cell aux siteID edgeID portID F net code cells _
    · intro i hi
      let j : Fin rows.length := ⟨i,by simpa only [rows,count] using hi⟩
      rw [hd j]
      exact delivery_cell_lt dir pp lp bound legal j
  refine ⟨ep,placement_of_columns N cell recv size l mem ep (Equiv.refl _) (wireOrd N cell edgeID)
    (finCongr count).toEmbedding ?_ ?_ ?_ ?_⟩
  · intro e
    dsimp only
    rw [hc,row_crossing N cell aux siteID edgeID portID F net code]
    split
    · exact Or.inr ⟨rfl,by assumption⟩
    · exact Or.inl ⟨rfl,rfl,rfl⟩
  · intro i
    exact Or.inl ⟨congrArg Prod.fst (hd i),congrArg Prod.snd (hd i)⟩
  · intro i hi
    rw [hc,row_unused N cell aux siteID edgeID portID F net code i hi]
    rfl
  · intro i hi
    exact (hi ((finCongr count).surjective i)).elim

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupDirectoryVolume.lean
section

/-! # Incoming width in the published seven-word delivery directory

The group-weight pass reads the width at offset six in each compact row. These
widths account for the private tail and up to two live literal fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex RoutingISA VPVNP.BurstRAM
open scoped BigOperators

/-- Summing the actual width column over the published row count recovers the
total width of the compact list. -/
theorem published_deliveryWidth_eq {W : ℕ} (l : Cube.LabelIndex.Layout) (m : Memory W)
    (rows : List Directory.Row) (head : ℕ) (count : l.deliveryCount = rows.length)
    (before : head + 9 < l.deliveries)
    (fits : ∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2 ^ W) :
    let pub := Directory.ISA.publish m head l.deliveries rows
    (∑ j : Fin l.deliveryCount, (deliveryAt l (readings pub) j.val).2) =
      (rows.map Directory.Row.width).sum := by
  intro pub
  rw [count]
  have datum (i : Fin rows.length) : (deliveryAt l (readings pub) i.val).2 = (rows.get i).width :=
    congrArg Prod.snd (deliveryAt_publish m head l rows before i (fits i))
  simp only [datum]
  conv_rhs => rw [← List.ofFn_get rows, List.map_ofFn, List.sum_ofFn]
  rfl

/-- All incoming deliveries in the seven-word directory fit three literal
fields per processor when the live-field count is at most two. -/
theorem published_deliveryWidth_le {W : ℕ} (l : Cube.LabelIndex.Layout) (m : Memory W)
    (src : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (head : ℕ)
    (hp : 0 < src.processors) (hf : 0 < src.fields) (hb : 0 < src.block) (fields : src.fields ≤ 2)
    (tails : src.entries * src.description ≤ src.teams * src.processors * (src.literal / 2))
    (count : l.deliveryCount = (src.directory pp lp).length) (before : head + 9 < l.deliveries)
    (fits : ∀ i : Fin (src.directory pp lp).length,
      ∀ a ∈ (src.directory pp lp)[i.val].words, a < 2 ^ W) :
    let pub := Directory.ISA.publish m head l.deliveries (src.directory pp lp)
    (∑ j : Fin l.deliveryCount, (deliveryAt l (readings pub) j.val).2) ≤
      3 * src.teams * src.processors * src.literal := by
  intro pub
  calc
    _ = _ := published_deliveryWidth_eq l m (src.directory pp lp) head count before fits
    _ ≤ src.teams * ((src.fields + 1) * (src.processors * src.literal)) :=
      src.populated_width pp lp hp hf hb tails
    _ ≤ src.teams * (3 * (src.processors * src.literal)) := by
      gcongr
      omega
    _ = _ := by ring

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsPublishedStream.lean
section

/-! # The public fragment scans consume the genuinely published seven-word rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Packing Diagonal.ExternalSew.Fragments
open DiagonalResidueRAM (word_val)

/-- Reading all counted seven-word records after publication gives the original
chronological directory, including empty and unused rows. -/
theorem rows_from_published {w : ℕ} (old : Memory w) (head base : ℕ) (D : Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (m : ℕ → ℕ) (original : readings old (head+8)=base) (apart : head+9<base)
    (room : (D.directory pp lp).length<2^w)
    (fit : ∀ i : Fin (D.directory pp lp).length, ∀ x ∈ (D.directory pp lp)[i.val].words, x<2^w) :
    let rows := D.directory pp lp
    let published := readings (Directory.ISA.publish old head base rows)
    let f := Layout.fromFrame head m
    m (head+8)=published (head+8) → m (head+9)=published (head+9) →
    (∀ a, base≤a → a<base+7*rows.length → m a=published a) →
    (List.range f.count).map (f.row m)=rows := by
  intro rows published f ptr count keep
  have samePtr := CableTriples.published_outside old head base rows (head+8) (by omega) (.inl (by omega))
  have baseEq : f.deliveries=base := ptr.trans ((congrArg Fin.val samePtr).trans original)
  have lenEq : f.count=rows.length := count.trans
    ((congrArg Fin.val (Directory.ISA.publish_read old head base rows apart).1).trans (word_val _ _ room))
  have demand (i : Fin rows.length) : f.row m i.val=rows[i.val] := by
    have atCol (k : ℕ) (hk : k<7) : m (base+7*i.val+k)=published (base+7*i.val+k) :=
      keep _ (by omega) (by have := i.isLt; omega)
    have first : m (base+7*i.val)=published (base+7*i.val) := atCol 0 (by decide)
    change Transmission.DataWriter.demandAt m (f.deliveries+7*i.val)=_
    rw [baseEq]
    have same : Transmission.DataWriter.demandAt m (base+7*i.val)=
        Transmission.DataWriter.demandAt published (base+7*i.val) := by
      simp only [Transmission.DataWriter.demandAt,first,atCol 1 (by decide),atCol 2 (by decide),
        atCol 3 (by decide),atCol 4 (by decide),atCol 5 (by decide),atCol 6 (by decide)]
    exact same.trans (Nat.mul_comm i.val 7 ▸ Transmission.DataWriter.demandAt_published old head base rows apart i (fit i))
  apply List.ext_getElem
  · simp [lenEq]
  · intro i hi hj
    simpa using demand ⟨i,hj⟩


/-- Later stages may change the cube banks while preserving the two directory frame
fields and the populated seven-word interval. The fragment emitter then reads exactly
the original chronological placement list, including when that list is empty. -/
theorem stream_from_published {w : ℕ} (old : Memory w) (head base : ℕ) (D : Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (m : ℕ → ℕ) (original : readings old (head+8)=base) (apart : head+9<base)
    (room : (D.directory pp lp).length<2^w)
    (fit : ∀ i : Fin (D.directory pp lp).length, ∀ x ∈ (D.directory pp lp)[i.val].words, x<2^w) :
    let rows := D.directory pp lp
    let published := readings (Directory.ISA.publish old head base rows)
    let f := Layout.fromFrame head m
    m (head+8)=published (head+8) → m (head+9)=published (head+9) →
    (∀ a, base≤a → a<base+7*rows.length → m a=published a) →
    f.stream m=Diagonal.ExternalSew.Fragments.stream f.host m (fun c => m (f.supplied+c)) rows := by
  intro rows published f ptr count keep
  exact congrArg (Diagonal.ExternalSew.Fragments.stream f.host m (fun c => m (f.supplied+c)))
    (rows_from_published old head base D pp lp m original apart room fit ptr count keep)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelPublishedVolume.lean
section

/-! # Reading the physical traffic volume after both sparse tables are published -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort RoutingISA VPVNP.BurstRAM
open Cube.LabelIndex DiagonalResidueRAM
open scoped BigOperators Classical

/-- The three-word geometry output and the seven-word compact directory carry at
most the physical intercell wire volume plus the total delivery capacity. -/
theorem published_inputWidth {D s n C d k w b W : ℕ} (l : Cube.LabelIndex.Layout)
    {P : Type} {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s l.cableCount n C d k w σ) (x : σ → Bool)
    (physical : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (hk : k ≤ b) (hw : w ≤ b) (wide : b ≤ W) (m : Memory W)
    (outputs : ∀ a : Fin (l.cableCount*3), m (l.cables+a.val) =
      word W (value fun j => (frame F hk hw).eval x (a,j)))
    (src : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (head : ℕ)
    (hp : 0 < src.processors) (hf : 0 < src.fields) (hb : 0 < src.block)
    (tails : src.entries*src.description ≤ src.teams*src.processors*(src.literal/2))
    (count : l.deliveryCount = (src.directory pp lp).length) (before : head+9 < l.deliveries)
    (hframe : head+9 < l.cables)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables)
    (fits : ∀ i : Fin (src.directory pp lp).length, ∀ a ∈ (src.directory pp lp)[i.val].words, a < 2^W) :
    let rows := src.directory pp lp
    let pub := Directory.ISA.publish m head l.deliveries rows
    inputWidth l (readings pub) ≤ Diagonal.ExternalSew.intercellWidth N cell +
      src.teams*((src.fields+1)*(src.processors*src.literal)) := by
  intro rows pub
  change l.deliveryCount = rows.length at count
  have cables (i : Fin l.cableCount) : cableAt l (readings pub) i = row F x i :=
    (cableAt_publish m head l rows hframe (by simpa only [← count] using separate) i).trans
      (cableAt_outputs F hk hw wide x l m outputs i)
  have sumc : sumWidth (Cube.LabelIndex.Cable.width ∘ cableAt l (readings pub)) l.cableCount =
      Diagonal.ExternalSew.intercellWidth N cell := by
    rw [sumWidth_eq_fin]
    simp only [Function.comp_apply,cables,raw_width_sum N cell aux siteID edgeID portID F physical code]
    unfold Diagonal.ExternalSew.intercellWidth Shortening.testedWidth
    apply Fintype.sum_of_injective (fun e : N.CrossingEdge cell => e.val) Subtype.val_injective
    · intro e he
      have h : ¬ cell (N.src e) ≠ cell (N.dst e) := fun hc => he ⟨⟨e,hc⟩,rfl⟩
      simp [h]
    · intro e
      simp [e.property]
  have datum (i : Fin rows.length) : (deliveryAt l (readings pub) i).2 = (rows.get i).width :=
    congrArg Prod.snd (deliveryAt_publish m head l rows before i (fits i))
  have sumd : sumWidth (Prod.snd ∘ deliveryAt l (readings pub)) l.deliveryCount = (rows.map Directory.Row.width).sum := by
    rw [count,sumWidth_eq_fin]
    change (∑ i : Fin rows.length, (deliveryAt l (readings pub) i).2) = _
    simp only [datum]
    conv_rhs => rw [← List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
    rfl
  unfold inputWidth
  rw [sumc,sumd]
  exact Nat.add_le_add_left (src.populated_width pp lp hp hf hb tails) _

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryLiveFrame.lean
section

/-! # The record and scalar pin frame for the native sparse packet initializer

The public row tape is generated from its shared arithmetic record-code frame.
A second shared stage computes the two owner histograms. The circuit and its
output pin numbering are fixed before the owner and operand values are supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open VPVNP.VerifierNetwork Packing.BankPacket Packing.Word ParseBatchSort
open CellSparse CellSparse.Packet

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C k w M : ℕ}

/-- Input frame containing the actual site labels, local scalar operands, validation
bit, and the geometry fields used by each typed site record emitter. -/
abbrev Base (s k w : ℕ) (E I : Type) := Input s k w E ⊕ (Fin s × I × Fin w)

private def rowSelect (T : Template E I Orig s C) :
    Input s k w T.Fields → Base s k w E I ⊕ (T.RowPin × Fin w)
  | .inl a => .inl (.inl (.inl a))
  | .inr (.inl (.inl e,j)) => .inl (.inl (.inr (.inl (e,j))))
  | .inr (.inl (.inr z,j)) => .inr (z,j)
  | .inr (.inr u) => .inl (.inl (.inr (.inr u)))

/-- Generate all tagged record words in parallel, including their physical base and
stride operands. All owner pins, scalar fields and the validity wire survive. -/
theorem Template.emitRows (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) :
    ∃ f : Frame σ (Input s k w T.Fields),
      f.size ≤ up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) ∧
      ∀ x, let g := up.eval x
        let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
        let fields := fun i a => value fun j => g (.inr (i,a,j))
        (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
        (∀ i j, f.eval x (.inl (i,j)) = g (.inl (.inl (i,j)))) ∧
        (∀ e, value (fun j => f.eval x (.inr (.inl (e,j)))) = T.arguments args fields e) ∧
        f.eval x (.inr (.inr ())) = g (.inl (.inr (.inr ()))) := by
  classical
  let selector := Frame.initial (Sum.inr : Fin s × I × Fin w → Base s k w E I)
  obtain ⟨words,size,eval⟩ := exists_tapeFrame T.format w selector
  let f := (words.withInput.select (rowSelect T)).subst up
  refine ⟨f,?_,?_⟩
  · simpa [f,selector,Frame.subst_size,Nat.add_assoc] using Nat.add_le_add_left size up.size
  · intro x g args fields fit
    refine ⟨fun i j => ?_,fun e => ?_,?_⟩
    · simp [f,g,rowSelect]
    · cases e with
      | inl e => simp [f,g,args,rowSelect,Template.arguments]
      | inr z =>
        have hfields : (fun i => value (fun j => selector.eval g (z.1,i,j))) = fields z.1 := by
          funext i; simp [selector,fields]
        have he := eval g z (hfields.symm ▸ fit z)
        rw [hfields,←tape_eval] at he
        simpa [f,g,rowSelect,Template.arguments,List.getElem?_eq_getElem z.2.isLt] using he
    · simp [f,g,rowSelect]

/-- One fixed live geometry frame for every runtime site assignment and fitted set
of operands. It exposes the genuine public stream, chunk owner keys, all site slot
operands and the original profile validity result. -/
theorem Template.exists_liveFrame (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (chunk : Fin M → Owner s C) :
    ∃ f : Frame σ (Schema.Pins T.atoms.length M k w T.Fields),
      f.size ≤ up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) +
        2*histogramBudget s C k w + T.atoms.length*(k+w) + M*k + Fintype.card T.Fields*w + 1 ∧
      ∀ x (owner : Fin s → Fin C), let g := up.eval x
        let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
        let fields := fun i a => value fun j => g (.inr (i,a,j))
        let D := T.directory owner args fields
        (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) → C < 2^k →
        (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
        (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
        (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
        (∀ i : Fin T.atoms.length, (D.words[i.val]?).map (fun t => (t.1.val,t.2)) =
          some (value (fun j => f.eval x (.inl (i,.inl j))),value (fun j => f.eval x (.inl (i,.inr j))))) ∧
        (∀ i, value (fun j => f.eval x (.inr (.inl (i,j)))) = ((chunk i).elim owner id).val) ∧
        (∀ e, value (fun j => f.eval x (.inr (.inr (.inl (e,j))))) = T.arguments args fields e) ∧
        f.eval x (.inr (.inr (.inr ()))) = g (.inl (.inr (.inr ()))) := by
  classical
  obtain ⟨pre,ps,rows⟩ := T.emitRows up
  let boxes := fun i => (T.boxes i).length
  let num := fun i => (T.format i).length
  let data := fun i : Fin T.atoms.length => T.atoms[i.val]
  let f := frame pre boxes num data chunk
  refine ⟨f,?_,?_⟩
  · have h := frame_size pre boxes num data chunk
    dsimp only [f]
    omega
  intro x owner g args fields D keys small bf rf fit lit
  obtain ⟨prKeys,prArgs,valid⟩ := rows x fit
  have key (i) : value (fun j => pre.eval x (.inl (i,j))) = (owner i).val :=
    (congrArg value (funext (prKeys i))).trans (keys i)
  have boxesFit (c) : total owner boxes c < 2^w := by
    rw [show total owner boxes c = (D.cellBoxes c).length from merged_length ..]; exact bf c
  have rowsFit (c) : total owner num c < 2^w := by
    have eqn := merged_length owner (fun i => (T.format i).map (RecordCode.read (fields i))) c
    simp only [List.length_map] at eqn
    exact eqn.trans_lt (rf c)
  obtain ⟨hk,hw,hr,kept⟩ := frame_values pre boxes num data chunk x owner key small boxesFit rowsFit lit
  have stream := T.atoms_eval owner args fields
  have args' : (fun e => value (fun j => pre.eval x (.inr (.inl (e,j))))) = T.arguments args fields := funext prArgs
  refine ⟨fun i => ?_,hr,fun e => ?_,?_⟩
  · have eqn := congrArg (fun ls : List (Fin C × ℕ) => ls[i.val]?) stream
    rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt, Option.map_some] at eqn
    change (D.words[i.val]?).map _ = _
    rw [← eqn, Option.map_some,hk,hw,args']
    rfl
  · exact (congrArg value (funext fun j => kept (.inl (e,j)))).trans (prArgs e)
  · exact (kept (.inr ())).trans valid

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryLiveRun.lean
section

/-! # One fixed native geometry table for all branches of the sparse initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C p d k w u : ℕ}

/-- The source stage consists of the single site-word arithmetic frame and the
two histogram frames. Its output labeling depends only on the template. -/
noncomputable def Template.sourcePins (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) :
    Frame σ (Schema.Pins T.atoms.length T.chunkLabels.length k w T.Fields) :=
  (T.exists_liveFrame up T.chunkLabels.get).choose

/-- Hardwired reference selected by the static global chunk ordinal. -/
def Template.reference (T : Template E I Orig s C) (baseOwner : Fin s → Fin C)
    (pin : Orig → T.Fields) (i : Fin T.chunkLabels.length) : Reference T.atoms.length T.Fields :=
  (T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)

/-- One table for all choices of input, owner cells, and private one-copy bodies. -/
noncomputable def Template.geometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :=
  compile (joint (Schema.source C p d (T.sourcePins up))
    (Schema.expression C d fit dest H (T.reference baseOwner pin))) pins

/-- A bound on the compiled literal gate table. The two sort budgets are shared
across all sections; each fixed record operand contributes its own expression size. -/
theorem Template.geometry_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :
    (T.geometry up baseOwner pin d fit dest H pins).size ≤
      4*(up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) +
      2*histogramBudget s C k w + T.atoms.length*(k+w) + T.chunkLabels.length*k + Fintype.card T.Fields*w + 1 +
      2^p*(k+w) + 2^d*k + Fintype.card T.Fields*w + 1 +
      (sortedFrame p k w).size + (sortedFrame d k w).size + 1 + 5*2^d*(100*(w+1)^2)) := by
  have a := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.1
  change (T.sourcePins up).size ≤ _ at a
  have b := Schema.joint_budget (d := d) (T.sourcePins up) fit dest H (T.reference baseOwner pin)
  exact (GeometryFrameEncoding.size_le _ pins).trans (Nat.mul_le_mul_left 4 (b.trans (by omega)))

/-- Running the literal fixed table on an accepted input constructs the actual
compact public source buffer and native chunk directory in RAM for every cell.
The table's source is individual site labels and fixed record operands. Both
the private factors and their repetition counts remain outside the public table. -/
theorem Template.execute_geometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (fit : C+T.atoms.length+C ≤ 2^p)
    (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d) (H : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : RoutingISA.Bank w) (mem : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) (owner : Fin s → Fin C) :
    let t := T.geometry up baseOwner pin d fit l.dest H pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let g := up.eval input
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let nEq := (T.wordCapacity owner args fields).symm
    let mEq := T.referenceCapacity owner pin args fields
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub mem f a L P l base start src t x → g (.inl (.inr (.inr ()))) = true →
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) →
    (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)), Runs pub mac reconstruct bank mem es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Schema.Buffers D (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((D.referenceRows pin).get i).2)
        (fun i => ((D.referenceRows pin).get i).1) (T.arguments args fields) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ mem bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro t input g args fields D nEq mEq layout physical valid keys boxFit rowFit fits literals
  obtain ⟨words,owners,arg,accept⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    input owner keys keysFit boxFit rowFit fits literals
  have own (i : Fin T.chunkLabels.length) : value (fun j => (T.sourcePins up).eval input (.inr (.inl (i,j)))) =
      ((D.referenceRows pin).get (i.cast mEq)).1.val := by
    have eqn := congrArg (fun a : List (Fin C) => a[i.val]?) (T.chunkLabels_eval owner args fields pin)
    have hi : i.val < (D.referenceRows pin).length := (i.cast mEq).isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some] at eqn
    change some _ = Option.map Prod.fst (D.referenceRows pin)[i.val]? at eqn
    rw [List.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq] at eqn
    exact (owners i).trans (congrArg Fin.val eqn)
  obtain ⟨es,z,mz,π,run,time,buf,unique⟩ := Schema.execute_fixed fit space H (T.reference baseOwner pin)
    (T.sourcePins up) pub mac bank mem f a L P l base start src pins x frameFits stripeFits keysFit sourceFit hd
    header one D pin nEq mEq (T.fixedReference_get baseOwner owner pin args fields) layout physical
    (accept.trans valid) words own
  have he : (fun e => value fun j => (T.sourcePins up).eval input (.inr (.inr (.inl (e,j))))) =
      T.arguments args fields := funext arg
  exact ⟨es,z,mz,π,run,time,he ▸ buf,unique⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySiteSort.lean
section

/-! # One additional stable sort of public record fields by final owning site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteSort

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {N M R p q k w start : ℕ} {E : Type*} [Fintype E]

/-- Actual public pins and the final site ID of each original scalar in the
record-word block. The two cell-header and factor sections do not use these IDs. -/
abbrev Input (N M R q k w : ℕ) (E : Type*) := Schema.Pins N M k w E ⊕ (Fin R × Fin q)

/-- Word column of the unsorted public record section. -/
def pos (room : start+R ≤ N) (i : Fin R) : Fin N := ⟨start+i.val,by omega⟩

private def combined (room : start+R ≤ N) (i : Fin R) : Fin (w+k) → Input N M R q k w E :=
  prepend (fun j => .inl (.inl (pos room i,.inl j))) (fun j => .inl (.inl (pos room i,.inr j)))

private noncomputable def load (room : start+R ≤ N) (pad : Fin (2^q)) :
    Stable.Input p q (w+k) → Expr (Input N M R q k w E)
  | (i,j) => if h : i.val < R then
      .input (j.elim (fun a => .inr (⟨i.val,h⟩,a)) (combined room ⟨i.val,h⟩))
    else j.elim (fun a => .const ((numberWords q).symm pad a)) (fun _ => .const false)

private noncomputable def packed (room : start+R ≤ N) (pad : Fin (2^q)) :
    Frame (Input N M R q k w E) (Stable.Input p q (w+k)) :=
  (Frame.initial id).step (load room pad)

private def output (fit : R ≤ 2^p) :
    Schema.Pins N M k w E → (Input N M R q k w E) ⊕ (Bank p × Fin (w+k))
  | .inl (i,j) => if h : start ≤ i.val ∧ i.val-start < R then
      .inr (.inl ⟨i.val-start,by omega⟩,j.elim (highPin w) (lowPin k))
    else .inl (.inl (.inl (i,j)))
  | .inr z => .inl (.inl (.inr z))

/-- The extra Batcher pass operates only on actual scalar row fields. It
retains all other pins by wires, including the private pointers and report bank. -/
noncomputable def frame (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q)) :
    Frame (Input N M R q k w E) (Schema.Pins N M k w E) :=
  let sort := (sortedFrame p q (w+k)).subst (packed room pad)
  sort.withInput.select (output (start := start) fit)

/-- Exact finite gate cost of the extra sort up to the packed scalar input pins. -/
theorem frame_size (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q)) :
    (frame (M := M) (k := k) (w := w) (E := E) room fit pad).size ≤
      2^p*(q+(w+k))+(sortedFrame p q (w+k)).size := by
  have each (v : Stable.Input p q (w+k)) : (load (M := M) (E := E) room pad v).size ≤ 1 := by
    rcases v with ⟨i,j⟩
    by_cases h : i.val<R
    · simp [load,h,StatementCircuit.Expr.size]
    · cases j <;> simp [load,h,StatementCircuit.Expr.size]
  have h := Frame.step_size_le (Frame.initial (id : Input N M R q k w E → _)) (load room pad) 1 each
  simpa only [frame,Frame.select_size,Frame.withInput_size,Frame.subst_size,packed,Frame.initial_size,
    Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one,zero_add] using
    Nat.add_le_add_right h (sortedFrame p q (w+k)).size

/-- Unsorted key of a true field or of padding after all real site ordinals. -/
def key (sites : ℕ) (atSite : Fin R → ℕ) (i : Fin (2^p)) :=
  if h : i.val < R then atSite ⟨i.val,h⟩ else sites

private theorem packed_key (room : start+R ≤ N) (pad : Fin (2^q)) (x : Input N M R q k w E → Bool)
    (i : Fin (2^p)) : Stable.key ((packed room pad).eval x) i =
      key pad.val (fun a => value fun j => x (.inr (a,j))) i := by
  by_cases h : i.val<R
  · simp [Stable.key,packed,Frame.step_eval,load,h,key,StatementCircuit.Expr.eval]
  · simp [Stable.key,packed,Frame.step_eval,load,h,key,StatementCircuit.Expr.eval,value_encode]

private theorem packed_payload (room : start+R ≤ N) (pad : Fin (2^q)) (x : Input N M R q k w E → Bool)
    (i : Fin (2^p)) (hi : i.val < R) (j : Fin (w+k)) :
    (packed room pad).eval x (i,.inr j) =
      prepend (fun b => x (.inl (.inl (pos room ⟨i.val,hi⟩,.inl b))))
        (fun b => x (.inl (.inl (pos room ⟨i.val,hi⟩,.inr b)))) j := by
  simp only [packed,Frame.step_eval,load,hi,dite_eq_left,Sum.elim_inr,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq,combined]
  exact congrFun (prepend_map x _ _) j

/-- A single actual sorting permutation controls both the final-cell label and
the numerical word of every real record. Other source and descriptor pins retain
their original values. -/
theorem frame_values (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q))
    (x : Input N M R q k w E → Bool) (width : 2^p ≤ 2^(w+k)) :
    let out := (frame room fit pad).eval x
    let sites := fun i : Fin R => value fun j => x (.inr (i,j))
    ∃ π : Equiv.Perm (Fin (2^p)),
      Monotone (fun i => 2*key pad.val sites (π i)*2^p+(π i).val) ∧
      (∀ i : Fin R, ∀ h : (π (i.castLE fit)).val < R, ∀ j : Fin k ⊕ Fin w,
        out (.inl (pos room i,j)) = x (.inl (.inl (pos room ⟨(π (i.castLE fit)).val,h⟩,j)))) ∧
      (∀ i : Fin N, (i.val < start ∨ start + R ≤ i.val) → ∀ j : Fin k ⊕ Fin w,
        out (.inl (i,j)) = x (.inl (.inl (i,j)))) ∧
      ∀ z, out (.inr z) = x (.inl (.inr z)) := by
  intro out sites
  let y := (packed (p := p) room pad).eval x
  obtain ⟨π,hπ,word,_⟩ := sortedFrame_values y width
  have keys (i : Fin (2^p)) : Stable.key y i = key pad.val sites i := packed_key room pad x i
  refine ⟨π,?_,?_,?_,?_⟩
  · simpa only [keys] using hπ
  · intro i hi j
    let target := i.castLE fit
    have bits := congrFun (value_injective (w+k) (word target))
    have range : start ≤ (pos room i).val ∧ (pos room i).val-start<R := by simp [pos]
    have back : (⟨(pos room i).val-start,by omega⟩ : Fin (2^p)) = target := Fin.ext (by simp [pos,target])
    have op : output (q := q) (M := M) (E := E) (start := start) fit (.inl (pos room i,j)) =
        .inr (.inl target,j.elim (highPin w) (lowPin k)) := by simp [output,range,back]
    simp only [out,frame,Frame.select_eval,op,Frame.withInput_eval_inr,Frame.subst_eval]
    change (sortedFrame p q (w+k)).eval y (.inl target,_) = _
    rw [bits]
    dsimp only [y]
    rw [packed_payload room pad x (π target) hi]
    cases j <;> simp [target]
  · intro i outside j
    have skip : ¬(start ≤ i.val ∧ i.val-start<R) := by omega
    simp [out,frame,output,skip]
  · intro z; simp [out,frame,output]

end CellPacketGeometry.SiteSort

end BorderVNP
end Computability
end OAI

end
