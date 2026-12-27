-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CompleteMapLabelsPatchTransport
import OAI.LinearAlgebra.SpectralBooks.ProgramCode.SignedProgramDecoding
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.DeriveFintype

-- OAI/LinearAlgebra/SpectralBooks/SignedProgramPadding.lean
section

/-! # Canonical padding of decoded transition tables -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine

def bounded (n x : ℕ) : Fin (n+1) := ⟨min n x, by omega⟩

private theorem bounded_val {n x : ℕ} (hx : x ≤ n) : (bounded n x).val = x := Nat.min_eq_right hx

private def blankMove (n : ℕ) : Move n := ⟨0, .left, fun _ ↦ (.blank,.left)⟩

private def blankRow (n : ℕ) : Row n := ⟨0,.blank,fun _ ↦ .blank,0,.zero,fun _ ↦ blankMove n⟩

def fromTransition (n : ℕ) (t : Transition) : Move n :=
  ⟨bounded n t.state,t.inputMove, fun i ↦ t.workMoves.getD i.val (.blank,.left)⟩

def fromRule (n : ℕ) (r : Rule) : Row n :=
  let base := blankRow n
  let data := {base with
    state := bounded n r.state
    input := r.inputSymbol
    reads := fun i ↦ r.workSymbols.getD i.val .blank}
  match r.action with
  | .halt o => {data with out := o}
  | .step t => {data with kind := 1, next := fun b ↦ if b then blankMove n else fromTransition n t}
  | .branch t s => {data with kind := 2, next := fun b ↦ if b then fromTransition n s else fromTransition n t}

def fromProgram (n : ℕ) (p : Program) : Table n :=
  ⟨bounded n p.workTapes, bounded n p.table.length,
   fun i ↦ ((p.table[i.val]?).map (fromRule n)).getD (blankRow n)⟩

private theorem activeList_getD {α β : Type*} {n : ℕ} {k : Fin (n+1)} (xs : List α)
    (d : α) (f : α → β) (hk : k.val = xs.length) :
    activeList k (fun i ↦ f (xs.getD i.val d)) = xs.map f := by
  apply List.ext_getElem
  · simp [activeList,hk]
  · intro i hi hj
    have hx : i < xs.length := by simpa using hj
    simp [activeList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]

private theorem activeList_getD_id {α : Type*} {n : ℕ} {k : Fin (n+1)} (xs : List α)
    (d : α) (hk : k.val = xs.length) :
    activeList k (fun i ↦ xs.getD i.val d) = xs :=
  (activeList_getD xs d id hk).trans (List.map_id _)

private theorem fromTransition_eq {n : ℕ} {tapes : Fin (n+1)} (t : Transition)
    (hs : t.state ≤ n) (ht : tapes.val = t.workMoves.length) :
    (fromTransition n t).transition tapes = t := by
  cases t with
  | mk st dir ms =>
    simp only [fromTransition, Move.transition, bounded_val hs]
    rw [activeList_getD_id _ _ ht]

private theorem fromRule_eq {n : ℕ} {tapes : Fin (n+1)} (r : Rule)
    (hr : r.state ≤ n) (hw : r.workSymbols.length = tapes.val)
    (ha : ProgramCode.ActionArity tapes.val r.action) (hb : ProgramCode.ActionStateBound n r.action) :
    (fromRule n r).rule tapes = r := by
  cases r with
  | mk s inp reads a =>
    cases a with
    | halt o =>
      simp [fromRule, blankRow, Row.rule, Row.action, bounded_val hr]
      exact activeList_getD_id _ _ hw.symm
    | step t =>
      have ht := fromTransition_eq t hb (Eq.symm ha)
      simp [fromRule, Row.rule, Row.action, bounded_val hr, ht]
      exact activeList_getD_id _ _ hw.symm
    | branch t u =>
      have ht := fromTransition_eq t hb.1 (Eq.symm ha.1)
      have hu := fromTransition_eq u hb.2 (Eq.symm ha.2)
      simp [fromRule, Row.rule, Row.action, bounded_val hr, ht, hu]
      exact activeList_getD_id _ _ hw.symm

end SignedProgram

namespace ProgramCode

open SignedMachine
open private bodyBits ruleBits actionBits transitionBits from
  OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CompleteMapLabelsPatchTransport

/-- Every state named in a program is bounded by the length of its canonical prefix. -/
theorem states_le_code (p : Program) {r : Rule} (hr : r ∈ p.table) :
    r.state ≤ (encode p).length ∧
    ActionStateBound (encode p).length r.action := by
  have hrow : (ruleBits r).length ≤ (p.table.flatMap ruleBits).length := by
    rw [List.length_flatMap]
    exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have h : (ruleBits r).length ≤ (encode p).length := by
    apply hrow.trans
    simp [encode, bodyBits, unary]
    omega
  have hu (v : ℕ) : (unary v).length = v + 1 := by simp [unary]
  simp only [ruleBits, List.length_append, hu] at h
  refine ⟨by omega,?_⟩
  cases he : r.action with
  | halt o => trivial
  | step t =>
    rw [he] at h
    simp only [actionBits, transitionBits, List.length_append, hu] at h
    change t.state ≤ _
    omega
  | branch s t =>
    rw [he] at h
    simp only [actionBits, transitionBits, List.length_append, hu] at h
    exact ⟨by omega, by omega⟩

end ProgramCode

namespace SignedProgram

open SignedMachine

private theorem stateBound_mono {m n : ℕ} {a : Action}
    (h : ProgramCode.ActionStateBound m a) (hmn : m ≤ n) :
    ProgramCode.ActionStateBound n a := by
  cases a with
  | halt => trivial
  | step => exact Nat.le_trans h hmn
  | branch => exact ⟨h.1.trans hmn,h.2.trans hmn⟩

theorem fromProgram_correct {bits : List Bool} {p : Program}
    (h : ProgramCode.decode bits = some p) :
    (fromProgram bits.length p).program = p := by
  obtain ⟨hw, hr⟩ := ProgramCode.decode_size_bounds h
  obtain ⟨hgood, data, hdata⟩ := ProgramCode.decode_eq_some_iff.mp h
  have hlen : (ProgramCode.encode p).length ≤ bits.length := by rw [hdata,List.length_append]; omega
  have hrow (r : Rule) (hr' : r ∈ p.table) :
      (fromRule bits.length r).rule (bounded bits.length p.workTapes) = r := by
    obtain ⟨hs,ht⟩ := ProgramCode.states_le_code p hr'
    obtain ⟨hd,ha⟩ := hgood.2 r hr'
    apply fromRule_eq r (hs.trans hlen)
    · rwa [bounded_val hw]
    · rwa [bounded_val hw]
    · exact stateBound_mono ht hlen
  cases p with
  | mk k rs =>
    simp only [fromProgram, Table.program, bounded_val hw, Program.mk.injEq, true_and]
    apply List.ext_getElem
    · simp [activeList, bounded_val hr]
    · intro i hi hj
      simpa [activeList,List.getElem?_eq_getElem hj] using hrow rs[i] (List.getElem_mem _)

/-- Fix all unused cells by requiring the table to be the standard padding of its program. -/
def Table.Canonical {n : ℕ} (t : Table n) : Prop := t = fromProgram n t.program

/-- There is a unique normalized table for a successful decode. -/
theorem existsUnique_table {bits : List Bool} {p : Program} (h : ProgramCode.decode bits = some p) :
    ∃! t : Table bits.length, t.Canonical ∧ t.program = p := by
  have he := fromProgram_correct h
  refine ⟨fromProgram bits.length p, ⟨by simp [Table.Canonical,he],he⟩,?_⟩
  rintro t ⟨hc,ht⟩
  exact hc.trans (congrArg _ ht)

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgramFields.lean
section

/-! # Fixed field positions for the signed program prefix

Every padded row and transition has fixed field positions. Inactive fields
emit the empty list. Active fields emit the manuscript encoding's unary word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine

def symbolCode : Symbol → ℕ
  | .blank => 0 | .zero => 1 | .one => 2

def directionCode : Direction → ℕ
  | .left => 0 | .stay => 1 | .right => 2

def outputCode : Output → ℕ
  | .zero => 0 | .pos => 1 | .neg => 2

def emit (fields : List (Option ℕ)) : List Bool :=
  fields.flatMap fun f ↦ f.elim [] ProgramCode.unary

@[simp] theorem emit_append (a b : List (Option ℕ)) : emit (a ++ b) = emit a ++ emit b := by
  simp [emit]

@[simp] theorem emit_nil : emit [] = [] := rfl

@[simp] theorem emit_cons (i : ℕ) (a : List (Option ℕ)) :
    emit (some i :: a) = ProgramCode.unary i ++ emit a := rfl

/-- Suppress a block without shifting its position in the schedule. -/
def mask (active : Bool) (fields : List (Option ℕ)) : List (Option ℕ) :=
  if active then fields else List.replicate fields.length none

@[simp] theorem length_mask (active : Bool) (fs : List (Option ℕ)) :
    (mask active fs).length = fs.length := by cases active <;> simp [mask]

@[simp] theorem emit_mask (b : Bool) (fs : List (Option ℕ)) :
    emit (mask b fs) = if b then emit fs else [] := by
  cases b <;> simp [mask,emit]

/-- Emit a fixed block for each possible row or tape, including padding. -/
def blocks {n : ℕ} (count : Fin (n+1)) (f : Fin n → List (Option ℕ)) : List (Option ℕ) :=
  (List.ofFn fun i ↦ mask (decide (i.val < count.val)) (f i)).flatten

theorem length_blocks {n c : ℕ} (k : Fin (n+1)) (f : Fin n → List (Option ℕ))
    (hc : ∀ i, (f i).length = c) : (blocks k f).length = n*c := by
  simp [blocks,List.length_flatten,List.map_ofFn,Function.comp_def,hc,List.ofFn_const]

private theorem emit_flatten (ls : List (List (Option ℕ))) :
    emit ls.flatten = (ls.map emit).flatten := by
  induction ls with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem emit_blocks {n : ℕ} (k : Fin (n+1)) (f : Fin n → List (Option ℕ)) :
    emit (blocks k f) = ((activeList k f).map emit).flatten := by
  obtain ⟨k,hk⟩ := k
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hk)
  rw [blocks, List.ofFn_add]
  simp [List.flatten_append, emit_flatten, activeList, List.map_ofFn,
    Function.comp_def, emit_mask, List.ofFn_const]

/-- Slots of one padded transition. -/
def Move.fields {n : ℕ} (m : Move n) (tapes : Fin (n+1)) : List (Option ℕ) :=
  [some m.state.val, some (directionCode m.inputMove)] ++
    blocks tapes (fun i ↦ [some (symbolCode (m.work i).1), some (directionCode (m.work i).2)])

/-- Slots of a padded rule. All three action formats share this layout. -/
def Row.fields {n : ℕ} (r : Row n) (tapes : Fin (n+1)) : List (Option ℕ) :=
  [some r.state.val, some (symbolCode r.input)] ++
    blocks tapes (fun i ↦ [some (symbolCode (r.reads i))]) ++
    [some r.kind.val] ++ mask (decide (r.kind = 0)) [some (outputCode r.out)] ++
    mask (decide (r.kind ≠ 0)) ((r.next false).fields tapes) ++
    mask (decide (r.kind = 2)) ((r.next true).fields tapes)

def Table.bodyFields {n : ℕ} (t : Table n) : List (Option ℕ) :=
  [some t.tapes.val, some t.rows.val] ++ blocks t.rows (fun i ↦ (t.row i).fields t.tapes)

def Table.fields {n : ℕ} (t : Table n) (frame : ℕ) : List (Option ℕ) :=
  some frame :: t.bodyFields

theorem Move.length_fields {n : ℕ} (m : Move n) (k : Fin (n+1)) :
    (m.fields k).length = 2+2*n := by
  simp [Move.fields, length_blocks (c := 2) k (fun i ↦ [some (symbolCode (m.work i).1), some (directionCode (m.work i).2)]) (fun _ ↦ rfl), Nat.mul_comm]
  omega

theorem Row.length_fields {n : ℕ} (r : Row n) (k : Fin (n+1)) :
    (r.fields k).length = 8+5*n := by
  simp [Row.fields, length_blocks (c := 1) k (fun i ↦ [some (symbolCode (r.reads i))]) (fun _ ↦ rfl), Move.length_fields]
  omega

theorem Table.length_fields {n : ℕ} (t : Table n) (frame : ℕ) :
    (t.fields frame).length = 3+n*(8+5*n) := by
  simp [Table.fields, Table.bodyFields, length_blocks _ _ (fun _ ↦ Row.length_fields ..)]
  omega

end SignedProgram

namespace ProgramCode

open SignedMachine SignedProgram
open private symbolBits directionBits outputBits moveBits transitionBits actionBits ruleBits bodyBits from
  OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CompleteMapLabelsPatchTransport

private theorem symbolBits_eq (s : Symbol) : symbolBits s = unary (symbolCode s) := by cases s <;> rfl
private theorem directionBits_eq (d : Direction) : directionBits d = unary (directionCode d) := by cases d <;> rfl
private theorem outputBits_eq (o : Output) : outputBits o = unary (outputCode o) := by cases o <;> rfl

private theorem active_flatMap {α β : Type*} {n : ℕ} (k : Fin (n+1)) (f : Fin n → α) (g : α → List β) :
    (activeList k f).flatMap g = (activeList k (fun i ↦ g (f i))).flatten := by
  have H (ls : List α) : (ls.map g).flatten = ls.flatMap g := by
    induction ls <;> simp [*]
  rw [← H, activeList, List.map_ofFn]
  rfl

private theorem active_map {α β : Type*} {n : ℕ} (k : Fin (n+1)) (f : Fin n → α) (g : α → β) :
    (activeList k f).map g = activeList k (fun i ↦ g (f i)) := by
  rw [activeList, List.map_ofFn]
  rfl

private theorem emit_move {n : ℕ} (m : Move n) (k : Fin (n+1)) :
    emit (m.fields k) = transitionBits (m.transition k) := by
  simp [Move.fields, emit_blocks, Move.transition, transitionBits, directionBits_eq,
    active_map, active_flatMap,moveBits,symbolBits_eq]

private theorem emit_row {n : ℕ} (r : Row n) (k : Fin (n+1)) :
    emit (r.fields k) = ruleBits (r.rule k) := by
  cases r with
  | mk s y ys tag sign moves =>
    fin_cases tag <;>
      simp [Row.fields, emit_blocks, Row.rule, Row.action, ruleBits, actionBits, symbolBits_eq,
        outputBits_eq, active_map, active_flatMap, emit_move, List.append_assoc]

theorem emit_bodyFields {n : ℕ} (t : Table n) : emit t.bodyFields = bodyBits t.program := by
  simp only [Table.bodyFields, Table.program, bodyBits, emit_append, emit_cons, emit_nil,
    List.append_nil, emit_blocks, active_map, active_flatMap, emit_row]
  simp [activeList]

/-- The emitted fields match the entire self-delimiting code when the frame
equals the emitted body length. -/
theorem emit_fields_eq_encode {n : ℕ} (t : Table n) :
    emit (t.fields (emit t.bodyFields).length) = encode t.program := by
  rw [Table.fields, emit_cons, emit_bodyFields, encode]

end ProgramCode

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramCertificate.lean
section

/-! # Unique local certificates for decoding the signed machine -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine

abbrev slotsCount (n : ℕ) := 3+n*(8+5*n)

def Table.slot {n : ℕ} (t : Table n) (frame : Fin (n+1)) (j : Fin (slotsCount n)) : Unary.Slot n :=
  (t.fields frame.val)[j.val]'(by rw [Table.length_fields]; exact j.isLt) |>.map (bounded n)

def Table.Fits {n : ℕ} (t : Table n) (frame : Fin (n+1)) : Prop :=
  ∀ v, some v ∈ t.fields frame.val → v ≤ n

private theorem emit_le_of_mem {v : ℕ} {fs : List (Option ℕ)} (h : some v ∈ fs) : v ≤ (emit fs).length := by
  induction fs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [ProgramCode.unary]
    · have hh := ih h
      cases a <;> simp [emit, ProgramCode.unary] at * <;> omega

theorem serialize_slot {n : ℕ} (t : Table n) (f : Fin (n+1)) (hfit : t.Fits f) :
    Unary.serialize (t.slot f) = emit (t.fields f.val) := by
  unfold Unary.serialize
  let fs := t.fields f.val
  have hlen : fs.length = slotsCount n := t.length_fields f.val
  have he : List.ofFn (t.slot f) = fs.map (Option.map (bounded n)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intros; simp [Table.slot,fs]
  rw [he,List.flatMap_map]
  apply List.flatMap_congr
  rintro (_ | v) hv
  · rfl
  · simp [Unary.emit,bounded,Nat.min_eq_right (hfit v hv)]

abbrev Marks (n : ℕ) := Fin (slotsCount n+1) → Fin (n+1) → Bool
abbrev DecodeWitness (n : ℕ) := Table n × Fin (n+1) × Marks n

/-- The frame is checked by the consumed length: its header occupies
`frame+1` bits and its body occupies `frame` bits. -/
def Accepts {n : ℕ} (input : Fin n → Bool) (w : DecodeWitness n) : Prop :=
  let t := w.1
  let f := w.2.1
  let mark := w.2.2
  t.Canonical ∧ ProgramCode.WellFormed t.program ∧ t.Fits f ∧
    Unary.LocalCheck input (t.slot f) (fun i j ↦ mark i j = true) ∧
    ∀ j, mark (Fin.last _) j = true → j.val = 2*f.val+1

private theorem accept_parts {n : ℕ} {x : Fin n → Bool} {w : DecodeWitness n} (hw : Accepts x w) :
    ProgramCode.decode (List.ofFn x) = some w.1.program ∧
      w.2.1.val = (emit w.1.bodyFields).length := by
  rcases w with ⟨t,f,m⟩
  obtain ⟨_,hg,hfit,hlocal,hframe⟩ := hw
  obtain ⟨e,he,hmarks⟩ := (Unary.localCheck_iff _ _ _).mp hlocal
  have hend := hframe _ ((hmarks (Fin.last _) _).mpr rfl)
  have hlen := Unary.last_cursor he
  rw [serialize_slot t f hfit, Table.fields, emit_cons, List.length_append] at hlen
  simp only [Fin.val_zero, Nat.zero_add, ProgramCode.unary, List.length_append,
    List.length_replicate,List.length_singleton] at hlen
  change (e (Fin.last (slotsCount n))).val = 2*f.val+1 at hend
  have ff : f.val = (emit t.bodyFields).length := by omega
  have hp := (Unary.exists_trace_iff x 0 (t.slot f)).mp ⟨e,he⟩
  rw [serialize_slot t f hfit, ff, ProgramCode.emit_fields_eq_encode] at hp
  obtain ⟨payload,hpayload⟩ : ProgramCode.encode t.program <+: List.ofFn x := by simpa using hp
  exact ⟨ProgramCode.decode_eq_some_iff.mpr ⟨hg,payload,hpayload.symm⟩,ff⟩

/-- Any accepting certificate yields the program that the universal interpreter uses. -/
theorem Accepts.decode {n : ℕ} {x : Fin n → Bool} {w : DecodeWitness n} (hw : Accepts x w) :
    ProgramCode.decode (List.ofFn x) = some w.1.program := (accept_parts hw).1

private theorem exists_accepting {n : ℕ} {x : Fin n → Bool} {p : Program}
    (hp : ProgramCode.decode (List.ofFn x) = some p) : ∃ w, Accepts x w ∧ w.1.program = p := by
  let t := fromProgram n p
  have hprog := fromProgram_correct hp
  rw [List.length_ofFn] at hprog
  change t.program = p at hprog
  obtain ⟨hg,payload,hprefix⟩ := ProgramCode.decode_eq_some_iff.mp hp
  have hh : emit (t.fields (emit t.bodyFields).length) <+: List.ofFn x := by
    rw [ProgramCode.emit_fields_eq_encode,hprog]
    exact ⟨payload,hprefix.symm⟩
  have hb := hh.length_le
  rw [List.length_ofFn] at hb
  have hframe : (emit t.bodyFields).length ≤ n := by
    rw [Table.fields,emit_cons,List.length_append] at hb
    omega
  let f : Fin (n+1) := ⟨(emit t.bodyFields).length, by omega⟩
  have hfit : t.Fits f := fun _ hv ↦ (emit_le_of_mem hv).trans hb
  have hs := Unary.existsUnique_marks_iff x (t.slot f)
  rw [serialize_slot t f hfit] at hs
  obtain ⟨m,hm,_⟩ := hs.mpr hh
  refine ⟨(t,f,m),⟨?_,hprog ▸ hg,hfit,hm,?_⟩,hprog⟩
  · change t = fromProgram n t.program
    rw [hprog]
  · intro j hj
    obtain ⟨e,he,hmarks⟩ := (Unary.localCheck_iff _ _ _).mp hm
    have hlast := Unary.last_cursor he
    rw [serialize_slot t f hfit,Table.fields,emit_cons,List.length_append] at hlast
    rw [(hmarks _ _).mp hj]
    simp [ProgramCode.unary, f] at hlast ⊢
    omega

theorem accepts_unique {n : ℕ} {x : Fin n → Bool} {u v : DecodeWitness n}
    (hu : Accepts x u) (hv : Accepts x v) : u = v := by
  obtain ⟨t,f,m⟩ := u
  obtain ⟨t',f',m'⟩ := v
  obtain ⟨hp,hf⟩ := accept_parts hu
  obtain ⟨hp',hf'⟩ := accept_parts hv
  have he : t.program = t'.program := Option.some.inj (hp.symm.trans hp')
  have ht : t = t' := hu.1.trans ((congrArg (fromProgram n) he).trans hv.1.symm)
  subst t'
  have heq : f = f' := Fin.ext (hf.trans hf'.symm)
  subst f'
  have h₁ := hu.2.2.2.1
  have h₂ := hv.2.2.2.1
  obtain ⟨e,htrace,hemark⟩ := (Unary.localCheck_iff _ _ _).mp h₁
  obtain ⟨e',htrace',hemark'⟩ := (Unary.localCheck_iff _ _ _).mp h₂
  obtain rfl := Unary.trace_unique htrace htrace'
  have h : m = m' := funext₂ fun i j ↦ Bool.eq_iff_iff.mpr ((hemark i j).trans (hemark' i j).symm)
  subst m'
  rfl

/-- Every successfully decoded program contributes one parse witness, including
when the unconsumed suffix is nonempty. Invalid prefixes contribute none. -/
theorem decode_iff_unique_witness {n : ℕ} (x : Fin n → Bool) (p : Program) :
    ProgramCode.decode (List.ofFn x) = some p ↔ ∃! w, Accepts x w ∧ w.1.program = p := by
  constructor
  · intro hp
    obtain ⟨w,hw,hp'⟩ := exists_accepting hp
    exact ⟨w, ⟨hw,hp'⟩, fun _ hu ↦ accepts_unique hu.1 hw⟩
  · rintro ⟨w,⟨hw,rfl⟩,_⟩
    exact hw.decode

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramLocal.lean
section

/-! # Local checks for padded transition tables -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine


@[simp] private theorem bounded_fin {n : ℕ} (x : Fin (n+1)) : bounded n x.val = x := by
  apply Fin.ext
  exact Nat.min_eq_right (Nat.le_of_lt_succ x.isLt)

private theorem activeList_at {n : ℕ} {α : Type*} (f : Fin n → α) (k : Fin (n+1)) (i : Fin n) :
    (activeList k f)[i.val]? = if i.val < k.val then some (f i) else none := by
  simp only [activeList,List.getElem?_ofFn]
  split <;> rfl

private def pad {α : Type*} {n : ℕ} (k : Fin (n+1)) (x : Fin n → α) (d : α) :
    Fin n → α := fun i ↦ if i.val < k.val then x i else d

private def Move.normal {n : ℕ} (m : Move n) (k : Fin (n+1)) : Move n :=
  {m with work := pad k m.work (.blank,.left)}

private theorem fromTransition_normal {n : ℕ} (m : Move n) (k : Fin (n+1)) :
    fromTransition n (m.transition k) = m.normal k := by
  cases m with
  | mk s a w =>
    simp only [fromTransition,Move.normal,Move.transition,bounded_fin]
    congr 1
    funext i
    simp only [List.getD_eq_getElem?_getD, activeList_at,pad]
    split <;> rfl

private def Row.normal {n : ℕ} (r : Row n) (k : Fin (n+1)) : Row n :=
  {r with
   reads := pad k r.reads .blank
   out := if r.kind = 0 then r.out else .zero
   next := fun b ↦
      if r.kind = 0 ∨ (r.kind = 1 ∧ b = true) then blankMove n else (r.next b).normal k}

private theorem fromRule_normal {n : ℕ} (r : Row n) (k : Fin (n+1)) :
    fromRule n (r.rule k) = r.normal k := by
  have hread : (fun i : Fin n ↦ (activeList k r.reads).getD i.val .blank) = pad k r.reads .blank := by
    funext i
    simp only [List.getD_eq_getElem?_getD,activeList_at,pad]
    split <;> rfl
  cases r with
  | mk s inp rd kind o tr =>
    dsimp only at hread
    fin_cases kind <;>
      simp only [Row.rule, Row.action, fromRule, Row.normal, bounded_fin, hread]
    all_goals
      simp [blankRow, -List.getD_eq_getElem?_getD]
    all_goals
      funext b
      cases b <;> simp [fromTransition_normal]

/-- Each row either is the all-default padding row or has default values only
in its unused fields, according to its action tag and the tape count. -/
def Table.LocalPadding {n : ℕ} (t : Table n) : Prop :=
  ∀ i, t.row i = if i.val < t.rows.val then (t.row i).normal t.tapes else blankRow n

theorem localPadding_iff {n : ℕ} (t : Table n) : t.LocalPadding ↔ t.Canonical := by
  have hrow (i : Fin n) : (fromProgram n t.program).row i =
      if i.val < t.rows.val then (t.row i).normal t.tapes else blankRow n := by
    rw [fromProgram, Table.program]
    simp only [activeList_at]
    split <;> simp [fromRule_normal]
  constructor
  · intro hl
    have he : t.row = (fromProgram n t.program).row := funext fun i ↦ (hl i).trans (hrow i).symm
    cases t with
    | mk k m rs =>
      change Table.mk k m rs = Table.mk _ _ _
      congr 1
      · exact (bounded_fin _).symm
      · simp [Table.program,activeList]
  · intro hc i
    exact (congrArg (fun u : Table n ↦ u.row i) hc).trans (hrow i)

/-- Pairwise inequality of the active keys; padding tapes play no part. -/
def Table.Distinct {n : ℕ} (t : Table n) : Prop :=
  ∀ i j : Fin n, i.val < t.rows.val → j.val < t.rows.val →
    (t.row i).state = (t.row j).state → (t.row i).input = (t.row j).input →
    (∀ k : Fin n, k.val < t.tapes.val → (t.row i).reads k = (t.row j).reads k) → i = j

private theorem read_eq {α : Type*} {n : ℕ} (k : Fin (n+1)) (f g : Fin n → α) :
    activeList k f = activeList k g ↔ ∀ j : Fin n, j.val < k.val → f j = g j := by
  rw [activeList,activeList,List.ofFn_inj,funext_iff]
  exact ⟨fun h j hj ↦ h ⟨j.val,hj⟩,fun h j ↦ h _ j.isLt⟩

theorem distinct_iff {n : ℕ} (t : Table n) : t.Distinct ↔ ProgramCode.WellFormed t.program := by
  have hkey : (t.program.table.map (fun r ↦ (r.state,r.inputSymbol,r.workSymbols))).Nodup ↔ t.Distinct := by
    simp only [Table.program,activeList,List.map_ofFn, List.nodup_ofFn, Function.Injective, Function.comp_apply,
      Row.rule, Prod.mk.injEq, Fin.val_inj]
    constructor
    · intro h i j hi hj he ha hw
      have e := h (a₁ := ⟨i.val,hi⟩) (a₂ := ⟨j.val,hj⟩)
        ⟨he,ha,(read_eq _ _ _).mpr hw⟩
      exact Fin.ext (congrArg (Fin.val (n := t.rows.val)) e)
    · intro hd i j h
      have e := hd _ _ i.isLt j.isLt h.1 h.2.1 ((read_eq _ _ _).mp h.2.2)
      exact Fin.ext (congrArg (Fin.val (n := n)) e)
  refine ⟨fun hd ↦ ⟨hkey.mpr hd,?_⟩, fun hg ↦ hkey.mp hg.1⟩
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  constructor
  · exact List.length_ofFn
  · simp only [Row.rule, Row.action]
    split
    · trivial
    · split
      · exact List.length_ofFn
      · exact ⟨List.length_ofFn,List.length_ofFn⟩

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramCells.lean
section

/-! # Scalar coordinates of a padded program -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Hot
open SignedMachine

inductive MoveCell (n : ℕ) where
  | state | inputMove | write (j : Fin n) | direction (j : Fin n)
  deriving DecidableEq, Fintype

inductive RowCell (n : ℕ) where
  | state | input | read (j : Fin n) | kind | out | move (b : Bool) (c : MoveCell n)
  deriving DecidableEq, Fintype

inductive Cell (n : ℕ) where
  | tapes | rows | row (i : Fin n) (c : RowCell n)
  deriving DecidableEq, Fintype

def MoveCell.value {n : ℕ} (m : Move n) : MoveCell n → ℕ
  | .state => m.state.val
  | .inputMove => directionCode m.inputMove
  | .write j => symbolCode (m.work j).1
  | .direction j => directionCode (m.work j).2

def RowCell.value {n : ℕ} (r : Row n) : RowCell n → ℕ
  | .state => r.state.val
  | .input => symbolCode r.input
  | .read j => symbolCode (r.reads j)
  | .kind => r.kind.val
  | .out => outputCode r.out
  | .move b c => c.value (r.next b)

def Cell.value {n : ℕ} (t : Table n) : Cell n → ℕ
  | .tapes => t.tapes.val
  | .rows => t.rows.val
  | .row i c => c.value (t.row i)

def MoveCell.arity {n : ℕ} : MoveCell n → ℕ
  | .state => n+1 | _ => 3

def RowCell.arity {n : ℕ} : RowCell n → ℕ
  | .state => n+1 | .move _ c => c.arity | _ => 3

def Cell.arity {n : ℕ} : Cell n → ℕ
  | .row _ c => c.arity | _ => n+1

private def sym (a : ℕ) := if a = 0 then Symbol.blank else if a = 1 then .zero else .one
private def dir (a : ℕ) := if a = 0 then Direction.left else if a = 1 then .stay else .right
private def out (a : ℕ) := if a = 0 then Output.zero else if a = 1 then .pos else .neg

@[simp] private theorem sym_val (s : Symbol) : sym (symbolCode s) = s := by cases s <;> decide
@[simp] private theorem dir_val (d : Direction) : dir (directionCode d) = d := by cases d <;> decide
@[simp] private theorem out_val (o : Output) : out (outputCode o) = o := by cases o <;> decide

private def reconstructMove (n : ℕ) (f : MoveCell n → ℕ) : Move n :=
  ⟨bounded n (f .state),dir (f .inputMove),fun i ↦ (sym (f (.write i)),dir (f (.direction i)))⟩

private def reconstructRow (n : ℕ) (f : RowCell n → ℕ) : Row n :=
  ⟨bounded n (f .state), sym (f .input), fun i ↦ sym (f (.read i)), bounded 2 (f .kind),
   out (f .out), fun b ↦ reconstructMove n (fun c ↦ f (.move b c))⟩

def reconstruct (n : ℕ) (f : Cell n → ℕ) : Table n :=
  ⟨bounded n (f .tapes),bounded n (f .rows),fun i ↦ reconstructRow n (fun c ↦ f (.row i c))⟩

@[simp] private theorem bounded_self {n : ℕ} (v : Fin (n+1)) : bounded n v.val = v :=
  Fin.ext (Nat.min_eq_right (Nat.le_of_lt_succ v.isLt))

private theorem reconstructMove_value {n : ℕ} (m : Move n) :
    reconstructMove n (MoveCell.value m) = m := by
  cases m; simp [reconstructMove,MoveCell.value]

private theorem reconstructRow_value {n : ℕ} (r : Row n) :
    reconstructRow n (RowCell.value r) = r := by
  cases r; simp [reconstructRow,RowCell.value,reconstructMove_value]

theorem reconstruct_value {n : ℕ} (t : Table n) : reconstruct n (Cell.value t) = t := by
  cases t; simp [reconstruct,Cell.value,reconstructRow_value]

private theorem sym_lt (s : Symbol) : symbolCode s < 3 := by cases s <;> decide
private theorem dir_lt (s : Direction) : directionCode s < 3 := by cases s <;> decide
private theorem out_lt (s : Output) : outputCode s < 3 := by cases s <;> decide

theorem Cell.value_lt {n : ℕ} (t : Table n) (c : Cell n) : c.value t < c.arity := by
  cases c with
  | tapes => exact t.tapes.isLt
  | rows => exact t.rows.isLt
  | row i c =>
    cases c with
    | state => exact (t.row i).state.isLt
    | read j => exact sym_lt _
    | input => exact sym_lt _
    | out => exact out_lt _
    | kind => exact (t.row i).kind.isLt
    | move b c =>
      cases c with
      | state => exact ((t.row i).next b).state.isLt
      | inputMove => exact dir_lt _
      | write j => exact sym_lt _
      | direction j => exact dir_lt _

theorem Cell.arity_bound {n : ℕ} (c : Cell n) : c.arity ≤ n+3 := by
  cases c with
  | row i r =>
    cases r with
    | move b m => cases m <;> simp [Cell.arity,RowCell.arity,MoveCell.arity]
    | _ => simp [Cell.arity,RowCell.arity]
  | _ => simp [Cell.arity]

private theorem code_sym {v : ℕ} (h : v < 3) : symbolCode (sym v) = v := by interval_cases v <;> decide
private theorem code_dir {v : ℕ} (h : v < 3) : directionCode (dir v) = v := by interval_cases v <;> decide
private theorem code_out {v : ℕ} (h : v < 3) : outputCode (out v) = v := by interval_cases v <;> decide

theorem value_reconstruct {n : ℕ} (f : Cell n → ℕ) (h : ∀ c, f c < c.arity) (c : Cell n) :
    c.value (reconstruct n f) = f c := by
  have ht := h c
  cases c with
  | tapes => exact Nat.min_eq_right (Nat.le_of_lt_succ ht)
  | rows => exact Nat.min_eq_right (Nat.le_of_lt_succ ht)
  | row i c =>
    cases c with
    | state | kind => exact Nat.min_eq_right (Nat.le_of_lt_succ ht)
    | read j => exact code_sym ht
    | input => exact code_sym ht
    | out => exact code_out ht
    | move b c =>
      cases c with
      | state => exact Nat.min_eq_right (Nat.le_of_lt_succ ht)
      | inputMove | direction j => exact code_dir ht
      | write j => exact code_sym ht

end SignedProgram.Hot

end SpectralBooks
end LinearAlgebra
end OAI

end
