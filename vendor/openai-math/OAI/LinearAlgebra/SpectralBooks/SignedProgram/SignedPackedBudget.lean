-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramCells
import OAI.Computability.QuantumFactoring.WordResize
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedFrameCircuit
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeightPadding

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramHot.lean
section

/-! # One-hot Boolean guesses for the decoder

A guess consists of the table's scalar equality flags, the body-length flag
and the cursor rows. All unused scalar values must be false.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram.Hot

open ExactQuantumFactoring BooleanNetwork
open scoped Classical
variable {n : ℕ}

abbrev GuessNames (n : ℕ) := (Cell n × Fin (n+3)) ⊕ (Fin (n+1) ⊕ (Fin (slotsCount n+1) × Fin (n+1)))
def decodeGuessWidth (n : ℕ) := Fintype.card (GuessNames n)

def index (c : GuessNames n) : Fin (decodeGuessWidth n) := Fintype.equivFin _ c

def guessBit (n : ℕ) (c : GuessNames n) : BooleanNetwork (n + decodeGuessWidth n) 1 :=
  bit (Fin.natAdd n (index c))

@[simp] theorem guessBit_eval (c : GuessNames n) (x : Basis n) (g : Basis (decodeGuessWidth n)) :
    (guessBit n c).eval (Fin.append x g) 0 = g (index c) := Fin.append_right _ _ _

@[simp] theorem guessBit_count (c : GuessNames n) : (guessBit n c).net.count = 0 := rfl

def fieldBit (n : ℕ) (c : Cell n) (v : ℕ) : BooleanNetwork (n+decodeGuessWidth n) 1 :=
  if hv : v < n+3 then guessBit n (.inl (c,⟨v,hv⟩)) else constant false

theorem fieldBit_count (n : ℕ) (c : Cell n) (v : ℕ) : (fieldBit n c v).net.count ≤ 1 := by
  by_cases h : v < n+3
  · rw [fieldBit,dite_eq_left h]
    simp
  · rw [fieldBit,dite_eq_right h]
    simp

private def valueOf (g : Basis (decodeGuessWidth n)) (c : Cell n) : ℕ :=
  if h : ∃ v : Fin (n+3), g (index (.inl (c,v))) = true then (Classical.choose h).val else 0

def tableOfBits {n : ℕ} (g : Basis (decodeGuessWidth n)) : Table n :=
  reconstruct n (valueOf g)

/-- Each coordinate is a legal scalar, and every bit of its one-hot row is
forced. The frame and cursor bits are checked separately. -/
def WellCoded {n : ℕ} (g : Basis (decodeGuessWidth n)) : Prop :=
  ∀ c : Cell n, ∃ a : Fin (n+3), a.val < c.arity ∧
    ∀ v : Fin (n+3), g (index (.inl (c,v))) = true ↔ v = a

private theorem valueOf_spec {g : Basis (decodeGuessWidth n)} (hg : WellCoded g) (c : Cell n) :
    valueOf g c < c.arity ∧ ∀ v : Fin (n+3), g (index (.inl (c,v))) = true ↔ v.val = valueOf g c := by
  obtain ⟨a,ha,he⟩ := hg c
  have hex : ∃ v : Fin (n+3), g (index (.inl (c,v))) = true := ⟨a,(he a).mpr rfl⟩
  have hval : valueOf g c = a.val := by
    rw [valueOf,dite_eq_left hex,(he _).mp (Classical.choose_spec hex)]
  simp only [hval]
  exact ⟨ha,fun v ↦ (he v).trans Fin.ext_iff⟩

theorem fieldBit_correct (c : Cell n) (v : ℕ) (x : Basis n) (g : Basis (decodeGuessWidth n))
    (h : WellCoded g) :
    (fieldBit n c v).eval (Fin.append x g) 0 = decide (c.value (tableOfBits g) = v) := by
  unfold tableOfBits
  rw [value_reconstruct _ (fun c ↦ (valueOf_spec h c).1)]
  apply Bool.eq_iff_iff.mpr
  by_cases hv : v < n+3
  · rw [fieldBit,dite_eq_left hv,guessBit_eval, decide_eq_true_eq]
    exact ((valueOf_spec h c).2 ⟨v,hv⟩).trans eq_comm
  · rw [fieldBit,dite_eq_right hv,eval_constant,decide_eq_true_eq]
    have hlt := ((valueOf_spec h c).1).trans_le c.arity_bound
    simp [show valueOf g c ≠ v by omega]

/-- Exactly one setting of the raw bits represents a given table, frame and cursor mask. -/
def encodeGuess (t : Table n) (f : Fin (n+1)) (m : Marks n) : Basis (decodeGuessWidth n) :=
  fun i ↦ match (Fintype.equivFin (GuessNames n)).symm i with
    | .inl (c,v) => decide (v.val = c.value t)
    | .inr (.inl v) => decide (v = f)
    | .inr (.inr (i,v)) => m i v

@[simp] theorem encodeGuess_table (t : Table n) (f : Fin (n+1)) (m : Marks n) (c : Cell n) (v : Fin (n+3)) :
    encodeGuess t f m (index (.inl (c,v))) = decide (v.val = c.value t) := by simp [encodeGuess,index]

@[simp] theorem encodeGuess_frame (t : Table n) (f v : Fin (n+1)) (m : Marks n) :
    encodeGuess t f m (index (.inr (.inl v))) = decide (v = f) := by simp [encodeGuess,index]

@[simp] theorem encodeGuess_mark (t : Table n) (f : Fin (n+1)) (m : Marks n) (i : Fin (slotsCount n + 1))
    (v : Fin (n+1)) : encodeGuess t f m (index (.inr (.inr (i,v)))) = m i v := by simp [encodeGuess,index]

theorem wellCoded_encodeGuess (t : Table n) (f : Fin (n+1)) (m : Marks n) : WellCoded (encodeGuess t f m) := by
  intro c
  refine ⟨⟨_, (c.value_lt t).trans_le c.arity_bound⟩, c.value_lt t, ?_⟩
  intro v
  simp [Fin.ext_iff]

@[simp] theorem tableOfBits_encodeGuess (t : Table n) (f : Fin (n+1)) (m : Marks n) :
    tableOfBits (encodeGuess t f m) = t := by
  rw [tableOfBits, ← reconstruct_value t]
  congr 1
  funext c
  let v : Fin (n+3) := ⟨c.value t, (c.value_lt t).trans_le c.arity_bound⟩
  have h := ((valueOf_spec (wellCoded_encodeGuess t f m) c).2 v).mp (by simp [v])
  simpa [v, reconstruct_value] using h.symm

def marksOfBits (g : Basis (decodeGuessWidth n)) : Marks n := fun i v ↦ g (index (.inr (.inr (i,v))))

end SignedProgram.Hot

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramOrder.lean
section

/-! # From the physical coordinates to the parser slot order -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Hot
open SignedMachine

def MoveCell.active {n : ℕ} (tapes : Fin (n+1)) : MoveCell n → Bool
  | .state | .inputMove => true
  | .write i | .direction i => decide (i.val < tapes.val)

def RowCell.active {n : ℕ} (tapes : Fin (n+1)) (kind : Fin 3) : RowCell n → Bool
  | .state | .input | .kind => true
  | .read j => decide (j.val < tapes.val)
  | .out => decide (kind = 0)
  | .move b c => (if b then decide (kind = 2) else decide (kind ≠ 0)) && c.active tapes

def Cell.active {n : ℕ} (t : Table n) : Cell n → Bool
  | .tapes | .rows => true
  | .row i c => decide (i.val < t.rows.val) && c.active t.tapes (t.row i).kind

private def copies {α : Type*} {n : ℕ} (f : Fin n → List α) : List α := (List.ofFn f).flatten

def moves (n : ℕ) : List (MoveCell n) :=
  [.state,.inputMove] ++ copies fun i ↦ [.write i,.direction i]

def rowCells (n : ℕ) : List (RowCell n) :=
  [.state,.input] ++ (List.ofFn .read) ++ [.kind,.out] ++
    (moves n).map (.move false) ++ (moves n).map (.move true)

def cells (n : ℕ) : List (Cell n) :=
  [.tapes,.rows] ++ copies fun i ↦ (rowCells n).map (.row i)

private theorem len_copies {α : Type*} {n l : ℕ} {f : Fin n → List α} (h : ∀ i, (f i).length = l) :
    (copies f).length = n*l := by
  simp [copies,List.length_flatten,List.map_ofFn,Function.comp_def,h,List.ofFn_const]

@[simp] theorem moves_length (n : ℕ) : (moves n).length = 2+2*n := by
  rw [moves, List.length_append, len_copies (l := 2) (fun _ ↦ rfl)]
  simp [Nat.mul_comm]

@[simp] theorem rowCells_length (n : ℕ) : (rowCells n).length = 8+5*n := by
  simp [rowCells]
  omega

@[simp] theorem cells_length (n : ℕ) : (cells n).length = 2+n*(8+5*n) := by
  rw [cells, List.length_append,len_copies (l := 8+5*n) (fun _ ↦ by simp)]
  rfl

theorem mem_moves {n : ℕ} (c : MoveCell n) : c ∈ moves n := by
  cases c <;> simp [moves,copies,List.mem_flatten,List.mem_ofFn]

theorem mem_rowCells {n : ℕ} (c : RowCell n) : c ∈ rowCells n := by
  cases c with
  | move b c => cases b <;> simp [rowCells,mem_moves]
  | _ => simp [rowCells,List.mem_ofFn]

theorem mem_cells {n : ℕ} (c : Cell n) : c ∈ cells n := by
  cases c with
  | row i r =>
    simp only [cells,List.cons_append,List.nil_append,List.mem_cons, reduceCtorEq,false_or,copies, List.mem_flatten,List.mem_ofFn]
    exact ⟨_, ⟨i,rfl⟩,List.mem_map.mpr ⟨r,mem_rowCells r,rfl⟩⟩
  | _ => simp [cells]

theorem cells_card_le (n : ℕ) : Fintype.card (Cell n) ≤ 2+n*(8+5*n) := by
  classical
  have he : (cells n).toFinset = Finset.univ := Finset.ext (by simp [mem_cells])
  simpa [he] using (cells n).toFinset_card_le

theorem decodeGuessWidth_le (n : ℕ) : decodeGuessWidth n ≤
    (2+n*(8+5*n))*(n+3)+(n+1)+(slotsCount n+1)*(n+1) := by
  unfold decodeGuessWidth GuessNames
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have h := Nat.mul_le_mul_right (n+3) (cells_card_le n)
  omega

private theorem map_copies {α β : Type*} {n : ℕ} (g : α → β) (f : Fin n → List α) :
    (copies f).map g = copies fun i ↦ (f i).map g := by
  simp [copies,List.map_flatten,List.map_ofFn,Function.comp_def]

private def selectValue (b : Bool) (x : ℕ) := if b then some x else none

private theorem mask_map {α : Type*} (b : Bool) (ls : List α) (on : α → Bool) (v : α → ℕ) :
    mask b (ls.map (fun c ↦ selectValue (on c) (v c))) =
      ls.map (fun c ↦ selectValue (b && on c) (v c)) := by
  cases b <;> simp [mask,selectValue]

private theorem move_slots {n : ℕ} (k : Fin (n+1)) (m : Move n) :
    m.fields k = (moves n).map (fun c ↦ selectValue (c.active k) (c.value m)) := by
  simp only [moves,List.map_append,List.map_cons,List.map_nil,map_copies,Move.fields,MoveCell.active,
    MoveCell.value,selectValue,ite_true]
  congr 1
  unfold blocks copies
  congr 2
  funext i
  by_cases h : i.val < k.val <;> simp [h,mask]

private theorem row_slots {n : ℕ} (k : Fin (n+1)) (r : Row n) :
    r.fields k = (rowCells n).map (fun c ↦ selectValue (c.active k r.kind) (c.value r)) := by
  have hread : blocks k (fun i ↦ [some (symbolCode (r.reads i))]) =
      List.ofFn (fun i : Fin n ↦ selectValue (decide (i.val < k.val)) (symbolCode (r.reads i))) := by
    unfold blocks
    have h (i : Fin n) : mask (decide (i.val < k.val)) [some (symbolCode (r.reads i))] =
        [selectValue (decide (i.val < k.val)) (symbolCode (r.reads i))] := by
      by_cases hi : i.val < k.val <;> simp [mask,selectValue,hi]
    simp_rw [h]
    have H := List.map_ofFn (f := fun i : Fin n ↦ selectValue (decide (i.val < k.val)) (symbolCode (r.reads i))) (g := fun v : Option ℕ ↦ [v])
    simp only [Function.comp_def] at H
    rw [← H]
    generalize List.ofFn _ = ls
    induction ls <;> simp [*]
  simp only [rowCells, Row.fields, hread,List.map_append,List.map_ofFn,List.map_map,Function.comp_def,
    List.map_cons,List.map_nil,RowCell.value,RowCell.active, Bool.false_eq_true, ite_false,ite_true,
    move_slots, mask_map]
  generalize r.kind = z
  fin_cases z <;> simp [selectValue,mask]

theorem body_slots {n : ℕ} (t : Table n) :
    t.bodyFields = (cells n).map (fun c ↦ selectValue (c.active t) (c.value t)) := by
  simp only [Table.bodyFields, cells,List.map_append, List.map_cons,List.map_nil,map_copies,List.map_map,
    Function.comp_def, Cell.value,Cell.active,blocks,row_slots,mask_map]
  rfl

theorem fits_iff {n : ℕ} (t : Table n) (f : Fin (n+1)) :
    t.Fits f ↔ ∀ c : Cell n, c.active t = true → c.value t ≤ n := by
  constructor
  · intro h c hc
    apply h
    rw [Table.fields,body_slots]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, mem_cells c, by simp [selectValue,hc]⟩)
  · intro h v hv
    rw [Table.fields,body_slots,List.mem_cons] at hv
    rcases hv with he | hm
    · exact Option.some.inj he ▸ Nat.le_of_lt_succ f.isLt
    · obtain ⟨c,_,hc⟩ := List.mem_map.mp hm
      by_cases ha : c.active t = true
      · have he : c.value t = v := by simpa [selectValue,ha] using hc
        exact he ▸ h c ha
      · simp [selectValue,ha] at hc

def cellAt (n : ℕ) (i : Fin (slotsCount n - 1)) : Cell n :=
  (cells n)[i.val]'(by rw [cells_length]; have := i.isLt; unfold slotsCount at this; omega)

def slotAt {n : ℕ} (t : Table n) (f : Fin (n+1)) (i : Fin (slotsCount n)) : Unary.Slot n :=
  if hi : i.val = 0 then some f else
    let c := cellAt n ⟨i.val-1,by have := i.isLt; omega⟩
    if c.active t then some (bounded n (c.value t)) else none

theorem slotAt_eq {n : ℕ} (t : Table n) (f : Fin (n+1)) (i : Fin (slotsCount n)) :
    slotAt t f i = t.slot f i := by
  unfold slotAt Table.slot
  split
  next hi =>
    have he : i = ⟨0,by simp [slotsCount]⟩ := Fin.ext hi
    subst i
    simp [Table.fields]
  next hi =>
    rcases i with ⟨j,hj⟩
    cases j with
    | zero => contradiction
    | succ j =>
      simp [Table.fields, body_slots, cellAt, selectValue]

end SignedProgram.Hot

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramGuessWidth.lean
section

/-! # A cubic bound for the packed decoder witness -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Hot

/-- Scalar equality flags, the body-length flag, and all cursor marks fit in cubic width. -/
theorem decodeGuessWidth_le_cubic (n : ℕ) : decodeGuessWidth n ≤ 100 * (n + 2) ^ 3 := by
  apply (decodeGuessWidth_le n).trans
  unfold slotsCount
  nlinarith only [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]

end SignedProgram.Hot

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramZeroPadding.lean
section

/-! # Checking unused one-hot cells -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Hot
open SignedMachine
open private blankMove blankRow from OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramCells
open private reconstructRow reconstructRow_value from OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramCells
open private Move.normal Row.normal pad from OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramCells

private theorem move_normal_val {n : ℕ} (k : Fin (n+1)) (m : Move n) (c : MoveCell n) :
    c.value (Move.normal m k) = if c.active k then c.value m else 0 := by
  cases c with
  | write i | direction i =>
    by_cases h : i.val < k.val <;> simp [Move.normal,pad,MoveCell.value,MoveCell.active,h,symbolCode,directionCode]
  | _ => rfl

private theorem move_blank_val {n : ℕ} (c : MoveCell n) : c.value (blankMove n) = 0 := by cases c <;> rfl

private theorem row_blank_val {n : ℕ} (c : RowCell n) : c.value (blankRow n) = 0 := by
  cases c with
  | move b c => exact move_blank_val _
  | _ => rfl

private theorem row_normal_val {n : ℕ} (k : Fin (n+1)) (r : Row n) (c : RowCell n) :
    c.value (Row.normal r k) = if c.active k r.kind then c.value r else 0 := by
  cases c with
  | state | input | kind => rfl
  | read i =>
    by_cases h : i.val < k.val <;> simp [Row.normal,pad,RowCell.value,RowCell.active,h,symbolCode]
  | out =>
    by_cases h : r.kind = 0 <;> simp [Row.normal,RowCell.value,RowCell.active,h,outputCode]
  | move b c =>
    simp only [Row.normal,RowCell.value,RowCell.active]
    generalize r.kind = tag
    fin_cases tag <;> cases b <;> simp [move_blank_val,move_normal_val]

theorem zeroPadding_iff {n : ℕ} (t : Table n) :
    (∀ c : Cell n, c.active t = false → c.value t = 0) ↔ t.Canonical := by
  rw [← localPadding_iff]
  constructor
  · intro hz i
    have hval (c : RowCell n) : c.value (t.row i) =
        c.value (if i.val < t.rows.val then Row.normal (t.row i) t.tapes else blankRow n) := by
      by_cases h : i.val < t.rows.val
      · rw [ite_eq_left h, row_normal_val]
        by_cases ha : c.active t.tapes (t.row i).kind = true
        · simp [ha]
        · simp only [ite_eq_right ha]
          exact hz (.row i c) (by simp [Cell.active,h,ha])
      · rw [ite_eq_right h, row_blank_val]
        exact hz (.row i c) (by simp [Cell.active,h])
    exact (reconstructRow_value (t.row i)).symm.trans
        ((congrArg (reconstructRow n) (funext hval)).trans (reconstructRow_value _))
  · intro h c hc
    cases c with
    | tapes | rows => contradiction
    | row i c =>
      change c.value (t.row i) = 0
      have he := h i
      by_cases hi : i.val < t.rows.val
      · have ha : c.active t.tapes (t.row i).kind = false := by simpa [Cell.active,hi] using hc
        rw [ite_eq_left hi] at he
        exact (congrArg (fun r ↦ c.value r) he).trans (by rw [row_normal_val]; simp [ha])
      · rw [ite_eq_right hi] at he
        rw [he, row_blank_val]

end SignedProgram.Hot

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramOneHot.lean
section

/-! # Checking and recovering the canonical one-hot decoder guess -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram.Hot
open ExactQuantumFactoring BooleanNetwork
open Unary
open private hot hot_eval hot_count from
  OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits
open scoped Classical
variable {n : ℕ}

def frameWire (n : ℕ) (j : Fin (n+1)) := guessBit n (.inr (.inl j))
def cursorWire (n : ℕ) (i : Fin (slotsCount n+1)) (j : Fin (n+1)) := guessBit n (.inr (.inr (i,j)))

def codeNet (n : ℕ) : BooleanNetwork (n+decodeGuessWidth n) 1 :=
  andOver fun c : Cell n ↦ orOver fun z : Fin (n+3) ↦
    if z.val < c.arity then hot (fun v : Fin (n+3) ↦ guessBit n (.inl (c,v))) z else constant false

theorem codeNet_correct (x : Basis n) (g : Basis (decodeGuessWidth n)) :
    (codeNet n).eval (Fin.append x g) 0 = true ↔ WellCoded g := by
  rw [codeNet,andOver_eval]
  unfold WellCoded
  apply forall_congr'
  intro c
  rw [orOver_eval]
  apply exists_congr
  intro v
  by_cases hv : v.val < c.arity
  · simp [hv,hot_eval]
  · simp [hv]

theorem codeNet_count (n : ℕ) : (codeNet n).net.count ≤
    (2+n*(8+5*n))*((n+3)*((n+3)*2+5)+2)+1 := by
  apply (andOver_count _ (C := (n+3)*((n+3)*2+5)+1) ?_).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (cells_card_le n)) _)
  intro c
  apply (orOver_count _ (C := (n+3)*2+1) ?_).trans (by simp)
  intro j
  by_cases hj : j.val < c.arity
  · rw [ite_eq_left hj]
    exact hot_count _ _ (C := 0) (fun _ ↦ le_rfl)
  · rw [ite_eq_right hj]
    simp

def FrameValid (g : Basis (decodeGuessWidth n)) : Prop :=
  ∃ f : Fin (n+1), ∀ j, g (index (.inr (.inl j))) = true ↔ j = f

def frameOfBits (g : Basis (decodeGuessWidth n)) : Fin (n+1) :=
  if h : FrameValid g then Classical.choose h else 0

theorem frameOfBits_spec {g : Basis (decodeGuessWidth n)} (h : FrameValid g) :
    ∀ j, g (index (.inr (.inl j))) = true ↔ j = frameOfBits g := by
  rw [frameOfBits,dite_eq_left h]
  exact Classical.choose_spec h

def frameCodeNet (n : ℕ) : BooleanNetwork (n+decodeGuessWidth n) 1 :=
  orOver fun z : Fin (n+1) ↦ hot (frameWire n) z

theorem frameCodeNet_correct (x : Basis n) (g : Basis (decodeGuessWidth n)) :
    (frameCodeNet n).eval (Fin.append x g) 0 = true ↔ FrameValid g := by
  simp [frameCodeNet,FrameValid,orOver_eval,hot_eval,frameWire]

theorem frameCodeNet_count (n : ℕ) : (frameCodeNet n).net.count ≤ (n+1)*((n+1)*2+5)+1 := by
  exact (orOver_count _ (fun z ↦ hot_count (frameWire n) z (C := 0) (fun _ ↦ le_rfl))).trans
    (by simp)

def unpack (g : Basis (decodeGuessWidth n)) : DecodeWitness n :=
  (tableOfBits g, frameOfBits g, marksOfBits g)

theorem frameValid_encode (w : DecodeWitness n) : FrameValid (encodeGuess w.1 w.2.1 w.2.2) :=
  ⟨w.2.1, by simp⟩

theorem unpack_encode (w : DecodeWitness n) : unpack (encodeGuess w.1 w.2.1 w.2.2) = w := by
  rcases w with ⟨t,f,m⟩
  have hf := ((frameOfBits_spec (frameValid_encode (t,f,m))) f).mp (by simp)
  simp only [unpack,tableOfBits_encodeGuess,← hf,Prod.mk.injEq,true_and]
  exact funext₂ (encodeGuess_mark t f m)

theorem encode_unpack {g : Basis (decodeGuessWidth n)} (hc : WellCoded g) (hf : FrameValid g) :
    encodeGuess (tableOfBits g) (frameOfBits g) (marksOfBits g) = g := by
  funext i
  obtain ⟨(⟨c,v⟩ | (z | ⟨j,u⟩)),rfl⟩ := (Fintype.equivFin (GuessNames n)).surjective i
  · change encodeGuess _ _ _ (index (.inl (c,v))) = g (index (.inl (c,v)))
    have h := fieldBit_correct c v.val (fun _ ↦ false) g hc
    rw [fieldBit,dite_eq_left v.isLt,guessBit_eval] at h
    rw [encodeGuess_table]
    apply (Bool.eq_iff_iff.mpr ?_)
    rw [decide_eq_true_eq, Bool.eq_iff_iff.mp h, decide_eq_true_eq]
    exact eq_comm
  · change encodeGuess _ _ _ (index (.inr (.inl z))) = _
    rw [encodeGuess_frame, Bool.eq_iff_iff, decide_eq_true_eq]
    exact (frameOfBits_spec hf z).symm
  · exact encodeGuess_mark _ _ _ _ _

end SignedProgram.Hot

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramHotLookup.lean
section

/-! # Reading instruction fields for one transition

The typed cells are the same coordinates checked by the program parser. A raw
reader may be lifted along a wire projection when the simulation has a larger
input register.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Hot
open SignedMachine ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork

variable {n a : ℕ}

/-- Each read tests whether the natural value of one table cell equals its argument. -/
abbrev CellReader (n a : ℕ) := Cell n → ℕ → BooleanNetwork a 1

def CellReader.Agrees (read : CellReader n a) (x : Fin a → Bool) (t : Table n) : Prop :=
  ∀ c v, (read c v).eval x 0 = decide (c.value t = v)

def CellReader.Bounded (read : CellReader n a) (C : ℕ) : Prop :=
  ∀ c v, (read c v).net.count ≤ C

theorem fieldBit_agrees (x : Basis n) (g : Basis (decodeGuessWidth n)) (h : WellCoded g) :
    CellReader.Agrees (fieldBit n) (Fin.append x g) (tableOfBits g) :=
  fun c v => fieldBit_correct c v x g h

theorem fieldBit_bounded (n : ℕ) : CellReader.Bounded (fieldBit n) 1 :=
  fieldBit_count n

/-- Read the checked table from selected input wires of a larger circuit. -/
noncomputable def packedReader (n : ℕ) (ρ : Fin (n + decodeGuessWidth n) → Fin a) : CellReader n a :=
  fun c v => (select ρ).comp (fieldBit n c v)

theorem packedReader_agrees (ρ : Fin (n + decodeGuessWidth n) → Fin a) (input : Basis a)
    (x : Basis n) (g : Basis (decodeGuessWidth n)) (hg : WellCoded g)
    (hρ : input ∘ ρ = Fin.append x g) :
    (packedReader n ρ).Agrees input (tableOfBits g) := by
  intro c v
  simpa only [packedReader, eval_comp, eval_select, hρ] using
    (show (fieldBit n c v).eval (Fin.append x g) 0 = _ from fieldBit_correct c v x g hg)

theorem packedReader_bounded (ρ : Fin (n + decodeGuessWidth n) → Fin a) :
    (packedReader n ρ).Bounded 1 := by
  intro c v
  simpa only [packedReader, count_comp, count_select, Nat.zero_add] using fieldBit_count n c v

/-- Read a row or tape only if its index is less than the stored count. -/
def activeBit (read : CellReader n a) (count : Cell n) (i : Fin n) : BooleanNetwork a 1 :=
  any (((List.ofFn (id : Fin (n+1) → Fin (n+1))).filter (fun k => decide (i.val < k.val))).map
    (fun k => read count k.val))

theorem activeBit_eval {read : CellReader n a} {x : Fin a → Bool} {t : Table n}
    (hread : read.Agrees x t) (count : Cell n) (hk : count.value t ≤ n) (i : Fin n) :
    (activeBit read count i).eval x 0 = decide (i.val < count.value t) := by
  apply Bool.eq_iff_iff.mpr
  rw [activeBit, any_eval, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    rw [hread] at he
    exact (of_decide_eq_true he) ▸ (of_decide_eq_true (List.mem_filter.mp hk).2)
  · intro hi
    let k : Fin (n+1) := ⟨count.value t, by omega⟩
    exact ⟨_, List.mem_map.mpr ⟨k, List.mem_filter.mpr
      ⟨List.mem_ofFn.mpr ⟨k,rfl⟩, decide_eq_true hi⟩, rfl⟩, by rw [hread]; exact decide_eq_true rfl⟩

theorem activeBit_count {read : CellReader n a} {C : ℕ} (hread : read.Bounded C)
    (count : Cell n) (i : Fin n) : (activeBit read count i).net.count ≤ (n+1)*(C+4)+1 := by
  unfold activeBit
  refine (any_count _ (c := C) (fun p hp => ?_)).trans ?_
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact hread _ _
  · simp only [List.length_map]
    have h := List.length_filter_le (fun k : Fin (n+1) => decide (i.val < k.val)) (List.ofFn id)
    rw [List.length_ofFn] at h
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

def actionSignals (read : CellReader n a) : ActionSignals n a where
  kind i d := read (.row i .kind) d.val
  out i o := read (.row i .out) (outputCode o)
  state i b q := read (.row i (.move b .state)) q.val
  inputMove i b d := read (.row i (.move b .inputMove)) (directionCode d)
  workWrite i b j s := read (.row i (.move b (.write j))) (symbolCode s)
  workMove i b j d := read (.row i (.move b (.direction j))) (directionCode d)

private theorem symbolCode_inj : Function.Injective symbolCode := by
  intro s t h; cases s <;> cases t <;> simp_all [symbolCode]
private theorem directionCode_inj : Function.Injective directionCode := by
  intro s t h; cases s <;> cases t <;> simp_all [directionCode]
private theorem outputCode_inj : Function.Injective outputCode := by
  intro s t h; cases s <;> cases t <;> simp_all [outputCode]

theorem actionSignals_agrees {read : CellReader n a} {x : Fin a → Bool} {t : Table n}
    (h : read.Agrees x t) : (actionSignals read).Agrees x t := by
  unfold CellReader.Agrees at h
  constructor <;> intros <;> simp only [actionSignals, h, Cell.value, RowCell.value, MoveCell.value,
    Fin.val_inj, outputCode_inj.eq_iff, directionCode_inj.eq_iff, symbolCode_inj.eq_iff]

theorem actionSignals_bounded {read : CellReader n a} {C : ℕ} (h : read.Bounded C) :
    (actionSignals read).Bounded C := by
  constructor <;> intros <;> apply h

/-- Join table-cell reads with the current frame's state and head-symbol reads. -/
def keyInputs (read : CellReader n a) (state : Fin (n+1) → BooleanNetwork a 1)
    (inputHead : Symbol → BooleanNetwork a 1) (workHead : Fin n → Symbol → BooleanNetwork a 1) :
    KeyInputs n a where
  rowActive := activeBit read .rows
  tapeActive := activeBit read .tapes
  rowState i q := read (.row i .state) q.val
  configState := state
  rowInput i s := read (.row i .input) (symbolCode s)
  inputHead := inputHead
  rowRead i j s := read (.row i (.read j)) (symbolCode s)
  workHead := workHead

theorem keyInputs_agrees {read : CellReader n a} {x : Fin a → Bool} {t : Table n}
    (h : read.Agrees x t) {q : Fin (n+1)} {s : Symbol} {w : Fin n → Symbol}
    (state : Fin (n+1) → BooleanNetwork a 1) (inputHead : Symbol → BooleanNetwork a 1)
    (workHead : Fin n → Symbol → BooleanNetwork a 1)
    (hq : ∀ p, (state p).eval x 0 = decide (q = p))
    (hs : ∀ c, (inputHead c).eval x 0 = decide (s = c))
    (hw : ∀ j c, (workHead j c).eval x 0 = decide (w j = c)) :
    (keyInputs read state inputHead workHead).Agrees x t q s w := by
  refine ⟨activeBit_eval h .rows (Nat.le_of_lt_succ t.rows.isLt),
    activeBit_eval h .tapes (Nat.le_of_lt_succ t.tapes.isLt), ?_, hq, ?_, hs, ?_, hw⟩
  all_goals unfold CellReader.Agrees at h; intros; simp only [keyInputs, h, Cell.value, RowCell.value, Fin.val_inj, symbolCode_inj.eq_iff]

theorem keyInputs_bounded {read : CellReader n a} {C : ℕ} (h : read.Bounded C)
    (state : Fin (n+1) → BooleanNetwork a 1) (inputHead : Symbol → BooleanNetwork a 1)
    (workHead : Fin n → Symbol → BooleanNetwork a 1)
    (hq : ∀ p, (state p).net.count ≤ C) (hs : ∀ c, (inputHead c).net.count ≤ C)
    (hw : ∀ j c, (workHead j c).net.count ≤ C) :
    (keyInputs read state inputHead workHead).Bounded ((n+1)*(C+4)+1) := by
  have hc : C ≤ (n+1)*(C+4)+1 := by nlinarith
  exact ⟨activeBit_count h .rows, activeBit_count h .tapes, fun _ _ => (h _ _).trans hc,
    fun p => (hq p).trans hc, fun _ _ => (h _ _).trans hc, fun c => (hs c).trans hc,
    fun _ _ _ => (h _ _).trans hc, fun j c => (hw j c).trans hc⟩

/-- A one-bit field of the first enabled row, compiled from the packed table
and the current frame's state and head selectors. -/
noncomputable def packedLookupBit (ρ : Fin (n + decodeGuessWidth n) → Fin a)
    (state : Fin (n+1) → BooleanNetwork a 1) (inputHead : Symbol → BooleanNetwork a 1)
    (workHead : Fin n → Symbol → BooleanNetwork a 1) (field : Fin n → BooleanNetwork a 1)
    (fallback : Bool) : BooleanNetwork a 1 :=
  lookupBitNet (keySignalsOfOneHot (keyInputs (packedReader n ρ) state inputHead workHead)) field fallback

theorem packedLookupBit_eval (ρ : Fin (n + decodeGuessWidth n) → Fin a) (input : Basis a)
    (x : Basis n) (g : Basis (decodeGuessWidth n)) (hg : WellCoded g)
    (hρ : input ∘ ρ = Fin.append x g)
    (q : Fin (n+1)) (s : Symbol) (w : Fin n → Symbol)
    (state : Fin (n+1) → BooleanNetwork a 1) (inputHead : Symbol → BooleanNetwork a 1)
    (workHead : Fin n → Symbol → BooleanNetwork a 1)
    (hq : ∀ p, (state p).eval input 0 = decide (q = p))
    (hs : ∀ c, (inputHead c).eval input 0 = decide (s = c))
    (hw : ∀ j c, (workHead j c).eval input 0 = decide (w j = c))
    (field : Fin n → BooleanNetwork a 1) (fallback : Bool) :
    (packedLookupBit ρ state inputHead workHead field fallback).eval input 0 =
      ((firstRow (tableOfBits g) q s w).map (fun i => (field i).eval input 0)).getD fallback :=
  lookupBitNet_eval _ field fallback input (tableOfBits g) q s w
    (keyInputs_agrees (packedReader_agrees ρ input x g hg hρ) state inputHead workHead hq hs hw).keySignals

theorem packedLookupBit_count (ρ : Fin (n + decodeGuessWidth n) → Fin a)
    (state : Fin (n+1) → BooleanNetwork a 1) (inputHead : Symbol → BooleanNetwork a 1)
    (workHead : Fin n → Symbol → BooleanNetwork a 1) {C F : ℕ} (hC : 1 ≤ C)
    (hq : ∀ p, (state p).net.count ≤ C) (hs : ∀ c, (inputHead c).net.count ≤ C)
    (hw : ∀ j c, (workHead j c).net.count ≤ C)
    (field : Fin n → BooleanNetwork a 1) (hf : ∀ i, (field i).net.count ≤ F) (fallback : Bool) :
    (packedLookupBit ρ state inputHead workHead field fallback).net.count ≤
      lookupBitBudget n ((n+3) * (2*((n+1)*(C+4)+1)+5)+1) F := by
  have hr : (packedReader n ρ).Bounded C := fun c v => (packedReader_bounded ρ c v).trans hC
  exact lookupBitNet_count _ field fallback (keyInputs_bounded hr state inputHead workHead hq hs hw).keySignals hf

end SignedProgram.Hot

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramSlotCircuit.lean
section

/-! # Unary field signals for the signed program decoder

Fixed slot numbers select a physical table coordinate or the frame-length
header. Gates check whether a field is enabled by the row, tape, and action
counts and read its one-hot value. Every circuit handles input lengths zero and one.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram.Hot

open SignedMachine ExactQuantumFactoring BooleanNetwork

variable {n a : ℕ}

private def moveEnabled (read : CellReader n a) : MoveCell n → BooleanNetwork a 1
  | .state | .inputMove => constant true
  | .write j | .direction j => activeBit read .tapes j

private def rowEnabled (read : CellReader n a) (i : Fin n) : RowCell n → BooleanNetwork a 1
  | .state | .input | .kind => constant true
  | .read j => activeBit read .tapes j
  | .out => read (.row i .kind) 0
  | .move b c => (if b then read (.row i .kind) 2 else (read (.row i .kind) 0).bnot).band
    (moveEnabled read c)

/-- Is this coordinate emitted by the unary serialization? -/
def activeNet (read : CellReader n a) : Cell n → BooleanNetwork a 1
  | .tapes | .rows => constant true
  | .row i c => (activeBit read .rows i).band (rowEnabled read i c)

theorem activeNet_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) (c : Cell n) : (activeNet read c).eval x 0 = c.active t := by
  have hT := activeBit_eval h .tapes (Nat.le_of_lt_succ t.tapes.isLt)
  have hR := activeBit_eval h .rows (Nat.le_of_lt_succ t.rows.isLt)
  have hm (m : MoveCell n) : (moveEnabled read m).eval x 0 = m.active t.tapes := by
    cases m with
    | state | inputMove => exact eval_constant _ _ _
    | write j | direction j => exact hT j
  have hk (i : Fin n) (v : Fin 3) :
      (read (.row i .kind) v.val).eval x 0 = decide ((t.row i).kind = v) := by
    rw [h]
    simp only [Cell.value, RowCell.value, Fin.val_inj]
  have hr (i : Fin n) (r : RowCell n) : (rowEnabled read i r).eval x 0 = r.active t.tapes (t.row i).kind := by
    cases r with
    | state | input | kind => exact eval_constant _ _ _
    | read j => exact hT j
    | out => exact hk i 0
    | move b m =>
      cases b with
      | false =>
        change (((read (.row i .kind) 0).bnot).band _).eval x 0 =
          (decide ((t.row i).kind ≠ 0) && m.active t.tapes)
        have hk0 : (read (.row i .kind) 0).eval x 0 = decide ((t.row i).kind = 0) := hk i 0
        rw [eval_band, eval_bnot, hk0, hm]
        simp
      | true =>
        change ((read (.row i .kind) 2).band _).eval x 0 =
          (decide ((t.row i).kind = 2) && m.active t.tapes)
        have hk2 : (read (.row i .kind) 2).eval x 0 = decide ((t.row i).kind = 2) := hk i 2
        rw [eval_band, hk2, hm]
  cases c with
  | tapes | rows => exact eval_constant _ _ _
  | row i r => rw [activeNet, eval_band, hR, hr]; rfl

def activeBudget (n C : ℕ) := 2*((n+1)*(C+4)+1)+C+4

theorem activeNet_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C) (c : Cell n) :
    (activeNet read c).net.count ≤ activeBudget n C := by
  let A := (n+1)*(C+4)+1
  have hA : 1 ≤ A := by dsimp [A]; omega
  have hm (m : MoveCell n) : (moveEnabled read m).net.count ≤ A := by
    cases m with
    | state | inputMove => exact hA
    | _ => apply activeBit_count h
  have hr (i : Fin n) (r : RowCell n) : (rowEnabled read i r).net.count ≤ A+C+2 := by
    cases r with
    | state | input | kind => change 1 ≤ _; omega
    | read j => exact (activeBit_count h .tapes j).trans (by change A ≤ _; omega)
    | out => exact (h (.row i .kind) 0).trans (by omega)
    | move b m =>
      have h1 := hm m
      have h2 := h (.row i .kind) 0
      have h3 := h (.row i .kind) 2
      cases b with
      | false =>
        change (((read (.row i .kind) 0).bnot).band (moveEnabled read m)).net.count ≤ _
        rw [count_band, count_bnot]
        omega
      | true =>
        change ((read (.row i .kind) 2).band (moveEnabled read m)).net.count ≤ _
        rw [count_band]
        omega
  cases c with
  | rows | tapes => change 1 ≤ 2*A+C+4; omega
  | row i r =>
    have h1 : (activeBit read .rows i).net.count ≤ A := activeBit_count h _ _
    have h2 := hr i r
    rw [activeNet, count_band]
    change _ ≤ 2*A+C+4
    omega

/-- Out-of-range scalar cell values are clamped in the candidate table's slots.
A separate range test rejects these values on active cells. -/
private def boundedNet (read : CellReader n a) (c : Cell n) (r : Fin (n+1)) :=
  Unary.orOver fun u : Fin (n+3) =>
    if bounded n u.val = r then read c u.val else constant false

private theorem boundedNet_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) (c : Cell n) (r : Fin (n+1)) :
    (boundedNet read c r).eval x 0 = true ↔ r = bounded n (c.value t) := by
  rw [boundedNet, Unary.orOver_eval]
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : bounded n j.val = r
    · rw [ite_eq_left he, h, decide_eq_true_eq] at hj
      rw [hj, he]
    · simp only [ite_eq_right he, eval_constant, Bool.false_eq_true] at hj
  · rintro rfl
    let v : Fin (n+3) := ⟨_, (c.value_lt t).trans_le c.arity_bound⟩
    exact ⟨v, by rw [ite_eq_left (show bounded n v.val = _ from rfl), h]; simp [v]⟩

private theorem boundedNet_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C)
    (c : Cell n) (r : Fin (n+1)) : (boundedNet read c r).net.count ≤ (n+3)*(C+5)+1 := by
  apply (Unary.orOver_count _ (C := C+1) ?_).trans
  · simp [Nat.add_assoc]
  · intro u
    by_cases he : bounded n u.val = r
    · rw [ite_eq_left he]; exact (h _ _).trans (by omega)
    · rw [ite_eq_right he, count_constant]; omega

private def slotCell (read : CellReader n a) (c : Cell n) : Unary.Slot n → BooleanNetwork a 1
  | none => (activeNet read c).bnot
  | some r => (activeNet read c).band (boundedNet read c r)

/-- The one-hot field signals consumed by the cursor checker. -/
def slotNet (read : CellReader n a) (frame : Fin (n+1) → BooleanNetwork a 1)
    (i : Fin (slotsCount n)) (z : Unary.Slot n) : BooleanNetwork a 1 :=
  if h : i.val = 0 then z.elim (constant false) frame
  else slotCell read (cellAt n ⟨i.val-1, by have := i.isLt; omega⟩) z

theorem slotNet_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) (frame : Fin (n+1) → BooleanNetwork a 1) (f : Fin (n+1))
    (hf : ∀ r, (frame r).eval x 0 = true ↔ r = f) (i : Fin (slotsCount n)) (z : Unary.Slot n) :
    (slotNet read frame i z).eval x 0 = true ↔ z = t.slot f i := by
  rw [← slotAt_eq]
  by_cases hi : i.val = 0
  · rw [slotNet, dite_eq_left hi, slotAt, dite_eq_left hi]
    cases z <;> simp [hf]
  · rw [slotNet, dite_eq_right hi, slotAt, dite_eq_right hi]
    let c := cellAt n ⟨i.val-1, by have := i.isLt; omega⟩
    change (slotCell read c z).eval x 0 = true ↔ z = if c.active t then _ else _
    cases z <;> cases ha : c.active t <;> simp [slotCell, activeNet_correct h, ha, boundedNet_correct h]
    rfl

def slotBudget (n C : ℕ) := activeBudget n C + (n+3)*(C+5)+C+3

theorem slotNet_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C)
    (frame : Fin (n+1) → BooleanNetwork a 1) (hf : ∀ j, (frame j).net.count ≤ C)
    (i : Fin (slotsCount n)) (z : Unary.Slot n) : (slotNet read frame i z).net.count ≤ slotBudget n C := by
  by_cases hi : i.val = 0
  · rw [slotNet,dite_eq_left hi]
    cases z with
    | none => change 1 ≤ _; unfold slotBudget; omega
    | some j => exact (hf j).trans (by unfold slotBudget; omega)
  · rw [slotNet,dite_eq_right hi]
    let c := cellAt n ⟨i.val-1,by have := i.isLt; omega⟩
    change (slotCell read c z).net.count ≤ _
    have ha := activeNet_count h c
    cases z with
    | none => rw [slotCell,count_bnot]; unfold slotBudget; omega
    | some r =>
      have hr := boundedNet_count h c r
      rw [slotCell,count_band]; unfold slotBudget; omega

/-- Every active field has a value at most the input length. There are exactly
two possible out-of-range codes below the common `n+3` bound. -/
def fitsNet (read : CellReader n a) : BooleanNetwork a 1 :=
  Unary.andOver fun c : Cell n =>
    ((activeNet read c).band ((read c (n+1)).bor (read c (n+2)))).bnot

theorem fitsNet_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) (f : Fin (n+1)) : (fitsNet read).eval x 0 = true ↔ t.Fits f := by
  rw [fitsNet, Unary.andOver_eval, fits_iff]
  apply forall_congr'
  intro c
  have hlt := (c.value_lt t).trans_le c.arity_bound
  rw [eval_bnot, eval_band, eval_bor, h, h, activeNet_correct h]
  cases ha : c.active t <;> simp
  omega

def fitsBudget (n C : ℕ) := (2+n*(8+5*n))*(activeBudget n C+2*C+7)+1

theorem fitsNet_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C) :
    (fitsNet read).net.count ≤ fitsBudget n C := by
  apply (Unary.andOver_count _ (C := activeBudget n C+2*C+6) ?_).trans
  · unfold fitsBudget
    gcongr
    exact cells_card_le n
  · intro c
    simp only [count_bnot,count_band,count_bor]
    have := activeNet_count h c
    have := h c (n+1)
    have := h c (n+2)
    omega

end SignedProgram.Hot

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramDistinctCircuit.lean
section

/-! # Boolean duplicate-key rejection for the signed verifier's program parser

Compare each active row with each other active row. Keys contain the state,
the input symbol, and the symbols read from the active work tapes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram

open ExactQuantumFactoring BooleanNetwork SignedMachine

variable {n a : ℕ}

private def distinctPair (R : Fin n → LookupSignals n a) (i j : Fin n) : BooleanNetwork a 1 :=
  if i = j then constant true else (((R j).rowActive j).band (rowMatchNet (R j) i)).bnot

def distinctNet (R : Fin n → LookupSignals n a) : BooleanNetwork a 1 :=
  Unary.andOver fun i => Unary.andOver fun j => distinctPair R i j

theorem distinctNet_correct (R : Fin n → LookupSignals n a) (t : Table n) (x : Basis a)
    (h : ∀ j, (R j).Agrees x t (t.row j).state (t.row j).input (t.row j).reads) :
    (distinctNet R).eval x 0 = true ↔ t.Distinct := by
  simp only [distinctNet, Unary.andOver_eval]
  have hp (i j : Fin n) : (distinctPair R i j).eval x 0 = true ↔
      (i.val < t.rows.val → j.val < t.rows.val → (t.row i).state = (t.row j).state →
        (t.row i).input = (t.row j).input →
        (∀ k : Fin n, k.val < t.tapes.val → (t.row i).reads k = (t.row j).reads k) → i = j) := by
    by_cases he : i = j
    · simp [distinctPair, he]
    · rw [distinctPair, ite_eq_right he, eval_bnot, eval_band, (h j).row, rowMatchNet_eval _ _ _ _ _ _ (h j)]
      simp only [keyMatch, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq, he,
        decide_eq_false_iff_not]
      tauto
  simp only [hp, Table.Distinct]

theorem distinctNet_count (R : Fin n → LookupSignals n a) (C : ℕ) (h : ∀ j, (R j).Bounded C) :
    (distinctNet R).net.count ≤ n*(n*(C+rowMatchBudget n C+3)+2)+1 := by
  apply (Unary.andOver_count _ (C := n*(C+rowMatchBudget n C+3)+1) ?_).trans
  · simp [Nat.add_assoc]
  · intro i
    apply (Unary.andOver_count _ (C := C+rowMatchBudget n C+2) ?_).trans
    · simp [Nat.add_assoc]
    · intro j
      by_cases he : i = j
      · rw [distinctPair, ite_eq_left he, count_constant]
        omega
      · rw [distinctPair, ite_eq_right he, count_bnot, count_band]
        have := rowMatchNet_count (R j) (h j) i
        have := (h j).row j
        omega

namespace Hot



private def rowKey (read : CellReader n a) (j : Fin n) : KeyInputs n a :=
  keyInputs read (fun q => read (.row j .state) q.val)
    (fun s => read (.row j .input) (symbolCode s))
    (fun k s => read (.row j (.read k)) (symbolCode s))

/-- Read every candidate key directly from the guessed program coordinates. -/
def distinctRows (read : CellReader n a) : BooleanNetwork a 1 :=
  distinctNet (fun j => keySignalsOfOneHot (rowKey read j))

theorem distinctRows_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) : (distinctRows read).eval x 0 = true ↔ t.Distinct := by
  apply distinctNet_correct
  intro j
  apply KeyInputs.Agrees.keySignals
  apply keyInputs_agrees h
  all_goals intros; rw [h]; simp only [Cell.value, RowCell.value, Fin.val_inj, symbolCode_inj.eq_iff]

def distinctRowsBound (n C : ℕ) :=
  let K := (n+3)*(2*((n+1)*(C+4)+1)+5)+1
  n*(n*(K+rowMatchBudget n K+3)+2)+1

theorem distinctRows_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C) :
    (distinctRows read).net.count ≤ distinctRowsBound n C := by
  apply distinctNet_count
  intro j
  apply KeyInputs.Bounded.keySignals
  apply keyInputs_bounded h <;> intros <;> apply h

end Hot
end SignedProgram

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramParserCircuit.lean
section

/-! # Parser circuit for the signed universal machine

The raw guess includes the padded table, body length, and a one-hot cursor
row for each field boundary. The parser circuit reads all of them and checks
the program prefix while leaving the arbitrary payload suffix available.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram.Hot

open ExactQuantumFactoring BooleanNetwork

variable {n a : ℕ}

/-- A disabled table coordinate must contain the zero code. -/
def paddingNet (read : CellReader n a) : BooleanNetwork a 1 :=
  Unary.andOver fun c : Cell n => (activeNet read c).bor (read c 0)

theorem paddingNet_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) : (paddingNet read).eval x 0 = true ↔ t.Canonical := by
  rw [paddingNet, Unary.andOver_eval, ← zeroPadding_iff]
  apply forall_congr'
  intro c
  rw [eval_bor, activeNet_correct h, h]
  cases ha : c.active t <;> simp

def paddingBudget (n C : ℕ) := (2+n*(8+5*n))*(activeBudget n C+C+5)+1

theorem paddingNet_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C) :
    (paddingNet read).net.count ≤ paddingBudget n C := by
  apply (Unary.andOver_count _ (C := activeBudget n C+C+4) ?_).trans
  · unfold paddingBudget
    gcongr
    exact cells_card_le n
  · intro c
    simp only [count_bor]
    have := activeNet_count h c
    have := h c 0
    omega

/-- Connect the input bits, one-hot fields and cursor guesses to the unary scanner. -/
def wires (n : ℕ) : Unary.Wires (n+decodeGuessWidth n) n (slotsCount n) where
  input i := bit (i.castAdd _)
  field := slotNet (fieldBit n) (frameWire n)
  cursor := cursorWire n

/-- All syntax, padding, and duplicate-key tests for the signed program prefix. -/
def parseNet (n : ℕ) : BooleanNetwork (n+decodeGuessWidth n) 1 :=
  (codeNet n).band <| (frameCodeNet n).band <| (paddingNet (fieldBit n)).band <|
    (distinctRows (fieldBit n)).band <| (fitsNet (fieldBit n)).band <|
    (Unary.check (wires n)).band (Unary.frameTest (frameWire n) (cursorWire n (Fin.last (slotsCount n))))

private theorem readBound (n : ℕ) : CellReader.Bounded (fieldBit n) 1 := fieldBit_count n

/-- Gate complexity of the concrete decoder as a function only of the input length. -/
theorem parseNet_count (n : ℕ) : (parseNet n).net.count ≤ 1000000*(n+2)^6 := by
  have hc := codeNet_count n
  have hf := frameCodeNet_count n
  have hp := paddingNet_count (readBound n)
  have hd := distinctRows_count (readBound n)
  have hfit := fitsNet_count (readBound n)
  have hcurs := Unary.check_count (wires n) (slotBudget n 1)
    (fun _ => Nat.zero_le _)
    (slotNet_count (readBound n) (frameWire n) (fun _ => Nat.zero_le 1))
    (fun _ _ => Nat.zero_le _)
  have hlast := Unary.frameTest_count (frameWire n) (cursorWire n (Fin.last (slotsCount n))) (C := 0)
    (fun _ => le_rfl) (fun _ => le_rfl)
  rw [parseNet]
  simp only [count_band]
  calc
    _ ≤ ((2+n*(8+5*n))*((n+3)*((n+3)*2+5)+2)+1) +
        (((n+1)*((n+1)*2+5)+1) + (paddingBudget n 1 + (distinctRowsBound n 1 +
          (fitsBudget n 1 + (200*(slotsCount n+1)*(n+2)^3*(slotBudget n 1+1) + ((n+1)*(2*0+5)+1) + 1)
          + 1) + 1) + 1) + 1) + 1 := by omega
    _ ≤ _ := by
      dsimp only [paddingBudget, distinctRowsBound, rowMatchBudget, fitsBudget, activeBudget,
        slotBudget, slotsCount]
      zify
      rw [← sub_nonneg]
      ring_nf
      positivity

end SignedProgram.Hot

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramParser.lean
section

/-! # Parsimonious Boolean decoder for the signed universal witness

The public input is the entire machine input, including its program prefix.
On success exactly one private bit string passes the decoder. This string
recovers the returned program through the table accessor used by execution.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Hot

open SignedMachine ExactQuantumFactoring BooleanNetwork
variable {n : ℕ}

private theorem check_and_frame {x : Basis n} {g : Basis (decodeGuessWidth n)}
    (hcode : WellCoded g) (hframe : FrameValid g) :
    ((Unary.check (wires n)).eval (Fin.append x g) 0 = true ∧
     (Unary.frameTest (frameWire n) (cursorWire n (Fin.last (slotsCount n)))).eval (Fin.append x g) 0 = true) ↔
    Unary.LocalCheck x ((tableOfBits g).slot (frameOfBits g)) (fun i j ↦ marksOfBits g i j = true) ∧
      ∀ j, marksOfBits g (Fin.last _) j = true → j.val = 2*(frameOfBits g).val+1 := by
  have hfr (v : Fin (n+1)) : (frameWire n v).eval (Fin.append x g) 0 = true ↔ v = frameOfBits g := by
    simpa only [frameWire,guessBit_eval] using frameOfBits_spec hframe v
  have hs := Unary.check_correct (wires n) (Fin.append x g) ((tableOfBits g).slot (frameOfBits g))
    (slotNet_correct (fieldBit_agrees x g hcode) (frameWire n) (frameOfBits g) hfr)
  simp only [wires, eval_bit, Fin.append_left, cursorWire, guessBit_eval] at hs
  change (Unary.check (wires n)).eval (Fin.append x g) 0 = true ↔ Unary.LocalCheck x _ (fun i j ↦ marksOfBits g i j = true) at hs
  rw [hs]
  apply and_congr_right
  intro hlocal
  obtain ⟨e,_,hmarks⟩ := (Unary.localCheck_iff _ _ _).mp hlocal
  have hend (v : Fin (n+1)) :
      (cursorWire n (Fin.last (slotsCount n)) v).eval (Fin.append x g) 0 = true ↔ v = e (Fin.last _) := by
    simpa [cursorWire,marksOfBits] using hmarks (Fin.last _) v
  rw [Unary.frameTest_correct _ _ _ _ _ hfr hend]
  constructor
  · intro h j hj
    exact (congrArg Fin.val ((hmarks _ _).mp hj)).trans h
  · intro h
    exact h _ ((hmarks _ _).mpr rfl)

/-- The Boolean network accepts exactly the normalized typed certificates, with
every private bit checked. -/
theorem parseNet_correct (x : Basis n) (g : Basis (decodeGuessWidth n)) :
    (parseNet n).eval (Fin.append x g) 0 = true ↔
      WellCoded g ∧ FrameValid g ∧ Accepts x (unpack g) := by
  simp only [parseNet,eval_band,Bool.and_eq_true,codeNet_correct,frameCodeNet_correct]
  apply and_congr_right
  intro hcode
  apply and_congr_right
  intro hf
  have hread := fieldBit_agrees x g hcode
  rw [paddingNet_correct hread,distinctRows_correct hread, distinct_iff,
    fitsNet_correct hread (frameOfBits g), check_and_frame hcode hf]
  rfl

/-- Invalid prefixes have no accepting assignment. -/
theorem parseNet_decode {x : Basis n} {g : Basis (decodeGuessWidth n)}
    (hg : (parseNet n).eval (Fin.append x g) 0 = true) :
    ProgramCode.decode (List.ofFn x) = some (tableOfBits g).program :=
  ((parseNet_correct _ _).mp hg).2.2.decode

theorem parseNet_wellCoded {x : Basis n} {g : Basis (decodeGuessWidth n)}
    (hg : (parseNet n).eval (Fin.append x g) 0 = true) : WellCoded g :=
  ((parseNet_correct _ _).mp hg).1

theorem parse_guesses_equal {x : Basis n} {g h : Basis (decodeGuessWidth n)}
    (hg : (parseNet n).eval (Fin.append x g) 0 = true)
    (hh : (parseNet n).eval (Fin.append x h) 0 = true) : g = h := by
  obtain ⟨cg,fg,ag⟩ := (parseNet_correct _ _).mp hg
  obtain ⟨ch,fh,ah⟩ := (parseNet_correct _ _).mp hh
  calc
    g = encodeGuess (unpack g).1 (unpack g).2.1 (unpack g).2.2 := (encode_unpack cg fg).symm
    _ = encodeGuess (unpack h).1 (unpack h).2.1 (unpack h).2.2 :=
      congrArg (fun u : DecodeWitness n ↦ encodeGuess u.1 u.2.1 u.2.2) (accepts_unique ag ah)
    _ = h := encode_unpack ch fh

/-- A successful parse has precisely one accepting Boolean guess, and that guess
supplies exactly the program appearing in the referee's interpreter. -/
theorem unique_parse (x : Basis n) (p : Program) :
    ProgramCode.decode (List.ofFn x) = some p ↔
      ∃! g : Basis (decodeGuessWidth n),
        (parseNet n).eval (Fin.append x g) 0 = true ∧ (tableOfBits g).program = p := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · obtain ⟨u,⟨hu,hp'⟩,_⟩ := (decode_iff_unique_witness x p).mp hp
    let g := encodeGuess u.1 u.2.1 u.2.2
    have hg : (parseNet n).eval (Fin.append x g) 0 = true :=
      (parseNet_correct x g).mpr ⟨wellCoded_encodeGuess u.1 u.2.1 u.2.2,frameValid_encode u,(unpack_encode u) ▸ hu⟩
    refine ⟨g, ⟨hg, ?_⟩, fun k hk ↦ parse_guesses_equal hk.1 hg⟩
    simpa only [g,tableOfBits_encodeGuess] using hp'
  · rintro ⟨g,⟨hg,rfl⟩,_⟩
    exact parseNet_decode hg

/-- The decoder works on the original public string, leaving its payload accessible to simulation. -/
theorem invalid_iff_no_parse (x : Basis n) :
    ProgramCode.decode (List.ofFn x) = none ↔
      ∀ g : Basis (decodeGuessWidth n), (parseNet n).eval (Fin.append x g) 0 = false := by
  constructor
  · intro h g
    cases hg : (parseNet n).eval (Fin.append x g) 0 with
    | false => rfl
    | true =>
      have he := parseNet_decode hg
      rw [h] at he
      contradiction
  · intro h
    cases hp : ProgramCode.decode (List.ofFn x) with
    | none => rfl
    | some p =>
      obtain ⟨g,⟨hg,_⟩,_⟩ := (unique_parse x p).mp hp
      simp [h g] at hg

end SignedProgram.Hot

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedPackedStep.lean
section

/-! # A signed-machine tick on the packed verifier registers

The immutable input and encoded program precede one branch bit and the old
tableau row. The circuit reads the table directly from this prefix and the
state and head symbols directly from the encoded row.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram

open SignedMachine ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork

abbrev packedStepWidth (n r : ℕ) :=
  ((n + Hot.decodeGuessWidth n) + 1) + Fintype.card (FrameWire n (r+1))

private def prefixWire (n r : ℕ) (i : Fin (n + Hot.decodeGuessWidth n)) : Fin (packedStepWidth n r) :=
  i.castSucc.castAdd _

def packedStepReader (n r : ℕ) : Hot.CellReader n (packedStepWidth n r) :=
  Hot.packedReader n (prefixWire n r)

def packedStepPrev (n r : ℕ) (w : FrameWire n (r+1)) : BooleanNetwork (packedStepWidth n r) 1 :=
  bit ((Fintype.equivFin _ w).natAdd ((n + Hot.decodeGuessWidth n) + 1))

def packedStepChoice (n r : ℕ) : BooleanNetwork (packedStepWidth n r) 1 :=
  bit ((Fin.natAdd (n + Hot.decodeGuessWidth n) (0 : Fin 1)).castAdd _)

def packedStepKey (n r : ℕ) : KeyInputs n (packedStepWidth n r) :=
  Hot.keyInputs (packedStepReader n r)
    (fun q => packedStepPrev n r (.inl (.inr q)))
    (fun s => packedStepPrev n r (.inr (none, Cell.center (r+1), s)))
    (fun j s => packedStepPrev n r (.inr (some j, Cell.center (r+1), s)))

/-- One complete tick with the immutable table, choice bit, and one-hot frame
in the layout used by the tableau unrolling circuit. -/
def packedStep (n r : ℕ) : BooleanNetwork (packedStepWidth n r) (Fintype.card (FrameWire n r)) :=
  frameStepNet (packedStepPrev n r) (keySignalsOfOneHot (packedStepKey n r))
    (Hot.actionSignals (packedStepReader n r)) (packedStepChoice n r)

/-- The packed tick computes the next row for every valid table encoding and
every frame whose live state belongs to the bounded state range. -/
theorem packedStep_eval {n r : ℕ} (x : Basis n) (g : Basis (Hot.decodeGuessWidth n))
    (b : Bool) (f : Frame n (r+1)) (hg : Hot.WellCoded g) (hf : f.bounded) :
    (packedStep n r).eval (Fin.append (Fin.append (Fin.append x g) (fun _ : Fin 1 => b)) f.encodeBits) =
      (f.tick (Hot.tableOfBits g) b).encodeBits := by
  let input := Fin.append (Fin.append (Fin.append x g) (fun _ : Fin 1 => b)) f.encodeBits
  have ht : (packedStepReader n r).Agrees input (Hot.tableOfBits g) := by
    apply Hot.packedReader_agrees _ _ x g hg
    funext i
    change input ((i.castAdd 1).castAdd _) = _
    simp [input]
  have hp (w : FrameWire n (r+1)) : (packedStepPrev n r w).eval input 0 = f.encode w := by
    simp [packedStepPrev, input]
  have hb : (packedStepChoice n r).eval input 0 = b := by
    simp [packedStepChoice, input]
  have hw : f.lookupAgrees (Hot.tableOfBits g) input (keySignalsOfOneHot (packedStepKey n r)) := by
    intro q hq
    have hqn : q ≤ n := by simpa [Frame.bounded, hq] using hf
    refine ⟨Nat.lt_succ_of_le hqn, ?_⟩
    apply KeyInputs.Agrees.keySignals
    apply Hot.keyInputs_agrees ht
    · intro p
      rw [hp]
      simp [Frame.encode, hq, Fin.ext_iff]
    · intro s
      exact hp _
    · intro j s
      exact hp _
  exact (frameStepNet_eval_encodeBits _ _ _ _ input _ f (Hot.actionSignals_agrees ht) hp hw).trans
    (congrArg (fun v => (f.tick (Hot.tableOfBits g) v).encodeBits) hb)

/-- Cost bound for the table lookup signals supplied to one tick. -/
def packedStepSignalBudget (n : ℕ) := (n+3)*(2*((n+1)*5+1)+5)+1

theorem packedStep_count_budget (n r : ℕ) :
    (packedStep n r).net.count ≤ Fintype.card (FrameWire n r) *
      frameTickBitBudget n (packedStepSignalBudget n) := by
  have hr : (packedStepReader n r).Bounded 1 := Hot.packedReader_bounded _
  have h1 : 1 ≤ packedStepSignalBudget n := Nat.le_add_left 1 _
  apply frameStepNet_count
  · intro w
    simp [packedStepPrev]
  · exact (Hot.keyInputs_bounded hr _ _ _
      (fun _ => by simp [packedStepPrev]) (fun _ => by simp [packedStepPrev])
      (fun _ _ => by simp [packedStepPrev])).keySignals
  · exact Hot.actionSignals_bounded (fun c v => (hr c v).trans h1)
  · simp [packedStepChoice]

end SignedProgram

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedPackedBudget.lean
section

/-! # Polynomial bound for a packed signed computation step -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

/-- The entire packed step, including row selection and every tape cell, uses
at most a fixed polynomial in the program input length and window radius. -/
theorem packedStep_count (n r : ℕ) :
    (packedStep n r).net.count ≤ 100000 * (n+r+2)^6 := by
  apply (packedStep_count_budget n r).trans
  rw [frameWire_card]
  unfold frameTickBitBudget lookupBitBudget rowMatchBudget packedStepSignalBudget
  ring_nf
  omega

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end
