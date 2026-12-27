-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.CellProfileWeaken
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.VPVNP.MonicGraphRelation

-- OAI/Computability/BorderVNP/FiniteCellPower.lean
section

/-! # Field powers from checked cell multiplicities

The weighted field validator reads the little-endian binary count at each
table position. A control state remembers the current base and squares it at
the next bit. The program scans each reported bit once and has no guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldPowers

open VPVNP.RAMTape

/-- Natural value of little-endian count bits. -/
def digits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2*digits bs

/-- Reading designated addresses from the assignment bank supplies exactly the
integer that the sparse cell checker compares with the actual multiplicity. -/
theorem digits_map (bank : ℕ → Bool) (indices : List ℕ) :
    digits (indices.map bank) = CellSparse.word bank indices := by
  induction indices with
  | nil => rfl
  | cons j js ih => cases h : bank j <;> simp [digits, CellSparse.word, h, ih]

/-- Descending table-position loop, bit reader, and weighted transition. -/
inductive State (k f : ℕ) where
  | visit (left : Fin (k+1))
  | read (idx : Fin k) (base : Fin f)
  | useBit (idx : Fin k) (base : Fin f) (bit : Bool)
  deriving DecidableEq, Fintype

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- A fixed field position has one input stack carrying the bits of its reported count. -/
noncomputable def program (v : Fin k → F) : StackCode (Fin k) (State k (Fintype.card F))
  | .visit l => if h : l.val = 0 then .halt true else
      let i : Fin k := ⟨l.val-1, by have := l.isLt; omega⟩
      .goto (.read i (Fintype.equivFin F (v i)))
  | .read i base => .pop i (fun z => z.elim (.visit i.castSucc) (.useBit i base))
  | .useBit i base _ => .goto (.read i (Fintype.equivFin F ((Fintype.equivFin F).symm base ^ 2)))

/-- Only a set count bit contributes the current power of the field scalar. -/
noncomputable def factor : State k (Fintype.card F) → F
  | .useBit _ base true => (Fintype.equivFin F).symm base
  | _ => 1

private theorem read_loop (v : Fin k → F) (i : Fin k) (bits : List Bool) (fuel : ℕ)
    (base : F) (s : Stacks (Fin k)) (hs : s i = bits) :
    FieldStack.productPaths (program v) factor (fun _ => 1) (2*bits.length+1+fuel)
      (.read i (Fintype.equivFin F base)) s =
    base ^ digits bits * FieldStack.productPaths (program v) factor (fun _ => 1) fuel
      (.visit i.castSucc) (Function.update s i []) := by
  induction bits generalizing base s with
  | nil =>
    rw [show 2*List.length ([] : List Bool)+1+fuel = fuel+1 by simp; omega]
    simp [FieldStack.productPaths, program, factor, hs, digits]
  | cons b bs ih =>
    rw [show 2*(b::bs).length+1+fuel = (2*bs.length+1+fuel)+1+1 by simp; omega]
    simp only [FieldStack.productPaths, program, factor, hs, List.head?_cons, List.tail_cons,
      Option.elim_some, Equiv.symm_apply_apply, one_mul]
    rw [ih (base^2) (Function.update s i bs) (Function.update_self ..)]
    simp only [Function.update_idem, digits, pow_add, pow_mul, mul_assoc]
    cases b <;> simp

private theorem visit_step (v : Fin k → F) (i : Fin k) (s : Stacks (Fin k)) (fuel : ℕ) :
    FieldStack.productPaths (program v) factor (fun _ => 1) (2*(s i).length+2+fuel) (.visit i.succ) s =
    v i ^ digits (s i) * FieldStack.productPaths (program v) factor (fun _ => 1) fuel
      (.visit i.castSucc) (Function.update s i []) := by
  rw [show 2*(s i).length+2+fuel = (2*(s i).length+1+fuel)+1 by omega]
  simpa [FieldStack.productPaths, program, factor] using read_loop v i (s i) fuel (v i) s rfl

/-- With `j` remaining positions, the deterministic program takes two transitions per
bit and two per visited position, then one terminal instruction. -/
theorem visit_value (v : Fin k → F) (j : ℕ) (hj : j ≤ k) (s : Stacks (Fin k)) :
    let read : Fin j → Fin k := Fin.castLE hj
    FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i : Fin j, (2*(s (read i)).length+2)) (.visit ⟨j,by omega⟩) s =
    ∏ i : Fin j, v (read i) ^ digits (s (read i)) := by
  induction j generalizing s with
  | zero => simp [FieldStack.productPaths, program, factor]
  | succ j ih =>
    dsimp only
    let p : Fin k := ⟨j,by omega⟩
    let hle : j ≤ k := by omega
    let r : Fin j → Fin k := Fin.castLE hle
    have cast₁ (i : Fin j) : Fin.castLE hj i.castSucc = r i := rfl
    have cast₂ : Fin.castLE hj (Fin.last j) = p := rfl
    have neq (i : Fin j) : r i ≠ p := by intro he; have hv := congrArg Fin.val he; exact i.isLt.ne hv
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [cast₁, cast₂]
    have he : (⟨j+1,by omega⟩ : Fin (k+1)) = p.succ := rfl
    rw [he, show 1 + ((∑ i : Fin j, (2*(s (r i)).length+2)) + (2*(s p).length+2)) =
      (2*(s p).length+2) + (1 + ∑ i : Fin j, (2*(s (r i)).length+2)) by omega, visit_step]
    have h := ih hle (Function.update s p [])
    change FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i : Fin j, (2*((Function.update s p []) (r i)).length+2)) (.visit p.castSucc)
      (Function.update s p []) = ∏ i : Fin j, v (r i) ^ digits (Function.update s p [] (r i)) at h
    simp only [Function.update_of_ne (neq _)] at h
    rw [h,mul_comm]

/-- The full finite control computes the exact product of powers of all reported entries. -/
theorem evaluate (v : Fin k → F) (s : Stacks (Fin k)) :
    FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i, (2*(s i).length+2)) (.visit (Fin.last k)) s =
      ∏ i, v i ^ digits (s i) := visit_value v k le_rfl s

end FieldPowers

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteCellEntries.lean
section

/-! # Exact cell factors from the sparse directory

A finite-field table entry is named by its position in a fixed field table.
The cell validates every proposed multiplicity, including that of a zero scalar.
The independently checked count bits then give the product of precisely the
selected entries, without expanding a shared table description in the advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldPowers

open CellSparse
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Look up a finite scalar position. Unallocated positions have value zero. -/
def entry {k : ℕ} (v : Fin k → F) (i : ℕ) : F :=
  if hi : i < k then v ⟨i,hi⟩ else 0

omit [Fintype F] in
private theorem prod_counted {k : ℕ} (v : Fin k → F) (ids : List ℕ) (h : ∀ j ∈ ids, j < k) :
    (ids.map (entry v)).prod = ∏ i, v i ^ ids.count i.val := by
  induction ids with
  | nil => simp
  | cons j ids ih =>
    have hj : j < k := h j (by simp)
    let p : Fin k := ⟨j,hj⟩
    have hi := ih (fun z hz => h z (by simp [hz]))
    have factors (i : Fin k) : v i ^ (j::ids).count i.val =
        (if i = p then v i else 1) * v i ^ ids.count i.val := by
      by_cases he : i = p
      · subst i; simp [p, pow_succ, mul_comm]
      · have hn : j ≠ i.val := fun hh => he (Fin.ext hh.symm)
        simp [hn, he]
    simp only [List.map_cons, List.prod_cons, hi, factors, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    simp [p, entry, hj]

/-- The sparse checker validates every exponent used by the actual finite-state
power scanner. The result equals the direct product of all observed table positions. -/
theorem checked_count_product (D : Directory) (bank : ℕ → Bool)
    (v : Fin D.reportedCounts.length → F) (obs : List (Bool × Option ℕ))
    (h : countsValid bank D.reportedCounts obs) :
    let counts := fun i : Fin D.reportedCounts.length => D.reportedCounts[i].map bank
    FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts =
      ((obs.filterMap Prod.snd).map (entry v)).prod := by
  intro counts
  rw [evaluate, prod_counted v _ h.1]
  apply Finset.prod_congr rfl
  intro i _
  rw [show digits (counts i) = (obs.filterMap Prod.snd).count i.val from
    (digits_map bank D.reportedCounts[i]).trans (h.2 i).symm]

/-- The cell's signed flags times the scanner output reproduce the full field product.
A missing row or invalid declaration contributes zero. -/
theorem cell_weight (D : Directory) (bank : ℕ → Bool) (v : Fin D.reportedCounts.length → F) :
    let counts := fun i : Fin D.reportedCounts.length => D.reportedCounts[i].map bank
    (D.weight bank : F) * FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts =
    (D.observations bank).elim 0 (fun obs =>
      if (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs then
        (if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1) * ((obs.filterMap Prod.snd).map (entry v)).prod
      else 0) := by
  intro counts
  unfold Directory.weight
  cases he : D.observations bank with
  | none => simp
  | some obs =>
    by_cases hv : (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs
    · have h := checked_count_product D bank v obs hv.2
      change FieldStack.productPaths _ _ _ _ _ counts = _ at h
      rw [h]
      cases hs : (obs.map Prod.fst).foldl Bool.xor false <;> simp [hv.2, hs]
    · simp [hv]

end FieldPowers

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedFieldWeight.lean
section

/-! # Field interpretation of a sparse site's local observations

Successful factor observations contribute their joint sign and one scalar for
each selected gadget position. This uses the field product in the cell entry
processor's evaluation formula.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- Field interpretation of a successful sequence of local box observations. -/
def fieldWeight {K : Type*} [Field K] (values : ℕ → K) (obs : List (Bool × Option ℕ)) : K :=
  (if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1) * ((obs.filterMap Prod.snd).map values).prod

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteCellDirectory.lean
section

/-! # Physical sparse entries for a finite-field bit network

Both ends of each internal lane read one and the same bank address. The local
row number follows the little-endian convention of the private cell checker.
Every scalar, including zero, is stored as an ordinary finite-field position.
A degree-three site with unit lanes therefore needs at most eight positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- A bit of an original internal cable or one external port. -/
abbrev Wire := (Σ e : N.Edge, Fin (N.width e)) ⊕ (Σ p : P, Fin (bits p))

/-- Number the private cable bits first, followed by the externally supplied
terminal bits. The field table reader and the sparse macro use this same order. -/
noncomputable def wireNumber : Wire N ≃ Fin (Fintype.card (Wire N)) :=
  ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv).trans
    (finCongr (Fintype.card_sum ..).symm)

/-- Private bit positions form the initial interval of the assignment bank. -/
theorem number_internal (e : Σ k : N.Edge, Fin (N.width k)) :
    (wireNumber N (.inl e)).val = (Fintype.equivFin _ e).val := rfl

/-- Supplied port values immediately follow all private cable bits. -/
theorem number_external (p : Σ k : P, Fin (bits k)) :
    (wireNumber N (.inr p)).val = Fintype.card (Σ k : N.Edge, Fin (N.width k)) +
      (Fintype.equivFin _ p).val := rfl

/-- Original lanes incident to a site, in the domain of its local table. -/
abbrev Lane (s : N.Site) :=
  (Σ e : {e : N.Edge // N.src e = s ∨ N.dst e = s}, Fin (N.width e.val)) ⊕
  (Σ p : {p : P // N.attach p = s}, Fin (bits p.val))

/-- The endpoint and external port restrictions name a bit without copying it. -/
def wire (s : N.Site) : Lane N s → Wire N
  | .inl ⟨e,j⟩ => .inl ⟨e.val,j⟩
  | .inr ⟨p,j⟩ => .inr ⟨p.val,j⟩

/-- Fixed scalar-independent addresses of the one-copy lane names. -/
noncomputable def addresses (s : N.Site) : List ℕ :=
  List.ofFn fun i : Fin (Fintype.card (Lane N s)) => (wireNumber N (wire N s ((Fintype.equivFin (Lane N s)).symm i))).val

/-- One row of the literal site table, with all incidence and port bits decoded. -/
noncomputable def row {F : Type*} (table : N.Tables F) (s : N.Site) (k : ℕ) : F :=
  table s (fun e j => k.testBit (Fintype.equivFin (Lane N s) (.inl ⟨e,j⟩)).val)
    (fun p j => k.testBit (Fintype.equivFin (Lane N s) (.inr ⟨p,j⟩)).val)

variable {F : Type*} [Fintype F]

/-- Literal field-code positions, ordered by the private checker's row numbering. -/
noncomputable def rowIds (table : N.Tables F) (s : N.Site) : List ℕ :=
  List.ofFn fun i : Fin (2^Fintype.card (Lane N s)) => (Fintype.equivFin F (row N table s i.val)).val

/-- One stored sparse factor for an actual input site. -/
noncomputable def factor (table : N.Tables F) (s : N.Site) : Factor := .gadget (addresses N s) (rowIds N table s)

/-- The private store bound for a site having at most three incident bits. -/
theorem literal_size (table : N.Tables F) (s : N.Site) (h : Fintype.card (Lane N s) ≤ 3) :
    (addresses N s).length ≤ 3 ∧ (rowIds N table s).length ≤ 8 :=
  ⟨by simpa [addresses] using h, by simpa [rowIds] using Nat.pow_le_pow_right (by decide : 0 < 2) h⟩

/-- One physical bank carries all selected cable bits and supplied external port bits.
Unused addresses can be used by the verifier for independent auxiliary fields. -/
noncomputable def bank (a : N.Assignment) (x : Ports bits) (tail : ℕ → Bool) (j : ℕ) : Bool :=
  if h : j < Fintype.card (Wire N) then
    match (wireNumber N).symm ⟨j,h⟩ with
    | .inl ⟨e,i⟩ => a e i
    | .inr ⟨p,i⟩ => x p i
  else tail j

omit [Fintype F] in
/-- The two ends of a cable and the attached external ports all read their
original values at the address selected by the row encoding. -/
theorem row_read (a : N.Assignment) (x : Ports bits) (tail : ℕ → Bool) (table : N.Tables F) (s : N.Site) :
    row N table s (word (bank N a x tail) (addresses N s)) = N.read table a x s := by
  have digit (u : Lane N s) :
      (word (bank N a x tail) (addresses N s)).testBit (Fintype.equivFin (Lane N s) u).val =
      bank N a x tail (wireNumber N (wire N s u)).val := by
    have hu := (Fintype.equivFin (Lane N s) u).isLt
    rw [word_digit _ _ _ (by simpa only [addresses,List.length_ofFn] using hu)]
    simp [addresses]
  have atWire (u : Wire N) : bank N a x tail (wireNumber N u).val =
      u.elim (fun e => a e.1 e.2) (fun p => x p.1 p.2) := by
    rw [bank,dite_eq_left (wireNumber N u).isLt,Fin.eta,Equiv.symm_apply_apply]
    cases u <;> rfl
  unfold row Network.read
  simp only [digit,atWire,wire,Sum.elim_inl,Sum.elim_inr]

/-- The actual sparse checker returns precisely the original field table position.
This remains a successful observation when the associated scalar equals zero. -/
theorem observe_factor (table : N.Tables F) (s : N.Site) (a : N.Assignment) (x : Ports bits) (tail : ℕ → Bool) (copy : ℕ) :
    (factor N table s).observe (bank N a x tail) 0 copy = some (false, some (Fintype.equivFin F (N.read table a x s)).val) := by
  let j := word (bank N a x tail) (addresses N s)
  have hj : j < 2^Fintype.card (Lane N s) := by simpa only [j,addresses,List.length_ofFn] using word_bound (bank N a x tail) (addresses N s)
  simp only [factor,Factor.observe,Nat.zero_add]
  rw [show (fun z : ℕ => z) = id from rfl,List.map_id]
  have hr : (rowIds N table s)[j]? = some (Fintype.equivFin F (row N table s j)).val := by
    rw [List.getElem?_eq_getElem (by simpa only [rowIds,List.length_ofFn] using hj)]
    simp only [rowIds,List.getElem_ofFn]
  rw [hr]
  simp [j,row_read]

end FieldDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteCellCounts.lean
section

/-! # Unique finite-field multiplicity reports in a private cell

The bit bank first lists the network lanes and then one fixed-width subtotal per
field element. For any list of local sites and any fixed cable assignment, exactly
one tuple of subtotal words passes the cell checker. Its field-valued scanner
returns the product of all selected site entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse VPVNP.RAMSerialization
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- Numbering of every bit of a subtotal following the last original wire bit. -/
noncomputable def claimAddress (w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) : ℕ :=
  Fintype.card (Wire N) + (finProdFinEquiv (i,v)).val

/-- A public box record references one copy of the cell's local input tables. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (w : ℕ) : Directory where
  boxes := [sites.map (factor N table)]
  records := [.box 0 0 1 0]
  reportedCounts := List.ofFn fun v : Fin (Fintype.card F) => List.ofFn (claimAddress N w v)

/-- Convert a guessed tuple of subtotal words to their actual bank positions. -/
noncomputable def tail (w : ℕ) (claims : Fin (Fintype.card F) → Fin w → Bool) (j : ℕ) : Bool :=
  if hj : j - Fintype.card (Wire N) < w * Fintype.card F then
    let pair := finProdFinEquiv.symm (⟨j-Fintype.card (Wire N),hj⟩ : Fin (w*Fintype.card F))
    claims pair.2 pair.1
  else false

private theorem bank_claim (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    bank N a x (tail N w c) (claimAddress N w v i) = c v i := by
  have h := (finProdFinEquiv (i,v)).isLt
  simp only [bank,claimAddress,Nat.not_lt_of_ge (Nat.le_add_right ..),dite_false,tail,Nat.add_sub_cancel_left,
    h,dite_true,Fin.eta,Equiv.symm_apply_apply]

/-- The checked subtotal at a named scalar equals the integer encoded by those
physical claim bits, including at the empty word width. -/
theorem word_claim (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) :
    word (bank N a x (tail N w c)) (List.ofFn (claimAddress N w v)) = ((wordBits w).symm (c v)).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [word_digit _ _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn,bank_claim]
    exact (congrFun ((wordBits w).apply_symm_apply (c v)) ⟨i,hi⟩).symm.trans (VPVNP.LiveHeader.testBit_wordBits _ _).symm
  · have hpow : 2^w ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    have hleft := word_bound (bank N a x (tail N w c)) (List.ofFn (claimAddress N w v))
    rw [List.length_ofFn] at hleft
    rw [Nat.testBit_lt_two_pow (hleft.trans_le hpow),Nat.testBit_lt_two_pow (((wordBits w).symm (c v)).isLt.trans_le hpow)]

/-- The scalar position selected at each stored site. -/
noncomputable def ids (sites : List N.Site) (table : N.Tables F) (a : N.Assignment) (x : Ports bits) : List ℕ :=
  sites.map fun s => (Fintype.equivFin F (N.read table a x s)).val

private theorem siteObservations (sites : List N.Site) (table : N.Tables F) (a : N.Assignment) (x : Ports bits)
    (extra : ℕ → Bool) (w : ℕ) : (directory N sites table w).observations (bank N a x extra) =
    some ((ids N sites table a x).map fun v => (false,some v)) := by
  have visits : (directory N sites table w).occurrences = sites.map (fun s => (⟨factor N table s,0,0⟩ : Occurrence)) := by
    simp [Directory.occurrences,directory,List.map_map,Function.comp_def,List.range_succ]
  rw [Directory.observations,visits]
  clear visits
  induction sites with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons,List.mapM_cons,observe_factor,Option.bind_some,ih,Option.pure_def,Option.bind_eq_bind,ids] at *

private theorem idFacts (vs : List ℕ) :
    ((vs.map fun v => (false,some v)).filterMap Prod.snd) = vs ∧
    (((vs.map fun v => (false,some v)).map Prod.fst).foldl Bool.xor false) = false := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    constructor
    · change v :: _ = v :: vs
      rw [ih.1]
    · exact ih.2

/-- The literal sparse count checks enforce exactly the true multiplicity in
every numbered field position. -/
theorem countsValid_iff (sites : List N.Site) (table : N.Tables F) (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) :
    countsValid (bank N a x (tail N w c)) (directory N sites table w).reportedCounts
      ((ids N sites table a x).map fun v => (false,some v)) ↔
      ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val := by
  simp only [countsValid,(idFacts _).1,directory,List.length_ofFn]
  constructor
  · rintro ⟨_, h⟩ j
    have hj := h (Fin.cast (List.length_ofFn ..).symm j)
    simpa only [Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast,word_claim] using hj
  · intro h
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz
      exact Fin.isLt _
    · rintro ⟨v,hv⟩
      let j : Fin (List.ofFn fun i : Fin (Fintype.card F) => List.ofFn (claimAddress N w i)).length := ⟨v,hv⟩
      have hj := h (Fin.cast (List.length_ofFn ..) j)
      simpa only [j,Fin.cast_mk,Fin.getElem_fin,List.getElem_ofFn,word_claim] using hj

/-- If all observations fit, there is exactly one accepted report tuple. -/
theorem unique_claims (sites : List N.Site) (table : N.Tables F) (w : ℕ) (fits : sites.length < 2^w)
    (a : N.Assignment) (x : Ports bits) :
    ∃! c : Fin (Fintype.card F) → Fin w → Bool,
      countsValid (bank N a x (tail N w c)) (directory N sites table w).reportedCounts
        ((ids N sites table a x).map fun v => (false,some v)) := by
  let idList := ids N sites table a x
  let num (j : Fin (Fintype.card F)) : Fin (2^w) := ⟨idList.count j.val,
    (List.count_le_length ..).trans_lt (by simpa [idList,ids] using fits)⟩
  refine ⟨fun j => wordBits w (num j), (countsValid_iff ..).mpr (fun j => by simp [num,idList]), ?_⟩
  intro c hc
  funext j
  apply (wordBits w).symm.injective
  apply Fin.ext
  simpa [num,idList] using ((countsValid_iff ..).mp hc j).symm

/-- Interpret each literal position as its original scalar. -/
noncomputable def scalar (sites : List N.Site) (table : N.Tables F) (w : ℕ) :
    Fin (directory N sites table w).reportedCounts.length → F :=
  fun j => (Fintype.equivFin F).symm (Fin.cast (by simp [directory]) j)

variable [Field F]

/-- With an arbitrary proposed tuple the field-valued private scanner returns
the original local product on the unique passing tuple and zero on the others. -/
theorem scan_claims (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : N.Assignment) (x : Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    let B := directory N sites table w
    let z := bank N a x (tail N w c)
    let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map z
    (B.weight z : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table w))
      FieldPowers.factor (fun _ => 1) (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts =
      if (∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val) then
        (sites.map (N.read table a x)).prod else 0 := by
  intro B z counts
  rw [FieldPowers.cell_weight,siteObservations]
  have hp : ∀ r ∈ B.records, r.Valid B.boxes z := by simp [B,directory,Record.Valid]
  change (if (∀ r ∈ B.records, r.Valid B.boxes z) ∧ countsValid z B.reportedCounts _ then _ else 0) = _
  by_cases hc : ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  · have hv := (countsValid_iff N sites table w a x c).mpr hc
    rw [ite_eq_left ⟨hp,hv⟩, ite_eq_left hc, (idFacts _).1,(idFacts _).2]
    simp only [Bool.false_eq_true,ite_false,one_mul]
    unfold ids
    rw [List.map_map]
    congr 2
    funext s
    have hh := (Fintype.equivFin F (N.read table a x s)).isLt
    simp only [Function.comp_apply,FieldPowers.entry,scalar,B,directory,List.length_ofFn,hh,dite_true]
    apply (Fintype.equivFin F).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext rfl
  · have hv := (countsValid_iff N sites table w a x c).not.mpr hc
    rw [ite_eq_right (fun h => hv h.2), ite_eq_right hc]


end FieldDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteCellEvaluation.lean
section

/-! # Exact physical field factors on cells of the substituted input network

A fixed tuple of original cable and port bits determines one passing report per
cell, even when a selected entry vanishes. Summing over these reported words
recovers the complete local tensor product. Partitioning sites by their actual
cell labels gives the original network contraction after summing the shared wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Field F] [Fintype F]

/-- Signed sparse validation followed by deterministic finite-field output. -/
noncomputable def scan (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : N.Assignment) (x : Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : F :=
  let B := directory N sites table w
  let z := bank N a x (tail N w c)
  let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map z
  (B.weight z : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table w))
      FieldPowers.factor (fun _ => 1) (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- Sum over every possible report without changing the field weight or the
number of choices of the underlying cable assignment. -/
theorem sum_scan (sites : List N.Site) (table : N.Tables F) (w : ℕ) (fits : sites.length < 2^w)
    (a : N.Assignment) (x : Ports bits) :
    (∑ c, scan N sites table w a x c) = (sites.map (N.read table a x)).prod := by
  obtain ⟨chosen,ok,uniq⟩ := unique_claims N sites table w fits a x
  let good (c : Fin (Fintype.card F) → Fin w → Bool) := ∀ j,
    (ids N sites table a x).count j.val = ((VPVNP.RAMSerialization.wordBits w).symm (c j)).val
  have eqc c : good c ↔ c = chosen := ⟨fun h => uniq c ((countsValid_iff ..).mpr h),
    fun h => h ▸ (countsValid_iff ..).mp ok⟩
  have val c : scan N sites table w a x c = if c = chosen then (sites.map (N.read table a x)).prod else 0 := by
    have h := scan_claims N sites table w a x c
    change scan N sites table w a x c = if good c then _ else 0 at h
    simpa only [eqc] using h
  simp [val]

variable {Cell : Type} [Fintype Cell] (cell : N.Site → Cell)

/-- Choose an order on the sites actually assigned to this cell, as permitted
in the nonuniform literal description of the proposed network. -/
noncomputable def siteList (v : Cell) : List N.Site :=
  List.ofFn fun i : Fin (Fintype.card {s : N.Site // cell s = v}) =>
    ((Fintype.equivFin {s : N.Site // cell s = v}).symm i).val

omit [Fintype P] [Fintype F] [Fintype Cell] in
private theorem siteList_prod (table : N.Tables F) (a : N.Assignment) (x : Ports bits) (v : Cell) :
    ((siteList N cell v).map (N.read table a x)).prod = ∏ s : {s : N.Site // cell s = v}, N.read table a x s.val := by
  rw [siteList,List.map_ofFn,List.prod_ofFn]
  exact (Fintype.equivFin {s : N.Site // cell s = v}).symm.prod_comp (fun s => N.read table a x s.val)

omit [Fintype Cell] in
/-- Each cell has exactly one successful tuple at the logarithmic field width
chosen from the number of its actual sites. -/
theorem sum_scan_cell (table : N.Tables F) (a : N.Assignment) (x : Ports bits) (v : Cell) :
    let w := Nat.clog 2 ((siteList N cell v).length+1)
    (∑ c, scan N (siteList N cell v) table w a x c) = ∏ s : {s : N.Site // cell s = v}, N.read table a x s.val := by
  intro w
  exact (sum_scan N _ _ w (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) _ _).trans
    (siteList_prod N cell table a x v)

/-- The exact input bit-network tensor, as the product of physically checked
cell scalars summed over the independent original internal cable words. -/
theorem value_by_cells (table : N.Tables F) (x : Ports bits) :
    N.value table x = ∑ a : N.Assignment, ∏ v : Cell,
      let sites := siteList N cell v
      ∑ c, scan N sites table (Nat.clog 2 (sites.length+1)) a x c := by
  unfold Network.value
  apply Finset.sum_congr rfl
  intro a _
  rw [← Fintype.prod_fiberwise cell (N.read table a x)]
  exact Finset.prod_congr rfl fun v _ => (sum_scan_cell N cell table a x v).symm

end FieldDirectory

end BorderVNP
end Computability
end OAI

end
