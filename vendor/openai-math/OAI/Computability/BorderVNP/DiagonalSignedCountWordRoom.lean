-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.PackedBankProfiles
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
import OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.PackedCellAddressRead
import OAI.Computability.BorderVNP.PackedSewnRecordCost
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.PackedFinalTieTerminal
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.CellPacketEncodeRecord
import OAI.Computability.BorderVNP.PackedFrozenSeedRead
import OAI.Computability.BorderVNP.DiagonalRoutingHeaderOperands
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.PackedFrozenTapePreTransport

-- OAI/Computability/BorderVNP/PackedFinalReportFrame.lean
section

/-! # Computing the scalar packet addresses of the actual gadget count bits

A shared cell-address frame already produces the two end markers of interest.
The added gates retain the private-region end and add each fixed bit ordinal
to the total-region end. The output order is gadget-major and then bit-major.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords DiagonalTallyCellReports
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Per-cell private count and every scalar used by a gadget report word. -/
abbrev Pin (C g digits : ℕ) := Fin C ⊕ (Fin C × Fin g × Fin digits)

/-- Fixed gadget and bit ordinals encoded into the report portion of the template. -/
def countPins {C g digits : ℕ} (c : Fin C) : List (List (Pin C g digits)) :=
  List.ofFn fun i : Fin g => List.ofFn fun j : Fin digits => .inr (c,i,j)

variable {s m n C g digits w : ℕ}

private def marker (c : Fin C) (i : Fin 3) (j : Fin w) : Expr (View s m n C × Fin w) :=
  .input (.inr (.inr (i,c)),j)

private noncomputable def constant (v : ℕ) (j : Fin w) : Expr (View s m n C × Fin w) :=
  .const ((ParseBatchCounts.numberWords w).symm ⟨v % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j)

private noncomputable def emit (ij : Pin C g digits × Fin w) : Expr (View s m n C × Fin w) :=
  match ij.1 with
  | .inl c => marker c 1 ij.2
  | .inr (c,i,j) => addWord (marker c 2) (constant (i.val*digits+j.val)) ij.2

/-- A single Boolean step on the already shared owner/address outputs. -/
noncomputable def frame {σ : Type*} [Fintype σ] (base : Frame σ (View s m n C × Fin w)) :
    Frame σ (Pin C g digits × Fin w) := base.step emit

/-- The added gates are linear in the count-field list length and quadratic
in the arithmetic word width. The shared address program is charged once. -/
theorem frame_size {σ : Type*} [Fintype σ] (base : Frame σ (View s m n C × Fin w)) :
    (frame (g := g) (digits := digits) base).size ≤
      base.size + (C+C*g*digits)*w*(100*(w+1)) := by
  have h (ij : Pin C g digits × Fin w) : (emit (s := s) (m := m) (n := n) ij).size ≤ 100*(w+1) := by
    rcases ij with ⟨c|⟨c,i,j⟩,a⟩
    · change 1 ≤ _; omega
    · have t := sumWord_size_le false (marker (s := s) (m := m) (n := n) c 2) (constant (i.val*digits+j.val)) 1
        (fun _ => le_refl 1) (fun _ => le_refl 1) a
      exact t.trans (by omega)
  have bound := Frame.step_size_le base emit _ h
  simpa only [frame,Pin,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.mul_assoc] using bound

private theorem constant_value (x : View s m n C × Fin w → Bool) (v : ℕ) (hv : v < 2^w) :
    wordValue x (constant v) = v := by
  exact (ParseBatchCounts.value_encode (w := w) ⟨v % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt hv)

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
  (portID : P ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
  {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- The compiled private-count column is the actual number of guessed bits. -/
theorem private_value (c : Fin C) :
    value (fun j => (frame (g := g) (digits := digits) (CellAddressViews.frame F)).eval x (.inl c,j)) =
      guessedSize N cell c + siteSize N cell c aux := by
  simpa only [frame,Frame.step_eval,emit,marker,StatementCircuit.Expr.eval,ite_false,Nat.add_zero,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using
    marker_value N cell aux siteID edgeID portID F h fit c 1

/-- The compiled bit-address column selects the exact supplied count bit of
this gadget at this cell. -/
theorem address_value (c : Fin C) (i : Fin g) (j : Fin digits)
    (room : guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + i.val*digits+j.val < 2^w) :
    value (fun a => (frame (CellAddressViews.frame F)).eval x (.inr (c,i,j),a)) =
      guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + i.val*digits+j.val := by
  let z := (CellAddressViews.frame F).eval x
  have base : wordValue z (marker c 2) = guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
    simpa only [wordValue,marker,StatementCircuit.Expr.eval,ite_false,ite_true,
      show (2 : Fin 3) ≠ 0 by decide] using marker_value N cell aux siteID edgeID portID F h fit c 2
  have fixed := constant_value z (i.val*digits+j.val) (by omega)
  simp only [frame,Frame.step_eval,emit]
  change wordValue z (addWord (marker c 2) (constant (i.val*digits+j.val))) = _
  rw [addWord_value z _ _ (by rw [base,fixed]; omega),base,fixed]
  omega

/-- The nested lists of operands delivered by the actual shared word frame
are exactly the canonical report bank of the typed cell. -/
theorem countPins_value (c : Fin C)
    (room : guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + g*digits ≤ 2^w) :
    (countPins (g := g) (digits := digits) c).map (List.map fun key =>
        value fun j => (frame (CellAddressViews.frame F)).eval x (key,j)) =
      countFields (guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c) g digits := by
  simp only [countPins,countFields,List.map_ofFn,Function.comp_def]
  congr 1
  funext i
  congr 1
  funext j
  apply address_value N cell aux siteID edgeID portID F h fit
  have hcap := Nat.mul_le_mul_right digits (show i.val+1 ≤ g from i.isLt)
  rw [Nat.add_mul,Nat.one_mul] at hcap
  have hj := j.isLt
  omega

end Packing.FinalReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalReportTemplate.lean
section

/-! # Count and private-wire fields in the actual sorted public packet template -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
open DiagonalTallyCellReports Inherited
open scoped Classical

variable {s m n C g digits w : ℕ} {E I Orig : Type}

/-- Install the fixed operand list in the native emitter template. Existing
site records and one-copy box references retain their physical row ordering. -/
def Template.installReports (T : Template E I Orig s C) (g digits : ℕ) :
    Template (Pin C g digits ⊕ E) I Orig s C where
  boxes := T.boxes
  format := T.format
  privateWires c := .inl (.inl c)
  reports c := (countPins c).map (List.map Sum.inl)

variable {σ : Type*} [Fintype σ] [Fintype E]

/-- Shared gate list exposing the computed report operands and the other
upstream public fields on the emitter's combined input alphabet. -/
noncomputable def joinFields (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    Frame σ ((Pin C g digits ⊕ E) × Fin w) :=
  (Crossing.parallelFrame (frame base) rest).select (fun z => z.1.elim (fun p => .inl (p,z.2)) (fun e => .inr (e,z.2)))

theorem joinFields_size (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    (joinFields (g := g) (digits := digits) base rest).size ≤
      base.size+(C+C*g*digits)*w*(100*(w+1))+rest.size := by
  rw [joinFields,Frame.select_size,Crossing.parallelFrame_size]
  exact Nat.add_le_add_right (frame_size base) _

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)

/-- Passing from the physical finite cell IDs to their natural numerals
preserves all three measured bank widths. -/
theorem bank_sizes (c : Fin C) :
    guessedSize N (fun v => (cell v).val) c.val = guessedSize N cell c ∧
    siteSize N (fun v => (cell v).val) c.val (fun v => (state v).size) =
      siteSize N cell c (fun v => (state v).size) ∧
    suppliedSize N (fun v => (cell v).val) c.val = suppliedSize N cell c := by
  refine ⟨?_,?_,?_⟩
  · let a : N.InsideEdge (fun v => (cell v).val) c.val ≃ N.InsideEdge cell c :=
      Equiv.subtypeEquivRight fun i => by simp only [Fin.val_inj]
    unfold guessedSize
    convert! Fintype.sum_equiv a (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let a : {v : N.Site // (cell v).val = c.val} ≃ {v : N.Site // cell v=c} :=
      Equiv.subtypeEquivRight fun _ => Fin.val_inj
    unfold siteSize
    convert! Fintype.sum_equiv a (fun v => (state v.val).size) (fun v => (state v.val).size) (fun _ => rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let a : Boundary N (fun v => (cell v).val) c.val ≃ Boundary N cell c :=
      { toFun := fun e => ⟨⟨e.val.val,fun he => e.val.property (congrArg Fin.val he)⟩,
          e.property.imp (fun h => Fin.ext h) (fun h => Fin.ext h)⟩
        invFun := fun e => ⟨⟨e.val.val,fun he => e.val.property (Fin.ext he)⟩,
          e.property.imp (congrArg Fin.val) (congrArg Fin.val)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let b := Equiv.subtypeEquivRight (p := fun u => (cell (N.attach u)).val = c.val)
      (q := fun u => cell (N.attach u)=c) (fun _ => Fin.val_inj)
    unfold suppliedSize
    convert! Fintype.sum_equiv (Equiv.sumCongr a b) (suppliedWidth N (fun v => (cell v).val) c.val)
      (suppliedWidth N cell c) (fun i => by cases i <;> rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d k w σ) {x : σ → Bool}
  (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
  (T : Template E I Orig s C) (rest : Frame σ (E × Fin w)) (owner : Fin s → Fin C)
  (localWords : Fin s → I → ℕ) (anchor : Fin s → Fin s)

include h fit

/-- Evaluation and owner sorting deliver the actual private-bank end and the
complete list of gadget count addresses to the cell. The field words come from
the physical marker frame. -/
theorem emitted (c : Fin C)
    (room : guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c+g*digits ≤ 2^w) :
    let f := joinFields (g := g) (digits := digits) (CellAddressViews.frame F) rest
    let args := fun p => value fun j => f.eval x (p,j)
    let G := ((Template.installReports T g digits).directory owner args localWords).regroup anchor
    G.privateWires c = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  obtain ⟨hguess,hsite,hsupply⟩ := bank_sizes N cell state c
  have hp := private_value (g := g) (digits := digits) N cell (fun v => (state v).size) siteID edgeID portID F h fit c
  have hc := countPins_value N cell (fun v => (state v).size) siteID edgeID portID F h fit c room
  dsimp only [Directory.regroup,Template.directory,Template.installReports]
  simp only [joinFields,Frame.select_eval,Sum.elim_inl,Crossing.parallelFrame_eval_inl,
    Function.comp_def,List.map_ofFn,countPins] at hc ⊢
  simpa only [FinalCell.privateBits,FinalCell.countBase,hguess,hsite,hsupply] using And.intro hp hc

omit fit in
/-- The terminal tile load and the actual external report length give the
width conditions for every physical marker and for the selected count fields. -/
theorem emitted_of_load (c : Fin C) (M E₀ : ℕ)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (hexp : ∀ u : Fin C, Shortening.localRecords N true (fun v => (state v).staticNodes)
      (fun v => (state v).expandedLoad) (fun v => cell v=u) ≤ M)
    (hext : suppliedSize N cell c + g*digits ≤ E₀) (width : 3*M+E₀ < 2^w) :
    let f := joinFields (g := g) (digits := digits) (CellAddressViews.frame F) rest
    let args := fun p => value fun j => f.eval x (p,j)
    let G := ((Template.installReports T g digits).directory owner args localWords).regroup anchor
    G.privateWires c = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  have cap (u : Fin C) := (merged_bank_capacity N state cell u hin).trans (Nat.mul_le_mul_left 3 (hexp u))
  apply emitted N cell state siteID edgeID portID F h (fun u => (cap u).trans_lt (by omega)) T rest owner localWords anchor c
  have hprivate := (Nat.le_add_right _ (suppliedSize N cell c)).trans (cap c)
  omega

end Packing.FinalReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalTieNatural.lean
section

/-! # Finite cell keys and the physical addresses of final binding records

Passing to the natural numeral of a finite cell preserves the start of each guessed cable,
each site slab, each crossing endpoint and each attached external port. The comparison
is on the start itself, including the start of a word of width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses
open private endRow from OAI.Computability.BorderVNP.DiagonalPostInputMap
open private offset from OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
open scoped Classical

private theorem start_congr {A B : Type*} (i : Fintype A) (j : Fintype B) (f : A ≃ B)
    (a : A ↪ ℕ) (b : B ↪ ℕ) (u : A → ℕ) (v : B → ℕ)
    (rows : ∀ z, a z = b (f z)) (widths : ∀ z, u z = v (f z)) (z : A) :
    @CellSlabs.start _ i a u z = @CellSlabs.start _ j b v (f z) := by
  let _ := i
  let _ := j
  unfold CellSlabs.start
  apply Fintype.sum_equiv f
  intro t
  rw [rows t,rows z,widths t]

variable {D s m np C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (c : Fin C)
local notation3 "key" => fun v => (cell v).val

private def inside : N.InsideEdge key c.val ≃ N.InsideEdge cell c :=
  Equiv.subtypeEquivRight fun _ => by simp only [Fin.val_inj]

private def boundary : Boundary N key c.val ≃ Boundary N cell c where
  toFun e := ⟨⟨e.val.val,fun h => e.val.property (congrArg Fin.val h)⟩,
    e.property.imp (fun h => Fin.ext h) (fun h => Fin.ext h)⟩
  invFun e := ⟨⟨e.val.val,fun h => e.val.property (Fin.ext h)⟩,
    e.property.imp (congrArg Fin.val) (congrArg Fin.val)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def supplied : Supplied N key c.val ≃ Supplied N cell c :=
  Equiv.sumCongr (boundary N cell c) (Equiv.subtypeEquivRight fun _ => Fin.val_inj)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : N.Site → Site)
local notation3 "size" => fun u => (state u).size

omit [Fintype P] in
private theorem supplied_number (t : Supplied N key c.val) :
    suppliedRow N key c.val edgeID portID t = suppliedRow N cell c edgeID portID (supplied N cell c t) := by
  rcases t with e | p
  · have ends : endRow N key c.val edgeID e = endRow N cell c edgeID (boundary N cell c e) := by
      simp only [endRow,Function.Embedding.coeFn_mk,boundary,Equiv.coe_fn_mk,Fin.val_inj]
      by_cases h : cell (N.src e.val.val) = c <;> simp [h]
    exact congrArg (fun z : Fin m ⊕ Fin m => ((finSumFinEquiv (Sum.inl (finSumFinEquiv z) :
      Fin (m+m) ⊕ Fin np)) : ℕ)) ends
  · rfl

omit [Fintype P] in
private theorem supplied_start (i : Fintype (Supplied N key c.val)) (j : Fintype (Supplied N cell c))
    (t : Supplied N key c.val) :
    @CellSlabs.start _ i (suppliedRow N key c.val edgeID portID) (suppliedWidth N key c.val) t =
      @CellSlabs.start _ j (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (supplied N cell c t) :=
  @start_congr _ _ i j (supplied N cell c) _ _ _ _ (supplied_number N cell c edgeID portID)
    (fun z => by cases z <;> rfl) t

private theorem external : externalBase N key c.val size = externalBase N cell c size := by
  obtain ⟨g,s,_⟩ := FinalReports.bank_sizes N cell state c
  exact congrArg₂ Nat.add g s

private theorem site (v : {v : N.Site // cell v = c}) :
    siteBase N key c.val siteID size ⟨v.val,congrArg Fin.val v.property⟩ = siteBase N cell c siteID size v := by
  let eqv : {v : N.Site // (cell v).val = c.val} ≃ {v : N.Site // cell v = c} :=
    Equiv.subtypeEquivRight fun _ => Fin.val_inj
  apply congrArg₂ Nat.add (FinalReports.bank_sizes N cell state c).1
  apply @start_congr _ _ _ _ eqv <;> intro _ <;> rfl

private theorem wire (v : {v : N.Site // cell v = c}) (e : Incident N v.val) :
    wireBase N key c.val edgeID portID size ⟨v.val,congrArg Fin.val v.property⟩ e =
      wireBase N cell c edgeID portID size v e := by
  by_cases h : cell (N.src e.val) = cell (N.dst e.val)
  · simp only [wireBase,h,dite_true]
    apply @start_congr _ _ _ _ (inside N cell c) <;> intro _ <;> rfl
  · have hn : (cell (N.src e.val)).val ≠ (cell (N.dst e.val)).val := fun H => h (Fin.ext H)
    simp only [wireBase,h,hn,dite_false]
    apply congrArg₂ Nat.add (external N cell c state)
    apply supplied_start N cell c edgeID portID

private theorem port (v : {v : N.Site // cell v = c}) (p : Attached N v.val) :
    portBase N key c.val edgeID portID size ⟨v.val,congrArg Fin.val v.property⟩ p =
      portBase N cell c edgeID portID size v p := by
  apply congrArg₂ Nat.add (external N cell c state)
  apply supplied_start N cell c edgeID portID

/-- The natural-labelled private cell binding and the finite-labelled physical emitter have
the same entire record list, including empty incidences and both classes of cable endpoints. -/
theorem binding_nat (v : N.Site) :
    Placement.ties N key (cell v).val siteID edgeID portID state ⟨v,rfl⟩ =
      Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩ := by
  unfold Placement.ties
  apply List.map_congr_left
  intro r _
  have hs := site N cell (cell v) siteID state ⟨v,rfl⟩
  rcases r with e | p
  · have hw := wire N cell (cell v) edgeID portID state ⟨v,rfl⟩ e
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inl,hs,hw]
  · have hp := port N cell (cell v) edgeID portID state ⟨v,rfl⟩ p
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inr,hs,hp]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedEncodedCellSlabs.lean
section

/-! # Bit readout under the native encoding of a finite cell number

The private and supplied arrays are the same ordered lists at the native
cell numeral and at the true finite owner. In particular the site slab read
at its public sparse row contains the same bits in both descriptions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellSparse
open scoped Classical


variable {D ns C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (c : Fin C) (state : N.Site → Site)
variable (siteID : N.Site ↪ Fin ns)
local notation3 "key" => fun v => (cell v).val
local notation3 "size" => fun v => (state v).size
local notation3 "widths" => FinalReports.bank_sizes N cell state c

/-- The native list of private-wire bits, site staging and supplied bits is exactly
the finite owner's bank, in its original bit order. -/
theorem bank_nat (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c size) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) :
    bank N key c.val size (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1) (x ∘ Fin.cast widths.2.2) =
      bank N cell c size g a x := by
  have castWords {u v : ℕ} (h : u=v) (f : Fin v → Bool) : List.ofFn (f ∘ Fin.cast h)=List.ofFn f := by
    subst v
    rfl
  simp only [bank,castWords]

/-- The actual RAM read at a finite owner's sparse site rank agrees with the
read at its natural-number label, for the complete staged site word. -/
theorem siteWords_nat (a : Fin (siteSize N cell c size) → Bool) (v : {v : N.Site // cell v=c}) :
    siteWords N key c.val siteID size (a ∘ Fin.cast widths.2.1) ⟨v.val,congrArg Fin.val v.property⟩ =
      siteWords N cell c siteID size a v := by
  let g : Fin (guessedSize N cell c) → Bool := fun _ => false
  let x : Fin (suppliedSize N cell c) → Bool := fun _ => false
  let vv : {v : N.Site // key v=c.val} := ⟨v.val,congrArg Fin.val v.property⟩
  funext j
  have num := site_at N key c.val size siteID (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1)
    (x ∘ Fin.cast widths.2.2) vv j
  rw [bank_nat N cell c state g a x,site N cell c siteID state v] at num
  exact num.symm.trans (site_at N cell c size siteID g a x v j)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedEncodedCellIncidence.lean
section

/-! # The true finite owner's incoming wire and port bits at the native cell numeral -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellSparse
open scoped Classical


variable {D m np C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (c : Fin C) (state : N.Site → Site)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np)
local notation3 "key" => fun v => (cell v).val
local notation3 "size" => fun v => (state v).size
local notation3 "widths" => FinalReports.bank_sizes N cell state c

/-- Encoding the cell by its physical numeral preserves every incident cable
and argument port of its canonical incoming vector, including loops. -/
theorem canonical_nat (v : {v : N.Site // cell v=c}) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) :
    Placement.canonical N key c.val edgeID portID ⟨v.val,congrArg Fin.val v.property⟩
      (g ∘ Fin.cast widths.1) (x ∘ Fin.cast widths.2.2) =
      Placement.canonical N cell c edgeID portID v g x := by
  let a : Fin (siteSize N cell c size) → Bool := fun _ => false
  let vv : {v : N.Site // key v=c.val} := ⟨v.val,congrArg Fin.val v.property⟩
  apply congrArg₂ (inputWords N edgeID portID v.val)
  · funext e j
    have num := wire_at N key c.val edgeID portID size (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1)
      (x ∘ Fin.cast widths.2.2) vv e j
    rw [bank_nat N cell c state g a x,wire N cell c edgeID portID state v e] at num
    exact num.symm.trans (wire_at N cell c edgeID portID size g a x v e j)
  · funext p j
    have num := port_at N key c.val edgeID portID size (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1)
      (x ∘ Fin.cast widths.2.2) vv p j
    rw [bank_nat N cell c state g a x,port N cell c edgeID portID state v p] at num
    exact num.symm.trans (port_at N cell c edgeID portID size g a x v p j)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalReportSpare.lean
section

/-! # Real count fields and the skipped owner in the native history template

The physical address frame ranges over the real cells. The history sorter
also has one last, skipped owner for unused rows. That owner's private-size
word uses one shared false pin and its empty report list contributes one
encoded length word. Other public fields include the original slot offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports.Spare

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
  VPVNP.VerifierNetwork CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
  Inherited Inherited.FrozenTape CellSparse.Packet DiagonalTallyCellReports
open Diagonal.ExternalSew.FieldExport (constants constants_eval constants_size)
open private zero_value from OAI.Computability.BorderVNP.PackedBankProfiles
open scoped Classical

/-- Shared report pins, the spare's literal zero, and the independent public
fields used elsewhere by the chronological packet emitter. -/
abbrev Field (C g digits : ℕ) (E : Type) := Option (Pin C g digits) ⊕ E

variable {a s m n C g digits w : ℕ} {E I Orig : Type}

/-- Source of the true private-wire word for each owner of the history table. -/
def priv : Fin (C+1) → Field C g digits E :=
  Fin.lastCases (.inl none) (fun c => .inl (some (.inl c)))

/-- Real rows have the complete gadget-major field list. The skipped owner
has an empty report list, including when there are no real cells. -/
def reports : Fin (C+1) → List (List (Field C g digits E)) :=
  Fin.lastCases [] (fun c => (countPins c).map (List.map (fun p => .inl (some p))))

/-- Install the spare-aware public report metadata on the full history roster. -/
def install (T : Template E I Orig s (C+1)) (g digits : ℕ) : Template (Field C g digits E) I Orig s (C+1) where
  boxes := T.boxes
  format := T.format
  privateWires := priv
  reports := reports

/-- Select a report wire, the shared literal-zero wire, or an independent
public operand at its original bit position. -/
def fieldPin {σ : Type*} (live : (Pin C g digits ⊕ E) × Fin w → σ) (zero : σ) :
    Field C g digits E × Fin w → σ
  | (.inl none,_) => zero
  | (.inl (some p),j) => live (.inl p,j)
  | (.inr p,j) => live (.inr p,j)

variable {σ : Type*} [Fintype σ] [Fintype E]

/-- Actual word frame for all real cells, plus the single constant wire
used for every bit of the skipped cell's private size. -/
noncomputable def fields (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    Frame σ (Field C g digits E × Fin w) :=
  ((constants _).subst (joinFields base rest)).select (fieldPin Sum.inl (.inr false))

/-- The optional field costs at most two shared constant gates in addition
to the real physical address frame and the independent public operand frame. -/
theorem fields_size (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    (fields (g := g) (digits := digits) base rest).size ≤
      base.size+(C+C*g*digits)*w*(100*(w+1))+rest.size+2 := by
  rw [fields,Frame.select_size,Frame.subst_size]
  have h := joinFields_size (g := g) (digits := digits) base rest
  have hc := constants_size ((Pin C g digits ⊕ E) × Fin w)
  omega

/-- Evaluation exposes the same physical report and public operands for
every real cell, and a genuine false Boolean at the spare. -/
theorem fields_eval (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w))
    (x : σ → Bool) (p : Field C g digits E) (j : Fin w) :
    (fields base rest).eval x (p,j) =
      p.elim (fun o => o.elim false (fun r => (FinalReports.frame base).eval x (r,j))) (fun z => rest.eval x (z,j)) := by
  rcases p with (_|r) | z <;>
    simp [fields,fieldPin,Frame.select_eval,Frame.subst_eval,constants_eval,joinFields]

variable {cap d t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

omit [Fintype E] in
/-- Numeric directory fields at a real physical owner of the chronological
roster, after the stable site regrouping. -/
theorem directory_real (args : Field C g digits E → ℕ) (c : Fin C) :
    let D := History.directory S L boxes sh lh priv reports args x y cells off box
    D.privateWires c.castSucc = args (.inl (some (.inl c))) ∧
      D.reports c.castSucc = (countPins c).map (List.map (fun p => args (.inl (some p)))) := by
  simp only [History.directory,Directory.regroup,Template.directory,History.template,priv,reports,
    Fin.lastCases_castSucc,List.map_map,Function.comp_def,and_self]

omit [Fintype E] in
/-- The actual skipped directory entry reads the designated zero operand
and contains exactly the empty report list. -/
theorem directory_spare (args : Field C g digits E → ℕ) :
    let D := History.directory S L boxes sh lh priv reports args x y cells off box
    D.privateWires (Fin.last C) = args (.inl none) ∧ D.reports (Fin.last C) = [] := by
  simp only [History.directory,Directory.regroup,Template.directory,History.template,priv,reports,
    Fin.lastCases_last,List.map_nil,and_self]

omit [Fintype E] in
/-- Each real native packet has one count-list prefix and the fixed
row length and digit addresses of each gadget field. -/
theorem reportWordCount_real (c : Fin C) :
    (History.template S L boxes sh lh (priv (g := g) (digits := digits) (E := E)) reports).reportWordCount c.castSucc =
      1+g*(1+digits) := by
  change 1+((reports (g := g) (digits := digits) (E := E) c.castSucc).map (fun r => 1+r.length)).sum = _
  simp [reports,countPins,List.map_ofFn,Function.comp_def]

omit [Fintype E] in
/-- The skipped native packet still encodes the zero length of its empty
count-list directory. -/
theorem reportWordCount_spare :
    (History.template S L boxes sh lh (priv (C := C) (g := g) (digits := digits) (E := E)) reports).reportWordCount
      (Fin.last C) = 1 := by
  change 1+((reports (g := g) (digits := digits) (E := E) (Fin.last C)).map (fun r => 1+r.length)).sum = _
  simp [reports]

omit [Fintype E] in
/-- Total report words, with each actual row prefix, every real cell prefix,
and the one empty skipped-cell prefix. -/
theorem reportWords_sum :
    (∑ c : Fin (C+1), (1+((reports (g := g) (digits := digits) (E := E) c).map (fun r => 1+r.length)).sum)) =
      C*(1+g*(1+digits))+1 := by
  rw [Fin.sum_univ_castSucc]
  simp [reports,countPins,List.map_ofFn,Function.comp_def]

/-- Exact static source volume for the full native template, including the
extra operand and the skipped owner's one report word. -/
theorem sourceVolume_eq :
    History.sourceVolume S L boxes (reports (C := C) (g := g) (digits := digits) (E := E)) =
      1+a+C+S.rows.length+History.tagWords S+L.rows.length+History.tagWords L+
      (C+C*g*digits+1+Fintype.card E)+(∑ i, (boxes i).length)+
      (∑ i, (CellPacketGeometry.SiteWords.boxWords (boxes i)).length)+(C*(1+g*(1+digits))+1) := by
  rw [History.sourceVolume,reportWords_sum]
  simp only [Field,Pin,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  ring

variable {D d₀ k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)
  (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d₀ k w σ) (z : σ → Bool) (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F z)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w)
  (rest : Frame σ (E × Fin w))
local notation3 "args₀" => fun p => value fun j => (fields (g := g) (digits := digits) (CellAddressViews.frame F) rest).eval z (p,j)

include h fit in
/-- The real owners of the native history directory contain the physical
private-bit size and canonical report addresses computed from the terminal network. -/
theorem emitted_real (c : Fin C)
    (room : guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c + g*digits ≤ 2^w) :
    let G := History.directory S L boxes sh lh priv reports args₀ x y cells off box
    G.privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c.castSucc = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  obtain ⟨hp,hr⟩ := directory_real S L boxes sh lh x y cells off box args₀ c
  obtain ⟨h₁,h₂,h₃⟩ := bank_sizes N cell state c
  dsimp only
  rw [hp,hr]
  simp only [fields_eval,Sum.elim_inl,Option.elim_some,FinalCell.privateBits,FinalCell.countBase,h₁,h₂,h₃]
  exact ⟨private_value N cell _ siteID edgeID portID F h fit c,
    countPins_value N cell _ siteID edgeID portID F h fit c room⟩

include h in
/-- The measured terminal tile load and external report length supply
the required word capacity for a real owner. -/
theorem emitted_real_of_load (c : Fin C) (M E₀ : ℕ)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (hexp : ∀ u : Fin C, Shortening.localRecords N true (fun v => (state v).staticNodes)
      (fun v => (state v).expandedLoad) (fun v => cell v=u) ≤ M)
    (hext : suppliedSize N cell c + g*digits ≤ E₀) (width : 3*M+E₀ < 2^w) :
    let G := History.directory S L boxes sh lh priv reports args₀ x y cells off box
    G.privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c.castSucc = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  have cap (u : Fin C) := (merged_bank_capacity N state cell u hin).trans (Nat.mul_le_mul_left 3 (hexp u))
  apply emitted_real S L boxes sh lh x y cells off box N cell state siteID edgeID portID F z h
    (fun u => (cap u).trans_lt (by omega)) rest c
  have hp := (Nat.le_add_right _ (suppliedSize N cell c)).trans (cap c)
  omega

/-- The spare entry of this actual Boolean frame emits numerical zero even
at width zero and never emits a subtotal field. -/
theorem emitted_spare (base : Frame σ (View s m n C × Fin w)) (z : σ → Bool) :
    let args := fun p => value fun j => (fields (g := g) (digits := digits) base rest).eval z (p,j)
    let G := History.directory S L boxes sh lh priv reports args x y cells off box
    G.privateWires (Fin.last C) = 0 ∧ G.reports (Fin.last C) = [] := by
  intro args G
  obtain ⟨hp,hr⟩ := directory_spare S L boxes sh lh x y cells off box args
  refine ⟨hp.trans ?_,hr⟩
  simpa only [args,fields_eval,Sum.elim_inl,Option.elim_none] using zero_value w

end Packing.FinalReports.Spare

namespace CellPacketGeometry.History.Native

open Packing.FinalReports

/-- Route the single additional emitter operand to the already shared zero
pin of the native access frame. -/
def Access.withSpareReports {a d t k w C g digits : ℕ} {R B U V E σ : Type}
    (A : Access R B U V (Pin C g digits ⊕ E) σ a d t k w) :
    Access R B U V (Spare.Field C g digits E) σ a d t k w where
  history := A.history
  binding := A.binding
  table := A.table
  field := Spare.fieldPin A.field A.zero
  valid := A.valid
  zero := A.zero

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalTieBinding.lean
section

/-! # Absolute binding words consumed by the final sparse-cell template -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ) (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)
variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w)
    (inc : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

include rep fit inc one live used in
/-- The ordinary terminal-site codebook and its recovered work fields yield exactly
the natural-cell directory's binding rows for every real host. The records already
contain absolute cell-local starts, so their native fields are read with offset zero. -/
theorem terminal_bindings (ordinal : ∀ i, (F.sites i).val = i.val) :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have h := terminal_id_section F occupied portUsed N rows ports cell state x rep fit inc one live used ordinal
  exact ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked)
    (binding_nat N cell rows.site rows.edge ports state v).symm)⟩

include rep fit inc one live used in
/-- An arbitrary injective physical site codebook can also feed the same natural-cell
template. The public key translation restores the raw site ID before extraction. -/
theorem index_bindings (work : Fin s.sites → Fin w → σ)
    (workRead : ∀ v, value (x ∘ work (rows.site v)) = (state v).work) :
    (tieSchema s.edges np w).Section ((indexTape F work occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have h := indexTape_section F work occupied portUsed one N rows ports cell state rep fit inc workRead live used
  exact ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked)
    (binding_nat N cell rows.site rows.edge ports state v).symm)⟩

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryTables.lean
section

/-! # The terminal site table for the native history-operand lookup

A single batched read decodes the terminal raw owner pins. The same decoded bus
feeds a segmented box-prefix scan whose per-site widths come from the public box
schedule. One address-view frame provides the bit starts and remains available
in full to the other consumers of terminal geometry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.TerminalTable

open Crossing Packing CellAddressCircuit CellAddresses Inherited FrozenTape CellSparse CellSparse.Packet
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open OAI.Computability.BorderVNP.Packing.Inherited.FinalTies (site)

variable {a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

include F in
omit [Fintype σ] in
private theorem cellRoom : C ≤ 2^k := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective F.cells F.cells.injective

private def decoded (v : ℕ) : ℕ := ∑ c : Fin C, if (F.cells c).val=v then c.val else 0

omit [Fintype σ] in
private theorem decoded_at (c : Fin C) : decoded F (F.cells c).val = c.val := by
  classical
  simp [decoded,Fin.val_inj,F.cells.injective.eq_iff]

omit [Fintype σ] in
private theorem decoded_small (cpos : 0<C) (v : ℕ) : decoded F v < C := by
  by_cases valid : ∃ c, (F.cells c).val=v
  · obtain ⟨c,rfl⟩ := valid
    exact (decoded_at F c) ▸ c.isLt
  · have miss (c : Fin C) : (F.cells c).val≠v := fun h => valid ⟨c,h⟩
    simpa [decoded,miss] using cpos

/-- Finite cell of every raw padded site key. Missing cell codes decode to zero. -/
def cell (cpos : 0<C) (x : σ → Bool) (i : Fin a) : Fin C :=
  ⟨decoded F (value (x ∘ F.owner i)),decoded_small F cpos _⟩

/-- Decode all site rows by querying the public cell-code directory once. -/
noncomputable def owners : Frame σ (Fin a × Fin k) :=
  queries (layout (Fin C) (Fin a)) (fun c => fixed (F.cells c))
    (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j))

private theorem owner_value (cpos : 0<C) (x : σ → Bool) (i : Fin a) :
    value (fun j => (owners F).eval x (i,j)) = (cell F cpos x i).val := by
  have fits (v : ℕ) : decoded F v < 2^k := (decoded_small F cpos v).trans_le (cellRoom F)
  simpa only [owners,cell,decoded,wordValue,fixed,StatementCircuit.Expr.eval,value_encode,Fin.val_castLE,Function.comp_def]
    using queries_value (layout (Fin C) (Fin a)) (fun c => fixed (σ := σ) (F.cells c))
      (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j)) x
      (by intro v; simpa only [decoded,fixed_value,Fin.val_castLE] using fits v) i

private theorem owners_size : (owners F).size ≤ lookupCost C a k k := by
  have h := queries_size (layout (Fin C) (Fin a)) (fun c => fixed (σ := σ) (F.cells c))
    (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j)) 1 le_rfl
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [owners,lookupCost,Fintype.card_fin,Nat.mul_one] using h

private noncomputable def counts (boxes : Fin a → List (Source.Box Orig)) :
    Frame (Fin a × Fin k) (BankBoxOrdinal.Input a k w) :=
  (Frame.initial id).step fun ij => ij.2.elim (fun j => .input (ij.1,j))
    (fixed (Fin.ofNat (2^w) (boxes ij.1).length))

private theorem counts_size (boxes : Fin a → List (Source.Box Orig)) :
    (counts (k := k) (w := w) boxes).size ≤ a*(k+w) := by
  unfold counts
  apply (Frame.step_size_le _ _ 1 (fun ⟨i,j⟩ => by cases j <;> exact le_rfl)).trans
  simp [BankBoxOrdinal.Input]

private noncomputable def boxBank (boxes : Fin a → List (Source.Box Orig)) :
    Frame σ ((Fin a × Fin k) ⊕ (Fin a × Fin w)) :=
  (((BankBoxOrdinal.frame a k w).subst (counts boxes)).withInput).subst (owners F)

/-- Shared output bank for physical addresses, decoded owner keys and box ordinals. -/
abbrev Outputs (a m n C k w : ℕ) :=
  (CellAddressViews.View a m n C × Fin w) ⊕ ((Fin a × Fin k) ⊕ (Fin a × Fin w))

/-- Evaluate the actual address-view frame and the box-prefix frame from the same
terminal input. The address, port, and region views survive for downstream users. -/
noncomputable def bank (boxes : Fin a → List (Source.Box Orig)) :
    Frame σ (Outputs a m n C k w) := parallelFrame (CellAddressViews.frame F) (boxBank F boxes)

/-- Physical pin selection used as the table field of the history's native access. -/
def pin (i : Fin a) : Column k w → Outputs a m n C k w
  | .inl j => .inr (.inl (i,j))
  | .inr (false,j) => .inl (.inr (.inl i),j)
  | .inr (true,j) => .inr (.inr (i,j))

/-- Install the table-pin selection on the joint raw-plus-terminal frame used by
the native lookup. The immutable history, binding, scalar, and validity pins
are retained from the same upstream computation. -/
def access {R B U V E : Type} {h t : ℕ} (historical : Pins R B h → σ) (binding : Pins U V t → σ)
    (field : E × Fin w → σ) (valid zero : σ) :
    Access R B U V E (σ ⊕ Outputs a m n C k w) a h t k w where
  history z := .inl (historical z)
  binding z := .inl (binding z)
  table i z := .inr (pin i z)
  field z := .inl (field z)
  valid := .inl valid
  zero := .inl zero

variable (boxes : Fin a → List (Source.Box Orig))

/-- Reading the owner column identifies the actual real cell on every padded site ID. -/
theorem bank_cell (cpos : 0<C) (x : σ → Bool) (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inl j))) = (cell F cpos x i).val := by
  simpa only [bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inl]
    using owner_value F cpos x i

/-- Actual bit-start operand of any table row, including the zero-width padded rows. -/
noncomputable def bitStart (x : σ → Bool) (i : Fin a) :=
  value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl i),j))

/-- The bit-start pin reads the terminal physical address scan at its stable site ID. -/
theorem bank_bits (x : σ → Bool) (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inr (false,j)))) = bitStart F x i := by
  simp only [bank,pin,parallelFrame_eval_inl,bitStart]

/-- The merged box prefix of the actual static one-copy tables at the decoded cell keys. -/
def boxStart (cpos : 0<C) (x : σ → Bool) (i : Fin a) :=
  BankBoxOrdinal.base (fun j => (cell F cpos x j).val) (fun j => (boxes j).length) i

private theorem counts_values (cpos : 0<C) (x : σ → Bool)
    (room : ∀ c, (BankBoxOrdinal.table (fun j => (cell F cpos x j).val) boxes c).length < 2^w) :
    let z := (counts (w := w) boxes).eval ((owners F).eval x)
    (∀ i, BankBoxOrdinal.ownerWord z i = (cell F cpos x i).val) ∧
      ∀ i, BankBoxOrdinal.countWord (w := w) z i = (boxes i).length := by
  intro z
  constructor
  · intro i
    simpa only [z,counts,BankBoxOrdinal.ownerWord,Frame.step_eval,Sum.elim_inl,StatementCircuit.Expr.eval,
      Frame.initial_eval,id_eq] using owner_value F cpos x i
  · intro i
    have small := Finset.single_le_sum (s := Finset.univ)
      (f := fun u : Fin a => if (cell F cpos x u).val=(cell F cpos x i).val then (boxes u).length else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have fits := room (cell F cpos x i).val
    rw [BankBoxOrdinal.table_length] at fits
    have len : (boxes i).length < 2^w := (by simpa only [ite_true] using small : (boxes i).length ≤ _).trans_lt fits
    simp only [z,counts,BankBoxOrdinal.countWord,Frame.step_eval,Sum.elim_inr,fixed,StatementCircuit.Expr.eval,
      value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt len]

/-- The physical box-prefix scan gives every padded site its true merged base,
using the raw owner inputs and the once-serialized box counts. -/
theorem bank_boxes (cpos : 0<C) (x : σ → Bool)
    (room : ∀ c, (BankBoxOrdinal.table (fun j => (cell F cpos x j).val) boxes c).length < 2^w)
    (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inr (true,j)))) = boxStart F boxes cpos x i := by
  let z := (counts (w := w) boxes).eval ((owners F).eval x)
  obtain ⟨ho,hc⟩ := counts_values F boxes cpos x room
  have sums (c : ℕ) : (∑ u, if BankBoxOrdinal.ownerWord z u = c then BankBoxOrdinal.countWord z u else 0) < 2^w := by
    simpa only [z,ho,hc,BankBoxOrdinal.table_length] using room c
  have pre := BankBoxOrdinal.frame_value z sums i
  simpa only [bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inr,
    z,funext ho,funext hc,boxStart] using pre

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (actual : N.Site → Fin C) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (state : N.Site → Site) {x : σ → Bool}

omit [Fintype P] [Fintype σ] in
/-- On live sites, the raw physical representation identifies the decoded owner. -/
theorem cell_live (cpos : 0<C)
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (v : N.Site) : cell F cpos x (siteID v) = actual v := by
  apply Fin.ext
  change decoded F (value (x ∘ F.owner (siteID v))) = _
  rw [physical.owner,decoded_at]

/-- The final typed private-bank address at a live site, expressed using the
natural cell names of the history initializer. -/
theorem bitStart_live
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N actual c+siteSize N actual c (fun v => (state v).size)+suppliedSize N actual c < 2^w)
    (v : N.Site) : bitStart F x (siteID v) =
      siteBase N (fun z => (actual z).val) (actual v).val siteID (fun z => (state z).size) ⟨v,rfl⟩ := by
  exact (CellAddressViews.site_value N actual _ siteID edgeID portID F physical fit v).trans
    (site N actual (actual v) siteID state ⟨v,rfl⟩).symm

omit [Fintype P] [Fintype σ] in
/-- For any resolved site table (in particular the original-box roster), the
computed merged prefix equals the one used by the genuine network's final cell. -/
theorem boxStart_live (cpos : 0<C) (x : σ → Bool) (fs : Orig → List CellSparse.Factor)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (v : N.Site) :
    boxStart F boxes cpos x (siteID v) = FinalCell.firstBox siteID (fun j => (cell F cpos x j).val) state v := by
  have len (i : Fin a) := congrArg List.length (resolved i)
  simp only [List.length_map] at len
  simp only [boxStart,FinalCell.firstBox,funext len]

/-- The three columns of the real terminal site table on a represented physical
branch. Box room is measured in the true occupied network-site roster. -/
theorem bank_live (cpos : 0<C) (fs : Orig → List CellSparse.Factor)
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (fit : ∀ c, guessedSize N actual c+siteSize N actual c (fun v => (state v).size)+suppliedSize N actual c < 2^w)
    (boxFit : ∀ c, (BankBoxOrdinal.table (fun i => (cell F cpos x i).val)
      (FinalCell.slots siteID (fun v => (state v).boxes)) c).length < 2^w) (v : N.Site) :
    let read := (bank F boxes).eval x
    value (fun j => read (pin (siteID v) (.inl j))) = (actual v).val ∧
    value (fun j => read (pin (siteID v) (.inr (false,j)))) =
      siteBase N (fun z => (actual z).val) (actual v).val siteID (fun z => (state z).size) ⟨v,rfl⟩ ∧
    value (fun j => read (pin (siteID v) (.inr (true,j)))) =
      FinalCell.firstBox siteID (fun j => (cell F cpos x j).val) state v := by
  intro read
  refine ⟨(bank_cell F boxes cpos x _).trans (congrArg Fin.val (cell_live F N actual siteID edgeID portID state cpos physical v)),
    (bank_bits F boxes x _).trans (bitStart_live F N actual siteID edgeID portID state physical fit v),?_⟩
  let z := (counts (w := w) boxes).eval ((owners F).eval x)
  have len (i : Fin a) : (boxes i).length = (FinalCell.slots siteID (fun v => (state v).boxes) i).length := by
    simpa only [List.length_map] using congrArg List.length (resolved i)
  have room (c : ℕ) : (BankBoxOrdinal.table (fun i => (cell F cpos x i).val) boxes c).length < 2^w := by
    simpa only [BankBoxOrdinal.table_length,len] using boxFit c
  obtain ⟨ho,hc⟩ := counts_values F boxes cpos x room
  have scan := FinalCell.firstBox_frame siteID (fun i => (cell F cpos x i).val) state z ho
    (fun i => (hc i).trans (len i)) boxFit v
  simpa only [read,bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inr,z] using scan

/-- Gate count of the full physical table and its retained address views is
linear in the sewn site, edge, port, and cell rows times a cubic width factor. -/
theorem bank_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (bank F boxes).size ≤ 5500*R*(W+1)^3 := by
  have view := LayerRows.cellView_cubic F rows widths
  have addRows : C+a+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have sourceRows : a+1 ≤ R := by omega
  have wb := (Nat.clog_mono_right 2 (by omega : a ≤ R)).trans widths.2.2.2
  have wl := (Nat.clog_mono_right 2 (by omega : C+a ≤ R)).trans widths.2.2.2
  have own := (owners_size F).trans (lookupCost_cubic C a k k W wl widths.2.1 widths.2.1)
  have ownCap := own.trans (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 1000 addRows))
  have per : BankBoxOrdinal.laneCost (Nat.clog 2 a) k w ≤ 500*(W+1)^3 := by
    unfold BankBoxOrdinal.laneCost
    calc
      _ ≤ ((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+40*W+63)+W^2*(24*(W+W)+1) := by
        obtain ⟨_,hk,hw,_⟩ := widths; gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have boxCap := (BankBoxOrdinal.frame_size a k w).trans
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 sourceRows) per) 2)
  have kw : k+w ≤ 2*(W+1)^3 := by
    obtain ⟨_,hk,hw,_⟩ := widths
    nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have cb := (counts_size (k := k) (w := w) boxes).trans (Nat.mul_le_mul (by omega : a≤R) kw)
  have unit : 1 ≤ R*((W+1)^3) := Nat.mul_le_mul (by omega : 1 ≤ R) (Nat.one_le_pow 3 (W+1) (by omega))
  simp only [bank,parallelFrame_size,boxBank,Frame.subst_size,Frame.withInput_size]
  rw [show 2*R*(500*(W+1)^3) = 1000*(R*((W+1)^3)) by ring] at boxCap
  rw [show R*(2*(W+1)^3) = 2*(R*((W+1)^3)) by ring] at cb
  simp only [Nat.mul_assoc] at view ownCap ⊢
  omega

end CellPacketGeometry.History.Native.TerminalTable

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryBoxVolume.lean
section

/-! # Public volume of the actual selected terminal box directory

Known paid tables use a number of words bounded by the fixed paid identity.
An opaque original description occupies one descriptor and no public factor
words. Consequently the full static table is linear in padded site rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited FrozenTape CellSparse PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {start T : ℕ} (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

local notation "sites" => (SelectedSchedule.boundaryShape S start T)
local notation "boxes" => scheduledBoxes dir count number pos

/-- A padded original/public site carries at most one box descriptor. -/
theorem scheduledBoxes_count : (∑ i, (boxes i).length) ≤ (sites).sites := by
  have bound (i : Fin (sites).sites) : (boxes i).length ≤ 1 := by
    rcases scheduledBoxes_cases dir count number pos i with h | ⟨_,_,h⟩ | ⟨_,h⟩ <;> simp [h]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)

/-- The emitted public table words are bounded without charging any byte of
the separately received original factor descriptions. -/
theorem scheduledBoxes_words : (∑ i, (boxWords (boxes i)).length) ≤ BoxRoster.paidWordLimit e*(sites).sites := by
  have bound (i : Fin (sites).sites) : (boxWords (boxes i)).length ≤ BoxRoster.paidWordLimit e := by
    rcases scheduledBoxes_cases dir count number pos i with h | ⟨a,v,h⟩ | ⟨j,h⟩
    · rw [h]; exact Nat.zero_le _
    · rw [h]; exact BoxRoster.paidBoxWords_le e number a v
    · rw [h]; exact Nat.zero_le _
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)

variable {C g digits : ℕ} {R B U V : Type} (old : Schema R B) (last : Schema U V)

/-- Complete sparse source charge for the true frozen and final record tapes,
the opaque-pointer column and the signed report layout, including the spare. -/
theorem scheduledBoxes_sourceVolume :
    sourceVolume old last boxes (FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin dir.entries)) ≤
      (3+BoxRoster.paidWordLimit e)*(1+(sites).sites+C*(1+g*(1+digits))+
        old.rows.length+tagWords old+last.rows.length+tagWords last+dir.entries) := by
  rw [FinalReports.Spare.sourceVolume_eq,Fintype.card_fin]
  let mass := 1+(sites).sites+C*(1+g*(1+digits))+old.rows.length+tagWords old+last.rows.length+tagWords last+dir.entries
  have descriptors := scheduledBoxes_count dir count number pos
  have words := scheduledBoxes_words dir count number pos
  have layout : C*(1+g*(1+digits)) = C+C*g+C*g*digits := by ring
  have smaller : (sites).sites ≤ mass := by dsimp [mass]; omega
  have large := Nat.mul_le_mul_left (BoxRoster.paidWordLimit e) smaller
  change _ ≤ (3+BoxRoster.paidWordLimit e)*mass
  rw [Nat.add_mul]
  dsimp only [mass] at large ⊢
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalBoxWordFits.lean
section

/-! # Numerical literals of the signed processor's public terminal boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch Shortening Packing Packing.Inherited CellSparse
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellPacketGeometry CellPacketGeometry.SiteWords
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {start T : ℕ}
    (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

/-- All publicly emitted scalar words fit. The only field-dependent entries
are the actual numerical identifiers of paid factors. Opaque original boxes
contribute no public data. -/
theorem scheduledBoxes_literal_words {w : ℕ} (known : BoxRoster.paidWordLimit e < 2^w)
    (three : 3 < 2^w) (ids : ∀ t, number t < 2^w)
    (i : Fin (SelectedSchedule.boundaryShape S start T).sites) :
    ∀ n ∈ boxWords (scheduledBoxes dir count number pos i), n < 2^w := by
  apply known_words_fit _ (bound := 2^w-1) (by omega) three
  intro fs member
  rcases scheduledBoxes_cases dir count number pos i with hx | ⟨a,v,hx⟩ | ⟨j,hx⟩
  · simp [hx] at member
  · rw [hx,List.mem_singleton,Sum.inl.injEq] at member
    subst fs
    refine ⟨by simp; omega,?_⟩
    intro f hf
    rw [List.mem_singleton] at hf
    subst f
    have h := (Finset.le_sup (s := Finset.univ)
      (f := fun z : (e.net a).Site => (3+PaidBox.arity e a z+2^PaidBox.arity e a z)+1)
      (Finset.mem_univ v)).trans (Finset.le_sup (s := Finset.univ) (f := fun b : Fin e.count =>
        Finset.univ.sup fun z : (e.net b).Site => (3+PaidBox.arity e b z+2^PaidBox.arity e b z)+1)
        (Finset.mem_univ a))
    change 3+PaidBox.arity e a v+2^PaidBox.arity e a v+1 ≤ BoxRoster.paidWordLimit e at h
    let arity := PaidBox.arity e a v
    have hdim : arity ≤ 3+arity+2^arity+1 :=
      ((Nat.le_add_left arity 3).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    have hsize : 2^arity ≤ 3+arity+2^arity+1 := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    have limit : BoxRoster.paidWordLimit e ≤ 2^w-1 := by omega
    exact BankCharges.paid_factorFields e number a v _ ((hdim.trans h).trans limit) ((hsize.trans h).trans limit)
      (fun t => by have := ids t; omega)
  · simp [hx] at member

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalScheduledSourceRate.lean
section

/-! # Uniform signed packet volume on the calibrated processor grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.Normalized.EnrichedOuter Diagonal Diagonal.ExternalSew TeamScales Filter
open CellPacketGeometry.History
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)
local notation "q" => Fintype.card (Cube D)

/-- Sparse source words of the *actual* signed terminal including the live
site-sewing interval records, final absolute binding tape, scheduled one-copy
paid/original boxes, transmitted original pointer bank and the spare report
cell. The rectangle uses the genuine transmitted original count. -/
theorem eventually_scheduled_sourceVolume {a x : ℕ} (scale : EpochScales S a x) (holesCap g digitsCap digitsDegree : ℕ) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
        (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies holes : ℕ),
        holes≤holesCap*GridHosts.tileCount q depth → ∀ cells live : ℕ,
        let shape := boundaryShape S start T
        ∀ (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
          (positive : 0<shape.sites) (digits : ℕ), digits≤digitsCap*(logWidth r n)^digitsDegree →
          let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
          let G := epoch S start w base T
          let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
          let L := FinalTies.tieSchema (shape.edges+4*live) live w
          let boxes := scheduledBoxes dir count number positive
          let report := FinalReports.Spare.reports (C:=cells) (g:=g) (digits:=digits) (E:=Fin dir.entries)
          sourceVolume F L boxes report ≤ A*routingRows shape cells dir.entries live*(logWidth r n)^(max 2 digitsDegree) := by
  obtain ⟨A,roster⟩ := eventually_sewn_roster S scale holesCap
  refine ⟨(3+BoxRoster.paidWordLimit e)*(A+4+g*(1+digitsCap)),?_⟩
  filter_upwards [roster,eventually_ge_atTop 1] with n issued hn
  intro r hr start depth T w qe qa order position channels groups copies holes hholes cells live shape
    dir count number positive digits hd base G F L boxes report
  let R := routingRows shape cells dir.entries live
  let H := logWidth r n
  let d := max 2 digitsDegree
  let U := R*H^d
  have pins := issued r hr order position channels groups copies holes hholes cells dir.entries live
  change F.rows.length+tagWords F+L.rows.length+tagWords L ≤ A*R*H^2 at pins
  have hh : 1≤H := (GeometryAdviceRate.indexWidths hr hn).1
  have one : 1≤R := by unfold R routingRows; omega
  have sites : shape.sites≤R := by unfold R routingRows CellAddressCircuit.count; omega
  have cs : cells≤R := by unfold R routingRows CellAddressCircuit.count; omega
  have orig : dir.entries≤R := by unfold R routingRows; omega
  have large : R≤U := Nat.le_mul_of_pos_right _ (Nat.succ_le_of_lt (pow_pos hh _))
  have digitsPower : H^digitsDegree≤H^d := Nat.pow_le_pow_right hh (le_max_right ..)
  have schemaPower : H^2≤H^d := Nat.pow_le_pow_right hh (le_max_left ..)
  have cg : cells*g≤g*U := (Nat.mul_le_mul_right g (cs.trans large)).trans_eq (Nat.mul_comm ..)
  have cd : cells*g*digits ≤ g*digitsCap*U := by
    calc
      _ ≤ (R*g)*(digitsCap*H^digitsDegree) := Nat.mul_le_mul (Nat.mul_le_mul_right g cs) hd
      _ ≤ (R*g)*(digitsCap*H^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ digitsPower)
      _ = _ := by dsimp only [U]; ring
  have charge : 1+shape.sites+cells*(1+g*(1+digits))+F.rows.length+tagWords F+L.rows.length+tagWords L+dir.entries ≤
      (A+4+g*(1+digitsCap))*U := by
    have schema : F.rows.length+tagWords F+L.rows.length+tagWords L ≤ A*U :=
      pins.trans ((Nat.mul_le_mul_left _ schemaPower).trans_eq (by dsimp only [U]; ring))
    nlinarith only [one.trans large,sites.trans large,cs.trans large,orig.trans large,cg,cd,schema]
  exact (scheduledBoxes_sourceVolume (g:=g) (digits:=digits) (C:=cells) dir count number positive F L).trans
    ((Nat.mul_le_mul_left _ charge).trans_eq (by dsimp only [U,R,H,d]; ring))

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenSignedOperandRoom.lean
section

/-! # Room for the relocated operands and paid literals in the selected signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports.Spare

/-- The absent spare reports and every live count vector have their native
length words at the chosen report precision, even for zero precision. -/
theorem packet_lengths {C g digits w : ℕ} {E : Type} (gfits : g < 2^w) (dfits : digits < 2^w) :
    (∀ c, (reports (C:=C) (g:=g) (digits:=digits) (E:=E) c).length < 2^w) ∧
    ∀ c r, r ∈ reports (C:=C) (g:=g) (digits:=digits) (E:=E) c → r.length < 2^w := by
  constructor
  · intro c
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp [reports]
    · simpa [reports,countPins] using gfits
  · intro c
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp [reports]
    · rintro r hr
      simp only [reports,Fin.lastCases_castSucc,List.mem_map] at hr
      obtain ⟨xs,member,rfl⟩ := hr
      obtain ⟨_,rfl⟩ := List.mem_ofFn.mp member
      simpa only [List.length_map,List.length_ofFn] using dfits

end Packing.FinalReports.Spare

namespace Diagonal

open Filter Cover Crossing Epoch TeamScales Packing Inherited DeckGrid InheritedBank Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

private theorem relocated_room {n r sites mass birth coefficient : ℕ} (hn : 15 ≤ n) (hr : 1 ≤ r)
    (hs : sites ≤ r*n) (hm : mass ≤ n) (hb : birth ≤ n) (hc : coefficient ≤ n) :
    max (15*mass) sites + max (max birth (coefficient*(mass+1))) (max 1 (15*mass))+1 < 2^(60*logWidth r n) := by
  let h := 2^(logWidth r n)
  have two : 2*n*r ≤ h := by
    dsimp only [h]
    rw [public_logWidth]
    exact Nat.le_pow_clog (by decide) _
  have rn : r*n ≤ h := (show r*n≤2*n*r by nlinarith only).trans two
  have nh : n ≤ h := (Nat.le_mul_of_pos_left n hr).trans rn
  have hh : 2 ≤ h := by omega
  have H1 : 15*mass ≤ h*h := Nat.mul_le_mul (hn.trans nh) (hm.trans nh)
  have H2 : coefficient*(mass+1) ≤ h*h+h := (Nat.mul_le_mul (hc.trans nh) (Nat.add_le_add_right (hm.trans nh) 1)).trans_eq (Nat.mul_succ _ _)
  have H3 : h ≤ h*h := Nat.le_mul_of_pos_left h (by omega)
  have H4 : max (15*mass) sites ≤ h*h := max_le H1 (hs.trans (rn.trans H3))
  have H5 : max (max birth (coefficient*(mass+1))) (max 1 (15*mass)) ≤ h*h+h :=
    max_le (max_le ((hb.trans nh).trans (Nat.le_add_left _ _)) H2)
      (max_le (by omega) (H1.trans (Nat.le_add_right _ _)))
  have square : 2*h ≤ h*h := Nat.mul_le_mul_right h hh
  have cube : 2*(h*h) ≤ h*h*h := by calc
    _ ≤ h*(h*h) := Nat.mul_le_mul_right _ hh
    _ = _ := by ring
  have fourth : 2*(h*h*h) ≤ h^4 := by calc
    _ ≤ h*(h*h*h) := Nat.mul_le_mul_right _ hh
    _ = _ := by ring
  calc
    _ < h^4 := by omega
    _ = 2^(logWidth r n*4) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete rebased address plus scalar extent fits before a particular
history, word, or team is selected. The same estimate works for every larger
serialization word used by the hardware. -/
theorem JointSchedule.eventually_frozen_operand_room (b : JointSchedule s E deg Q A B j)
    (header : ℕ) (number : e.Entry → ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let T := epochs s.τ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := width n s.α
      let mass := S.publicProgramFactor^T*initialMass (D:=D) n r d copies header
      let grid := Fintype.card (Cube D)
      let birth := max 2 (max copies (seedBoxCapacity n r grid d (Fintype.card (Direction grid))))
      let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      ∀ w ≥ 60*logWidth r n,
        max (15*mass) (boundary S (d+1) T).sites + max (max birth (coeff*(mass+1))) (max 1 (15*mass))+1 < 2^w ∧
          BoxRoster.paidWordLimit e < 2^w ∧ 3 < 2^w ∧ ∀ t, number t < 2^w := by
  let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
  let table := Finset.univ.sup number
  filter_upwards [b.eventually_programSeedStorage header,eventually_boundaries S s,
    eventually_ge_atTop (15+coeff+BoxRoster.paidWordLimit e+table)] with n stored rectangles hn
  intro r T d copies mass grid birth cc w hw
  have hr : 1 ≤ r := stretch_one ..
  have h15 : 15 ≤ n := by omega
  have h1 : 1 ≤ n := by omega
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have hi : 1≤CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]; omega
  have hs : (boundary S (d+1) T).sites ≤ r*n := by
    rw [hd]
    exact (show _ ≤ (boundary S (CoverScale.initialDepth (Cube D) r n) T).volume
      (CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)) by unfold Shortening.PublicCapacity.Shape.volume; omega).trans
      ((rectangles r hr).1 T le_rfl)
  have small : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : 1≤(n:ℝ)) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have loaded : 7*mass ≤ TeamScales.width n (1/5) := stored.2.1
  have hm : mass ≤ n := (by omega : mass ≤ TeamScales.width n (1/5)).trans small
  have initial : birth ≤ initialMass (D:=D) n r d copies header := by
    apply le_trans _ (SeedPlan.seedScalar_le_mass (D:=D))
    exact max_le_max le_rfl (max_le_max le_rfl (le_max_left ..))
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have low : birth ≤ n := (initial.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos pos))).trans hm
  have coefficient : coeff ≤ n := by omega
  have raw := relocated_room h15 hr hs hm low coefficient
  have extend := Nat.pow_le_pow_right (by decide : 0<2) hw
  have one : n < 2^w := (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨raw.trans_le extend,(by omega),by omega,?_⟩
  intro t
  have bound : number t ≤ table := Finset.le_sup (s:=Finset.univ) (Finset.mem_univ t)
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedCountWordRoom.lean
section

/-! # The address of the last signed count in a compact cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Cover Crossing Epoch TeamScales Packing Inherited DeckGrid
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

private theorem four_mul_le_two_pow {k : ℕ} (hk : 4 ≤ k) : 4*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete cell stack followed by one full hardware word per fixed
gadget fits in the native count-marker address, for all larger word choices
on the same calibrated processor and all sufficiently large lengths. -/
theorem JointSchedule.eventually_signed_count_room (b : JointSchedule s E deg Q A B j) (header gadgets : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let L := S.publicProgramFactor^(epochs s.τ n)*initialMass (D:=D) n r d (width n s.α) header
      ∀ w ≥ 60*logWidth r n, 15*L + gadgets*w ≤ 2^w := by
  filter_upwards [b.eventually_programSeedStorage header,eventually_ge_atTop (gadgets+1)] with n storage hn
  intro r d L w hw
  have npos : 1≤n := by omega
  have small : width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast npos : 1≤(n:ℝ))
      (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have measured : 7*L ≤ width n (1/5:ℝ) := storage.2.1
  have cap : L≤n := by omega
  let h := logWidth r n
  have hr : 1 ≤ r := stretch_one ..
  have hpos : 1 ≤ h := (GeometryAdviceRate.indexWidths hr npos).1
  have dom : n ≤ 2^h := (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).le
  change 60*h ≤ w at hw
  have units := four_mul_le_two_pow (k:=w-h) (by omega)
  calc
    15*L+gadgets*w ≤ 15*2^h+2^h*w :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (cap.trans dom)) (Nat.mul_le_mul_right _ ((by omega : gadgets ≤ n).trans dom))
    _ = 2^h*(15+w) := by ring
    _ ≤ 2^h*2^(w-h) := Nat.mul_le_mul_left _ ((by omega : 15+w ≤ 4*(w-h)).trans units)
    _ = 2^w := by rw [←pow_add,show h+(w-h)=w by omega]

end Diagonal

end BorderVNP
end Computability
end OAI

end
