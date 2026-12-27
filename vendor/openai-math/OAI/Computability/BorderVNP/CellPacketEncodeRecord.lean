-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedBankEmitBound
import OAI.Computability.BorderVNP.CellPacketPhysical
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.BranchCurveComponentField
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.CellGeneratorDepth

-- OAI/Computability/BorderVNP/PackedBankPacketFields.lean
section

/-! # Raw field and stored factor bounds for the seed-site packets

The full private row-ID table is charged even for a term of multiplicity zero.
All words of the public packet, including length prefixes and arithmetic
intermediates, have a uniform bound obtained from the fixed arithmetic tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket Word Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Full static mass of the stored one-copy gadget matrix. -/
theorem paid_staticMass (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidBox.tableFactor e position a v).staticMass =
      (PaidBox.arity e a v + 1)*(2^(PaidBox.arity e a v) + 1) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Factor.staticMass,PaidBox.arity]

/-- The stored private directory mass at a paid site includes its one-copy
matrix once, for all multiplicities. -/
theorem paid_storedMass (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) (copies : ℕ) :
    Packet.storedMass (PaidBox.siteDirectory e position a v copies) =
      1 + (PaidBox.arity e a v + 1)*(2^(PaidBox.arity e a v) + 1) := by
  simp [PaidBox.siteDirectory,Packet.storedMass,paid_staticMass]

/-- Bounds all relative wire numbers, dimension prefixes, and actual gadget IDs
in the private one-copy table for this site. -/
theorem paid_factorFields (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)
    (U : ℕ) (hw : PaidBox.arity e a v ≤ U) (hr : 2^(PaidBox.arity e a v) ≤ U)
    (hid : ∀ t, position t ≤ U) : Packet.FactorFields (PaidBox.tableFactor e position a v) U := by
  simp only [Packet.FactorFields,Factor.FieldBound,Factor.TableBound,PaidBox.tableFactor,
    CellBox.factor,CellBox.rows,List.length_ofFn,List.forall_mem_ofFn_iff]
  exact ⟨⟨⟨hw,hr⟩,fun i => i.isLt.le.trans hw⟩,fun _ => hid _⟩

/-- Bounds on all serialized natural words imply the raw field conditions of a
sparse record, including histogram entries and all four box operands. -/
theorem recordFields_of_words (r : Record) (U : ℕ)
    (h : ∀ x ∈ Packet.record r, x ≤ U) : Packet.RecordFields r U := by
  cases r <;>
    simp [Packet.RecordFields,Record.GuardBound,CellSparse.Profile.PortBound,Packet.record,
      Packet.port,Packet.fieldList,Packet.vector,Packet.route] at h ⊢ <;> try tauto
  obtain ⟨_,hc,hb,hs,hl,hw,hh,h⟩ := h
  refine ⟨⟨hc,hw,hh,h _ (Or.inr (Or.inl rfl)),⟨hb,hs,hl⟩,fun r hr => ?_⟩,
    fun k hk => h _ (Or.inl hk)⟩
  repeat' apply And.intro
  all_goals apply h; exact Or.inr (Or.inr ⟨r,hr,by tauto⟩)

/-- Static upper coefficient for any nonnegative value computed by a word expression. -/
def coefficient {I : Type*} : WidthExpr I → ℕ
  | .field _ => 1
  | .const k => k
  | .binary _ a b => coefficient a + coefficient b

private theorem op_le (op : Op) (a b : ℕ) : op.apply a b ≤ a+b := by
  cases op <;> simp only [Op.apply] <;> omega

/-- Every intermediate arithmetic value is at most the sum of the scaled leaf bounds. -/
theorem eval_le {I : Type*} (f : WidthExpr I) (x : I → ℕ) {M : ℕ} (hx : ∀ i, x i ≤ M) :
    f.eval x ≤ coefficient f * (M+1) := by
  induction f with
  | field i => exact (hx i).trans (by simp [coefficient])
  | const k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | binary op a b ha hb =>
    rw [coefficient,Nat.add_mul]
    exact (op_le _ _ _).trans (Nat.add_le_add ha hb)

/-- The same static coefficient guarantees that every subexpression fits its installed word. -/
theorem fits_of_coefficient {I : Type*} (f : WidthExpr I) (x : I → ℕ) (w M : ℕ)
    (hx : ∀ i, x i ≤ M) (h : coefficient f * (M+1) < 2^w) : f.Fits w x := by
  induction f with
  | field i => exact ((eval_le (.field i) x hx).trans_lt h)
  | const k => exact ((eval_le (.const k) x hx).trans_lt h)
  | binary op a b ha hb =>
    have hsize := h
    rw [coefficient,Nat.add_mul] at hsize
    exact ⟨ha (by omega),hb (by omega),(eval_le (.binary op a b) x hx).trans_lt h⟩

private theorem entry_le_sum {α : Type*} (f : α → ℕ) (l : List α) (a : α) (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · exact (ih ha).trans (Nat.le_add_left _ _)

/-- Uniform coefficient for all arithmetic subexpressions of a frozen physical site tape. -/
noncomputable def wordCoefficient (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  ((tape (format e first v).2).map coefficient).sum

/-- Every serialized public record at the site satisfies the concrete raw-field bound,
including values affected by offsets, merged IDs and the physical bundle addresses. -/
theorem emitted_recordFields (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) (M : ℕ) (hx : ∀ i, x i ≤ M) (r : Record)
    (hr : r ∈ (format e first v).2.map (RecordCode.read x)) :
    Packet.RecordFields r (wordCoefficient e first v * (M+1)) := by
  apply recordFields_of_words
  intro k hk
  let rows := (format e first v).2
  have hm : k ∈ Packet.fieldList Packet.record (rows.map (RecordCode.read x)) :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,hk⟩)
  rw [← tape_eval] at hm
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
  exact (eval_le f x hx).trans (Nat.mul_le_mul_right _ (entry_le_sum coefficient (tape rows) f hf))

/-- The frozen frame can be used at this word width simultaneously on every output. -/
theorem emitted_fits (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) (w M : ℕ) (hx : ∀ i, x i ≤ M)
    (h : wordCoefficient e first v * (M+1) < 2^w) :
    ∀ f ∈ tape (format e first v).2, f.Fits w x := by
  intro f hf
  apply fits_of_coefficient f x w M hx
  exact (Nat.mul_le_mul_right _ (entry_le_sum coefficient _ f hf)).trans_lt h

/-- The contribution of a seed site to the full private metadata matrix mass. -/
noncomputable def stored : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨a,v⟩) => 1 + (PaidBox.arity e a v+1)*(2^(PaidBox.arity e a v)+1)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Sum of private matrix masses in any tile of the actual sewn output, charged
once per physical site and uniformly over all multiplicities. -/
theorem stored_tile_le (prior payload : (output e p bin perm positive first q).layout.Site → ℕ)
    (test : (output e p bin perm positive first q).layout.Site → Prop) :
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0)
      (fun z : Σ _ : A, TemplateSite e => stored e z.2)) test ≤
      (∑ v, stored e v) * localRecords (output e p bin perm positive first q).layout
        false prior payload test :=
  static_tile_le e p bin perm positive first q (stored e) false prior payload test

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankSiteProof.lean
section

/-! # Unique staging of the physical origin and terminal packets

The cell checker reads an arbitrary owning-cell assignment. The whole-cable
ties and padding records determine the auxiliary slab on every allocated bit.
The profile record on that slab then tests the actual selector and feeder data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open BankCircuit Crossing.Profile Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- Agreement with the padded physical assignment throughout the allocated slab. -/
def Stages (localBank : ℕ → Bool) (data : L.Data) : Prop :=
  ∀ k : Fin (Fintype.card R * L.stride), localBank k.val = paddedBank L data k.val

/-- All occupied lanes together with the suffix records specify exactly one slab. -/
theorem stages_iff (localBank : ℕ → Bool) (data : L.Data) (boxes : List (List Factor)) :
    Stages L localBank data ↔
      (∀ r, (padding L r).Valid boxes localBank) ∧
        ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), localBank ((L.port r).atBit i k) = data r i k := by
  constructor
  · intro h
    constructor
    · intro r
      rw [padding_valid]
      intro k hlo hk
      have hidx := (finProdFinEquiv (Fintype.equivFin R r, (⟨k,hk⟩ : Fin L.stride))).isLt
      have hbound : address L r k < Fintype.card R * L.stride := by
        simpa [address, Nat.mul_comm, Nat.add_comm] using hidx
      exact (h ⟨_,hbound⟩).trans ((padding_valid L r boxes _).mp (padded_valid L data boxes r) k hlo hk)
    · intro r i k
      exact (h ⟨_,L.atBit_lt r i k⟩).trans (padded_read L data r i k)
  · rintro ⟨hp,ha⟩ k
    exact padded_unique L data boxes localBank hp ha k.isLt

private theorem rows_iff {T : Type*} [Fintype T] (f : T → Record) (P : Record → Prop) :
    (∀ z ∈ allRows f, P z) ↔ ∀ t, P (f t) := by
  simp only [allRows,List.forall_mem_ofFn_iff]
  constructor
  · intro h t
    simpa using h (Fintype.equivFin T t)
  · exact fun h i => h _

variable {D A : ℕ} (b j : ℕ) (p : Fin A → ℕ) (x : SiteInput D A → ℕ)
variable (hx : localHeader x = headerWord b (fun i => i.elim j p))
variable (boxes : List (List Factor)) (bank : ℕ → Bool)

include hx in
/-- On any assignment of the owning cell, the emitted origin tape checks the
physical origin predicate and fixes every bit of its reserved slab. -/
theorem origin_accept_iff (first : Fin D × Bool) :
    let L := originLayout (Fin D × Bool) j A
    let phys := fun u => physicalPort b x (.inl u)
    let s := fun u => selector (A := A) (j := j) bank (phys u)
    (∀ z ∈ (origin (A := A) b first).map (RecordCode.read x), z.Valid boxes bank) ↔
      Stages L (fun t => bank (x none+t)) (fun u i k => bank ((phys u).atBit i k)) ∧ originTest first p s := by
  intro L phys s
  let g := fun t => bank (x none+t)
  let data : L.Data := fun u i k => bank ((phys u).atBit i k)
  have hbind (u : Fin D × Bool) : bind b x none (.inl u) = tie L (x none) phys u := by
    unfold bind
    rw [hx,origin_port]
    rfl
  have hports : (fun u => readPort b (headerWord b (fun i => i.elim j p)) (.inl u)) = L.port :=
    funext (origin_port b j p)
  rw [origin_read,List.forall_mem_append,List.forall_mem_map,rows_iff,hx]
  simp only [Record.valid_shift,hbind,tie_valid,originList,List.forall_mem_append,rows_iff,
    origin_padding,hports]
  change ((∀ z ∈ originRecords j p first L.port,z.Valid boxes g) ∧
    (∀ u, (padding L u).Valid boxes g)) ∧
    (∀ u (i : Fin (L.copies u)) (k : Fin (L.lanes u)), g ((L.port u).atBit i k) = data u i k) ↔ _
  rw [origin_records_iff,stages_iff L g data boxes]
  have hs (h : ∀ u (i : Fin (L.copies u)) (k : Fin (L.lanes u)), g ((L.port u).atBit i k) = data u i k) :
      (fun u => selector (A := A) (j := j) g (L.port u)) = s := by
    funext u i k
    exact congrArg finTwoEquiv.symm (h u i k)
  constructor
  · rintro ⟨⟨ht,hp⟩,ha⟩
    exact ⟨⟨hp,ha⟩,hs ha ▸ ht⟩
  · rintro ⟨⟨hp,ha⟩,ht⟩
    exact ⟨⟨(hs ha).symm ▸ ht,hp⟩,ha⟩


private abbrev TerminalRow (A : ℕ) := Unit ⊕ Unit ⊕ Fin A
private abbrev spoke {A : ℕ} : TerminalRow A := .inl ()
private abbrev input {A : ℕ} : TerminalRow A := .inr (.inl ())
private abbrev feeder {A : ℕ} (a : Fin A) : TerminalRow A := .inr (.inr a)

/-- Block coordinates of an original terminal bit agree with its consecutive linear address. -/
theorem input_address (i : Fin j) (k : Fin b) :
    let o := (terminalLayout j b p).port (.inr (.inl ()))
    o.atBit i k = o.atBit 0 (finProdFinEquiv (i,k)).val := by
  simp [BankLayout.port,Port.atBit,terminalLayout,Nat.mul_comm,Nat.add_comm,Nat.add_assoc]

private theorem terminal_reads (g : ℕ → Bool) (phys : TerminalRow A → Port) (orig : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let s := selector (A := A) (j := j) bank (phys spoke)
    let f := feeders (b := b) p bank (fun a => phys (feeder a))
    (∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)),
      g ((L.port r).atBit i k) = terminalData p s f orig r i k) ↔
      ((∀ (i : Fin j) (k : Fin (Nat.clog 2 A)), g ((L.port spoke).atBit i k) = bank ((phys spoke).atBit i k)) ∧
        ∀ a (i : Fin (p a)) (k : Fin b), g ((L.port (feeder a)).atBit i k) = bank ((phys (feeder a)).atBit i k)) ∧
      ∀ k : Fin (j*b), g ((L.port input).atBit 0 k.val) = orig k := by
  intro L s f
  constructor
  · intro h
    refine ⟨⟨fun i k => ?_,fun a i k => h (feeder a) i k⟩,fun z => ?_⟩
    · simpa [terminalData,spoke,s,selector] using h spoke i k
    · obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective z
      rw [← input_address b j p i k]
      exact h input i k
  · rintro ⟨⟨hs,hf⟩,ho⟩ (⟨⟩ | ⟨⟩ | a) i k
    · simpa [terminalData,s,selector] using hs i k
    · exact (congrArg g (input_address b j p i k)).trans (ho _)
    · exact hf a i k

include hx in
/-- The terminal's packet ties the selector and all feeder cables. Once its clipped
hook rows supply the gathered input, its checks fix the entire slab and test the
order-preserving physical feeder routing. -/
theorem terminal_accept_iff (hp : ∑ a, p a = j) (orig : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let phys := fun r => physicalPort b x (.inr r)
    let s := selector (A := A) (j := j) bank (phys (.inl ()))
    let f := feeders (b := b) p bank (fun a => phys (.inr (.inr a)))
    ((∀ z ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x), z.Valid boxes bank) ∧
      ∀ k : Fin (j*b), bank (((L.port (.inr (.inl ()))).shift (x none)).atBit 0 k.val) = orig k) ↔
      Stages L (fun t => bank (x none+t)) (terminalData p s f orig) ∧ terminalTest p s f orig := by
  intro L phys s f
  let g := fun t => bank (x none+t)
  let data := terminalData p s f orig
  have hbS : bind b x none (.inr spoke) = tie L (x none) phys spoke := by
    unfold bind
    rw [hx,terminal_port b j p hp]
    rfl
  have hbF (a : Fin A) : bind b x (some a) (.inr (feeder a)) = tie L (x none) phys (feeder a) := by
    unfold bind
    rw [hx,terminal_port b j p hp]
    rfl
  rw [terminal_read,List.forall_mem_append,List.forall_mem_map,hx]
  simp only [List.forall_mem_cons,List.forall_mem_ofFn_iff,Record.valid_shift,terminalList,rows_iff,
    terminal_port b j p hp,terminal_padding b j p hp,hbS,hbF,tie_valid,Port.atBit_shift]
  change (((profileValid g j (L.port spoke) (Nat.clog 2 A) (List.ofFn p)
      (routes A b (L.port input) (fun a => L.port (feeder a))) ∧
    (∀ r, (padding L r).Valid boxes g)) ∧
      (∀ (i : Fin j) (k : Fin (Nat.clog 2 A)), g ((L.port spoke).atBit i k) = bank ((phys spoke).atBit i k)) ∧
        ∀ a (i : Fin (p a)) (k : Fin b), g ((L.port (feeder a)).atBit i k) = bank ((phys (feeder a)).atBit i k)) ∧
    (∀ k : Fin (j*b), g ((L.port input).atBit 0 k.val) = orig k)) ↔ _
  rw [terminal_record_iff,stages_iff L g data boxes]
  have hparts := terminal_reads b j p bank g phys orig
  have replace (h : ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), g ((L.port r).atBit i k) = data r i k) :
      (terminalTest p (selector g (L.port spoke)) (feeders p g (fun a => L.port (feeder a)))
          (external (j := j) (b := b) g (L.port input))) ↔ terminalTest p s f orig := by
    have hs : selector (A := A) (j := j) g (L.port spoke) = s := by
      funext i k
      exact (congrArg finTwoEquiv.symm (h spoke i k)).trans (finTwoEquiv.symm_apply_apply _)
    have hf : feeders (b := b) p g (fun a => L.port (feeder a)) = f := by
      funext a i k
      exact h (feeder a) i k
    have ho : external (j := j) (b := b) g (L.port input) = orig := by
      apply blocks.injective
      funext i k
      rw [external,Equiv.apply_symm_apply]
      exact h input i k
    rw [hs,hf,ho]
  constructor
  · rintro ⟨⟨⟨ht,hp'⟩,hbind⟩,ho⟩
    have ha := hparts.mpr ⟨hbind,ho⟩
    exact ⟨⟨hp',ha⟩,(replace ha).mp ht⟩
  · rintro ⟨⟨hp',ha⟩,ht⟩
    have hh := hparts.mp ha
    exact ⟨⟨⟨(replace ha).mpr ht,hp'⟩,hh.1⟩,hh.2⟩

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankSiteHooks.lean
section

/-! # Physical site acceptance for an emitted seed and its clipped hooks

The seed compiler's actual origin packet and terminal packets read the public
site offsets and canonical cable starts. The terminal assignments may belong to
different cells. Each clipped wire supplies its own side of the gathered word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Crossing.Profile Crossing.Profile.Cell Shortening Shortening.SeedIntervals
open BankPacket BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (raw : Raw e → ℕ)

/-- The public operands of the seed's origin packet. -/
noncomputable def originWords : SiteInput D e.count → ℕ :=
  fun i => word e raw (pin e (.inl ()) i)

/-- The public operands of one actual terminal of the seed. -/
noncomputable def terminalWords (t : Fin D × Bool) : SiteInput D e.count → ℕ :=
  fun i => word e raw (pin e (.inr (.inl t)) i)

variable (first : Fin D × Bool)

/-- The returned origin records test the selector words at the physical bases
and fix all allocated bits behind the emitted origin offset. -/
theorem emitted_origin_accept (j : ℕ) (p : Fin e.count → ℕ)
    (hcount : ∀ i, raw (.inl i) = i.elim j p) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    let x := originWords e raw
    let L := originLayout (Fin D × Bool) j e.count
    let phys := fun u => physicalPort m x (.inl u)
    (∀ r ∈ emitted e first raw (.inl ()),r.Valid boxes bank) ↔
      Stages L (fun t => bank (x none+t)) (fun u i k => bank ((phys u).atBit i k)) ∧
        originTest first p (fun u => selector (j := j) bank (phys u)) := by
  apply origin_accept_iff
  change headerWord (D := D) m (fun i => raw (.inl i)) = _
  rw [funext hcount]

/-- The linear terminal destination addressed by all clipped hooks of this orientation. -/
noncomputable def gatheredPort (j : ℕ) (p : Fin e.count → ℕ) (t : Fin D × Bool) : Port :=
  ((terminalLayout j m p).port (.inr (.inl ()))).shift (terminalWords e raw t none)

variable [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S : Type} (bin : N.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool) (a : S)
variable (cuts : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))
variable (hooks : ∀ d, {z : N.Edge // bin z = some (perm d a)} → Bool → Port)
variable (boxes : Fin D × Bool → List (List Factor)) (bank : Fin D × Bool → ℕ → Bool)

/-- All emitted terminal packets and all clipped-hook rows accept exactly the
physical terminal predicates on the true gathered exterior words. Each accepted
assignment has the prescribed padded auxiliary bits at every terminal. -/
theorem emitted_terminals_hooks_accept (p : Fin e.count → ℕ)
    (hp : ∑ t, p t = blocks N bin perm m a)
    (hcount : ∀ i, raw (.inl i) = i.elim (blocks N bin perm m a) p)
    (hread : ∀ d z src k, let r := endpointRecord N bin perm m binName siteName positive a d z src
      bank (d,r.side) ((hooks d z src).atBit 0 k.val) = hookBit N bin perm m a cuts d z src k) :
    let j := blocks N bin perm m a
    let L := terminalLayout j m p
    let gathered := (bundle N bin perm m positive a).gather cuts
    ((∀ t r, r ∈ emitted e first raw (.inr (.inl t)) → r.Valid (boxes t) (bank t)) ∧
      ∀ d z src, let r := endpointRecord N bin perm m binName siteName positive a d z src
        (directHook r.wire (hooks d z src) (gatheredPort e raw j p (d,r.side))).Valid
          (boxes (d,r.side)) (bank (d,r.side))) ↔
    ∀ t, let x := terminalWords e raw t
      let phys := fun r => physicalPort m x (.inr r)
      let s := selector (A := e.count) (j := j) (bank t) (phys (.inl ()))
      let f := feeders (b := m) p (bank t) (fun a' => phys (.inr (.inr a')))
      Stages L (fun i => bank t (x none+i)) (terminalData p s f (gathered t)) ∧
        terminalTest p s f (gathered t) := by
  intro j L gathered
  rw [directHooksAt_iff N bin perm m binName siteName positive a cuts hooks
    (gatheredPort e raw j p) boxes bank hread]
  have hh (t : Fin D × Bool) :
      localHeader (terminalWords e raw t) = headerWord m (fun i => i.elim j p) := by
    change headerWord (D := D) m (fun i => raw (.inl i)) = _
    rw [funext hcount]
  have one (t : Fin D × Bool) := terminal_accept_iff m j p (terminalWords e raw t) (hh t)
    (boxes t) (bank t) hp (gathered t)
  constructor
  · rintro ⟨hrec,hhook⟩ t
    exact (one t).mp ⟨hrec t,hhook t⟩
  · intro h
    exact ⟨fun t => ((one t).mpr (h t)).1,fun t => ((one t).mpr (h t)).2⟩

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankProfileFactor.lean
section

/-! # The sewn physical factors at an origin and a terminal

Each seed reads selectors and feeders on its actual named bank cables.
Its input word is the true concatenation of its clipped hooks in the sewn
assignment. These observations identify the factors of the combining step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)
private noncomputable abbrev J := blocks p.layout bin perm m a
private noncomputable abbrev part := partition p.layout bin perm m
private noncomputable abbrev B := bundle p.layout bin perm m positive a
variable (y : (G e p bin perm positive first q).Assignment)

/-- The actual hook assignment at this seed, in the two-ended cut-port representation. -/
noncomputable def cuts := (part p bin perm (m := m)).inputs (fun z => y (.inl z)) a

/-- The physical selector blocks on a sewn spoke. -/
noncomputable def selectors (t : Fin D × Bool) :
    Fin (J p bin perm (m := m) a) → Fin (Nat.clog 2 e.count) → Fin 2 :=
  Profile.spokeBlocks (y (.inr (.inr ⟨a,.inl t⟩)))

/-- The compacted physical blocks on a feeder for one term at this terminal. -/
def feederBlocks (t : Fin D × Bool) (u : Fin e.count) : Fin ((q a).val u) → Fin m → Bool :=
  Profile.blocks (y (.inr (.inr ⟨a,.inr (.inl (u,t))⟩)))

private theorem parallel_read {D : ℕ} {P A : Type} {bits : P → ℕ} {R : Type*} [Fintype A]
    {N : Network D P bits} (t : AddressPartition N A)
    (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
    (T : ∀ a, (G a).Tables R)
    (z : (t.parallel G).Assignment) (h : Ports (N.cutWidths t.selected)) (a : A) (v : (G a).Site) :
    (t.parallel G).read (t.parallelTables G T) z h ⟨a,v⟩ =
      (G a).read (T a) (fun u => z ⟨a,u⟩) (t.inputs h a) v := by
  apply congrArg (T a v _)
  funext u
  rcases u with ⟨u | u, hu⟩ <;> rfl

private theorem seed_read (x : Ports bits) (v : TemplateSite e) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,v⟩) =
      (e.profile (J p bin perm (m := m) a) (q a).val).read
        (e.profileTables (J p bin perm (m := m) a) (q a).val first)
        (fun z => y (.inr (.inr ⟨a,z⟩))) ((B p bin perm (m := m) positive a).gather
          (cuts e p bin perm positive first q a y)) v := by
  let j := blocks p.layout bin perm m
  let t := partition p.layout bin perm m
  let bundles := bundle p.layout bin perm m positive
  let src := pieces (m := m) p bin perm
  let tables := seedTables e j (p := src) t bundles first q
  let H := seedNetwork e j (p := src) t bundles q
  let z : (t.parallel H).Assignment := fun u => y (.inr (.inr u))
  let h : Ports (src.layout.cutWidths t.selected) := fun u => y (.inl u)
  change (t.parallel H).read (t.parallelTables H tables) z h ⟨a,v⟩ = _
  trans (H a).read (tables a) (fun u => z ⟨a,u⟩) (t.inputs h a) v
  · exact parallel_read t H tables z h a v
  · rfl

/-- The actual sewn table at the origin is exactly its selector/histogram indicator. -/
theorem origin_factor (x : Ports bits) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,.inl ()⟩) =
      if Profile.originTest first (q a).val (selectors e p bin perm positive first q a y) then 1 else 0 := by
  rw [seed_read]
  rfl

/-- The physical terminal factor reads precisely the selector, compact feeder
blocks and gathered actual hook assignment of this terminal. -/
theorem terminal_factor (x : Ports bits) (t : Fin D × Bool) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,.inr (.inl t)⟩) =
      if Profile.terminalTest (q a).val (selectors e p bin perm positive first q a y t)
        (feederBlocks e p bin perm positive first q a y t)
        ((B p bin perm (m := m) positive a).gather (cuts e p bin perm positive first q a y) t) then 1 else 0 := by
  rw [seed_read]
  rfl

end Packing.BankSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPacketLocality.lean
section

/-! # Locality of the complete native profile packets

The origin and terminal acceptance proofs reduce the record list to its
allocated auxiliary slab and physical cable lanes. Consequently two bank
assignments that agree on precisely these addresses give the same verdict.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Crossing.Profile Crossing.Profile.Cell BankCircuit CellSparse
open scoped Classical

variable {D A : ℕ} (b j : ℕ) (p : Fin A → ℕ) (x : SiteInput D A → ℕ)
variable (hx : localHeader x = headerWord b (fun i => i.elim j p)) (boxes : List (List Factor)) (f g : ℕ → Bool)

private theorem stages_congr {R : Type*} [Fintype R] (L : BankLayout R) (data : L.Data)
    (off : ℕ) (h : ∀ k : Fin (Fintype.card R * L.stride), f (off+k.val) = g (off+k.val)) :
    Stages L (fun k => f (off+k)) data ↔ Stages L (fun k => g (off+k)) data :=
  forall_congr' fun k => by dsimp only; rw [h k]

include hx in
/-- All possible origin checks agree when the auxiliary slab and source spokes agree. -/
theorem origin_congr (first : Fin D × Bool)
    (slab : ∀ k : Fin (Fintype.card (Fin D × Bool)*(originLayout (Fin D × Bool) j A).stride),
      f (x none+k.val) = g (x none+k.val))
    (cables : ∀ t (i : Fin j) (k : Fin (Nat.clog 2 A)),
      f ((physicalPort b x (.inl t)).atBit i k) = g ((physicalPort b x (.inl t)).atBit i k)) :
    (∀ r ∈ (origin (A := A) b first).map (RecordCode.read x),r.Valid boxes f) ↔
      ∀ r ∈ (origin (A := A) b first).map (RecordCode.read x),r.Valid boxes g := by
  apply (origin_accept_iff b j p x hx boxes f first).trans
  apply Iff.trans _ (origin_accept_iff b j p x hx boxes g first).symm
  let L := originLayout (Fin D × Bool) j A
  let bits (bank : ℕ → Bool) : L.Data := fun t i k => bank ((physicalPort b x (.inl t)).atBit i k)
  let s (bank : ℕ → Bool) := fun t => selector (A := A) (j := j) bank (physicalPort b x (.inl t))
  have hbits : bits f = bits g := funext fun t => funext fun i => funext (cables t i)
  have hs : s f = s g := funext fun t => funext fun i => funext fun k => congrArg finTwoEquiv.symm (cables t i k)
  change Stages L _ (bits f) ∧ originTest first p (s f) ↔ Stages L _ (bits g) ∧ originTest first p (s g)
  rw [hbits,hs]
  exact and_congr_left' (stages_congr f g L (bits g) (x none) slab)

/-- A linear bit of the staged original terminal word is inside its allocated slab. -/
theorem inputBit_lt (k : Fin (j*b)) :
    let L := terminalLayout j b p
    (L.port (.inr (.inl ()))).atBit 0 k.val < Fintype.card (Unit ⊕ Unit ⊕ Fin A)*L.stride := by
  intro L
  obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [← input_address b j p i l]
  exact L.atBit_lt (.inr (.inl ())) i l

include hx in
/-- Terminal packet validity depends only on the allocated slab, the physical
selector and the compact feeders. Its staged input can be arbitrary. -/
theorem terminal_congr (hp : ∑ a,p a = j)
    (slab : ∀ k : Fin (Fintype.card (Unit ⊕ Unit ⊕ Fin A)*(terminalLayout j b p).stride),
      f (x none+k.val) = g (x none+k.val))
    (spoke : ∀ (i : Fin j) (k : Fin (Nat.clog 2 A)),
      f ((physicalPort b x (.inr (.inl ()))).atBit i k) = g ((physicalPort b x (.inr (.inl ()))).atBit i k))
    (feed : ∀ a (i : Fin (p a)) (k : Fin b), f ((physicalPort b x (.inr (.inr (.inr a)))).atBit i k) =
      g ((physicalPort b x (.inr (.inr (.inr a)))).atBit i k)) :
    (∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x),r.Valid boxes f) ↔
      ∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x),r.Valid boxes g := by
  let L := terminalLayout j b p
  let t := ((L.port (.inr (.inl ()))).shift (x none))
  let orig := fun k : Fin (j*b) => f (t.atBit 0 k)
  have hf (k : Fin (j*b)) : f (t.atBit 0 k) = orig k := rfl
  have hg (k : Fin (j*b)) : g (t.atBit 0 k) = orig k := by
    dsimp only [orig,t]
    rw [Port.atBit_shift]
    exact (slab ⟨_,inputBit_lt b j p k⟩).symm
  have htF := terminal_accept_iff b j p x hx boxes f hp orig
  have htG := terminal_accept_iff b j p x hx boxes g hp orig
  dsimp only at htF htG
  rw [and_iff_left hf] at htF
  rw [and_iff_left hg] at htG
  rw [htF,htG]
  let s (bank : ℕ → Bool) := selector (j := j) (A := A) bank (physicalPort b x (.inr (.inl ())))
  let y (bank : ℕ → Bool) := feeders (b := b) p bank (fun a => physicalPort b x (.inr (.inr (.inr a))))
  have hs : s f = s g := funext fun i => funext fun k => congrArg finTwoEquiv.symm (spoke i k)
  have hy : y f = y g := funext fun a => funext fun i => funext (feed a i)
  change Stages L _ (terminalData p (s f) (y f) orig) ∧ terminalTest p (s f) (y f) orig ↔
    Stages L _ (terminalData p (s g) (y g) orig) ∧ terminalTest p (s g) (y g) orig
  rw [hs,hy]
  exact and_congr_left' (stages_congr f g L _ (x none) slab)

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactWrite.lean
section

/-!
# Native compact descriptor writer

The counted loop packs the payload into consecutive little-endian words. One
final store supplies the zero terminator and padding, including the case where
the payload ends exactly on a word boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM Packing.Directory.ISA

variable {w src dst : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem setup_run (s : Bank w) (m : Memory w) (N : ℕ) (words : ℕ → ℕ)
    (hw : 0 < w) (width : readings s 2 = w) (source : readings s 3 = src)
    (length : readings s 4 = N) (destination : readings s 5 = dst) :
    BoundedRun pub macros setup s m setup.slots (fun z =>
      Ready w src N dst 0 z ∧ At w dst words (readings m) 0 z) := by
  have one : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.safeReadOnly, one]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor <;> constructor <;>
    simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, width, source, length, destination]
  · omega
  · funext a
    simp [image]

private theorem image_eq_putWords (m : Memory w) (xs : List (Word w)) (dst : ℕ) :
    image (fun i => (xs[i]?.getD 0).val) (readings m) dst xs.length =
      readings (putWords m dst xs) := by
  funext a
  by_cases ha : dst ≤ a ∧ a-dst < xs.length
  · let i : Fin xs.length := ⟨a-dst, ha.2⟩
    have eq : dst + i.val = a := Nat.add_sub_of_le ha.1
    have hv := putWords_read m dst xs i
    rw [eq] at hv
    simp [image, readings, ha, hv, i]
  · simp [image, ha, readings, putWords_outside m dst a xs (by omega)]

private theorem finish_run (xs : List Bool) (original : Memory w) (hw : 0 < w)
    (s : Bank w) (m : Memory w)
    (h : At w dst (targetWords w xs) (readings original) (2*xs.length) (.ofWords s m)) :
    BoundedRun pub macros (.store 7 9) s m 1
      (fun z => z.mem = readings (putWords original dst (CompactFrame.pack w xs)) ∧
        z.reg 7 = dst + (2*xs.length)/w) := by
  let j := 2*xs.length
  have full : targetWords w xs (j/w) % 2^(j%w) = targetWords w xs (j/w) :=
    CompactFrame.last_partial hw xs
  have len : j/w+1 = (CompactFrame.pack w xs).length := by
    rw [CompactFrame.length_pack, ← CompactFrame.wordCount, CompactFrame.wordCount_terminator hw]
  apply ((Code.store 7 9).runFixed pub macros s m trivial).mono le_rfl
  rintro _ rfl
  refine ⟨?_,h.address⟩
  change Function.update (NatState.ofWords s m).mem ((NatState.ofWords s m).reg 7)
    ((NatState.ofWords s m).reg 9) = _
  rw [h.memory, h.address, h.value, full, image_succ, len]
  exact image_eq_putWords ..

/-- Starting from the four caller registers, the complete physical program writes
the exact packed descriptor and preserves every other address. -/
theorem writer_run_cursor (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    BoundedRun pub macros writer s m (setup.slots + (step.slots+1)*xs.length + 2)
      (fun z => z.mem = readings (putWords m dst (CompactFrame.pack w xs)) ∧
        z.reg 7 = dst + (2*xs.length)/w) := by
  let I (i : ℕ) (z : NatState) :=
    Ready w src xs.length dst i z ∧ At w dst (targetWords w xs) (readings m) (2*i) z
  have start : BoundedRun pub macros setup s m setup.slots (I 0) := by
    simpa only [I, Nat.mul_zero] using
      setup_run (pub := pub) (macros := macros) s m xs.length (targetWords w xs) hw width base length destination
  have each (i : ℕ) (hi : i < xs.length) (u : Bank w) (mu : Memory w) (h : I i (.ofWords u mu)) :=
    step_run (pub := pub) (macros := macros) xs m hw hi source separate srcFit dstFit h.1 h.2
  have loop (u : Bank w) (mu : Memory w) (h : I 0 (.ofWords u mu)) :=
    run_counted_loop pub macros 6 4 step xs.length step.slots I
      (fun _ _ h => ⟨h.1.index,h.1.length⟩) each 0 (Nat.zero_le _) u mu h
  have run := start.seq fun u mu h => (loop u mu h).seq fun t mt ht =>
    finish_run xs m hw t mt ht.2
  exact run.mono (by rw [Nat.sub_zero, Nat.mul_comm xs.length]; omega) (fun _ h => h)

/-- The packed-word memory after running the complete physical writer. -/
theorem writer_run (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    BoundedRun pub macros writer s m (setup.slots + (step.slots+1)*xs.length + 2)
      (fun z => z.mem = readings (putWords m dst (CompactFrame.pack w xs))) := by
  exact (writer_run_cursor s m xs hw width base length destination source separate srcFit dstFit).mono le_rfl
    (fun _ h => h.1)

/-- The actual returned word memory is the chronological store of the packed array. -/
theorem writer_runs (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    ∃ es t, Runs pub macros writer s m es t (putWords m dst (CompactFrame.pack w xs)) ∧
      traceCost es ≤ setup.slots + (step.slots+1)*xs.length + 2 := by
  obtain ⟨es,t,mt,run,cost,mem⟩ :=
    writer_run (pub := pub) (macros := macros) s m xs hw width base length destination source separate srcFit dstFit
  have exactMemory : mt = putWords m dst (CompactFrame.pack w xs) :=
    funext fun i => Fin.ext (congrFun mem i)
  exact ⟨es,t,exactMemory ▸ run,cost⟩

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketEncodeModel.lean
section

/-! # Native encoding of the natural-word sparse directory

The source is a consecutive interval of machine words. Register 14 addresses the next
source word, 15 is its exclusive end, and 20 addresses the next output digit. The
generator reads a one record marker, zero-tagged little-endian digits, and a one
terminator per word. The optional enclosing word adds a zero tag to every emitted
packet bit. All loops and memory operations are physical team instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open RationalHitting.StackLanguage

/-- Sparse bitstream consumed by the generator's record scanner. -/
def packet (words : List ℕ) : List Bool := CellMacro.Generator.records (words.map Nat.bits)

/-- An enclosing self-delimiting field inserts a zero before every payload bit. -/
def tags (enclosed : Bool) (bs : List Bool) : List Bool :=
  if enclosed then pairWord bs else bs

@[simp] theorem tags_nil (enclosed : Bool) : tags enclosed [] = [] := by cases enclosed <;> rfl

@[simp] theorem tags_append (enclosed : Bool) (xs ys : List Bool) :
    tags enclosed (xs ++ ys) = tags enclosed xs ++ tags enclosed ys := by cases enclosed <;> simp [tags]

/-- The optional outer framing multiplies the number of scratch cells by at most two. -/
theorem tags_length (enclosed : Bool) (bs : List Bool) :
    (tags enclosed bs).length = (if enclosed then 2 else 1)*bs.length := by
  cases enclosed
  · simp [tags]
  · have h := codeWord_length bs
    rw [codeWord_pair, List.length_append] at h
    simp only [tags, ite_true]
    simpa using (by simp at h; omega : (pairWord bs).length = 2*bs.length)

/-- One complete sparse record consists of its iteration marker and framed scalar. -/
theorem packet_cons (a : ℕ) (rest : List ℕ) :
    packet (a::rest) = [true] ++ pairWord a.bits ++ [true] ++ packet rest := by
  simp [packet, CellMacro.Generator.records, codeWord_pair]

/-- Each scalar in a physical source occupies at most twice the machine width plus two bits. -/
theorem packet_length_le {w : ℕ} (xs : List ℕ) (h : ∀ a ∈ xs, a < 2^w) :
    (packet xs).length ≤ xs.length*(2*w+2) := by
  induction xs with
  | nil => simp [packet, CellMacro.Generator.records]
  | cons a xs ih =>
    have ha := Nat.size_le.mpr (h a List.mem_cons_self)
    rw [← Nat.size_eq_bits_len] at ha
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    change (true :: (codeWord a.bits ++ packet xs)).length ≤ _
    simp only [List.length_cons, List.length_append, codeWord_length]
    rw [Nat.add_mul, one_mul]
    omega

/-- Chronological stores of Boolean-valued machine words in shared memory. -/
def putDigits (m : ℕ → ℕ) (dst : ℕ) : List Bool → ℕ → ℕ
  | [] => m
  | b :: bs => putDigits (Function.update m dst b.toNat) (dst+1) bs

/-- Consecutive runs of the writer concatenate their bitstreams. -/
theorem putDigits_append (m : ℕ → ℕ) (dst : ℕ) (xs ys : List Bool) :
    putDigits m dst (xs++ys) = putDigits (putDigits m dst xs) (dst+xs.length) ys := by
  induction xs generalizing m dst with
  | nil => simp [putDigits]
  | cons b xs ih => simp only [List.cons_append, putDigits, List.length_cons, ih]; congr 1; omega

/-- The encoder preserves every address outside its output interval. -/
theorem putDigits_outside (m : ℕ → ℕ) (dst j : ℕ) (bs : List Bool)
    (outside : j < dst ∨ dst+bs.length ≤ j) : putDigits m dst bs j = m j := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at outside
    rw [putDigits, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ dst)]

/-- The output interval reads back the original Boolean digits in order. -/
theorem putDigits_read (m : ℕ → ℕ) (dst : ℕ) (bs : List Bool) (i : Fin bs.length) :
    putDigits m dst bs (dst+i) = bs[i].toNat := by
  induction bs generalizing m dst with
  | nil => exact i.elim0
  | cons b bs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.add_zero, putDigits]
      rw [putDigits_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
      rfl
    · simp only [Fin.val_succ, putDigits]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (Function.update m dst b.toNat) (dst+1) k

/-- The source, temporary quotient and remainder, and destination cursors are the only
registers changed after the constants have been initialized. -/
def Fixed (start finish : Reg → ℕ) : Prop :=
  ∀ j, j ≠ 14 → j ≠ 16 → j ≠ 17 → j ≠ 20 → finish j = start j

/-- Values of the three arithmetic constants used in the loop. -/
def Constants (r : Reg → ℕ) : Prop := r 0 = 0 ∧ r 1 = 1 ∧ r 18 = 2

/-- Protected constants survive one or more writer steps. -/
theorem Fixed.constants {r t : Reg → ℕ} (h : Fixed r t) (c : Constants r) : Constants t :=
  ⟨(h 0 (by decide) (by decide) (by decide) (by decide)).trans c.1,
    (h 1 (by decide) (by decide) (by decide) (by decide)).trans c.2.1,
    (h 18 (by decide) (by decide) (by decide) (by decide)).trans c.2.2⟩

/-- Register preservation across successive native code fragments. -/
theorem Fixed.trans {r t u : Reg → ℕ} (h : Fixed r t) (g : Fixed t u) : Fixed r u :=
  fun j a b c d => (g j a b c d).trans (h j a b c d)

/-- Emit one bit into the unpacked scratch interval, optionally prefixing a zero tag. -/
def emit (enclosed : Bool) (r : Reg) : Code :=
  let write (v : Reg) : Code := .seq (.store 20 v) (.binary .add 20 20 1)
  if enclosed then .seq (write 0) (write r) else write r

/-- One native binary division and two writes of a tagged little-endian digit. -/
def digit (enclosed : Bool) : Code := .seq (.block [.binary .mod 17 16 18, .binary .div 16 16 18])
  (.seq (emit enclosed 0) (emit enclosed 17))

/-- Consume one source word and surround its tagged digits with the generator's two markers. -/
def record (enclosed : Bool) : Code :=
  .seq (.block [.load 16 14, .binary .add 14 14 1]) (.seq (emit enclosed 1)
    (.seq (.whileLt 0 16 (digit enclosed)) (emit enclosed 1)))

/-- Stream the entire source interval using a fixed finite instruction sequence. -/
def encoder (enclosed : Bool) : Code := .whileLt 14 15 (record enclosed)

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketChunk.lean
section

/-!
# Public address descriptors for sparse private-cell packets

A public descriptor carries a source address and a length field. For public natural
words this is a word count. For a private site the length field is the fixed width of
the binary length header in the delivered opaque slice. Only the physical payload tells
the team how many private bits to copy. Copy multiplicities stay inside the private
packet's strided records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open CellPacketEncode

/-- One compact packet source and its mathematical interpretation. The public directory
contains `descriptor`, which omits the private body and its length. -/
inductive Chunk
  | words (base : ℕ) (xs : List ℕ)
  | box (base headerWidth : ℕ) (payload : List Bool)

/-- The sparse packet bits contributed by a single input range. -/
def Chunk.bits : Chunk → List Bool
  | .words _ xs => packet xs
  | .box _ _ bs => bs

/-- A fixed three-word public descriptor. Private payload size is read from the opaque
header at runtime. -/
def Chunk.descriptor : Chunk → List ℕ
  | .words a xs => [0,a,xs.length]
  | .box a h _ => [1,a,h]

/-- Actual source representation in shared memory, independently of any destination
or other packet fields. An opaque box begins with its little-endian length header. -/
def Chunk.Stored (mem : ℕ → ℕ) : Chunk → Prop
  | .words a xs => ∀ i : Fin xs.length, mem (a+i.val) = xs[i.val]
  | .box a h bs => bs.length < 2^h ∧
      (∀ i : Fin h, mem (a+i.val) = (bs.length.testBit i.val).toNat) ∧
      ∀ i : Fin bs.length, mem (a+h+i.val) = bs[i].toNat

/-- Exclusive end of all physically consumed input data for a chunk. -/
def Chunk.endSource : Chunk → ℕ
  | .words a xs => a+xs.length
  | .box a h bs => a+h+bs.length

/-- Charge in the sparse loop, depending on actual public word count and private bytes
but independent of every represented repetition count. -/
def Chunk.work (w : ℕ) : Chunk → ℕ
  | .words _ xs => 60*(xs.length+1)*(w+1)
  | .box _ h bs => 60*(h+bs.length+1)

/-- Words for the array scanned by the outer fixed program. -/
def descriptors (cs : List Chunk) : List ℕ := cs.flatMap Chunk.descriptor

/-- An array of descriptors has three words for each sparse chunk. -/
theorem descriptors_length (cs : List Chunk) : (descriptors cs).length = 3*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [descriptors, Chunk.descriptor] at ih ⊢ <;> omega

/-- A contiguous list of natural words at its actual shared-memory addresses. -/
def WordsAt (mem : ℕ → ℕ) (base : ℕ) (xs : List ℕ) : Prop :=
  ∀ i : Fin xs.length, mem (base+i.val) = xs[i.val]

/-- Reading the leading portion of a contiguous array of actual words. -/
theorem WordsAt.left {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ} (h : WordsAt mem a (xs++ys)) :
    WordsAt mem a xs := by
  intro i
  simpa only [List.getElem_append_left i.isLt] using h ⟨i.val,by simp; omega⟩

/-- The remaining words begin immediately after the leading portion. -/
theorem WordsAt.right {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ} (h : WordsAt mem a (xs++ys)) :
    WordsAt mem (a+xs.length) ys := by
  intro i
  simpa only [Nat.add_assoc, List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val),
    Nat.add_sub_cancel_left] using h ⟨xs.length+i.val, by simp⟩

/-- Writing scratch bits after a reserved source range leaves the entire chunk readable. -/
theorem Chunk.Stored.putDigits {m : ℕ → ℕ} {c : Chunk} (h : c.Stored m)
    {a : ℕ} (apart : c.endSource ≤ a) (bs : List Bool) : c.Stored (putDigits m a bs) := by
  cases c with
  | words x xs =>
    intro i
    rw [putDigits_outside _ _ _ _ (Or.inl (by change x+xs.length ≤ a at apart; have := i.isLt; omega))]
    exact h i
  | box x hd ys =>
    change x+hd+ys.length ≤ a at apart
    refine ⟨h.1, fun i => ?_, fun i => ?_⟩
    · rw [putDigits_outside _ _ _ _ (Or.inl (by have := i.isLt; omega))]
      exact h.2.1 i
    · rw [putDigits_outside _ _ _ _ (Or.inl (by have := i.isLt; omega))]
      exact h.2.2 i

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketLoad.lean
section

/-! # Native reading of a three-word sparse cell descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

/-- The table opcode distinguishing natural-word and opaque-site ranges. -/
def Chunk.kind : Chunk → ℕ | .words .. => 0 | .box .. => 1

/-- Physical base of this range in the team memory. -/
def Chunk.base : Chunk → ℕ | .words a _ | .box a _ _ => a

/-- The public count field denotes words or length-header bits. -/
def Chunk.count : Chunk → ℕ | .words _ xs => xs.length | .box _ h _ => h

/-- The scalar descriptor's exclusive input end is within the declared total input extent. -/
theorem Chunk.count_end_le (c : Chunk) : c.base+c.count ≤ c.endSource := by
  cases c <;> simp [Chunk.base, Chunk.count, Chunk.endSource]

/-- The packet loop retains the stop register, external input range, scratch and burst bases,
and the fixed arithmetic constants. Register 2 is the advancing directory cursor. -/
def Persistent (a b : Reg → ℕ) : Prop :=
  ∀ i : Reg, (i.val ≤ 9 ∧ i ≠ 2) ∨ i = 18 → b i = a i

theorem Persistent.trans {a b c : Reg → ℕ} (f : Persistent a b) (g : Persistent b c) :
    Persistent a c := fun i hi => (g i hi).trans (f i hi)

/-- The integer zero, one and two are invariant under a persistent-register update. -/
theorem Persistent.constants {a b : Reg → ℕ} (h : Persistent a b) (hc : Constants a) : Constants b :=
  ⟨(h 0 (by decide)).trans hc.1, (h 1 (by decide)).trans hc.2.1, (h 18 (by decide)).trans hc.2.2⟩

/-- The word and bit emitters retain all persistent packet controls. -/
theorem persistent_of_fixed {a b : Reg → ℕ} (h : Fixed a b) : Persistent a b := by
  intro i hi
  have small : i.val ≤ 9 ∨ i = 18 := hi.imp And.left id
  apply h <;> intro he <;> subst i <;> norm_num at small

/-- Read kind, source and length from consecutive table cells. The source end in register
15 is computed from the count; for a private box this is the end of the length header. -/
def loadChunk : Code := .block [
  .load 10 2, .binary .add 2 2 1, .load 14 2, .binary .add 2 2 1,
  .load 15 2, .binary .add 2 2 1, .binary .add 15 14 15]

/-- Execute the descriptor reads with the actual initialized shared memory and preserve
the packet writer's destination cursor. -/
theorem loadChunk_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (c : Chunk) (a : ℕ) (hs : readings s 2 = a)
    (const : Constants (readings s)) (row : WordsAt (readings m) a c.descriptor)
    (hdesc : a+3 < 2^w) (hsrc : c.endSource < 2^w) :
    BoundedRun pub macros loadChunk s m 7 (fun z =>
      Persistent (readings s) z.reg ∧ z.reg 2 = a+3 ∧ z.reg 10 = c.kind ∧
      z.reg 14 = c.base ∧ z.reg 15 = c.base+c.count ∧ z.reg 20 = readings s 20 ∧ z.mem = readings m) := by
  have len : c.descriptor.length = 3 := by cases c <;> rfl
  have h0 : readings m a = c.kind := by
    have h := row ⟨0,by omega⟩
    cases c <;> exact h
  have h1 : readings m (a+1) = c.base := by
    have h := row ⟨1,by omega⟩
    cases c <;> exact h
  have h2 : readings m (a+2) = c.count := by
    have h := row ⟨2,by omega⟩
    cases c <;> exact h
  have hsum := c.count_end_le.trans_lt hsrc
  have hsafe : loadChunk.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [loadChunk, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, addressOp, NatState.ofWords,
      hs, const.2.1, h1, h2]
    omega
  apply (loadChunk.runFixed pub macros s m hsafe).mono (by decide)
  rintro z rfl
  constructor
  · intro i hi
    have n2 : i ≠ 2 := by rcases hi with h | rfl; exact h.2; decide
    have n10 : i ≠ 10 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    have n14 : i ≠ 14 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    have n15 : i ≠ 15 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    simp [loadChunk, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords, n2, n10, n14, n15]
  · simp (config := {decide := true}) [loadChunk, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, hs, const.2.1, h0, h1, h2]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketEncodeDigit.lean
section

/-! # Physical execution of the sparse integer digit writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The digit writer changes only register 20 and fills consecutive scratch addresses. -/
structure Written (start : NatState) (bs : List Bool) (finish : NatState) : Prop where
  /-- Every other register is preserved. -/
  regs : ∀ j, j ≠ 20 → finish.reg j = start.reg j
  /-- Cursor immediately past the encoded digits. -/
  cursor : finish.reg 20 = start.reg 20 + bs.length
  /-- Chronological writes of the digits. -/
  mem : finish.mem = putDigits start.mem (start.reg 20) bs

/-- Consecutive digit writes preserve all other registers and concatenate their outputs. -/
theorem Written.append {s t z : NatState} {xs ys : List Bool}
    (a : Written s xs t) (b : Written t ys z) : Written s (xs++ys) z :=
  ⟨fun j hj => (b.regs j hj).trans (a.regs j hj),
    by rw [b.cursor,a.cursor,List.length_append,Nat.add_assoc],
    by rw [putDigits_append, ← a.mem, ← a.cursor, b.mem]⟩

private theorem single_run (s : Bank w) (m : Memory w) (r : Reg) (b : Bool)
    (value : readings s r = b.toNat) (one : readings s 1 = 1)
    (fit : readings s 20 + 1 < 2^w) :
    BoundedRun pub macros (emit false r) s m 2 (Written (.ofWords s m) [b]) := by
  let z := NatState.ofWords s m
  have safe : (emit false r).fixedSafe w (readings pub) z := by
    simpa [emit, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, addressOpFits, z, NatState.ofWords,
      one] using fit
  apply ((emit false r).runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j hj => ?_,?_,?_⟩ <;>
    simp_all [emit, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, putDigits]

/-- Each emitted logical digit has either one or two actual stores. -/
theorem emit_run (e : Bool) (s : Bank w) (m : Memory w) (r : Reg) (hr : r ≠ 20) (b : Bool)
    (value : readings s r = b.toNat) (c : Constants (readings s))
    (fit : readings s 20 + (tags e [b]).length < 2^w) :
    BoundedRun pub macros (emit e r) s m 4 (Written (.ofWords s m) (tags e [b])) := by
  cases e with
  | false =>
    exact (single_run s m r b value c.2.1 fit).mono (by decide) fun _ h => h
  | true =>
    change readings s 20 + 2 < 2^w at fit
    have first := single_run (pub := pub) (macros := macros) s m 0 false c.1 c.2.1 (by omega)
    apply first.seq (b := emit false r) (t := 2)
    intro t mt h
    have cursor : readings t 20 = readings s 20+1 := h.cursor
    have next := single_run (pub := pub) (macros := macros) t mt r b
      ((h.regs r hr).trans value) ((h.regs 1 (by decide)).trans c.2.1) (by omega)
    exact next.mono le_rfl fun _ h' => h.append h'

private theorem divide_run (s : Bank w) (m : Memory w) (a : ℕ) (hv : readings s 16 = a)
    (two : readings s 18 = 2) :
    BoundedRun pub macros (.block [.binary .mod 17 16 18, .binary .div 16 16 18]) s m 2
      (fun z => z.reg 16 = a/2 ∧ z.reg 17 = a.bodd.toNat ∧
        (∀ j, j ≠ 16 → j ≠ 17 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let block := Code.block [.binary .mod 17 16 18, .binary .div 16 16 18]
  have safe : block.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [block, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, NatState.ofWords, two]
  apply (block.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    NatState.ofWords, hv, two, Nat.mod_two_of_bodd]
  intro j h16 h17
  simp [h16,h17]

/-- One native division step emits a zero tag and the least significant bit. -/
theorem digit_run (e : Bool) (s : Bank w) (m : Memory w) (a : ℕ)
    (c : Constants (readings s)) (hv : readings s 16 = a)
    (fit : readings s 20 + (tags e [false,a.bodd]).length < 2^w) :
    BoundedRun pub macros (digit e) s m 10 (fun z =>
      z.reg 16 = a/2 ∧ (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (tags e [false,a.bodd]).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e [false,a.bodd])) := by
  rw [show [false,a.bodd] = [false] ++ [a.bodd] by rfl, tags_append, List.length_append] at fit
  apply (divide_run (pub := pub) (macros := macros) s m a hv c.2.2).seq (b := .seq (emit e 0) (emit e 17)) (t := 8)
  rintro t mt ⟨quotient,remainder,regs,mem⟩
  have ct : Constants (readings t) :=
    ⟨(regs 0 (by decide) (by decide)).trans c.1, (regs 1 (by decide) (by decide)).trans c.2.1,
      (regs 18 (by decide) (by decide)).trans c.2.2⟩
  have cursor : readings t 20 = readings s 20 := regs 20 (by decide) (by decide)
  apply (emit_run (pub := pub) (macros := macros) e t mt 0 (by decide) false ct.1 ct (by omega)).seq (b := emit e 17) (t := 4)
  intro u mu h
  have cu := Fixed.constants (fun j _ _ _ hj => h.regs j hj) ct
  have curu : readings u 20 = readings t 20 + (tags e [false]).length := h.cursor
  apply (emit_run (pub := pub) (macros := macros) e u mu 17 (by decide) a.bodd
    ((h.regs 17 (by decide)).trans remainder) cu (by omega)).mono le_rfl
  intro z g
  have total := h.append g
  rw [← tags_append] at total
  exact ⟨(total.regs 16 (by decide)).trans quotient,
    fun j ha hb hc => (total.regs j hc).trans (regs j ha hb),
    total.cursor.trans (congrArg (· + _) cursor),
    total.mem.trans (by change putDigits (readings mt) (readings t 20) _ = _; rw [cursor]; exact congrArg (fun f => putDigits f _ _) mem)⟩

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketEncodeInner.lean
section

/-! # Binary length and physical loop execution for one sparse integer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A false native loop guard accounts for exactly one tick and preserves the state. -/
theorem loop_done {x y : Reg} {body : Code} {s : Bank w} {m : Memory w} {P : NatState → Prop}
    (guard : ¬ s x < s y) (h : P (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m 1 P :=
  ⟨_,s,m,Runs.whileDone guard,le_rfl,h⟩

/-- A true guard adds one tick to the body and remaining loop execution. -/
theorem loop_step {x y : Reg} {body : Code} {s : Bank w} {m : Memory w} {d f : ℕ}
    {P Q : NatState → Prop} (guard : s x < s y) (first : BoundedRun pub macros body s m d P)
    (rest : ∀ t mt, P (.ofWords t mt) → BoundedRun pub macros (.whileLt x y body) t mt f Q) :
    BoundedRun pub macros (.whileLt x y body) s m (1+d+f) Q := by
  obtain ⟨es,t,mt,r,hr,h⟩ := first
  obtain ⟨fs,u,mu,g,hg,k⟩ := rest t mt h
  refine ⟨_,u,mu,Runs.whileStep guard r g,?_,k⟩
  change 1+traceCost (es++fs) ≤ _
  rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

/-- Execution of the inner loop consumes precisely the canonical little-endian binary
expansion. In particular zero emits no digits. -/
theorem inner_run (e : Bool) (a : ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (hv : readings s 16 = a)
    (fit : readings s 20 + (tags e (pairWord a.bits)).length < 2^w) :
    BoundedRun pub macros (.whileLt 0 16 (digit e)) s m (11*a.bits.length+1) (fun z =>
      (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (tags e (pairWord a.bits)).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e (pairWord a.bits))) := by
  induction a using Nat.binaryRec' generalizing s m with
  | zero =>
    simp only [Nat.zero_bits, List.length_nil, Nat.mul_zero, Nat.zero_add,
      pairWord_nil, tags_nil, Nat.add_zero, putDigits]
    exact loop_done (show ¬readings s 0 < readings s 16 by rw [c.1,hv]; omega)
      ⟨fun _ _ _ _ => rfl,rfl,rfl⟩
  | bit b a normal ih =>
    let first := tags e [false,b]
    let tail := tags e (pairWord a.bits)
    have bits := Nat.bits_append_bit a b normal
    have split : tags e (pairWord (Nat.bit b a).bits) = first++tail := by
      rw [bits, pairWord_cons, show false :: b :: pairWord a.bits = [false,b] ++ pairWord a.bits by rfl,
        tags_append]
    have pos : 0 < Nat.bit b a := by
      cases b <;> simp [Nat.bit_val] at normal ⊢; omega
    have guard : s 0 < s 16 := show readings s 0 < readings s 16 by rw [c.1,hv]; exact pos
    rw [split, List.length_append] at fit
    have d := digit_run (pub := pub) (macros := macros) e s m (Nat.bit b a) c hv
      (by rw [Nat.bodd_bit]; change readings s 20+first.length < 2^w; omega)
    rw [Nat.bodd_bit, Nat.bit_div_two] at d
    have tailRun (t : Bank w) (mt : Memory w) (hq : readings t 16 = a)
        (hr : ∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → readings t j = readings s j)
        (hc : readings t 20 = readings s 20+first.length)
        (hm : readings mt = putDigits (readings m) (readings s 20) first) :=
      ih t mt ((show Fixed (readings s) (readings t) from fun j _ => hr j).constants c) hq
        (by change readings t 20 + tail.length < 2^w; omega)
    apply (loop_step (f := 11*a.bits.length+1) guard d (Q := fun z =>
      (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (first++tail).length ∧
      z.mem = putDigits (readings m) (readings s 20) (first++tail)) ?_).mono
    · rw [bits,List.length_cons,Nat.mul_add]; omega
    · intro z h
      simpa only [split] using h
    · rintro t mt ⟨hq,hr,hc,hm⟩
      apply (tailRun t mt hq hr hc hm).mono le_rfl
      rintro z ⟨regs,cursor,mem⟩
      change readings t 20 = readings s 20+first.length at hc
      change readings mt = putDigits (readings m) (readings s 20) first at hm
      exact ⟨fun j a' b' c' => (regs j a' b' c').trans (hr j a' b' c'),
        by rw [cursor,hc,List.length_append,Nat.add_assoc],
        by rw [putDigits_append, ← hm, ← hc, mem]⟩

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketEncodeRecord.lean
section

/-! # One physical source load and one complete generator record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Observable effect of consuming a number of source words and emitting their digits. -/
structure Effect (start : NatState) (count : ℕ) (bits : List Bool) (finish : NatState) : Prop where
  /-- Scratch and cursor registers alone can change. -/
  fixed : Fixed start.reg finish.reg
  /-- Number of source words consumed. -/
  source : finish.reg 14 = start.reg 14 + count
  /-- Output cursor after the encoded digits. -/
  destination : finish.reg 20 = start.reg 20 + bits.length
  /-- Full output memory image. -/
  memory : finish.mem = putDigits start.mem (start.reg 20) bits

/-- Word consumption and digit writes compose in their chronological order. -/
theorem Effect.append {s t z : NatState} {a b : ℕ} {xs ys : List Bool}
    (f : Effect s a xs t) (g : Effect t b ys z) : Effect s (a+b) (xs++ys) z :=
  ⟨f.fixed.trans g.fixed, by rw [g.source,f.source,Nat.add_assoc],
    by rw [g.destination,f.destination,List.length_append,Nat.add_assoc],
    by rw [putDigits_append, ← f.memory, ← f.destination, g.memory]⟩

/-- Writing a bit does not consume a source word. -/
theorem Written.effect {s t : NatState} {xs : List Bool} (h : Written s xs t) : Effect s 0 xs t :=
  ⟨fun j _ _ _ d => h.regs j d, (h.regs 14 (by decide)).trans (Nat.add_zero _).symm,
    h.cursor,h.mem⟩

private theorem load_run (s : Bank w) (m : Memory w) (a : ℕ)
    (src : readings m (readings s 14) = a) (c : Constants (readings s))
    (fit : readings s 14 + 1 < 2^w) :
    BoundedRun pub macros (.block [.load 16 14, .binary .add 14 14 1]) s m 2
      (fun z => Effect (.ofWords s m) 1 [] z ∧ z.reg 16 = a) := by
  let block := Code.block [.load 16 14, .binary .add 14 14 1]
  have safe : block.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [block, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, NatState.ofWords, c.2.1, fit]
  apply (block.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor
    · intro j a' b' _ _
      simp [block, Code.block, Code.fixedEval, Code.evalNat, a',b']
    all_goals simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, putDigits,c.2.1]
  · simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords, src]

/-- Exact output of a single record, including its iteration marker and scalar terminator. -/
def recordBits (e : Bool) (a : ℕ) := tags e [true] ++ tags e (pairWord a.bits) ++ tags e [true]

/-- The list scanner concatenates precisely the chunks emitted by this loop. -/
theorem packet_chunk (e : Bool) (a : ℕ) (xs : List ℕ) :
    tags e (packet (a::xs)) = recordBits e a ++ tags e (packet xs) := by
  simp only [packet_cons, tags_append, recordBits]

/-- The complete word body, including its shared-memory source load, fits the linear bit budget. -/
theorem record_run (e : Bool) (s : Bank w) (m : Memory w) (a : ℕ)
    (src : readings m (readings s 14) = a) (c : Constants (readings s))
    (srcFit : readings s 14 + 1 < 2^w)
    (dstFit : readings s 20 + (recordBits e a).length < 2^w) :
    BoundedRun pub macros (record e) s m (11*a.bits.length+11)
      (Effect (.ofWords s m) 1 (recordBits e a)) := by
  let marker := tags e [true]
  let body := tags e (pairWord a.bits)
  let count := 11*a.bits.length+1
  change readings s 20 + ((marker ++ body) ++ marker).length < 2^w at dstFit
  simp only [List.length_append] at dstFit
  have load := load_run (pub := pub) (macros := macros) s m a src c srcFit
  have run := load.seq (b := .seq (emit e 1) (.seq (.whileLt 0 16 (digit e)) (emit e 1)))
    (t := 4+(count+4)) (Q := Effect (.ofWords s m) 1 (recordBits e a)) (by
      rintro t mt ⟨f,hv⟩
      have ct := f.fixed.constants c
      have cur : readings t 20 = readings s 20 := by simpa [NatState.ofWords] using f.destination
      apply (emit_run (pub := pub) (macros := macros) e t mt 1 (by decide) true ct.2.1 ct
        (by change readings t 20 + marker.length < 2^w; omega)).seq
        (b := .seq (.whileLt 0 16 (digit e)) (emit e 1)) (t := count+4)
      intro u mu head
      have cu := head.effect.fixed.constants ct
      have cur' : readings u 20 = readings t 20+marker.length := head.cursor
      apply (inner_run (pub := pub) (macros := macros) e a u mu cu ((head.regs 16 (by decide)).trans hv)
        (by change readings u 20+body.length < 2^w; omega)).seq (b := emit e 1) (t := 4)
      rintro v mv ⟨regs,cv,memory⟩
      have inner : Effect (.ofWords u mu) 0 body (.ofWords v mv) :=
        ⟨fun j _ => regs j, (regs 14 (by decide) (by decide) (by decide)).trans (Nat.add_zero _).symm,cv,memory⟩
      have c' := inner.fixed.constants cu
      change readings v 20 = readings u 20 + body.length at cv
      apply (emit_run (pub := pub) (macros := macros) e v mv 1 (by decide) true c'.2.1 c'
        (by change readings v 20 + marker.length < 2^w; omega)).mono le_rfl
      intro z final
      simpa only [List.nil_append, Nat.add_zero, recordBits] using
        (((f.append head.effect).append inner).append final.effect))
  exact run.mono (by dsimp [count]; omega) (fun _ h => h)

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end
