-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBankBoxOrdinal
import OAI.Computability.BorderVNP.PackedBankEmitBound
import OAI.Computability.BorderVNP.CellPacketSourceSize
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.CellPacketEncodeRecord
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.PackedBankInheritedRead
import OAI.Computability.BorderVNP.ShortenDenseFitted
import OAI.Computability.BorderVNP.ShortenPublicEndpointIndex
import OAI.Computability.BorderVNP.ShortenPublicEndpointDense
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.ShortenStaticOldRows
import OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
import OAI.Computability.BorderVNP.ShortenPublicRelative

-- OAI/Computability/BorderVNP/PackedBankBoxDirectory.lean
section

/-! # Box ordinals in the transmitted sparse cell packet

The chunk schedule mixes opaque original-site strings with fixed paid-term
factors. The public stable count scan indexes this mixed list. Resolving the
private strings and then traversing the actual directory selects the factors
specified by the corresponding paid tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open CellSparse CellSparse.Packet.Source ParseBatchSort Crossing
open scoped Classical

variable {Site : Type} {s k w : ℕ}
variable (x : Input s k w → Bool) (owner : Fin s → ℕ) (boxes : Fin s → List (Box Site))
variable (ho : ∀ i, ownerWord x i = owner i) (hc : ∀ i, countWord x i = (boxes i).length)
variable (room : ∀ c, (table owner boxes c).length < 2^w)

/-- Physical box entries in the order read by the chunk encoder's directory. -/
def resolved (fs : Site → List Factor) (c : ℕ) : List (List Factor) :=
  (table owner boxes c).map (factors fs)

/-- The complete bit packet assembled from these merged boxes is the encoding
of the directory indexed by the public scan. -/
theorem packet_bits (fs : Site → List Factor) (c : ℕ) (slot : Site → ℕ)
    (header wires : ℕ) (rows : List Record) (reports : List (List ℕ)) (start : ℕ) :
    (chunks slot header fs start (plan wires (table owner boxes c) rows reports)).flatMap
      RoutingISA.CellPacket.Chunk.bits =
      CellSparse.Packet.bits ⟨resolved owner boxes fs c,rows,reports⟩ wires :=
  CellSparse.Packet.Source.packet_bits _ _ _ _ _ _ _ _

include ho hc room in
/-- The stable public ordinal resolves the genuine one-copy factors, including
for an inherited box whose bits arrived in a private site string. -/
theorem resolved_getD (fs : Site → List Factor) (r : Fin s) (j : Fin (boxes r).length) :
    (resolved owner boxes fs (owner r)).getD
      (value (fun b => (frame s k w).eval x (r,b)) + j.val) [] =
      factors fs ((boxes r).get j) := by
  have h := frame_getD x owner boxes ho hc room r j (Sum.inl [] : Box Site)
  exact (List.getD_map (table owner boxes (owner r)) (.inl []) (factors fs)).trans (congrArg (factors fs) h)

variable {D m : ℕ} {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

include ho hc room in
/-- The emitted public box ID and the mixed directory discharge the lookup
in the paid site's actual occurrence traversal. -/
theorem paid_observations (fs : Site → List Factor) (r : Fin s)
    (atSite : boxes r = [.inl [PaidBox.tableFactor e position a v]]) (copies off : ℕ)
    (physical : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)) → ℕ) (bank : ℕ → Bool) :
    let id := value (fun b => (frame s k w).eval x (r,b))
    let merged := resolved owner boxes fs (owner r)
    let dir := PaidBinding.fragment (PaidBox.widths (e.net a) v) copies off id physical merged
    (∀ rec ∈ dir.records, rec.Valid merged bank) →
      dir.observations bank =
        some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt copies e a v physical bank i)))) := by
  intro id merged dir valid
  let j : Fin (boxes r).length := ⟨0,by simp [atSite]⟩
  have hread := resolved_getD x owner boxes ho hc room fs r j
  have hj : (boxes r).get j = .inl [PaidBox.tableFactor e position a v] := by
    change (boxes r)[0]'j.isLt = _
    simp only [atSite,List.getElem_cons_zero]
  have hbox : merged.getD id [] = [PaidBox.tableFactor e position a v] := by
    simpa only [j,Nat.add_zero,hj,factors,Sum.elim_inl,id_eq,merged,id] using hread
  exact PaidBinding.observations copies off id e position a v physical merged bank hbox valid

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankMergeCharges.lean
section

/-! # Static and expanded charges for the merged crossing-bank directory

The new site fragments share the cell's final table order. Their public guard
counts depend only on the fixed profile and gadget shapes. A paid site has
one resolved box block whose factor is visited once for every paid copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open CellSparse BankPacket Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical
open private ordered zero ties from OAI.Computability.BorderVNP.PackedBankProfileWidths
open private tie from OAI.Computability.BorderVNP.PackedBankEmitBound

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Exact static guard charge of a site's frozen record tape. -/
noncomputable def guardNodes (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  Directory.recordNodes ((format e first v).2.map (RecordCode.read (fun _ => 0)))

/-- All operands that vary with the history or the relocation leave the public
guard size fixed, including the profile's selector width. -/
theorem emitted_recordNodes (first : Fin D × Bool) (v : TemplateSite e) (x : (format e first v).1 → ℕ) :
    Directory.recordNodes ((format e first v).2.map (RecordCode.read x)) = guardNodes e first v := by
  rcases v with _ | _ | ⟨i,v⟩ <;>
    simp [guardNodes,Directory.recordNodes,format,origin,terminal,Paid.rows,ordered,zero,ties,tie,
      Record.guardMassBound,RecordCode.read,Word.WidthExpr.eval,List.map_ofFn,Function.comp_def]

/-- Exact charge for the one-copy table entry stored at each seed site. -/
theorem emitted_tableNodes (position : e.Entry → ℕ) (v : TemplateSite e) :
    Directory.tableNodes (metadata e position v) = stored e v := by
  rcases v with _ | _ | ⟨i,v⟩ <;> simp [Directory.tableNodes,metadata,stored,paid_staticMass]

/-- One-copy factor sweep size at the paid sites; origin and terminal profiles
have no private factor sweeps. -/
noncomputable def sweepNodes : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨i,v⟩) =>
    5 + 10000*((PaidBox.arity e i v+1)*(2^(PaidBox.arity e i v)+1))

private def resolve (boxes : List (List Factor)) : Record → Option BoxBlock
  | .box id base copies stride => some ⟨base,copies,stride,boxes.getD id []⟩
  | _ => none

private theorem skip_ofFn {n : ℕ} {α β : Type*} (f : α → Option β) (g : Fin n → α)
    (h : ∀ i, f (g i) = none) : (List.ofFn g).filterMap f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rw [h i] at he
  cases he

private theorem origin_blocks {A : ℕ} (x : SiteInput D A → ℕ) (first : Fin D × Bool)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((origin m first).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [origin,ordered,zero,ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩) <;> rfl

private theorem terminal_blocks {A : ℕ} (x : SiteInput D A → ℕ) (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((terminal m).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [terminal,ordered,zero,ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | rfl | ⟨_,rfl⟩) <;> rfl

/-- Resolution of the sole public paid-box reference in the full cell's
directory; the bundle ties and lane equalities introduce no other block. -/
theorem paid_blocks {n : ℕ} (w : Fin n → ℕ) (x : Paid.Input n (∑ r,w r) → ℕ)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((Paid.rows w).map (RecordCode.read x)) =
      [⟨x (.inl ()) + x (.inr (.inr (.inl (some none)))), x (.inr (.inr (.inl none))),
        ∑ r,w r, boxes.getD (x (.inr (.inl ()))) []⟩] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [Paid.read_rows,PaidBox.decode,Paid.withBoxID,Record.shift,resolve,List.map_ofFn,Function.comp_def]
  rw [skip_ofFn _ _ (fun _ => rfl),skip_ofFn _ _ (fun _ => rfl)]
  rfl

/-- The runtime operands name the site's own one-copy table in the merged list.
At paid sites they also carry the multiplicity of the selected histogram. -/
def ResolvedOperands (position : e.Entry → ℕ) (first : Fin D × Bool) (boxes : List (List Factor))
    (h : Fin e.count → ℕ) : (v : TemplateSite e) → ((format e first v).1 → ℕ) → Prop
  | .inl _, _ | .inr (.inl _), _ => True
  | .inr (.inr ⟨i,v⟩), x =>
    boxes.getD (x (.inr (.inl ()))) [] = [PaidBox.tableFactor e position i v] ∧
      x (.inr (.inr (.inl none))) = h i

/-- Static resolved sweep cost and expanded traversal count of the actual site
rows, as used in the merged cell compiler. -/
theorem emitted_blocks (position : e.Entry → ℕ) (first : Fin D × Bool) (boxes : List (List Factor))
    (j : ℕ) (h : Fin e.count → ℕ) (v : TemplateSite e) (x : (format e first v).1 → ℕ)
    (hx : ResolvedOperands e position first boxes h v x) :
    let bs := Directory.resolvedRows boxes ((format e first v).2.map (RecordCode.read x))
    Directory.blockNodes bs = sweepNodes e v ∧
      (bs.map fun b => b.copies*b.factors.length).sum = bankUses e j h v := by
  rcases v with _ | _ | ⟨i,v⟩
  · dsimp only [format]
    rw [origin_blocks (m := m) (A := e.count) x first boxes]
    exact ⟨rfl,rfl⟩
  · dsimp only [format]
    rw [terminal_blocks (m := m) (D := D) (A := e.count) x boxes]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hid,hcount⟩ := hx
    dsimp only [format]
    rw [paid_blocks (PaidBox.widths (e.net i) v) x boxes,hid,hcount]
    simp [Directory.blockNodes,sweepNodes,bankUses,paid_staticMass]

open CellSparse.Packet.Source ParseBatchSort BankBoxOrdinal

/-- The stable public box-number scan establishes the lookup and count conditions
for the installed paid packet in a cell containing both inherited and paid boxes. -/
theorem ordinal_resolvedOperands {Site : Type} {s k w : ℕ}
    (position : e.Entry → ℕ) (first : Fin D × Bool) (h : Fin e.count → ℕ)
    (i : Fin e.count) (v : (e.net i).Site) (r : Fin s)
    (x : BankBoxOrdinal.Input s k w → Bool) (owner : Fin s → ℕ)
    (boxes : Fin s → List (Box Site)) (fs : Site → List Factor)
    (ho : ∀ a, ownerWord x a = owner a) (hc : ∀ a, countWord x a = (boxes a).length)
    (room : ∀ c, (table owner boxes c).length < 2^w)
    (atSite : boxes r = [.inl [PaidBox.tableFactor e position i v]]) (off : ℕ)
    (physical : Fin (Fintype.card (PaidBox.Bundle (e.net i) v)) → ℕ) :
    let id := value (fun b => (frame s k w).eval x (r,b))
    let merged := resolved owner boxes fs (owner r)
    ResolvedOperands e position first merged h (.inr (.inr ⟨i,v⟩))
      (PaidBinding.fields (PaidBox.widths (e.net i) v) (h i) off id physical) := by
  dsimp only [ResolvedOperands]
  refine ⟨?_,rfl⟩
  let j : Fin (boxes r).length := ⟨0,by simp [atSite]⟩
  have hj : (boxes r).get j = .inl [PaidBox.tableFactor e position i v] := by
    change (boxes r)[0]'j.isLt = _
    simp only [atSite,List.getElem_cons_zero]
  have he := resolved_getD x owner boxes ho hc room fs r j
  simpa only [j,Nat.add_zero,hj,factors,Sum.elim_inl,id_eq,PaidBinding.fields,
    Sum.elim_inr] using he

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

/-- Static sums of the actual resolved rows and stored tables on a tested set
of physical sites. The constants depend only on the paid identity's template. -/
theorem merged_static_tile_le (position : e.Entry → ℕ)
    (x : ∀ (_ : A) (v : TemplateSite e), (format e first v).1 → ℕ)
    (tables : A → TemplateSite e → List (List Factor))
    (hx : ∀ a v, ResolvedOperands e position first (tables a v) (q a).val v (x a v))
    (prior payload : (L e p bin perm positive first q).Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let rows := fun (z : Σ _ : A, TemplateSite e) =>
      (format e first z.2).2.map (RecordCode.read (x z.1 z.2))
    let mass := localRecords (L e p bin perm positive first q) false prior payload test
    let tested := fun (cost : (Σ _ : A, TemplateSite e) → ℕ) =>
      testedWidth (Sum.elim (fun _ : p.layout.Site => 0) cost) test
    tested (fun z => Directory.recordNodes (rows z)) ≤ (∑ v, guardNodes e first v) * mass ∧
      tested (fun z => Directory.blockNodes (Directory.resolvedRows (tables z.1 z.2) (rows z))) ≤
        (∑ v, sweepNodes e v) * mass ∧
      tested (fun z => Directory.tableNodes (metadata e position z.2)) ≤ (∑ v, stored e v) * mass := by
  intro rows mass tested
  have hg (z : Σ _ : A, TemplateSite e) : Directory.recordNodes (rows z) = guardNodes e first z.2 :=
    emitted_recordNodes e first _ _
  have hs (z : Σ _ : A, TemplateSite e) :
      Directory.blockNodes (Directory.resolvedRows (tables z.1 z.2) (rows z)) = sweepNodes e z.2 :=
    (emitted_blocks e position first _ 0 (q z.1).val _ _ (hx z.1 z.2)).1
  have ht (z : Σ _ : A, TemplateSite e) : Directory.tableNodes (metadata e position z.2) = stored e z.2 :=
    emitted_tableNodes e position _
  rw [funext hg, funext hs, funext ht]
  exact ⟨static_tile_le e p bin perm positive first q _ false prior payload test,
    static_tile_le e p bin perm positive first q _ false prior payload test,
    static_tile_le e p bin perm positive first q _ false prior payload test⟩

/-- The expanded paid visits are counted once per actual copy at its own
site, and fit directly in the local payload charge of the physical output. -/
theorem merged_visits_tile_le (position : e.Entry → ℕ)
    (x : ∀ (_ : A) (v : TemplateSite e), (format e first v).1 → ℕ)
    (tables : A → TemplateSite e → List (List Factor))
    (hx : ∀ a v, ResolvedOperands e position first (tables a v) (q a).val v (x a v))
    (prior payload : p.layout.Site → ℕ) (test : (L e p bin perm positive first q).Site → Prop) :
    let j := SeedIntervals.blocks p.layout bin perm m
    let visits := fun (z : Σ _ : A, TemplateSite e) =>
      ((Directory.resolvedRows (tables z.1 z.2)
        ((format e first z.2).2.map (RecordCode.read (x z.1 z.2)))).map fun b => b.copies*b.factors.length).sum
    let uses := fun (z : Σ _ : A, TemplateSite e) => bankUses e (j z.1) (q z.1).val z.2
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0) visits) test ≤
      localRecords (L e p bin perm positive first q) true (Sum.elim prior (fun _ => 0)) (Sum.elim payload uses) test := by
  intro j visits uses
  have hu : visits = uses := funext fun z => (emitted_blocks e position first _ (j z.1) _ _ _ (hx z.1 z.2)).2
  rw [hu]
  have h : testedWidth (Sum.elim (fun _ : p.layout.Site => 0) uses) test ≤
      testedWidth (fun v => boxCost true (Sum.elim prior (fun _ => 0) v) (Sum.elim payload uses v)) test := by
    apply Finset.sum_le_sum
    intro v _
    by_cases ht : test v
    · simp only [ht,ite_true]
      rcases v with old | seed <;> simp [boxCost,recordCost]
    · simp only [ht,ite_false,le_refl]
  exact h.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInheritedCharges.lean
section

/-! # Cumulative local resource charges of a chosen physical histogram

At a retained site we keep its prior syntax and private payload once and
reserve a slab for its old incident cable words and external ports. The
band ties use one equality per distinct live hook or retained cable at each
incident site. At a seed site we charge its frozen guard and box syntax, its
one-copy private table, and its multiplicity-dependent bank and visits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals BankCharges
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed contribution of a complete seed packet, its stored one-copy table,
its public record syntax and its resolved one-copy factor sweep. -/
noncomputable def staticLoad (first : Fin D × Bool) (v : TemplateSite e) :=
  wordCount e first v + guardNodes e first v + stored e v + sweepNodes e v

private noncomputable def templateBound := ∑ u : Fin D × Bool, ∑ v : TemplateSite e, staticLoad e u v

private theorem staticLoad_le (first : Fin D × Bool) (v : TemplateSite e) :
    staticLoad e first v ≤ templateBound e :=
  (Finset.single_le_sum (fun i _ => Nat.zero_le (staticLoad e first i)) (Finset.mem_univ v)).trans
    (Finset.single_le_sum (fun u _ => Nat.zero_le (∑ i, staticLoad e u i)) (Finset.mem_univ first))

/-- Fixed per-epoch multiplier for all guard, table, staging and visit costs.
It is chosen before the field-valued packs, selected profile and tile test. -/
noncomputable def loadMultiplier := 1 + 1100 + templateBound e + (1 + BankCharges.bound e)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- Only the retained and hook wires are joined to the prior or gathered bank.
On a cut self-loop the old table reads its source hook. The fixed profile-internal
cables already have ties in their frozen packets. -/
def gathered : (G e p bin perm positive first q).Site → (G e p bin perm positive first q).Edge → Prop
  | .inl old, .inl (.inr c) => p.layout.src c.val.1 ≠ old
  | _, .inl _ | _, .inr (.inl _) => True
  | _, .inr (.inr _) => False

/-- Every retained site inherits its previous static metadata once. Every
new site contributes its fixed table and packet. The tie allowance covers
one public equality guard and its serialized fields. -/
noncomputable def nextPrior (prior : p.layout.Site → ℕ) (v : (G e p bin perm positive first q).Site) :=
  Sum.elim prior (fun z : Σ _ : A, TemplateSite e => staticLoad e first z.2) v +
    1100 * tieRows (G e p bin perm positive first q) (gathered e p bin perm positive first q v) v

/-- Actual cumulative payload allowance. The prior site's area is carried
once. Its old cable and port words are staged once, and a new site's rectangular
bank and its expanded paid visits are charged at the selected multiplicity. -/
noncomputable def nextPayload (payload : p.layout.Site → ℕ) : (G e p bin perm positive first q).Site → ℕ
  | .inl old => payload old + (incidentWidth p.layout old + portWidth p.layout old)
  | .inr ⟨a,v⟩ => volume e (blocks p.layout bin perm m a) (q a).val v

private theorem oldSlab_le (prior payload : (G e p bin perm positive first q).Site → ℕ) (v : p.layout.Site) :
    incidentWidth p.layout v + portWidth p.layout v ≤
      localRecords (G e p bin perm positive first q) true prior payload (fun u => u = .inl v) := by
  let L := G e p bin perm positive first q
  let old : L.Site := .inl v
  have hw := output_incidentWidth_le e p bin perm positive first q v
  have hp := output_portWidth e p bin perm positive first q v
  apply (Nat.add_le_add hw hp.symm.le).trans
  have h := local_incidence_le L true prior payload old (fun _ => True) L.width bits
    (fun c => Nat.le_add_left _ 1) (fun t => Nat.le_add_left _ 1)
  let equiv : Inherited.Incident L old ≃ {c : L.Edge // True ∧ (L.src c = old ∨ L.dst c = old)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun hc => ⟨trivial,hc⟩,And.right⟩
  have he := Fintype.sum_equiv equiv (fun c => L.width c.val) (fun c => L.width c.val) (fun _ => rfl)
  refine (Nat.add_le_add_right he.le _).trans ?_
  convert! h using 1
  congr! 3

/-- Complete local history and payload on any region of an actual sewn output.
The right hand side uses the retained physical-record estimate for that very
histogram. In particular the multiplier is independent of the attained copy
counts, the number of sites and the cover level. -/
theorem output_load_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (G e p bin perm positive first q).Site → Prop) :
    localRecords (G e p bin perm positive first q) ex
        (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test ≤
      loadMultiplier e * localRecords (G e p bin perm positive first q) ex
        (Sum.elim prior (fun _ => 0))
        (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) test := by
  let L := G e p bin perm positive first q
  let hist : L.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : L.Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  let newHist := nextPrior e p bin perm positive first q prior
  let newPay := nextPayload e p bin perm positive first q payload
  apply localRecords_of_singletons L ex hist pay newHist newPay
  intro v
  let M := localRecords L ex hist pay (fun u => u = v)
  have one : 1 ≤ M := one_le_siteRecords L ex hist pay v
  let rows := tieRows L (gathered e p bin perm positive first q v) v
  have row : rows ≤ M := tieRows_le L ex hist pay _ v
  have hrow := Nat.mul_le_mul_left 1100 row
  have hstatic := Nat.mul_le_mul_left (templateBound e) one
  rw [Nat.mul_one] at hstatic
  have hswap := exchange_site_records L ex hist pay newHist newPay v
  change _ + boxCost ex (hist v) (pay v) = M + boxCost ex (newHist v) (newPay v) at hswap
  change _ ≤ loadMultiplier e * M
  rw [loadMultiplier,Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul,Nat.add_mul,one_mul]
  rcases v with old | ⟨a,v⟩
  · cases ex with
    | false =>
      change _ + (prior old + 1) = M + (prior old + 1100*rows + 1) at hswap
      omega
    | true =>
      have hs : incidentWidth p.layout old + portWidth p.layout old ≤ M :=
        oldSlab_le e p bin perm positive first q hist pay old
      change _ + (prior old + (1+payload old)) =
        M + ((prior old+1100*rows)+(1+(payload old+(incidentWidth p.layout old+portWidth p.layout old)))) at hswap
      omega
  · have hs := staticLoad_le e first v
    cases ex with
    | false =>
      change _ + 1 = M + (staticLoad e first v+1100*rows+1) at hswap
      omega
    | true =>
      have ht := BankCharges.tile_le e p bin perm positive first q true prior payload
        (fun u => u = (.inr ⟨a,v⟩ : L.Site))
      have hv : sparse e v + volume e (blocks p.layout bin perm m a) (q a).val v ≤ BankCharges.bound e * M := by
        let site : L.Site := .inr ⟨a,v⟩
        let f := BankCharges.charge e p bin perm positive first q true
        have h := Finset.single_le_sum (fun z _ => Nat.zero_le (if z = site then f z else 0)) (Finset.mem_univ site)
        exact (by simpa only [testedWidth,ite_true] using h : f site ≤ testedWidth f (fun z => z = site)).trans ht
      change _ + (0+(1+bankUses e (blocks p.layout bin perm m a) (q a).val v)) =
        M + ((staticLoad e first v+1100*rows)+(1+volume e (blocks p.layout bin perm m a) (q a).val v)) at hswap
      omega

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInheritedDense.lean
section

/-! # Inherited site words in public sparse and dense cable order

The old private table uses its own cable addresses. Relabeling a cable in the
public array or compacting the occupied rows pulls back each original bit
with its original lane ordinal. Virtual rows have no lanes and introduce no
extra input or observation. The same formula holds for tagged and field tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals DirectoryCircuit
open Diagonal.CellEntries
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
  (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

/-- Pull the site-local input words on a public cable array back to the live
old incidents and their actual bit indices. No virtual array entry is read. -/
noncomputable def liveWords (v : N.Site)
    (w : ∀ z : Incident (Names.layout N rows dummy) v, Fin ((Names.layout N rows dummy).width z.val) → Bool)
    (z : Incident N v) (k : Fin (N.width z.val)) : Bool :=
  w ⟨Names.slot N rows z.val, z.property.imp (fun h => (Names.src_slot N rows dummy z.val).trans h)
    (fun h => (Names.dst_slot N rows dummy z.val).trans h)⟩
    (Fin.cast (Names.width_slot N rows dummy z.val).symm k)

/-- Exact old row of a named physical array, pointwise before any private contraction. -/
theorem named_table {R : Type*} (t : N.Tables R) (v : N.Site)
    (w : ∀ z : Incident (Names.layout N rows dummy) v, Fin ((Names.layout N rows dummy).width z.val) → Bool)
    (port : ∀ u : {u : P // N.attach u = v}, Fin (bits u.val) → Bool) :
    Names.tables N rows dummy t v w port = t v (liveWords N rows dummy v w) port := rfl

/-- Unoccupied virtual rows contribute no bit to any old site. -/
theorem no_virtual_input (r : Fin M) (hr : r ∉ Set.range rows) :
    IsEmpty (Fin ((Names.layout N rows dummy).width (Names.rowSlot r))) := by
  rw [(Names.unused_row N rows dummy r hr).2.2]
  infer_instance

variable {K : Type*} [Field K] {m : ℕ} [NeZero D] (e : PaidIdentity K D m) (p : Pack D P bits K)
    (slot : p.layout.Edge ↪ Fin M) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

private noncomputable abbrev dense := densePack p slot
private noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm

variable (q : Counts e (dense p slot) (which p slot bin) perm)

private noncomputable abbrev next := output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q

/-- The reconstructed input of the original site after the actual dense-save,
band split, cut and simultaneous profile insertion. -/
noncomputable def denseOldWords (y : (next e p slot bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) : ∀ z : Incident p.layout v, Fin (p.layout.width z.val) → Bool :=
  liveWords p.layout (Names.denseRank p.layout slot).toEmbedding
    (fun k => p.layout.src ((Names.denseRank p.layout slot).symm k)) v
    (oldWireWords e (dense p slot) (which p slot bin) perm (orient p slot positive) first q y v)

/-- The dense successor reads the original field table once at these old words
and at the original external port words, on every assignment. -/
theorem dense_old_read (y : (next e p slot bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let out := next e p slot bin perm positive first q
    out.layout.read out.table y x (.inl v) =
      p.table v (denseOldWords e p slot bin perm positive first q y v) (oldPortWords p x v) :=
  old_table_read e (dense p slot) (which p slot bin) perm (orient p slot positive) first q y x v

/-- Arbitrary original tagged rows survive dense-save and the actual tagged
combining round with their old internal and external input ordinals. -/
theorem dense_tagged_read {Param Gadget : Type*} (tags : p.layout.Tables (Entry Param Gadget))
    (position : e.Entry → Gadget) (y : (next e p slot bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let src : Pack D P bits (Entry Param Gadget) := densePack ⟨p.layout,tags⟩ slot
    let out := roundTags src (which p slot bin) perm e position (orient p slot positive) first q
    out.layout.read out.table y x (.inl v) =
      tags v (denseOldWords e p slot bin perm positive first q y v) (oldPortWords p x v) :=
  old_tagged_read e (dense p slot) (which p slot bin) perm (orient p slot positive) first q
    (densePack (⟨p.layout,tags⟩ : Pack D P bits (Entry Param Gadget)) slot).table position y x v

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicEndpointMerge.lean
section

/-! # Merging the old-band and seed-bank cable circuits in stable row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {B σ : Type*} [Fintype B] [Fintype σ]
variable {n nSeeds s w : ℕ} (seed : A ≃ Fin nSeeds)

/-- A next-stage input table together with the occupancy bit of every cable candidate. -/
abbrev Next (B : Type*) (s n w : ℕ) := Inputs B s n w w ⊕ Fin n

private abbrev Wires (B A : Type*) (s n w : ℕ) :=
  (Fin s × B) ⊕ (Serializer.Row n D × Serializer.Output w) ⊕
    (A × TemplateEdge e × Packing.BankCircuit.Column × Fin w) ⊕ Unit

/-- Bank serializer column read by the corresponding field of the complete cable table. -/
def bankColumn : Serializer.Column → Packing.BankCircuit.Column
  | .src => .source | .dst => .destination | .width => .width

private def columnPin (r : Serializer.Row n D ⊕ (A × TemplateEdge e)) (col : Serializer.Column) (j : Fin w) :
    Wires e B A s n w :=
  r.elim (fun t => .inr (.inl (t,.inr (col,j)))) (fun t => .inr (.inr (.inl (t.1,t.2,bankColumn col,j))))

private noncomputable def pin : Next B s (edgeCapacity e n nSeeds) w → Wires e B A s n w
  | .inl (.inl t) => .inl t
  | .inl (.inr (i,.inl j)) => columnPin e ((candidateEquiv e n seed).symm i) .width j
  | .inl (.inr (i,.inr (true,j))) => columnPin e ((candidateEquiv e n seed).symm i) .src j
  | .inl (.inr (i,.inr (false,j))) => columnPin e ((candidateEquiv e n seed).symm i) .dst j
  | .inr i => ((candidateEquiv e n seed).symm i).elim (fun r => .inr (.inl (r,.inl ()))) (fun _ => .inr (.inr (.inr ())))

variable (sites : Frame σ (Fin s × B))
variable (old : Frame σ (Serializer.Row n D × Serializer.Output w))
variable (bank : Frame σ (A × TemplateEdge e × Packing.BankCircuit.Column × Fin w))

private noncomputable def present (σ : Type*) [Fintype σ] : Frame σ Unit :=
  (Frame.initial (Empty.elim : Empty → σ)).step fun _ => .const true

/-- Emit the site table, padded source and target IDs, widths, and occupancy as one Boolean frame.
All fully populated seed rectangles share a single constant occupancy gate. -/
noncomputable def merge : Frame σ (Next B s (edgeCapacity e n nSeeds) w) :=
  (parallelFrame sites (parallelFrame old (parallelFrame bank (present σ)))).select (pin e seed)

/-- Fixed permutation and field wiring charge at most one gate beyond the producing frames. -/
theorem merge_size : (merge e seed sites old bank).size ≤ sites.size + old.size + bank.size + 1 := by
  have hp : (present σ).size ≤ 1 := by
    simpa [present] using Frame.step_size_le (Frame.initial (Empty.elim : Empty → σ))
      (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
  simp only [merge,Frame.select_size,parallelFrame_size]
  omega

variable (x : σ → Bool)

/-- Site payloads are forwarded without changes to their public names or bits. -/
theorem merge_site (i : Fin s) (j : B) :
    (merge e seed sites old bank).eval x (.inl (.inl (i,j))) = sites.eval x (i,j) := by
  simp [merge,pin]

/-- An old band's occupancy remains the computed enable bit, even for a zero-width live hook. -/
theorem merge_present_old (r : Serializer.Row n D) :
    (merge e seed sites old bank).eval x (.inr (candidateEquiv e n seed (.inl r))) = old.eval x (r,.inl ()) := by
  simp [merge,pin]

/-- Every cable in the fixed seed template is present on every accepted histogram branch. -/
theorem merge_present_bank (a : A) (u : TemplateEdge e) :
    (merge e seed sites old bank).eval x (.inr (candidateEquiv e n seed (.inr (a,u)))) = true := by
  simp [merge,pin,present,StatementCircuit.Expr.eval]

/-- Pin of a width or endpoint ID in a complete public table. -/
def fieldPin {B : Type*} {s n w : ℕ} (i : Fin n) (col : Serializer.Column) (j : Fin w) : Inputs B s n w w :=
  match col with
  | .width => .inr (i,.inl j)
  | .src => .inr (i,.inr (true,j))
  | .dst => .inr (i,.inr (false,j))

/-- The three numeric fields in an old-band row are the outputs of that band serializer. -/
theorem merge_field_old (r : Serializer.Row n D) (col : Serializer.Column) :
    value (fun j => (merge e seed sites old bank).eval x (.inl (fieldPin (candidateEquiv e n seed (.inl r)) col j))) =
      value (fun j => old.eval x (r,.inr (col,j))) := by
  apply congrArg value
  funext j
  cases col <;> simp [merge,pin,fieldPin,columnPin]

/-- The source, target and width words in a seed row are the actual compiled bank fields. -/
theorem merge_field_bank (a : A) (u : TemplateEdge e) (col : Serializer.Column) :
    value (fun j => (merge e seed sites old bank).eval x (.inl (fieldPin (candidateEquiv e n seed (.inr (a,u))) col j))) =
      value (fun j => bank.eval x (a,u,bankColumn col,j)) := by
  apply congrArg value
  funext j
  cases col <;> simp [merge,pin,fieldPin,columnPin]

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicEndpointSuccessor.lean
section

/-!
# Public cable and site table for the next shortening epoch

One circuit consumes the preceding cut descriptors, site payloads and histogram
counts. Its rows describe the actual sewn layout, including the unused slots, on
every branch. A single copy of the frame producing these inputs suffices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals CombiningStep StaticRows ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable {nSites nEdges nSeeds w : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ≃ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm) {B : Type*}

/-- Input to the successor serializer after interval cuts and the shared histogram computation. -/
abbrev Source (B A : Type*) (nSites nEdges nSeeds w : ℕ) :=
  (Fin (siteCapacity e nSites nSeeds) × B) ⊕ (Serializer.Row nEdges D × Serializer.DirectoryInput w) ⊕
    (A × Option (Fin e.count) × Fin w)

/-- The data consumed by the cable and bank serializers are the actual current-round outputs. -/
structure SourceData (x : Source e B A nSites nEdges nSeeds w → Bool) : Prop where
  /-- Cut, inverse-seed and old cable records at every physical candidate, including padding. -/
  directory : ∀ r, Serializer.DirectoryRepresents e p bin perm positive oldSite old seed.toEmbedding dummy r
    (fun t => x (.inr (.inl (r,.inl t))))
    (fun t => value (fun j => x (.inr (.inl (r,.inr (t,j)))) ))
  /-- Matched block count and multiplicities of every term in the branch histogram. -/
  histogram : ∀ a (i : Option (Fin e.count)), value (fun j => x (.inr (.inr (a,i,j)))) =
    i.elim (blocks p.layout bin perm m a) (q a).val
  /-- All emitted bank cable widths fit in the width field. -/
  bankWidths : ∀ a u, Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u .width < 2^w

/-- Complete correspondence between the compiled successor table and the sewn pack. -/
structure Result (x : Source e B A nSites nEdges nSeeds w → Bool)
    (y : Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w → Bool) : Prop where
  /-- Old and new site records have their prescribed public data. -/
  sites : ∀ z, y (.inl (.inl z)) = x (.inl z)
  /-- Endpoint words and widths are correct at every cable number, including holes. -/
  rows : PublicEndpoints.Represents (output e p bin perm positive first q).layout (siteRows e p oldSite seed.toEmbedding)
    (outputRows e p bin perm positive first q old seed.toEmbedding) dummy (y ∘ Sum.inl)
  /-- The enable bit agrees with physical cable presence independently of its width. -/
  occupied : ∀ i, y (.inr i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q old seed.toEmbedding)

private theorem bank_padded (a : A) (u : TemplateEdge e) (col : Serializer.Column) :
    Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u (bankColumn col) =
      Serializer.fieldAt (Packing.Names.layout (output e p bin perm positive first q).layout
        (outputRows e p bin perm positive first q old seed.toEmbedding) dummy)
        (siteRows e p oldSite seed.toEmbedding) (Packing.Names.rowSlot (candidateEquiv e nEdges seed (.inr (a,u)))) col := by
  rw [candidateEquiv_bank e p bin perm old seed]
  let L := (output e p bin perm positive first q).layout
  let names := outputRows e p bin perm positive first q old seed.toEmbedding
  let z : L.Edge := .inr (.inr ⟨a,u⟩)
  cases col
  · exact congrArg (fun v => (siteRows e p oldSite seed.toEmbedding v).val) (Packing.Names.src_slot L names dummy z).symm
  · exact congrArg (fun v => (siteRows e p oldSite seed.toEmbedding v).val) (Packing.Names.dst_slot L names dummy z).symm
  · exact (Packing.Names.width_slot L names dummy z).symm

/-- Gate budget of the combined serializer, after sharing its incoming table. -/
def cost (nEdges nSeeds w : ℕ) : ℕ :=
  3 + nEdges*(2*D+1)*3 * (2*StaticTerminalCircuit.nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) +
    nSeeds * (4 * (∑ u : TemplateEdge e, Packing.BankCircuit.nodeBudget e u) * (100*(w+1)^2))

set_option maxHeartbeats 2000000 in
/-- A fixed Boolean frame produces the next table for every choice of the old pack, bins and
histogram, at a cost linear in the number of candidate rows and quadratic in word length. -/
theorem exists_frame (B : Type*) [Fintype B] (nSites nEdges w : ℕ) (seed : A ≃ Fin nSeeds)
    (siteFits : siteCapacity e nSites nSeeds ≤ 2^w) (edgeFits : edgeCapacity e nEdges nSeeds ≤ 2^w) :
    ∃ f : Frame (Source e B A nSites nEdges nSeeds w)
        (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w),
      f.size ≤ cost e nEdges nSeeds w ∧
      ∀ {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
        (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
        (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
        (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
        (first : Fin D × Bool) (q : Counts e p bin perm) (x : Source e B A nSites nEdges nSeeds w → Bool),
        SourceData e p bin perm positive oldSite old seed dummy first q x →
          Result e p bin perm positive oldSite old seed dummy first q x (f.eval x) := by
  let S := Source e B A nSites nEdges nSeeds w
  let sites : Frame S (Fin (siteCapacity e nSites nSeeds) × B) := Frame.initial Sum.inl
  let dir : Frame S (Serializer.Row nEdges D × Serializer.DirectoryInput w) := Frame.initial (Sum.inr ∘ Sum.inl)
  let hist : Frame S (A × Option (Fin e.count) × Fin w) := Frame.initial (Sum.inr ∘ Sum.inr)
  obtain ⟨fo,hfo,eo⟩ := Serializer.exists_physical_oldRows e nSites nEdges w dir
  obtain ⟨fb,hfb,eb⟩ := Packing.BankCircuit.exists_bankFrame e (fun a => (seed a).val) nSites nEdges w hist
  let f := merge e seed sites fo fb
  refine ⟨f,?_,?_⟩
  · have hsize := merge_size e seed sites fo fb
    have ha : Fintype.card A = nSeeds := (Fintype.card_congr seed).trans (Fintype.card_fin _)
    rw [ha] at hfb
    simp only [sites,dir,hist,Frame.initial_size,zero_add] at hsize hfo hfb
    dsimp only [f,cost,sites]
    omega
  intro P bits p bin perm positive oldSite old dummy first q x h
  let L := (output e p bin perm positive first q).layout
  let names := outputRows e p bin perm positive first q old seed.toEmbedding
  let verts := siteRows e p oldSite seed.toEmbedding
  let padded := Packing.Names.layout L names dummy
  have oldVals (r : Serializer.Row nEdges D) := eo p bin perm positive oldSite old seed.toEmbedding dummy x r
    siteFits (by simpa [dir,Function.comp_def] using h.directory r) first q
  have bankVals (a : A) (u : TemplateEdge e) (c : Packing.BankCircuit.Column) :
      value (fun j => fb.eval x (a,u,c,j)) =
        Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c := by
    let raw (i : Option (Fin e.count)) := value (fun j => hist.eval x (a,i,j))
    have he : raw = fun i => i.elim (blocks p.layout bin perm m a) (q a).val := by
      funext i
      simpa [raw,hist] using h.histogram a i
    have hr : Packing.BankCircuit.read e (fun s => (seed s).val) nSites nEdges a u raw c =
        Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c := by
      rw [he]
      exact Packing.BankCircuit.read_physical e p bin perm positive first q oldSite old seed.toEmbedding a u c
    have room : Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c < 2^w := by
      cases c
      · exact (names _).isLt.trans_le edgeFits
      · exact (verts _).isLt.trans_le siteFits
      · exact (verts _).isLt.trans_le siteFits
      · exact h.bankWidths a u
    exact (eb x a u c (hr.trans_lt room)).trans hr
  have fields (i : Fin (edgeCapacity e nEdges nSeeds)) (col : Serializer.Column) :
      value (fun j => f.eval x (.inl (fieldPin i col j))) =
        Serializer.fieldAt padded verts (Packing.Names.rowSlot i) col := by
    obtain ⟨r,rfl⟩ := (candidateEquiv e nEdges seed).surjective i
    rcases r with r | ⟨a,u⟩
    · rw [show f = merge e seed sites fo fb from rfl,merge_field_old,candidateEquiv_old]
      exact (oldVals r).2 col
    · exact (merge_field_bank e seed sites fo fb x a u col).trans
        ((bankVals a u _).trans (bank_padded e p bin perm positive oldSite old seed dummy first q a u col))
  refine ⟨fun z => (merge_site e seed sites fo fb x z.1 z.2).trans (Frame.initial_eval _ _ _),
    ⟨?_,fun i => fields i .width⟩,?_⟩
  · intro i side
    cases side
    · exact fields i .dst
    · exact fields i .src
  · intro i
    obtain ⟨r,rfl⟩ := (candidateEquiv e nEdges seed).surjective i
    rcases r with r | ⟨a,u⟩
    · rw [show f = merge e seed sites fo fb from rfl,merge_present_old,candidateEquiv_old]
      exact (oldVals r).1
    · exact iff_of_true (merge_present_bank e seed sites fo fb x a u)
        ⟨.inr (.inr ⟨a,u⟩), (candidateEquiv_bank e p bin perm old seed a u).symm⟩

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicEndpointCharge.lean
section

/-!
# Successor charge flags on the physical sewn network

Hooks and bank cables are charged. Each retained interval inherits its old
cable's charge, so a present frozen cable can keep its width and both sites
while being excluded from the next shortening population.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows SeedIntervals CombiningStep VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)

private abbrev Pins := Source e B A nSites nEdges nSeeds w ⊕
  Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w

/-- Append one successor charge bit to every row while retaining its separate occupancy. -/
abbrev Charged (B : Type*) (sites edges w : ℕ) := Next B sites edges w ⊕ Fin edges

private def inherited : Serializer.Row nEdges D ⊕ (A × TemplateEdge e) → Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w)
  | .inr _ => .const true
  | .inl r => if r.2.2.val = 2 then .input (.inl (.inr (.inl (r,.inl .charged)))) else .const true

private noncomputable def chargeBit (i : Fin (edgeCapacity e nEdges nSeeds)) : Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w) :=
  (.input (.inr (.inr i)) : Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w)).and
    (inherited e B nSites nEdges w ((candidateEquiv e nEdges seed).symm i))

variable (f : Frame (Source e B A nSites nEdges nSeeds w) (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- Charge computation using shared presence bits from the completed successor serializer. -/
noncomputable def withCharges : Frame (Source e B A nSites nEdges nSeeds w)
    (Charged B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w) :=
  let reads := (Frame.initial id).step (chargeBit e B nSites nEdges w seed)
  (reads.withInput.select (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)).subst f.withInput

omit [NeZero D] in
/-- Each reserved cable row incurs at most three gates for the successor charge. -/
theorem withCharges_size : (withCharges e B nSites nEdges w seed f).size ≤ f.size + 3 * edgeCapacity e nEdges nSeeds := by
  have single (i : Fin (edgeCapacity e nEdges nSeeds)) : (chargeBit e B nSites nEdges w seed i).size ≤ 3 := by
    unfold chargeBit inherited
    cases (candidateEquiv e nEdges seed).symm i with
    | inr _ => exact le_rfl
    | inl r => by_cases hr : r.2.2.val = 2 <;> simp [hr,StatementCircuit.Expr.size]
  have hs := Frame.step_size_le (Frame.initial id) _ 3 single
  simp only [Frame.initial_size,Fintype.card_fin,zero_add] at hs
  simpa only [withCharges,Frame.subst_size,Frame.select_size,Frame.withInput_size,Nat.mul_comm 3] using Nat.add_le_add_left hs f.size

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

omit [NeZero D] in
/-- Site and cable bits, including occupancy, agree with the previous frame. -/
theorem withCharges_table (j : Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w) :
    (withCharges e B nSites nEdges w seed f).eval x (.inl j) = f.eval x j := by
  simp [withCharges]

omit [NeZero D] in
private theorem withCharges_read (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr i) = (f.eval x (.inr i) &&
      (((candidateEquiv e nEdges seed).symm i).elim
        (fun r => if r.2.2.val = 2 then x (.inr (.inl (r,.inl .charged))) else true)
        (fun _ => true))) := by
  simp only [withCharges,Frame.subst_eval,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,
    Frame.step_eval,chargeBit,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq]
  cases (candidateEquiv e nEdges seed).symm i with
  | inr _ => rfl
  | inl r => by_cases h : r.2.2.val = 2 <;> simp [inherited,h,StatementCircuit.Expr.eval]

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

include src out in
/-- Every physical cable's stored charge is the exact geometric post-mask of the sewn pack. -/
theorem withCharges_edge (z : EdgeShape e p bin perm) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr (edgeRows e p bin perm old seed.toEmbedding z)) =
      postMask p bin perm e positive q z := by
  have present : f.eval x (.inr (edgeRows e p bin perm old seed.toEmbedding z)) = true := (out.occupied _).mpr ⟨z,rfl⟩
  rw [withCharges_read,present,Bool.true_and]
  rcases z with (u | u) | c | ⟨a,v⟩
  · let r : Serializer.Row nEdges D := (old u.val.1,u.val.2,0)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inl (.inl u)) = candidateEquiv e nEdges seed (.inl r) :=
      (hook_candidate e p bin perm old seed.toEmbedding u).1.trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    rfl
  · let r : Serializer.Row nEdges D := (old u.val.1,u.val.2,1)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inl (.inr u)) = candidateEquiv e nEdges seed (.inl r) :=
      (hook_candidate e p bin perm old seed.toEmbedding u).2.trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    rfl
  · let r : Serializer.Row nEdges D := (old c.val.1,c.val.2,2)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inr (.inl c)) = candidateEquiv e nEdges seed (.inl r) :=
      (retained_candidate e p bin perm old seed.toEmbedding c).trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    exact ((src.directory r).flags c.val.1 rfl).1
  · rw [← candidateEquiv_bank e p bin perm old seed a v,Equiv.symm_apply_apply]
    rfl

include out in
/-- Every reserved hole is inactive, independently of its stale inherited charge word. -/
theorem withCharges_hole (i : Fin (edgeCapacity e nEdges nSeeds)) (hi : i ∉ Set.range (edgeRows e p bin perm old seed.toEmbedding)) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr i) = false := by
  have hn : f.eval x (.inr i) = false := Bool.not_eq_true _ |>.mp ((out.occupied i).not.mpr hi)
  rw [withCharges_read,hn,Bool.false_and]

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicEndpointSegmentInput.lean
section

/-! # Wiring a complete successor table into the next segment classifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows CombiningStep VPVNP.VerifierNetwork

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)
variable (f : Frame (Source e B A nSites nEdges nSeeds w) (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- Select the designated charge and the complete public cable/site table in the exact
input order used by the next epoch's geometric classifier. -/
noncomputable def segmentInput : Frame (Source e B A nSites nEdges nSeeds w)
    (PublicSegments.Raw B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :=
  (withCharges e B nSites nEdges w seed f).select (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))

/-- The reader costs at most three additional gates per public cable candidate. -/
theorem segmentInput_size : (segmentInput e B nSites nEdges w seed f).size ≤ f.size + 3*edgeCapacity e nEdges nSeeds := by
  rw [segmentInput,Frame.select_size]
  exact withCharges_size e B nSites nEdges w seed f

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

/-- Both the full site payload and the sparse cable fields pass through the selection. -/
theorem segmentInput_table (i : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inr i) = f.eval x (.inl i) :=
  (Frame.select_eval ..).trans (withCharges_table e B nSites nEdges w seed f x (.inl i))

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

include out in
/-- The actual successor pointers and widths satisfy the next endpoint join's representation predicate. -/
theorem segmentInput_rows :
    PublicEndpoints.Represents (output e p bin perm positive first q).layout (siteRows e p oldSite seed.toEmbedding)
      (outputRows e p bin perm positive first q old seed.toEmbedding) dummy
      ((segmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr) := by
  have fields : (segmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr = f.eval x ∘ Sum.inl :=
    funext (segmentInput_table e B nSites nEdges w seed f x)
  rw [fields]
  exact out.rows

include out in
/-- A public successor site carries exactly the payload supplied by the preceding site circuit. -/
theorem segmentInput_site (s : Fin (siteCapacity e nSites nSeeds)) (j : B) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inr (.inl (s,j))) = x (.inl (s,j)) :=
  (segmentInput_table e B nSites nEdges w seed f x _).trans (out.sites _)

include src out in
/-- The geometric classifier receives the actual post-mask at every occupied cable name. -/
theorem segmentInput_charge (z : EdgeShape e p bin perm) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inl (edgeRows e p bin perm old seed.toEmbedding z)) =
      postMask p bin perm e positive q z :=
  (Frame.select_eval ..).trans (withCharges_edge e B nSites nEdges w seed f x p bin perm positive oldSite old dummy first q src out z)

include out in
/-- Unused physical row numbers arrive at the geometric classifier with a false charge. -/
theorem segmentInput_hole (i : Fin (edgeCapacity e nEdges nSeeds)) (hi : i ∉ Set.range (edgeRows e p bin perm old seed.toEmbedding)) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inl i) = false :=
  (Frame.select_eval ..).trans (withCharges_hole e B nSites nEdges w seed f x p bin perm positive oldSite old dummy first q out i hi)

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicDirectoryOccupancy.lean
section

/-! # Physical occupancy alongside the successor segment table

A live interval can have width zero and a retained cable can have its charge cleared.
The old-cable directory therefore needs the successor serializer's separate occupancy bit.
The same charge computation supplies both this directory and the geometric classifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows CombiningStep VPVNP.VerifierNetwork

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)
variable (f : Frame (Source e B A nSites nEdges nSeeds w)
  (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- The geometric segment table together with one independent presence bit per public cable. -/
noncomputable def occupiedSegmentInput : Frame (Source e B A nSites nEdges nSeeds w)
    (Fin (edgeCapacity e nEdges nSeeds) ⊕
      PublicSegments.Raw B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :=
  (withCharges e B nSites nEdges w seed f).select
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)))

/-- Keeping the occupancy wires uses the same gates as producing the segment table alone. -/
theorem occupiedSegmentInput_size :
    (occupiedSegmentInput e B nSites nEdges w seed f).size =
      (segmentInput e B nSites nEdges w seed f).size := by
  simp only [occupiedSegmentInput,segmentInput,Frame.select_size]

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

/-- Dropping the presence wires recovers the existing next-epoch reader on every input. -/
theorem occupiedSegmentInput_raw :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr =
      (segmentInput e B nSites nEdges w seed f).eval x := by
  funext j
  simp only [Function.comp_apply,occupiedSegmentInput,segmentInput,Frame.select_eval,Sum.elim_inr]

/-- The presence wire is the exact output of the successor serializer. -/
theorem occupiedSegmentInput_flag (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x (.inl i) = f.eval x (.inr i) :=
  (Frame.select_eval ..).trans (withCharges_table e B nSites nEdges w seed f x (.inr i))

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Presence is equivalent to having a cable in the actual sewn layout, for all widths. -/
theorem occupiedSegmentInput_occupied
    (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))
    (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x (.inl i) = true ↔
      i ∈ Set.range (outputRows e p bin perm positive first q old seed.toEmbedding) := by
  rw [occupiedSegmentInput_flag]
  exact out.occupied i

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicRelativeRounds.lean
section

/-!
# Dynamic motion selection throughout the finite catalog sequence

Each row carries the motion chosen for its pack. Dispatching the finite
candidate list retains the modular cost of the individual site updates.
The bound is chosen once for the prepared rounds, before any cover depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Semantics when the motion index is supplied on the row's input wires. -/
def MotionRow (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ)
    (f : Frame (Fin p.moves ⊕ (↥S ⊕ (ProductSlots q (d+2*p.depth) ⊕
      ProductSlots q (d+2*p.depth+2*p.depth)))) (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S))) : Prop :=
  ∀ (n : Fin p.moves) shift x (hx : normalize x ∈ S),
    f.eval (Sum.elim (fun u => decide (u=n)) (siteInput enum S _ _ shift x hx)) =
      Sum.elim (tileWord enum _ (moved p n shift x)) (fun t => decide (t = movedIndex p e S n shift x hx))

/-- A single circuit per depth handles all motions. Every descriptor of a
pack may read the same one-hot motion choice and posttranslation. -/
theorem motionRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, MotionRow enum p e S d f ∧ f.size ≤ C*(d+1)^k := by
  choose C k h using siteRow_frames enum p e S
  let M := Finset.univ.sup C
  let u := Finset.univ.sup k
  let l : TimeBound := TimeBound.variable + .const (2*p.depth)
  let Y : TimeBound := .const (90*q) * l + .const (p.nextSites e S).card
  let B : TimeBound := 1 + .const (p.moves*M) * TimeBound.variable^u + Y * .const (4*p.moves+1)
  obtain ⟨A,b,_,_,hB⟩ := B.growth
  refine ⟨A,b,?_⟩
  intro d hd
  choose rows hr hs using fun i => h i d hd
  obtain ⟨f,hf,he⟩ := catalogDispatch rows
  refine ⟨f,?_,?_⟩
  · intro n shift x hx
    rw [he,hr n shift x hx]
  · have hb (i) : (rows i).size ≤ M*(d+1)^u := (hs i).trans (Nat.mul_le_mul
      (Finset.le_sup (Finset.mem_univ i)) (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ i))))
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have hout : Fintype.card (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) = Y.eval (d+1) := by
      simp [ProductSlots,Slots,Cover.AddressCircuit.width,Y,l,TimeBound.eval_add,TimeBound.eval_mul]
      ring
    have htotal := hB (d+1) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_const,
      TimeBound.eval_numeral,TimeBound.eval_variable] at htotal
    rw [hout,Fintype.card_fin] at hf
    apply hf.trans
    rw [Nat.mul_assoc] at htotal
    exact (Nat.add_le_add_right (Nat.add_le_add_left hsum 1) _).trans htotal

/-- All chosen rounds have one depth-polynomial gate bound. The catalogs
may be prepared recursively from the preceding relative types. -/
theorem finiteRound_frames (enum : Fin q ≃ I) (e : PaidIdentity K D m)
    (initial : Finset (HyperbolicHost I)) (round : ℕ → Finset (HyperbolicHost I) → Pattern I D)
    (b : ℕ) :
    ∃ C k : ℕ, ∀ (j : Fin b) (d : ℕ), 1 ≤ d →
      let S := siteCatalogs e initial round j
      ∃ f, MotionRow enum (round j S) e S d f ∧ f.size ≤ C*(d+1)^k := by
  choose C k h using fun j : Fin b =>
    motionRow_frames enum (round j (siteCatalogs e initial round j)) e (siteCatalogs e initial round j)
  refine ⟨Finset.univ.sup C,Finset.univ.sup k,?_⟩
  intro j d hd
  obtain ⟨f,hf,hs⟩ := h j d hd
  exact ⟨f,hf,hs.trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ j))
    (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ j))))⟩

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicRelativeBank.lean
section

/-!
# Successor rows for inserted terminals and bank sites

The relative seed address and the bank site are a single finite lookup key.
Their canonical chart fixes the lifted position before any counts are known.
The output row applies the shared seed translation to this position and
records the resulting tile together with its next-catalog index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Fixed chart position of an inserted public site, indexed by bin and bank site. -/
noncomputable def bankPoint (p : Pattern I D) (e : PaidIdentity K D m) (t : Fin p.bins × BankSite e) :
    HyperbolicHost I := (p.chart t.1).atSite (bankPosition e t.2)

/-- The catalog index of an inserted site is chosen independently of its
seed tile, histogram and private bits. -/
noncomputable def bankIndex (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (t : Fin p.bins × BankSite e) : ↥(p.nextSites e S) :=
  ⟨normalize (bankPoint p e t),
   Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)⟩

/-- The type emitted from the finite key names the exact position in the
posttranslated tile, on its boundary as well as in its interior. -/
theorem bankIndex_exact (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (t : Fin p.bins × BankSite e) (shift : I → gamma 1) :
    (bankIndex p e S t).val = normalize (translatePoint shift (bankPoint p e t)) :=
  (normalize_translate shift (bankPoint p e t)).symm

/-- Semantics of an inserted site descriptor. The input contains just the
one-hot seed/site key and the actual output-level tile of the seed. -/
def BankRow (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ) (f : Frame ((Fin p.bins × BankSite e) ⊕ ProductSlots q d)
      (ProductSlots q d ⊕ ↥(p.nextSites e S))) : Prop :=
  ∀ t (shift : I → gamma 1),
    f.eval (Sum.elim (fun v => decide (v=t)) (productWires d fun i => (shift (enum i) : Deck d))) =
      Sum.elim (tileWord enum d (translatePoint shift (bankPoint p e t))) (fun v => decide (v = bankIndex p e S t))

private noncomputable def zeroTileInputs (T : Type*) [Fintype T] (q d : ℕ) :
    Frame (T ⊕ ProductSlots q d) (T ⊕ (ProductSlots q d ⊕ ProductSlots q d)) :=
  (Frame.initial id).step (fun j => match j with
    | .inl t => .input (.inl t)
    | .inr (.inl s) => .input (.inr s)
    | .inr (.inr s) => .const (deckWires d 1 s.2))

private theorem zeroTileInputs_size (T : Type*) [Fintype T] (q d : ℕ) :
    (zeroTileInputs T q d).size ≤ Fintype.card T + 180*q*(d+1) := by
  unfold zeroTileInputs
  apply (Frame.step_size_le _ _ 1 ?_).trans
  · simp [ProductSlots,Slots,Cover.AddressCircuit.width]; ring_nf; exact le_rfl
  · rintro (t | s | s) <;> rfl

set_option maxHeartbeats 1200000 in
/-- One circuit for all seed addresses and profile sites at the indicated depth.
The fixed chart lookup and modular deck multiplication have polynomial cost. -/
theorem bankRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, BankRow enum p e S d f ∧ f.size ≤ C*(d+1)^k := by
  let T := Fin p.bins × BankSite e
  let g (_ : Fin q) : Cover.Frame.SL := 1
  have hg (i) : Cover.Frame.Clears (g i) 0 := Cover.Frame.clears_lattice 1 (Subgroup.one_mem _)
  obtain ⟨M,k,h⟩ := geometricPackRow_frames (T := T) (I := ↥(p.nextSites e S)) hg
  simp only [Nat.mul_zero,Nat.add_zero] at h
  let B : TimeBound := .const (Fintype.card T) + .const (180*q) * TimeBound.variable +
    .const M * TimeBound.variable^k
  obtain ⟨C,u,_,_,hB⟩ := B.growth
  refine ⟨C,u,?_⟩
  intro d hd
  let types (t : T) (i : Fin q) := (bankPoint p e t (enum i)).toSL2R
  let classify (t : T) (_ : Fin q → Cover.Frame.SL) (v : ↥(p.nextSites e S)) := decide (v = bankIndex p e S t)
  obtain ⟨row,hs,he⟩ := h d hd (Equiv.refl _) types classify
  refine ⟨row.subst (zeroTileInputs T q d),?_,?_⟩
  · intro t shift
    let v := Sum.elim (fun s : T => decide (s=t)) (productWires d fun i => (shift (enum i) : Deck d))
    have hread : (zeroTileInputs T q d).eval v = rowInput t (fun i => (shift (enum i) : Deck d)) (fun _ => (1 : Deck d)) := by
      funext j
      rcases j with t | s | s <;> simp [zeroTileInputs,v,rowInput,productWires,Expr.eval]
    change (row.subst _).eval v = _
    funext j
    rw [Frame.subst_eval,hread]
    have hout := he t (fun i => shift (enum i)) (fun _ => (1 : gamma 1))
    simp only [g,Equiv.refl_apply,map_one,one_mul,QuotientGroup.mk_one] at hout
    refine (congrFun hout j).trans ?_
    rcases j with ⟨i,s⟩ | v
    · change deckWires _ (Cover.Frame.frameCarry (gammaSL 1 (shift (enum i)) * types t i) : Deck _) s = _
      rw [Cover.Frame.frameCarry,mul_smul,UpperHalfPlane.toSL2R_smul_I]
      rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,classify,decide_eq_true_eq]
  · rw [Frame.subst_size]
    have bound := hB (d+1) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_variable,
      TimeBound.eval_const] at bound
    exact (Nat.add_le_add (zeroTileInputs_size T q d) hs).trans bound

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicRelativeBatch.lean
section

/-!
# Parallel site reconstruction on stable public row numbers

All retained sites of a copy read the very same selected motion and deck
translation. All inserted sites of a seed read the same bin and output tile.
A bank-site tag is hardwired by its row in the seed's fixed bank rectangle.
The batch uses one depth-polynomial gate allowance for each reserved site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Shared per-copy fields, retained per-site fields and shared per-seed fields. -/
abbrev BatchPorts (q : ℕ) (p : Pattern I D) (S : Finset (HyperbolicHost I)) (d copies sites seeds : ℕ) :=
  (Fin copies × (Fin p.moves ⊕ ProductSlots q (d+2*p.depth))) ⊕
  (Fin sites × (↥S ⊕ ProductSlots q (d+2*p.depth+2*p.depth))) ⊕
  (Fin seeds × (Fin p.bins ⊕ ProductSlots q (d+2*p.depth)))

/-- Numbering used by the packed site rows, including padding and all fixed bank sites. -/
noncomputable def siteOrdinal (e : PaidIdentity K D m) (sites seeds : ℕ) :
    Fin sites ⊕ (Fin seeds × BankSite e) ≃ Fin (StaticRows.siteCapacity e sites seeds) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _)
    (Fintype.equivFin (BankSite e))).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Wiring of one old site. Its selected candidate and shift are shared with
all other sites whose stable numbers belong to the same copy. -/
def oldPin (q : ℕ) (p : Pattern I D) (S : Finset (HyperbolicHost I)) (d : ℕ)
    {copies sites seeds : ℕ} (home : Fin sites → Fin copies) (r : Fin sites) :
    Fin p.moves ⊕ (↥S ⊕ (ProductSlots q (d+2*p.depth) ⊕ ProductSlots q (d+2*p.depth+2*p.depth))) →
      BatchPorts q p S d copies sites seeds
  | .inl n => .inl (home r,.inl n)
  | .inr (.inl t) => .inr (.inl (r,.inl t))
  | .inr (.inr (.inl s)) => .inl (home r,.inr s)
  | .inr (.inr (.inr s)) => .inr (.inl (r,.inr s))

/-- Read the seed bin and tile and form the joint bin/site tag of this bank row. -/
noncomputable def bankRead (q : ℕ) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds) (v : BankSite e) :
    Frame (BatchPorts q p S d copies sites seeds) ((Fin p.bins × BankSite e) ⊕ ProductSlots q (d+2*p.depth)) :=
  (Frame.initial id).step fun j => match j with
    | .inl (k,u) => if u=v then .input (.inr (.inr (a,.inl k))) else .const false
    | .inr s => .input (.inr (.inr (a,.inr s)))

private theorem bankRead_size (q : ℕ) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds) (v : BankSite e) :
    (bankRead q p e S d copies sites a v).size ≤ p.bins*Fintype.card (BankSite e) + 90*q*(d+2*p.depth+1) := by
  unfold bankRead
  apply (Frame.step_size_le _ _ 1 ?_).trans_eq
  · simp [ProductSlots,Slots,Cover.AddressCircuit.width]; ring
  · rintro (⟨k,u⟩ | s)
    · by_cases h : u=v <;> simp [h,Expr.size]
    · rfl

/-- Correctness of the hardwired bank-site tag requires only the seed bin and its tile. -/
theorem bankRead_eval (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds)
    (v : BankSite e) (z : BatchPorts q p S d copies sites seeds → Bool)
    (k : Fin p.bins) (shift : I → gamma 1)
    (hz : ∀ s, z (.inr (.inr (a,s))) = Sum.elim (fun u => decide (u=k))
      (productWires _ fun i => (shift (enum i) : Deck _)) s) :
    (bankRead q p e S d copies sites a v).eval z =
      Sum.elim (fun u => decide (u=(k,v))) (productWires _ fun i => (shift (enum i) : Deck _)) := by
  funext j
  rcases j with ⟨h,u⟩ | s
  · by_cases he : u=v
    · subst u
      simp [bankRead,Expr.eval,hz]
    · simp [bankRead,he,Expr.eval]
  · simp [bankRead,Expr.eval,hz]

/-- Physical output of any occupied site row. Each premise describes just the
fields read by this row, so arbitrary padding rows never require catalog data. -/
structure BatchRows (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ) {copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    (f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))) : Prop where
  /-- Semantics at an occupied retained row. -/
  old : ∀ (z : BatchPorts q p S d copies sites seeds → Bool) r n shift x (hx : normalize x ∈ S),
    z ∘ oldPin q p S d home r = Sum.elim (fun u => decide (u=n)) (siteInput enum S _ _ shift x hx) →
      ∀ j, f.eval z (siteOrdinal e sites seeds (.inl r),j) =
        Sum.elim (tileWord enum _ (moved p n shift x)) (fun t => decide (t = movedIndex p e S n shift x hx)) j
  /-- Semantics at an occupied seed rectangle. -/
  bank : ∀ (z : BatchPorts q p S d copies sites seeds → Bool) a v k (shift : I → gamma 1),
    (∀ s, z (.inr (.inr (a,s))) = Sum.elim (fun u => decide (u=k))
      (productWires _ fun i => (shift (enum i) : Deck _)) s) →
      ∀ j, f.eval z (siteOrdinal e sites seeds (.inr (a,v)),j) =
        Sum.elim (tileWord enum _ (translatePoint shift (bankPoint p e (k,v))))
          (fun t => decide (t = bankIndex p e S (k,v))) j

set_option maxHeartbeats 1200000 in
/-- The gate bound is linear in the number of reserved sites times a fixed
polynomial in the cover depth. There is no multiplicative bit-width or tile-count scan. -/
theorem batchRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ (copies sites seeds : ℕ) (home : Fin sites → Fin copies),
      ∃ f, BatchRows enum p e S d (seeds := seeds) home f ∧
        f.size ≤ (1 + StaticRows.siteCapacity e sites seeds) * C * (d+1)^k := by
  obtain ⟨M,u,hM⟩ := motionRow_frames enum p e S
  obtain ⟨B,v,hB⟩ := bankRow_frames enum p e S
  let l : TimeBound := TimeBound.variable + .const (2*p.depth)
  let bound : TimeBound := 1 + .const M * TimeBound.variable^u + .const (p.bins*Fintype.card (BankSite e)) +
    .const (90*q)*l + .const B*l^v
  obtain ⟨C,k,hC,_,hc⟩ := bound.growth
  refine ⟨C,k,?_⟩
  intro d hd copies sites seeds home
  let o := d+2*p.depth
  obtain ⟨old,hold,hs⟩ := hM d hd
  obtain ⟨bank,hbank,ht⟩ := hB o (by dsimp [o]; omega)
  let Row := Fin sites ⊕ (Fin seeds × BankSite e)
  let Y := ProductSlots q o ⊕ ↥(p.nextSites e S)
  let lane : Row → Frame (BatchPorts q p S d copies sites seeds) Y := Sum.elim
    (fun r => old.subst (Frame.initial (oldPin q p S d home r)))
    (fun a => bank.subst (bankRead q p e S d copies sites a.1 a.2))
  obtain ⟨out,hout,he⟩ := exists_parallelFrames (out := fun _ : Row => Y) lane
  refine ⟨out.select (fun j => ⟨(siteOrdinal e sites seeds).symm j.1,j.2⟩),⟨?_,?_⟩,?_⟩
  · intro z r n shift x hx hz j
    rw [Frame.select_eval,Equiv.symm_apply_apply,he]
    change (old.subst (Frame.initial (oldPin q p S d home r))).eval z j = _
    have read : (Frame.initial (oldPin q p S d home r)).eval z = z ∘ oldPin q p S d home r :=
      funext (Frame.initial_eval _ _)
    rw [Frame.subst_eval,read,hz]
    exact congrFun (hold n shift x hx) j
  · intro z a v k shift hz j
    rw [Frame.select_eval,Equiv.symm_apply_apply,he]
    change (bank.subst (bankRead q p e S d copies sites a v)).eval z j = _
    rw [Frame.subst_eval,bankRead_eval enum p e S d copies sites a v z k shift hz]
    exact congrFun (hbank (k,v) shift) j
  · have hl : l.eval (d+1) = o+1 := by simp [l,o]; omega
    have hb := hc (d+1) (by omega)
    simp only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,hl] at hb
    have hlane (r : Row) : (lane r).size ≤ C*(d+1)^k := by
      rcases r with r | ⟨a,v⟩
      · change (old.subst (Frame.initial _)).size ≤ _
        rw [Frame.subst_size,Frame.initial_size,zero_add]
        omega
      · change (bank.subst (bankRead q p e S d copies sites a v)).size ≤ _
        rw [Frame.subst_size]
        have h := bankRead_size q p e S d copies sites a v
        change _ ≤ p.bins*Fintype.card (BankSite e) + 90*q*(o+1) at h
        omega
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlane i)
    have hcard : Fintype.card Row = StaticRows.siteCapacity e sites seeds :=
      (Fintype.card_congr (siteOrdinal e sites seeds)).trans (Fintype.card_fin _)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard] at hsum
    have hone : 1 ≤ C*(d+1)^k := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hC.ne' (pow_ne_zero _ (by omega)))
    rw [Frame.select_size,add_mul,one_mul,Nat.add_mul,Nat.mul_assoc]
    exact hout.trans (Nat.add_le_add hone hsum)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end
