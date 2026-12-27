-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBankInheritedRead
import OAI.Computability.BorderVNP.PackedCellAddressRead
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.BranchCurveComponentField
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.DiagonalPostInputMap
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.RoutingISACallModel

-- OAI/Computability/BorderVNP/PackedBankInheritedWidths.lean
section

/-! # Cable and external port widths at an inherited site

Each band of an incident input cable has its own physical wire in the combining
output. For a selected loop the old table reads the source hook, so the second
hook can increase the total physical width. Every external port keeps its width
and its inherited attachment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Total width of the distinct cables incident at a site, counting a loop once. -/
noncomputable def incidentWidth (N : Network D P bits) (v : N.Site) : ℕ :=
  ∑ c : Incident N v, N.width c.val

/-- Total width of the external ports attached to a site. -/
noncomputable def portWidth [Fintype P] (N : Network D P bits) (v : N.Site) : ℕ :=
  ∑ t : {t : P // N.attach t = v}, bits t.val

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm) (v : p.layout.Site)

/-- A retained wire or a chosen hook remembers both the original cable and its band. -/
theorem oldBandWire_injective :
    Function.Injective (fun s : Incident p.layout v × Band D =>
      oldBandWire e p bin perm positive first q v s.1 s.2) := by
  let G := (output e p bin perm positive first q).layout
  let recover : G.Edge → Option (p.layout.Edge × Band D) :=
    Sum.elim (Sum.elim (fun z => some z.val) (fun z => some z.val))
      (Sum.elim (fun z => some z.val) (fun _ => none))
  have decodes (c : Incident p.layout v) (b : Band D) :
      recover (oldBandWire e p bin perm positive first q v c b).val = some (c.val,b) := by
    unfold oldBandWire
    split
    · split <;> rfl
    · rfl
  rintro ⟨c,b⟩ ⟨c',b'⟩ h
  have hpair := Option.some.inj ((decodes c b).symm.trans
    ((congrArg (fun z : Incident G (.inl v) => recover z.val) h).trans (decodes c' b')))
  have hb : b = b' := congrArg Prod.snd hpair
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) hb

/-- The physical cables at the inherited site contain all incident input bits. -/
theorem output_incidentWidth_le : incidentWidth p.layout v ≤
    incidentWidth (output e p bin perm positive first q).layout (.inl v) := by
  let bandWidth (s : Incident p.layout v × Band D) :=
    (layout p.layout bin perm m).width (s.1.val,s.2)
  have sumWidth : (∑ s, bandWidth s) = incidentWidth p.layout v := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => p.layout.sum_bands_width (label p.layout bin perm m) c.val
  rw [← sumWidth]
  exact Finset.sum_le_sum_of_injOn _ (oldBandWire_injective e p bin perm positive first q v).injOn
    (Finset.subset_univ _) (fun s _ => (oldBandWire_width e p bin perm positive first q v s.1 s.2).symm.le)
    (fun _ _ _ => Nat.zero_le _)

/-- The output has precisely the original external port width at each inherited site. -/
theorem output_portWidth [Fintype P] :
    portWidth (output e p bin perm positive first q).layout (.inl v) = portWidth p.layout v := by
  let G := (output e p bin perm positive first q).layout
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  exact Fintype.sum_equiv ports _ _ fun _ => rfl

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedAddresses.lean
section

/-! # Stable order of the incidence words staged at a retained site

Regard each site as a virtual cell with zero staging. Its one shared word
for every loop comes first. All nonloop endpoints and attached ports follow
in the existing public endpoint order. The word starts are therefore
exactly the canonical outputs of the cell address pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- The total length of the virtual site's canonical incoming array. -/
noncomputable def incoming := guessedSize N id v + suppliedSize N id v

/-- An exterior port word attached to the specified fine site. -/
abbrev Attached := {u : P // N.attach u = v}

/-- Start of a cable in the virtual site's incoming array, counting each self-loop once. -/
noncomputable def wireStart (z : Incident N v) : ℕ := wireBase N id v edgeID portID (fun _ => 0) ⟨v,rfl⟩ z

/-- Start of an attached exterior port in the same virtual array. -/
noncomputable def portStart (u : Attached N v) : ℕ := portBase N id v edgeID portID (fun _ => 0) ⟨v,rfl⟩ u

/-- Each physical input lane of a fine site's own tensor table. -/
abbrev InputLane := (Σ z : Incident N v, Fin (N.width z.val)) ⊕ (Σ u : Attached N v, Fin (bits u.val))

private abbrev GroupLane := (Σ z : N.InsideEdge id v, Fin (N.width z.val)) ⊕
  (Σ u : Supplied N id v, Fin (suppliedWidth N id v u))

private noncomputable def group : InputLane N v ≃ GroupLane N v where
  toFun
    | .inr ⟨u,k⟩ => .inr ⟨.inr u,k⟩
    | .inl ⟨z,k⟩ =>
      if h : N.src z.val = N.dst z.val then
        .inl ⟨⟨z.val,by rcases z.property with h'|h' <;> simp_all⟩,k⟩
      else .inr ⟨.inl ⟨⟨z.val,h⟩,z.property⟩,k⟩
  invFun
    | .inl ⟨z,k⟩ => .inl ⟨⟨z.val,.inl z.property.1⟩,k⟩
    | .inr ⟨.inl u,k⟩ => .inl ⟨⟨u.val.val,u.property⟩,k⟩
    | .inr ⟨.inr u,k⟩ => .inr ⟨u,k⟩
  left_inv := by
    rintro (⟨z,k⟩ | ⟨u,k⟩)
    · dsimp only
      by_cases h : N.src z.val = N.dst z.val <;> simp only [h,dite_true,dite_false]
    · rfl
  right_inv := by
    rintro (⟨z,k⟩ | ⟨u,k⟩)
    · dsimp only
      have h : N.src z.val = N.dst z.val := z.property.1.trans z.property.2.symm
      simp only [h,dite_true]
    · rcases u with u | u
      · dsimp only
        have h : N.src u.val.val ≠ N.dst u.val.val := u.val.property
        simp only [h,dite_false]
      · rfl

/-- Address bijection in the canonical physical order, including zero-width rows. -/
noncomputable def sourceOrder : InputLane N v ≃ Fin (incoming N v) :=
  (group N v).trans ((Equiv.sumCongr
    (CellSlabs.ordinal (guessedRow N id v edgeID) (fun z => N.width z.val))
    (CellSlabs.ordinal (suppliedRow N id v edgeID portID) (suppliedWidth N id v))).trans finSumFinEquiv)

omit [Fintype P] in
private theorem external_zero : externalBase N id v (fun _ => 0) = guessedSize N id v := by
  simp [externalBase,siteSize]

/-- The cable address computed by the virtual-cell view is the stable ordered lane. -/
theorem wireOrdinal (z : Incident N v) (k : Fin (N.width z.val)) :
    (sourceOrder N edgeID portID v (.inl ⟨z,k⟩)).val = wireStart N edgeID portID v z+k.val := by
  by_cases h : N.src z.val = N.dst z.val
  · simp [sourceOrder,group,h,wireStart,wireBase,Equiv.trans_apply]
    rfl
  · simp [sourceOrder,group,h,wireStart,wireBase,Equiv.trans_apply,external_zero,Nat.add_assoc]
    rfl

/-- An attached port's ordinal follows the same external base used by the public lookup. -/
theorem portOrdinal (u : Attached N v) (k : Fin (bits u.val)) :
    (sourceOrder N edgeID portID v (.inr ⟨u,k⟩)).val = portStart N edgeID portID v u+k.val := by
  simp [sourceOrder,group,portStart,portBase,Equiv.trans_apply,external_zero,Nat.add_assoc]
  rfl

/-- End of every cable row, also when no lane is present to witness its fit. -/
theorem wireEnd_le (z : Incident N v) : wireStart N edgeID portID v z+N.width z.val ≤ incoming N v := by
  unfold wireStart wireBase
  split
  · exact (CellSlabs.end_le_capacity _ _ _).trans (Nat.le_add_right _ _)
  · rw [external_zero,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- End of every attached port row, including zero-width ports. -/
theorem portEnd_le (u : Attached N v) : portStart N edgeID portID v u+bits u.val ≤ incoming N v := by
  rw [portStart,portBase,external_zero,Nat.add_assoc]
  exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedRelabel.lean
section

/-! # Incidence addresses in an injectively named singleton cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses
open private endRow from OAI.Computability.BorderVNP.DiagonalPostInputMap
open scoped Classical

variable {D s m n : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (v : N.Site)

private def loops : N.InsideEdge siteID (siteID v) ≃ N.InsideEdge id v :=
  Equiv.subtypeEquivRight fun e => by simp

private def boundary : Boundary N siteID (siteID v) ≃ Boundary N id v where
  toFun e := ⟨⟨e.val.val,by simpa using e.val.property⟩,by simpa using e.property⟩
  invFun e := ⟨⟨e.val.val,by simpa using e.val.property⟩,by simpa using e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def supplied : Supplied N siteID (siteID v) ≃ Supplied N id v :=
  Equiv.sumCongr (boundary N siteID v) (Equiv.subtypeEquivRight fun p => by simp)

private theorem supplied_width (u : Supplied N siteID (siteID v)) :
    suppliedWidth N id v (supplied N siteID v u) = suppliedWidth N siteID (siteID v) u := by
  cases u <;> rfl

private theorem supplied_row (u : Supplied N siteID (siteID v)) :
    suppliedRow N id v edgeID portID (supplied N siteID v u) =
    suppliedRow N siteID (siteID v) edgeID portID u := by
  rcases u with e | p
  · by_cases hs : N.src e.val.val = v <;> simp [supplied,suppliedRow,endRow,boundary,hs]
  · rfl

private theorem sum_equiv {A B : Type*} {a : Fintype A} {b : Fintype B}
    (π : A ≃ B) (f : A → ℕ) (g : B → ℕ) (h : ∀ x, f x = g (π x)) :
    ∑ x ∈ @Finset.univ A a, f x = ∑ y ∈ @Finset.univ B b, g y :=
  @Fintype.sum_equiv _ _ ℕ a b _ π f g h

/-- Relabeling a singleton cell by its public site slot preserves its total loop width. -/
theorem guessed_relabel : guessedSize N siteID (siteID v) = guessedSize N id v := by
  unfold guessedSize
  exact sum_equiv (loops N siteID v) (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl)

/-- Relabeling the site preserves the total of all nonloop incident and attached words. -/
theorem supplied_relabel [Fintype P] : suppliedSize N siteID (siteID v) = suppliedSize N id v := by
  unfold suppliedSize
  exact sum_equiv (supplied N siteID v) (suppliedWidth N siteID (siteID v)) (suppliedWidth N id v)
    fun u => (supplied_width N siteID v u).symm

private theorem start_equiv {A B : Type*} {a : Fintype A} {b : Fintype B}
    (π : A ≃ B) (r : A ↪ ℕ) (t : B ↪ ℕ) (f : A → ℕ) (g : B → ℕ)
    (hr : ∀ x, t (π x) = r x) (hw : ∀ x, g (π x) = f x) (x : A) :
    @CellSlabs.start _ a r f x = @CellSlabs.start _ b t g (π x) := by
  apply @Fintype.sum_equiv _ _ ℕ a b _ π
  intro y
  simp only [hr,hw]

/-- Cable bases computed with static site-row names agree with the intrinsic site's address. -/
theorem wire_relabel [Fintype P] (z : Incident N v) :
    wireBase N siteID (siteID v) edgeID portID (fun _ => 0) ⟨v,rfl⟩ z =
    wireStart N edgeID portID v z := by
  by_cases h : N.src z.val = N.dst z.val
  · simp only [wireBase,wireStart,h,id_eq,dite_true]
    exact start_equiv (loops N siteID v) (guessedRow N siteID (siteID v) edgeID) (guessedRow N id v edgeID)
      (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl) (fun _ => rfl) _
  · simp only [wireBase,wireStart,Function.Embedding.apply_eq_iff_eq,h,id_eq,dite_false,externalBase,
      siteSize,Finset.sum_const_zero,Nat.add_zero,guessed_relabel]
    congr 1
    apply start_equiv (supplied N siteID v) _ _ _ _ (supplied_row N siteID edgeID portID v) (supplied_width N siteID v)

/-- Exterior port bases computed using static site rows agree with the intrinsic addresses. -/
theorem port_relabel [Fintype P] (p : Attached N v) :
    portBase N siteID (siteID v) edgeID portID (fun _ => 0) ⟨v,rfl⟩ p =
    portStart N edgeID portID v p := by
  simp only [portStart,portBase,externalBase,siteSize,Finset.sum_const_zero,Nat.add_zero,guessed_relabel]
  congr 1
  apply start_equiv (supplied N siteID v) _ _ _ _ (supplied_row N siteID edgeID portID v) (supplied_width N siteID v)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenHookCellBank.lean
section

/-!
# Hook equality records in the concrete compact cell bank

At either end of a hook, one equality record reads the appropriate slice of
that fine site's staging area and the actual physical wire. An internal
wire reads its canonical shared guess; a crossing wire reads the cell's
supplied endpoint word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing CellSparse

/-- Relative start in the old site or the crossing-terminal staging word. -/
def CutDescriptor.stageOffset (d : CutDescriptor) (oldEnd : Bool) : ℕ :=
  if oldEnd then d.localStart else d.ordinal

variable {D edges ports sites : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (L : Network D P bits)
variable {C : Type} (cell : L.Site → C) (c : C) (edgeID : L.Edge ↪ Fin edges) (portID : P ↪ Fin ports)
variable (siteID : L.Site ↪ Fin sites) (aux : L.Site → ℕ)
variable (v : {v : L.Site // cell v = c}) (wire : {e : L.Edge // L.src e = v.val ∨ L.dst e = v.val})

/-- One fine site's staged word and its incident hook are tied inside the same cell's bank. -/
noncomputable def stagedHookRecord (d : CutDescriptor) (oldEnd : Bool) (base : ℕ) : Record :=
  let stage : Port := ⟨CellAddresses.siteBase L cell c siteID aux v + base,0,1⟩
  let canonical : Port := ⟨CellAddresses.wireBase L cell c edgeID portID aux v wire,0,1⟩
  d.hookRow oldEnd 1 stage canonical

/-- Exact sparse-record semantics on the three physical stack blocks, for both fine ends
and both internal and crossing physical hook cables. -/
theorem stagedHookRecord_valid (d : CutDescriptor) (oldEnd : Bool) (base : ℕ)
    (hw : L.width wire.val = d.span) (hroom : base + d.stageOffset oldEnd + d.span ≤ aux v.val)
    (boxes : List (List Factor)) (guessed : Fin (CellAddresses.guessedSize L cell c) → Bool)
    (staged : Fin (CellAddresses.siteSize L cell c aux) → Bool)
    (supplied : Fin (CellAddresses.suppliedSize L cell c) → Bool) :
    (stagedHookRecord L cell c edgeID portID siteID aux v wire d oldEnd base).Valid boxes
      (lookup (CellAddresses.bank L cell c aux guessed staged supplied)) ↔
    ∀ i : Fin d.span, CellAddresses.siteWords L cell c siteID aux staged v
        ⟨base + d.stageOffset oldEnd + i.val,by omega⟩ =
      (CellAddresses.wire L cell c edgeID portID v wire (Fin.cast hw.symm i)).elim guessed supplied := by
  let read := lookup (CellAddresses.bank L cell c aux guessed staged supplied)
  let stage : Port := ⟨CellAddresses.siteBase L cell c siteID aux v + base,0,1⟩
  let canonical : Port := ⟨CellAddresses.wireBase L cell c edgeID portID aux v wire,0,1⟩
  let sp := if oldEnd then d.oldPort stage else d.terminalPort stage
  have hs (i : Fin d.span) : read (sp.atBit 0 i.val) =
      CellAddresses.siteWords L cell c siteID aux staged v ⟨base + d.stageOffset oldEnd + i.val,by omega⟩ := by
    have he : sp.atBit 0 i.val = CellAddresses.siteBase L cell c siteID aux v + (base + d.stageOffset oldEnd + i.val) := by
      cases oldEnd <;> simp [sp,stage,CutDescriptor.oldPort,CutDescriptor.terminalPort,
        CutDescriptor.slice,CutDescriptor.stageOffset,Port.atBit,Nat.add_assoc]
    rw [he]
    exact CellAddresses.site_at L cell c aux siteID guessed staged supplied v ⟨base + d.stageOffset oldEnd + i.val, by omega⟩
  have hd (i : Fin d.span) : read (canonical.atBit 0 i.val) =
      (CellAddresses.wire L cell c edgeID portID v wire (Fin.cast hw.symm i)).elim guessed supplied := by
    have he : canonical.atBit 0 i.val = CellAddresses.wireBase L cell c edgeID portID aux v wire + i.val := by
      simp [canonical,Port.atBit]
    rw [he]
    exact CellAddresses.wire_at L cell c edgeID portID aux guessed staged supplied v wire (Fin.cast hw.symm i)
  change (∀ copy < 1, ∀ i < d.span, read (sp.atBit copy i) = read (canonical.atBit copy i)) ↔ _
  constructor
  · intro h i
    exact (hs i).symm.trans ((h 0 Nat.zero_lt_one i.val i.isLt).trans (hd i))
  · intro h copy hc i hi
    obtain rfl : copy = 0 := by omega
    exact (hs ⟨i,hi⟩).trans ((h ⟨i,hi⟩).trans (hd ⟨i,hi⟩).symm)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPhysicalHookBank.lean
section

/-!
# The two local staging checks on every sewn seed hook

The old end and inserted terminal are addressed separately in their own
cells. The layout supplies the physical hook and the proven split width,
so the local sparse record needs only the site's staging-word base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep Packing CellSparse

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ)

/-- Site receiving one of the two local checks on an incident wire. -/
def incidentSite {H : Type} {b : H → ℕ} (N : Network D H b) (z : N.Edge) (oldEnd : Bool) : N.Site :=
  if oldEnd then N.src z else N.dst z

/-- The named physical wire at its chosen incident site. -/
def incidentWire {H : Type} {b : H → ℕ} (N : Network D H b) (z : N.Edge) (oldEnd : Bool) :
    {u : N.Edge // N.src u = incidentSite N z oldEnd ∨ N.dst u = incidentSite N z oldEnd} :=
  ⟨z,by cases oldEnd <;> simp [incidentSite]⟩

/-- Reading either endpoint's record in the compact cell stack is exactly its site staging
read equated to the guessed or supplied physical hook word. Width comes from the actual
sorted allocator; each endpoint uses its own cell and its own stage base. -/
theorem physicalHookRecord_valid (a : A) (d : Fin D)
    (u : {u : p.layout.Edge // bin u = some (perm d a)}) (source oldEnd : Bool)
    {C : Type} (cell : SiteShape e p A → C) {ns ne np : ℕ}
    (siteID : SiteShape e p A ↪ Fin ns) (edgeID : EdgeShape e p bin perm ↪ Fin ne) (portID : P ↪ Fin np)
    (aux : SiteShape e p A → ℕ) (base : ℕ) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d u source
    let v := incidentSite L z oldEnd
    let c := cell v
    let desc := descriptor p.layout bin perm m binName u (some (d,true))
    let hwidth := (hook_fields e p bin perm positive first q binName a d u source).2.2
    ∀ (room : base + desc.stageOffset oldEnd + desc.span ≤ aux v) (boxes : List (List Factor))
      (g : Fin (CellAddresses.guessedSize L cell c) → Bool) (s : Fin (CellAddresses.siteSize L cell c aux) → Bool)
      (x : Fin (CellAddresses.suppliedSize L cell c) → Bool),
      (stagedHookRecord L cell c edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire L z oldEnd) desc oldEnd base).Valid
        boxes (lookup (CellAddresses.bank L cell c aux g s x)) ↔
      ∀ i : Fin desc.span, CellAddresses.siteWords L cell c siteID aux s ⟨v,rfl⟩
        ⟨base + desc.stageOffset oldEnd + i.val,(Nat.add_lt_add_left i.isLt _).trans_le room⟩ =
        (CellAddresses.wire L cell c edgeID portID ⟨v,rfl⟩ (incidentWire L z oldEnd)
          (Fin.cast hwidth.symm i)).elim g x := by
  intro L z v c desc hw room boxes g s x
  exact stagedHookRecord_valid L cell c edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire L z oldEnd)
    desc oldEnd base hw room boxes g s x

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankSiteView.lean
section

/-! # Physical word views at the two ends of a sewn cable

Each cell supplies its internal guesses, staging bits and received words. Reading
the packed port at either end gives the corresponding site-local physical
assignment at the same cable lane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing CellSparse Shortening.StaticRows
open scoped Classical

variable {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → C)
variable (aux : N.Site → ℕ)

/-- The three blocks of the arbitrary bit assignment in each owning cell. -/
structure CellBanks where
  /-- Internal cable bits are guessed once per cell. -/
  guessed : ∀ c, Fin (CellAddresses.guessedSize N cell c) → Bool
  /-- Auxiliary words reserved for all sites in the cell. -/
  staged : ∀ c, Fin (CellAddresses.siteSize N cell c aux) → Bool
  /-- Endpoint and exterior data supplied to the owning cell. -/
  supplied : ∀ c, Fin (CellAddresses.suppliedSize N cell c) → Bool

variable {N cell aux} (W : CellBanks N cell aux) {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- The bank queried by a sparse record at a fine site. -/
noncomputable def CellBanks.read (v : N.Site) : ℕ → Bool :=
  let c := cell v
  lookup (CellAddresses.bank N cell c aux (W.guessed c) (W.staged c) (W.supplied c))

/-- The complete assignment obtained by extending the site's local physical wire values. -/
noncomputable def CellBanks.wires (v : N.Site) : N.Assignment :=
  let c := cell v
  CellAddresses.assignment N cell c edgeID portID (W.guessed c) (W.supplied c)

variable (N cell aux)

/-- The actual cable word base at the named source or destination. -/
noncomputable def cableBase (z : N.Edge) (src : Bool) : ℕ :=
  let v := incidentSite N z src
  CellAddresses.wireBase N cell (cell v) edgeID portID aux ⟨v,rfl⟩ (incidentWire N z src)

/-- The canonical contiguous bit at either end is precisely the chosen physical
assignment. Self-loops share their one guessed cable word. -/
theorem cable_read (z : N.Edge) (src : Bool) (k : Fin (N.width z)) :
    W.read (incidentSite N z src) (cableBase N cell aux edgeID portID z src+k.val) =
      W.wires edgeID portID (incidentSite N z src) z k := by
  let v := incidentSite N z src
  exact CellAddresses.assignment_at N cell (cell v) edgeID portID aux (W.guessed _) (W.staged _) (W.supplied _)
    ⟨v,rfl⟩ (incidentWire N z src) k

end Packing.BankSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySitePrefix.lean
section

/-! # Real record prefix after the public stable site sort

The final key is used only for padding. In particular the last actual site
keeps every record, even when that site denotes an inactive physical cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteOrder

open scoped Classical

variable {A : Type*} {sites : ℕ}

/-- Physical sort key, reserving one site strictly beyond all real site names. -/
def rowKey (raw : List (Fin sites × A)) (i : ℕ) : ℕ :=
  if h : i < raw.length then raw[i].1.val else sites

private def placedSite : Option (Fin sites × A) → Fin (sites+1)
  | some z => z.1.castSucc
  | none => Fin.last sites

private theorem placed_key (raw : List (Fin sites × A)) (i : ℕ) :
    (placedSite raw[i]?).val = rowKey raw i := by
  by_cases h : i < raw.length
  · simp [rowKey,h,placedSite]
  · simp [rowKey,h,placedSite]

private theorem padded_list {X : Type*} (raw : List X) {M : ℕ} (fit : raw.length ≤ M) :
    List.ofFn (fun i : Fin M => raw[i.val]?) = raw.map some ++ List.replicate (M-raw.length) none := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    rw [List.getElem_ofFn]
    by_cases h : i < raw.length
    · simp [List.getElem_append_left (by simpa using h : i < (raw.map some).length),
        List.getElem?_eq_getElem h]
    · simp [List.getElem_append_right (by simpa using Nat.le_of_not_lt h : (raw.map some).length ≤ i),
        List.getElem?_eq_none (by omega : raw.length ≤ i)]

private theorem real_rows (t : Fin sites) (raw : List (Fin sites × A)) (pads : ℕ) :
    (((raw.map some ++ List.replicate pads none).filter (fun x => decide (placedSite x = t.castSucc))).map
      (fun x : Option (Fin sites × A) => x.map Prod.snd)) = (raw.filterMap (fun z => if z.1=t then some z.2 else none)).map some := by
  induction raw with
  | nil => simp [placedSite,Ne.symm (Fin.castSucc_ne_last t)]
  | cons z zs ih =>
    by_cases h : z.1 = t <;> simp_all [placedSite]

private theorem padding_rows (raw : List (Fin sites × A)) (pads : ℕ) :
    (((raw.map some ++ List.replicate pads none).filter (fun x => decide (placedSite x = Fin.last sites))).map
      (fun x : Option (Fin sites × A) => x.map Prod.snd)) = List.replicate pads none := by
  induction raw with
  | nil => simp [placedSite]
  | cons z zs ih =>
    have hz : placedSite (some z) ≠ Fin.last sites := Fin.castSucc_ne_last _
    simpa only [List.map_cons,List.cons_append,List.filter_cons,decide_eq_false hz,
      Bool.false_eq_true,↓reduceIte] using ih

private theorem take_indices {X : Type*} {M k : ℕ} (fit : k ≤ M) (f : Fin M → X) :
    (List.ofFn f).take k = List.ofFn (fun i : Fin k => f (Fin.castLE fit i)) := by
  apply List.ext_getElem
  · simp [fit]
  · intro i hi hj; simp

/-- The real output prefix of a full padded sorting network is the site-major
concatenation of the chronological per-site records. The theorem covers
empty lists, empty sites, and repeated words at the same site. -/
theorem sorted_prefix (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val) :
    List.ofFn (fun j : Fin raw.length => raw[(π (Fin.castLE fit j)).val]?.map Prod.snd) =
      ((List.finRange sites).flatMap
        (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))).map some := by
  let f := fun i : Fin M => raw[i.val]?
  let proj := fun x : Option (Fin sites × A) => x.map Prod.snd
  let g := fun t : Fin sites => raw.filterMap (fun z => if z.1=t then some z.2 else none)
  have hs : Monotone fun i => 2*(placedSite (f (π i))).val*M+(π i).val := by
    simpa only [f,placed_key] using sorted
  have full := congrArg (List.map proj) (sorted_payloads placedSite f π hs)
  have expanded : List.ofFn (fun i : Fin M => proj (f (π i))) =
      ((List.finRange sites).flatMap g).map some ++ List.replicate (M-raw.length) none := by
    simpa only [f,proj,List.map_ofFn,Function.comp_def,padded_list raw fit,
      List.finRange_succ_last,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_append,List.map_flatMap,real_rows,padding_rows,g] using full
  have hlen := congrArg List.length expanded
  simp only [List.length_ofFn,List.length_append,List.length_replicate] at hlen
  have hsize : (((List.finRange sites).flatMap g).map some).length = raw.length := by omega
  rw [← take_indices fit (fun i : Fin M => proj (f (π i))),expanded]
  change (((List.finRange sites).flatMap g).map some ++ _).take raw.length = _
  rw [← hsize,List.take_append_of_le_length (le_refl _),List.take_length]

/-- Exactly the original number of real payloads is emitted by the stable sort. -/
theorem sorted_prefix_length (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val) :
    ((List.finRange sites).flatMap
      (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))).length = raw.length := by
  have eq := congrArg List.length (sorted_prefix raw fit π sorted)
  simpa only [List.length_ofFn,List.length_map] using eq.symm

/-- The row at every real output slot names an actual input row. Its payload
is precisely the word fetched at this ordinal of the site-major stream. -/
theorem sorted_prefix_get (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val)
    (j : Fin raw.length) :
    let out := (List.finRange sites).flatMap (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))
    ∃ h : (π (Fin.castLE fit j)).val < raw.length,
      out[j.val]? = some (raw[(π (Fin.castLE fit j)).val]'h).2 := by
  let out := (List.finRange sites).flatMap (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))
  have ho : j.val < out.length := (sorted_prefix_length raw fit π sorted).symm ▸ j.isLt
  let read := fun i : Fin raw.length => raw[(π (Fin.castLE fit i)).val]?.map Prod.snd
  have eq : List.ofFn read = out.map some := sorted_prefix raw fit π sorted
  have hget := congrArg (fun l : List (Option A) => l[j.val]?) eq
  have hj : j.val < (List.ofFn read).length := by simp
  have hmap : j.val < (out.map some).length := by simpa using ho
  rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hmap,List.getElem_ofFn,List.getElem_map] at hget
  have hval : raw[(π (Fin.castLE fit j)).val]?.map Prod.snd = some out[j.val] :=
    Option.some.inj hget
  have real : (π (Fin.castLE fit j)).val < raw.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at hval
    contradiction
  refine ⟨real,?_⟩
  rw [List.getElem?_eq_getElem real] at hval
  exact (List.getElem?_eq_getElem ho).trans hval.symm

end CellPacketGeometry.SiteOrder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PrivatePlacementSupplied.lean
section

/-! # The supplied prefix in the actual packed network's cell-bank addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Crossing CellAddresses Function
open private endRow from OAI.Computability.BorderVNP.DiagonalPostInputMap
open scoped Classical

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- All supplied words of all cells, including each oriented crossing incidence and
each actual attached external port. -/
abbrev SuppliedWord := (c : Fin C) × Supplied N cell c

private noncomputable def rowBounded (c : Fin C) : Supplied N cell c ↪ Fin ((m+m)+n) :=
  (((endRow N cell c edgeID).trans finSumFinEquiv.toEmbedding).sumMap
    ((Embedding.subtype _).trans portID)).trans finSumFinEquiv.toEmbedding

/-- Number supplied words first by their cell and then by the native sparse cable and
port row inside that cell. -/
noncomputable def suppliedID : SuppliedWord N cell ↪ Fin (C*((m+m)+n)) where
  toFun x := finProdFinEquiv (x.1,rowBounded N cell edgeID portID x.1 x.2)
  inj' := by
    rintro ⟨c,a⟩ ⟨c',b⟩ eq
    have parts := finProdFinEquiv.injective eq
    obtain rfl : c = c' := congrArg Prod.fst parts
    exact congrArg (Sigma.mk c) ((rowBounded N cell edgeID portID c).injective (congrArg Prod.snd parts))

/-- Width of a supplied network word, on its actual owning cell. -/
def supplyWidth (x : SuppliedWord N cell) := suppliedWidth N cell x.1 x.2

/-- In the original network's physical supplied bank, the cell-keyed total is the
sum of its true crossing and argument widths. -/
theorem dataSlabs_size (c : Fin C) :
    DataSlabs.size (fun x : SuppliedWord N cell => x.1) (supplyWidth N cell) c = suppliedSize N cell c := by
  rw [DataSlabs.size, Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · simp only [supplyWidth,suppliedSize,ite_true]
    apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    exact fun _ _ => rfl
  · intro c' _ ne; simp [ne]
  · simp

/-- The within-cell prefix in the global supplied-word table agrees exactly with the
cell-local ordinal used by the native packet-scatter and private-cell compiler. -/
theorem dataSlabs_base (c : Fin C) (a : Supplied N cell c) :
    DataSlabs.base (fun x : SuppliedWord N cell => x.1)
      ((suppliedID N cell edgeID portID).trans Fin.valEmbedding) (supplyWidth N cell) ⟨c,a⟩ =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) a := by
  rw [DataSlabs.base, CellSlabs.start, Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · apply Finset.sum_congr rfl
    intro b _
    have ib : (rowBounded N cell edgeID portID c b).val = suppliedRow N cell c edgeID portID b := rfl
    have ia : (rowBounded N cell edgeID portID c a).val = suppliedRow N cell c edgeID portID a := rfl
    change (if (finProdFinEquiv (c,rowBounded N cell edgeID portID c b)).val <
      (finProdFinEquiv (c,rowBounded N cell edgeID portID c a)).val then
      (if c = c then suppliedWidth N cell c b else 0) else 0) = _
    simp only [finProdFinEquiv_apply_val, ib, ia, Nat.add_lt_add_iff_right,ite_true]
  · intro c' _ ne
    apply Finset.sum_eq_zero; intro b _
    change (if _ then (if c' = c then _ else 0) else 0) = 0
    simp [ne]
  · simp

/-- The attached external port is an actual supplied word. Distinct port indices
remain distinct even when their sites are packed into the same cell. -/
def suppliedPort : P ↪ SuppliedWord N cell where
  toFun p := ⟨cell (N.attach p),.inr ⟨p,rfl⟩⟩
  inj' := by
    intro p q h
    let port? : SuppliedWord N cell → Option P := fun x => x.2.elim (fun _ => none) (fun a => some a.val)
    exact Option.some.inj (congrArg port? h)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDataKeys.lean
section

/-! # Recovering populated data candidates from destination keys and lanes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open private inside quotient from OAI.Computability.BorderVNP.PackedDirectoryBudget
open private liveReencode from OAI.Computability.BorderVNP.PackedDirectoryBudget

/-- A destination word names a private description, or a site in a team's live copy. -/
abbrev Layout.DestinationKey (d : Layout) := Fin d.entries ⊕ (Fin d.teams × Fin d.sites)

/-- Number of genuine lanes in the destination word. -/
def Layout.keyWidth (d : Layout) : d.DestinationKey → ℕ
  | .inl _ => d.description
  | .inr _ => d.block

/-- The two physical placement directories interpreted at the typed destination word. -/
def Layout.keyPlacement (d : Layout) (pp lp : ℕ → ℕ × ℕ) : d.DestinationKey → ℕ × ℕ
  | .inl j => pp j.val
  | .inr (t,s) => lp (t.val*d.sites+s.val)

/-- A placement-independent word together with a lane strictly within that word. -/
abbrev Layout.DestinationSlot (d : Layout) := (key : d.DestinationKey) × Fin (d.keyWidth key)

/-- A bit in the raw public candidate enumeration. Empty slices contribute no bits. -/
abbrev Layout.CandidateBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  (i : Fin d.candidates) × Fin (d.row pp lp i).width

/-- Bounds for recovering a source processor and field from its destination site and lane. -/
structure Layout.DestinationBounds (d : Layout) : Prop where
  /-- Nonempty processor tails for private data. -/
  tail : 0 < d.literal/2
  /-- Nonempty site blocks. -/
  block : 0 < d.block
  /-- At least one processor per team. -/
  processors : 0 < d.processors
  /-- An ordinary literal and at most one extra pin field per processor. -/
  fields : d.fields ≤ 2
  /-- A team's processor slots fit its sequence of site blocks. -/
  room : d.processors*d.stride ≤ d.sites*d.block

/-- Recover the raw candidate and within-row offset from the logical destination word
and its lane. No final cell number or slot base is consulted. -/
def Layout.recoverDestination (d : Layout) : d.DestinationSlot → ℕ × ℕ
  | ⟨.inl j, lane⟩ =>
    let start := j.val*d.description
    let pos := start+lane.val
    let k := pos/(d.literal/2)-start/(d.literal/2)
    (privateIndex j k,pos-(slice start d.description (d.literal/2) k).1)
  | ⟨.inr (t,site), lane⟩ =>
    let pos := site.val*d.block+lane.val
    let p := pos/d.stride
    let spacing := d.literal+(d.teams-1)*d.link
    let f := (pos%d.stride)/spacing
    let start := p*d.stride+f*spacing
    let k := site.val-start/d.block
    (d.liveIndex t p f k,pos-(slice start d.literal d.block k).1)

private theorem private_slot (d : Layout) (bounds : d.DestinationBounds) (j : Fin d.entries)
    (k : Fin 2) (e : ℕ) (he : e < (slice (j.val*d.description) d.description (d.literal/2) k).2) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (privateIndex j k,e) ∧ ∀ pp lp,
      (d.privateRow pp j k).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.privateRow pp j k).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  let start := j.val*d.description
  let sl := slice start d.description (d.literal/2) k
  let pos := sl.1+e
  obtain ⟨lo,hi,blo,bhi⟩ := inside he
  have le : start ≤ sl.1 := le_max_left ..
  have lane : pos-start < d.description := by change pos < start+d.description at hi; omega
  let x : d.DestinationSlot := ⟨.inl j,⟨pos-start,lane⟩⟩
  have back : start+(pos-start) = pos := by change start ≤ pos at lo; omega
  have block : pos/(d.literal/2) = start/(d.literal/2)+k.val := quotient bounds.tail blo bhi
  refine ⟨x,?_,fun pp lp => ⟨rfl,?_⟩⟩
  · let raw := start+(pos-start)
    let step := raw/(d.literal/2)-start/(d.literal/2)
    have hs : step = k.val := by simp only [step,raw,back,block,Nat.add_sub_cancel_left]
    change (privateIndex j step,raw-(slice start d.description (d.literal/2) step).1) = _
    rw [hs,show raw = pos from back]
    change (_,pos-sl.1) = _
    simp only [pos,Nat.add_sub_cancel_left]
  · change (pp j).2+(sl.1-start)+e = (pp j).2+(pos-start)
    dsimp only [pos]; omega

private theorem live_slot (d : Layout) (bounds : d.DestinationBounds) (t : Fin d.teams)
    (p : Fin d.processors) (f : Fin d.fields) (k : Fin (d.literal/d.block+2)) (e : ℕ)
    (he : e < (slice (p.val*d.stride+f.val*(d.literal+(d.teams-1)*d.link)) d.literal d.block k).2) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (d.liveIndex t p f k,e) ∧ ∀ pp lp,
      (d.liveRow lp t p f k).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.liveRow lp t p f k).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  let spacing := d.literal+(d.teams-1)*d.link
  let start := p.val*d.stride+f.val*spacing
  let sl := slice start d.literal d.block k
  let pos := sl.1+e
  let site := start/d.block+k.val
  have ⟨lo,hi,blo,bhi⟩ : start ≤ pos ∧ pos < start+d.literal ∧
      site*d.block ≤ pos ∧ pos < site*d.block+d.block := inside he
  have span : f.val*spacing+d.literal ≤ d.stride := by
    have hf := f.isLt
    have lim := bounds.fields
    have cases : f.val = 0 ∧ (d.fields = 1 ∨ d.fields = 2) ∨ f.val = 1 ∧ d.fields = 2 := by omega
    rcases cases with ⟨h,h'|h'⟩ | ⟨h,h'⟩ <;> simp only [h,h',Layout.stride,spacing,zero_mul,zero_add,
      one_mul,Nat.two_mul] <;> omega
  change p.val*d.stride+f.val*spacing ≤ pos at lo
  change pos < p.val*d.stride+f.val*spacing+d.literal at hi
  change site*d.block ≤ pos at blo
  change pos < site*d.block+d.block at bhi
  have pHi : pos < p.val*d.stride+d.stride := by omega
  have pLo : p.val*d.stride ≤ pos := (Nat.le_add_right ..).trans lo
  have pIdx : pos/d.stride = p.val := quotient (by omega) pLo pHi
  have offset : pos % d.stride = pos-p.val*d.stride := by
    have h := Nat.div_add_mod' pos d.stride
    rw [pIdx] at h
    omega
  have fIdx : pos % d.stride / spacing = f.val := by
    rw [offset]
    apply quotient (by dsimp only [spacing]; have := bounds.tail; omega)
    · omega
    · have : d.literal ≤ spacing := Nat.le_add_right ..
      omega
  have extent : pos < d.sites*d.block :=
    (pHi.trans_le (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right d.stride p.isLt)).trans_le bounds.room
  have siteFit : site < d.sites := (Nat.mul_lt_mul_right bounds.block).mp (blo.trans_lt extent)
  have lane : pos-site*d.block < d.block := by omega
  let x : d.DestinationSlot := ⟨.inr (t,⟨site,siteFit⟩),⟨pos-site*d.block,lane⟩⟩
  have back : site*d.block+(pos-site*d.block) = pos := by omega
  refine ⟨x,?_,fun pp lp => ⟨rfl,?_⟩⟩
  · let raw := site*d.block+(pos-site*d.block)
    let proc := raw/d.stride
    let field := (raw%d.stride)/spacing
    let start' := proc*d.stride+field*spacing
    let step := site-start'/d.block
    have hp : proc = p.val := by simp only [proc,raw,back,pIdx]
    have hf : field = f.val := by simp only [field,raw,back,fIdx]
    have hstart : start' = start := by simp only [start',hp,hf,start]
    have hs : step = k.val := by simp only [step,hstart,site,Nat.add_sub_cancel_left]
    change (d.liveIndex t proc field step,raw-(slice start' d.literal d.block step).1) = _
    rw [hp,hf,hstart,hs,show raw = pos from back]
    change (_,pos-sl.1) = _
    simp only [pos,Nat.add_sub_cancel_left]
  · change (lp (t.val*d.sites+site)).2+(sl.1-site*d.block)+e = (lp (t.val*d.sites+site)).2+(pos-site*d.block)
    have lb : site*d.block ≤ sl.1 := le_max_right ..
    dsimp only [pos]; omega

private theorem width_eq (d : Layout) (pp lp : ℕ → ℕ × ℕ) (i : ℕ) :
    (d.row pp lp i).width = (d.row (fun _ => (0,0)) (fun _ => (0,0)) i).width := by
  unfold Layout.row
  split <;> rfl

private theorem slot_exists (d : Layout) (bounds : d.DestinationBounds) (i : Fin d.candidates) (e : ℕ)
    (he : e < (d.row (fun _ => (0,0)) (fun _ => (0,0)) i).width) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (i.val,e) ∧ ∀ pp lp,
      (d.row pp lp i).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.row pp lp i).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  by_cases privateRow : i.val < 2*d.entries
  · let j : Fin d.entries := ⟨i.val/2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)⟩
    let k : Fin 2 := ⟨i.val%2, Nat.mod_lt _ (by decide)⟩
    have eq : privateIndex j k = i.val := Nat.div_add_mod i.val 2
    rw [← eq,(d.row_privateIndex _ _ j k).2] at he
    obtain ⟨x,hx,hh⟩ := private_slot d bounds j k e he
    refine ⟨x,hx.trans (congrArg (·,e) eq),fun pp lp => ?_⟩
    rw [← eq,(d.row_privateIndex pp lp j k).2]
    exact hh pp lp
  · let n := i.val-2*d.entries
    let pieces := d.literal/d.block+2
    let u := n/pieces
    let a := u/d.fields
    have hn : n < d.teams*d.processors*d.fields*pieces := by
      have hi := i.isLt
      change i.val < 2*d.entries + d.teams*d.processors*d.fields*pieces at hi
      dsimp only [n]; omega
    have hp : 0 < pieces := Nat.zero_lt_succ _
    have hf : 0 < d.fields := by
      by_contra! hz
      rw [show d.fields = 0 from by omega, Nat.mul_zero, Nat.zero_mul] at hn
      omega
    have hu : u < d.teams*d.processors*d.fields := (Nat.div_lt_iff_lt_mul hp).mpr hn
    have ha : a < d.teams*d.processors := (Nat.div_lt_iff_lt_mul hf).mpr hu
    let t : Fin d.teams := ⟨a/d.processors,(Nat.div_lt_iff_lt_mul bounds.processors).mpr ha⟩
    let p : Fin d.processors := ⟨a%d.processors,Nat.mod_lt _ bounds.processors⟩
    let f : Fin d.fields := ⟨u%d.fields,Nat.mod_lt _ hf⟩
    let k : Fin pieces := ⟨n%pieces,Nat.mod_lt _ hp⟩
    have eq : d.liveIndex t p f k = i.val := liveReencode d i (by omega)
    rw [← eq,(d.row_liveIndex _ _ t p f k).2] at he
    obtain ⟨x,hx,hh⟩ := live_slot d bounds t p f k e he
    refine ⟨x,hx.trans (congrArg (·,e) eq),fun pp lp => ?_⟩
    rw [← eq,(d.row_liveIndex pp lp t p f k).2]
    exact hh pp lp

/-- Classify a genuine candidate bit by its logical word and lane. The defining choice
uses the raw candidate index and bit, and the witness works for every placement. -/
noncomputable def Layout.destinationKey (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) : d.DestinationSlot :=
  Classical.choose (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))

/-- The key and lane recover the original candidate number and the bit within it. -/
theorem Layout.recover_destinationKey (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) :
    d.recoverDestination (d.destinationKey pp lp bounds b) = (b.1.val,b.2.val) :=
  (Classical.choose_spec (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))).1

/-- Distinct populated candidate bits occupy distinct logical word/lane pairs. -/
theorem Layout.destinationKey_injective (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds) :
    Function.Injective (d.destinationKey pp lp bounds) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ eq
  have back := (d.recover_destinationKey pp lp bounds ⟨i,e⟩).symm.trans
    ((congrArg d.recoverDestination eq).trans (d.recover_destinationKey pp lp bounds ⟨j,f⟩))
  have ij : i = j := Fin.ext (congrArg Prod.fst back)
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd back))

/-- The row actually names the cell in the placement directory, and its receiving slot
plus the bit offset is the placed word base plus the logical lane. -/
theorem Layout.destinationKey_placement (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) :
    let x := d.destinationKey pp lp bounds b
    (d.row pp lp b.1).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.row pp lp b.1).slot+b.2.val = (d.keyPlacement pp lp x.1).2+x.2.val :=
  (Classical.choose_spec (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))).2 pp lp

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDataAddresses.lean
section

/-! # Absolute cell-bank addresses of the true compacted demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

/-- An actual bit of the compacted output of the public placement scan. -/
abbrev Layout.PopulatedBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  (i : Fin (d.directory pp lp).length) × Fin ((d.directory pp lp)[i.val]).width

/-- Forget only the compression of empty rows. The bit number within the row
is retained unchanged. -/
def Layout.rawBit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (b : d.PopulatedBit pp lp) : d.CandidateBit pp lp :=
  ⟨d.populatedIndex pp lp b.1, ⟨b.2.val, by simpa only [← d.populatedRow pp lp] using b.2.isLt⟩⟩

private theorem rawBit_injective (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    Injective (d.rawBit pp lp) := by
  rintro ⟨i,k⟩ ⟨i',k'⟩ e
  obtain rfl : i = i' := (d.populatedIndex pp lp).injective (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x : d.CandidateBit pp lp => x.2.val) e))

/-- Absolute destination of one packed demand lane in fixed-stride cell banks. -/
def Layout.deliveredAt (d : Layout) (pp lp : ℕ → ℕ × ℕ) (origin stride : ℕ)
    (b : d.PopulatedBit pp lp) : ℕ :=
  let r := (d.directory pp lp)[b.1.val]
  origin+r.cell*stride+r.slot+b.2.val

/-- The frame's private and live placement entries refer to distinct logical words
of the full supplied-input bank. Its prefix offsets may include other supplied words
that do not occur in this delivery directory. -/
structure BankPlacement (d : Layout) (pp lp : ℕ → ℕ × ℕ) (A : Type*) [Fintype A]
    {cells : ℕ} (cell : A → Fin cells) (id : A ↪ ℕ) (width : A → ℕ) where
  /-- Public supplied-word index corresponding to each private description or live-site word. -/
  key : d.DestinationKey ↪ A
  /-- The true number of private or live slots at each supplied word. -/
  width_eq : ∀ k, width (key k) = d.keyWidth k
  /-- The addressed physical placement table gives its actual owner and prefix displacement. -/
  entry : ∀ k, d.keyPlacement pp lp k =
    ((cell (key k)).val, DataSlabs.base cell id width (key k))

namespace BankPlacement

variable {d : Layout} {pp lp : ℕ → ℕ × ℕ} {A : Type*} [Fintype A] {cells : ℕ}
    {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)

/-- Send the logical word and lane to its actual typed bank index. -/
def slot (x : d.DestinationSlot) : (a : A) × Fin (width a) :=
  ⟨place.key x.1, x.2.cast (place.width_eq x.1).symm⟩

private theorem slot_injective : Injective place.slot := by
  rintro ⟨a,k⟩ ⟨b,j⟩ e
  obtain rfl : a = b := place.key.injective (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk a) (Fin.ext (congrArg (fun x : (a : A) × Fin (width a) => x.2.val) e))

/-- The lowered absolute destination equals the injective typed slab address of the
private or live bit recovered from the true source candidate. -/
theorem deliveredAt_eq (bound : d.DestinationBounds) (origin stride : ℕ) (b : d.PopulatedBit pp lp) :
    d.deliveredAt pp lp origin stride b = DataSlabs.address cell id width origin stride
      (place.slot (d.destinationKey pp lp bound (d.rawBit pp lp b))) := by
  let x := d.rawBit pp lp b
  let y := d.destinationKey pp lp bound x
  have row := d.populatedRow pp lp b.1
  obtain ⟨hc,hl⟩ := d.destinationKey_placement pp lp bound x
  change (d.row pp lp x.1).cell = (d.keyPlacement pp lp y.1).1 at hc
  change (d.row pp lp x.1).slot+b.2.val = (d.keyPlacement pp lp y.1).2+y.2.val at hl
  rw [place.entry] at hc hl
  change origin+((d.directory pp lp)[b.1.val]).cell*stride+((d.directory pp lp)[b.1.val]).slot+b.2.val =
    origin+(cell (place.key y.1)).val*stride+DataSlabs.base cell id width (place.key y.1)+y.2.val
  rw [congrArg Row.cell row, congrArg Row.slot row]
  change origin+(d.row pp lp x.1).cell*stride+(d.row pp lp x.1).slot+b.2.val = _
  rw [hc, Nat.add_assoc, hl, ← Nat.add_assoc]

include place

/-- Distinct populated data slots never overwrite each other, including demands split
at a processor or site boundary. -/
theorem deliveredAt_injective (bound : d.DestinationBounds) (origin stride : ℕ)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) : Injective (d.deliveredAt pp lp origin stride) := by
  intro x y eq
  rw [place.deliveredAt_eq bound, place.deliveredAt_eq bound] at eq
  exact rawBit_injective d pp lp ((d.destinationKey_injective pp lp bound)
    (place.slot_injective (DataSlabs.address_injective cell id width origin stride room eq)))

/-- Every actual delivery lane lies below the end of the complete allocated data bank. -/
theorem deliveredAt_lt (bound : d.DestinationBounds) (origin stride : ℕ)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) (x : d.PopulatedBit pp lp) :
    d.deliveredAt pp lp origin stride x < origin+cells*stride := by
  rw [place.deliveredAt_eq bound]
  generalize place.slot (d.destinationKey pp lp bound (d.rawBit pp lp x)) = y
  obtain ⟨a,i⟩ := y
  have h := (Nat.add_lt_add_left i.isLt (DataSlabs.base cell id width a)).trans_le
    ((DataSlabs.base_end_le cell id width a).trans (room _))
  have ht := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt (cell a).isLt)
  rw [Nat.succ_mul] at ht
  change origin + (cell a).val * stride + DataSlabs.base cell id width a + i.val < _
  omega

end BankPlacement
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDataPlacement.lean
section

/-! # Concrete two-word private and live placement tables for cell data slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

/-- At a private-site index the table stores its owner and the start of that description's
input word. All out-of-range lookups take the same unused value. -/
def Layout.privatePlacements (d : Layout) (place : d.DestinationKey → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if h : i < d.entries then place (.inl ⟨i,h⟩) else (0,0)

/-- At flat team/site index the table stores the owner and the start of the block
receiving this site's genuine live argument fields. -/
def Layout.livePlacements (d : Layout) (place : d.DestinationKey → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if h : i < d.teams*d.sites then place (.inr (finProdFinEquiv.symm ⟨i,h⟩)) else (0,0)

/-- The two physical lookup domains partition the typed word keys, even when a team
has zero sites or when there are no private descriptions. -/
theorem Layout.keyPlacement_tabulate (d : Layout) (place : d.DestinationKey → ℕ × ℕ)
    (k : d.DestinationKey) :
    d.keyPlacement (d.privatePlacements place) (d.livePlacements place) k = place k := by
  cases k with
  | inl j => simp [Layout.keyPlacement,Layout.privatePlacements]
  | inr ts =>
    obtain ⟨t,s⟩ := ts
    have index : (finProdFinEquiv (t,s)).val = t.val*d.sites+s.val := by
      simp only [finProdFinEquiv_apply_val, Nat.mul_comm d.sites t.val, Nat.add_comm]
    have fit : t.val*d.sites+s.val < d.teams*d.sites := index ▸ (finProdFinEquiv (t,s)).isLt
    change d.livePlacements place (t.val*d.sites+s.val) = place (.inr (t,s))
    simp only [Layout.livePlacements,dite_eq_left fit]
    rw [show (⟨t.val*d.sites+s.val,fit⟩ : Fin (d.teams*d.sites)) = finProdFinEquiv (t,s) from Fin.ext index.symm,
      Equiv.symm_apply_apply]

/-- Place both kinds of input in one compact bank per cell. The injection into the
full word directory may reserve distinct sections for private metadata and actual
algebraic input ports. There is no requirement that metadata be a tensor argument. -/
noncomputable def BankPlacement.tabulate (d : Layout) {A : Type*} [Fintype A] {cells : ℕ}
    (cell : A → Fin cells) (id : A ↪ ℕ) (width : A → ℕ) (key : d.DestinationKey ↪ A)
    (wordWidths : ∀ k, width (key k) = d.keyWidth k) :
    let place := fun k => ((cell (key k)).val, DataSlabs.base cell id width (key k))
    BankPlacement d (d.privatePlacements place) (d.livePlacements place) A cell id width :=
  ⟨key,wordWidths,fun k => d.keyPlacement_tabulate _ k⟩

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryISA.lean
section

/-! # Fixed team instruction table for the Section 7.3 delivery directory

The output pointer comes from frame word 8. The frame's words 64–70 hold the private and
live placement-table bases, bottom bundle/site count, site count, site block width, padded
description width and presence of the additional pin field. The preceding placement stage
writes two words per table entry, the final cell and the start of the slot range within its bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- Load public layout words and compute the row-major loop dimensions. Register 19
counts candidates, 20 is the next output word, and 21 retains the start of the output. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2,
  readFrame 3 62 63 1, readFrame 4 62 63 2, readFrame 5 62 63 3, readFrame 6 62 63 4,
  readFrame 7 62 63 67, readFrame 8 62 63 68, readFrame 9 62 63 69,
  readFrame 10 62 63 70, .binary .add 10 10 1,
  readFrame 11 62 63 64, readFrame 12 62 63 65, readFrame 13 62 63 66,
  .binary .mul 13 13 2, .binary .div 14 5 8, .binary .add 14 14 2,
  .binary .div 15 5 2, .binary .sub 17 3 1, .binary .mul 17 17 6,
  .binary .mul 16 10 5, .binary .add 16 16 17, .binary .add 17 5 17,
  .binary .mul 18 3 4, .binary .mul 18 18 10, .binary .mul 18 18 14, .binary .add 18 13 18,
  .copy 19 0, readFrame 21 62 63 8, .copy 20 21]

/-- Compute the overlap of one source field and one uniform block. The inputs 22–25
are the source start, source width, block width and candidate block step. The outputs
26, 27, 28 and 38 hold the absolute block number, block start, overlap start and width. -/
def intersection : Code := .block [
  .binary .div 26 22 24, .binary .add 26 26 25, .binary .mul 27 26 24,
  .ifLt 22 27 (.copy 28 27) (.copy 28 22),
  .binary .add 29 22 23, .binary .add 30 27 24,
  .ifLt 30 29 (.copy 29 30) .nop,
  .ifLt 29 28 (.copy 38 0) (.binary .sub 38 29 28)]

/-- Fetch a two-word placement. Register 31 holds the placement index and the
two results are delivered to the cell and destination-start registers 36 and 37. -/
def getPlacement (base : Reg) : Code := .block [
  .binary .mul 39 31 2, .binary .add 39 base 39, .load 36 39,
  .binary .add 39 39 1, .load 37 39]

/-- One private candidate addresses a suffix of a live literal. The first bit delivered
is the overlap start relative to the physical processor tail. -/
def privateCandidate : Code := .block [
  .binary .div 31 19 2, .binary .mod 25 19 2, .binary .mul 22 31 9,
  .copy 23 9, .copy 24 15, intersection,
  .binary .div 32 26 4, .binary .mod 33 26 4, .copy 34 0,
  .binary .sub 35 5 15, .binary .sub 40 28 27, .binary .add 35 35 40,
  getPlacement 11, .binary .sub 40 28 22, .binary .add 37 37 40]

/-- One live-field candidate transports a consecutive range from the actual literal
or pinned-field source to the correct occurrence of the initial site block. -/
def liveCandidate : Code := .block [
  .binary .sub 41 19 13, .binary .div 42 41 14, .binary .mod 25 41 14,
  .binary .div 43 42 10, .binary .div 32 43 4, .binary .mod 33 43 4,
  .binary .mod 34 42 10, .binary .mul 22 33 16, .binary .mul 41 34 17,
  .binary .add 22 22 41, .copy 23 5, .copy 24 8, intersection,
  .binary .sub 35 28 22, .binary .mul 31 32 7, .binary .add 31 31 26,
  getPlacement 12, .binary .sub 40 28 27, .binary .add 37 37 40]

/-- Seven consecutive output words are calculated in registers 32–38. -/
def candidate : Code := .ifLt 19 13 privateCandidate liveCandidate

/-- Store a list of source registers at consecutive word addresses, advancing the cursor
once after every store. The emitted instruction sequence has fixed length. -/
def pushWords : List Reg → Code
  | [] => .nop
  | r :: rs => .seq (.store 20 r) (.seq (.binary .add 20 20 1) (pushWords rs))

/-- Emit a candidate if and only if it contains at least one bit, then advance to the
next candidate. -/
def rowStep : Code := .block [
  candidate, .ifLt 0 38 (pushWords [32,33,34,35,36,37,38]) .nop,
  .binary .add 19 19 1]

/-- Compute the output row count and the address of frame word nine. -/
def finishCalc : Code := .block [.binary .sub 40 20 21,.constant 41 7,.binary .div 40 40 41,
  .publicWord 62 0,.constant 63 9,.binary .add 62 62 63]

/-- Store the populated row count in frame word 9 using the displacement of the
seven-word-aligned output cursor. -/
def finish : Code := .seq finishCalc (.store 62 40)

/-- The complete length-independent assembly fragment generating private, literal and
extra pinned-field demands from the reconstructed placements. -/
def program : Code := .block [setup, .whileLt 19 18 rowStep, finish]

/-- The delivery directory makes no guesses and calls no private subroutine. -/
theorem deterministic : program.deterministic = true := by decide

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryWriter.lean
section

/-! # Native stores for the seven-word placement directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- Chronological stores at consecutive natural addresses. -/
def putWords (m : Memory w) (atWord : ℕ) : List (Word w) → Memory w
  | [] => m
  | x::xs => putWords (Function.update m atWord x) (atWord+1) xs

/-- The seven-word writer fills just the declared interval. -/
theorem putWords_outside (m : Memory w) (a j : ℕ) (xs : List (Word w))
    (outside : j < a ∨ a + xs.length ≤ j) : putWords m a xs j = m j := by
  induction xs generalizing a m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    rw [putWords, ih (Function.update m a x) (a+1) (by omega), Function.update_of_ne (by omega : j ≠ a)]

/-- The output directory can be appended by emitting successive record intervals. -/
theorem putWords_append (m : Memory w) (a : ℕ) (xs ys : List (Word w)) :
    putWords m a (xs++ys) = putWords (putWords m a xs) (a+xs.length) ys := by
  induction xs generalizing m a with
  | nil => simp [putWords]
  | cons x xs ih => simp only [List.cons_append, List.length_cons, putWords, ih]; congr 1; omega

/-- The word at any written address is the matching source-list element. -/
theorem putWords_read (m : Memory w) (a : ℕ) (xs : List (Word w)) (i : Fin xs.length) :
    putWords m a xs (a+i) = xs[i] := by
  induction xs generalizing m a with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.add_zero, putWords]
      rw [putWords_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
      rfl
    · simp only [Fin.val_succ, putWords]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (Function.update m a x) (a+1) k

/-- A list of store/increment instructions copies exactly the requested registers into
memory, preserving their values and advancing the cursor once per word. -/
theorem pushWords_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (rs : List Reg)
    (s : Bank w) (m : Memory w) (a : ℕ) (hc : s 20 = word w a) (hu : s 1 = 1)
    (hfit : a + rs.length < 2^w) (hreg : ∀ r ∈ rs, r ≠ 20) :
    ∃ es, Runs pub macros (pushWords rs) s m es
      (Function.update s 20 (word w (a+rs.length))) (putWords m a (rs.map s)) ∧
      traceCost es = 2*rs.length+1 := by
  induction rs generalizing s m a with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.map_nil, putWords, pushWords, ← hc, Function.update_eq_self]
    exact ⟨_, Runs.localStep m rfl rfl, rfl⟩
  | cons r rs ih =>
    simp only [List.length_cons] at hfit
    have ha : (s 20).val = a := hc ▸ word_val w a (by omega)
    let m' := Function.update m a (s r)
    let s' := Function.update s 20 (word w (a+1))
    have store := Runs.store pub macros 20 r s m
    rw [ha] at store
    have add : Runs pub macros (.binary .add 20 20 1) s m' [tick w] s' m' := by
      apply Runs.localStep _ rfl
      simp only [s',Code.atom,BinaryOp.eval,hc,hu,word_add,DiagonalResidueRAM.word_one]
      rfl
    have hs' : s' 1 = 1 := by simpa [s'] using hu
    obtain ⟨es,h,ct⟩ := ih s' m' (a+1) (Function.update_self ..) hs' (by omega)
      (fun v hv => hreg v (List.mem_cons_of_mem _ hv))
    have map_eq : rs.map s' = rs.map s := by
      apply List.map_congr_left
      intro v hv
      exact Function.update_of_ne (hreg v (List.mem_cons_of_mem _ hv)) ..
    have rend : Function.update s' 20 (word w (a+1+rs.length)) =
        Function.update s 20 (word w (a+(rs.length+1))) := by
      dsimp only [s']; rw [Function.update_idem]; congr 2; omega
    rw [rend, map_eq] at h
    exact ⟨_, .seq store (.seq add h), by
      change 1+(1+traceCost es) = 2*(rs.length+1)+1
      omega⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryEval.lean
section

/-! # Register semantics of the placement directory's candidate calculation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- Immutable loop registers loaded from the common public frame. -/
structure Prepared (d : Layout) (privateBase liveBase : ℕ) (s : Reg → ℕ) : Prop where
  /-- The zero, one and two registers. -/
  constants : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2
  /-- Scalar fields in registers 3–10. -/
  sizes : s 3 = d.teams ∧ s 4 = d.processors ∧ s 5 = d.literal ∧ s 6 = d.link ∧
    s 7 = d.sites ∧ s 8 = d.block ∧ s 9 = d.description ∧ s 10 = d.fields
  /-- Public array bases. -/
  bases : s 11 = privateBase ∧ s 12 = liveBase
  /-- Cached candidate counts and input strides. -/
  derived : s 13 = 2*d.entries ∧ s 14 = d.literal/d.block+2 ∧ s 15 = d.literal/2 ∧
    s 16 = d.stride ∧ s 17 = d.literal+(d.teams-1)*d.link ∧ s 18 = d.candidates

/-- Decode the public scalar parameters installed by the layout stage. -/
def frameLayout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let f := frameField pub mem
  ⟨f 1, f 2, f 3, f 4, f 67, f 68, f 69, f 66, f 70 + 1⟩

/-- The read-only setup computes all the loop sizes and points the writer at the
public output bank. Its starting candidate is zero. -/
theorem setup_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let t := setup.evalNat pub mem s
    Prepared (frameLayout pub mem) (frameField pub mem 64) (frameField pub mem 65) t ∧
      t 19 = 0 ∧ t 20 = frameField pub mem 8 ∧ t 21 = frameField pub mem 8 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp (config := { decide := true }) [setup, Code.block, Code.evalNat, readFrameFixed, addressOp,
      frameLayout, Layout.stride, Layout.candidates, Nat.mul_comm]

/-- Read the pair of words at the indexed placement entry. -/
def placement (mem : ℕ → ℕ) (base j : ℕ) : ℕ × ℕ :=
  (mem (base + j*2), mem (base + j*2 + 1))

/-- The seven native result registers in their wire order. -/
def result (s : Reg → ℕ) : Row := ⟨s 32,s 33,s 34,s 35,s 36,s 37,s 38⟩

/-- The overlap fragment returns the actual start, end and saturated width. -/
theorem intersect_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let i := s 22/s 24+s 25
    let left := i*s 24
    let lo := max (s 22) left
    let hi := min (s 22+s 23) (left+s 24)
    intersection.evalNat pub mem s =
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s 26 i) 27 left) 28 lo) 30 (left+s 24)) 29 hi) 38
          (if hi < lo then s 0 else hi-lo) := by
  dsimp only
  by_cases left : s 22 < (s 22/s 24+s 25)*s 24 <;>
    by_cases right : (s 22/s 24+s 25)*s 24+s 24 < s 22+s 23 <;>
    simp (config := { decide := true }) [intersection, Code.block, Code.evalNat, addressOp,
      left, right, max_def_lt, min_def_lt', Function.update_comm (show (29 : Reg) ≠ 30 by decide),
      Function.update_idem] <;> split <;> simp_all

/-- Every seven-word candidate calculated by the public machine agrees with the
corresponding private-tail or live-site intersection, including zero-width candidates. -/
theorem candidate_eval {d : Layout} {p l : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d p l s) :
    result (candidate.evalNat pub mem s) = d.row (placement mem p) (placement mem l) (s 19) := by
  rcases h with ⟨⟨h0,h1,h2⟩,⟨h3,h4,h5,h6,h7,h8,h9,h10⟩,⟨h11,h12⟩,⟨h13,h14,h15,h16,h17,h18⟩⟩
  by_cases priv : s 19 < 2*d.entries <;>
    simp (config := { decide := true }) [candidate, Code.block, Code.evalNat, privateCandidate,
      liveCandidate, intersect_eval, getPlacement, addressOp, result, Layout.row, Layout.privateRow,
      Layout.liveRow, placement, slice, priv, h0,h1,h2,h4,h5,h7,h8,h9,h10,h11,h12,h13,
      h14,h15,h16,h17] <;> omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end
