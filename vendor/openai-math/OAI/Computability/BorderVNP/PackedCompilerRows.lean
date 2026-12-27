-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
import OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.PackedGridPadding
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology
import OAI.Computability.BorderVNP.PackedBottomGridRowSize
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.PackedBottomSelectedReports

-- OAI/Computability/BorderVNP/PackedInheritedBirthRawFrame.lean
section

/-! # One shared executable intrinsic operand frame for every seed

The two live histogram inputs and the virtual endpoint address views supply
the complete immutable site fields. The circuit is chosen before the represented
combining step, works on all accepted branches, and uses no physical constants
from the current contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork Word CellAddressCircuit CellAddressPhysical
open private zero zero_size from OAI.Computability.BorderVNP.ShortenPublicParallelNames
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n s k u C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))

private noncomputable def zeroIDs : Frame σ (Fin (siteCapacity e s n) × Fin w) :=
  (zero (σ := σ)).select (fun _ => ())

variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u)
variable (cell : (G e p bin perm positive first q).Site → Fin C) (aux : (G e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
variable {x : σ → Bool} (rep : Represents (G e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (room : ∀ v, incoming (G e p bin perm positive first q) v < 2^w)

include rep room in
private theorem source_adjust (a : S)
    (hcount : ∀ i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val)
    (r : Raw e) :
    let base := rawWord e seed s k counts (Views.frame F) (zeroIDs (s := s) (n := n) e) x a
    (adjust e r).eval base = relativeRaw e p bin perm positive first q a eID portID r := by
  intro base
  have hc (i : Option (Fin e.count)) : base (.inl i) = i.elim (blocks p.layout bin perm m a) (q a).val := hcount i
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact hc i
  · rfl
  · rfl
  · cases hr : reference e v b with
    | none => simp [adjust,relativeRaw,hr,WidthExpr.eval]
    | some pair =>
      obtain ⟨z,src⟩ := pair
      have he : base (.inr ⟨v,some (some b)⟩) = newEnd e p bin perm positive first q a eID portID z src := by
        cases src
        · simp only [base,rawWord,hr]
          change value (fun j => (Views.frame F).eval x (.inl (.inl (.inr (edgeSlot e k (seed a) z))),j)) = _
          rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
          exact Views.dest_value F G₀ cell aux sID eID portID rep room _
        · simp only [base,rawWord,hr]
          change value (fun j => (Views.frame F).eval x (.inl (.inl (.inl (edgeSlot e k (seed a) z))),j)) = _
          rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
          exact Views.source_value F G₀ cell aux sID eID portID rep room _
      simp only [adjust,hr,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval,hc,he,relativeRaw,Option.elim_some,
        intrinsicWork]

omit rep room in
private theorem relative_fit (a : S) (hcount : ∀ i, value (fun j => counts.eval x (a,i,j)) =
    i.elim (blocks p.layout bin perm m a) (q a).val)
    (fit : ∀ v, intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
      incoming G₀ (seedSite e p bin perm positive first q a v) < 2^w) (r : Raw e) :
    relativeRaw e p bin perm positive first q a eID portID r < 2^w := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact (hcount i).symm.trans_lt (value_lt _)
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _
  · cases hr : reference e v b with
    | none => simp [relativeRaw,hr]
    | some pair =>
      obtain ⟨z,src⟩ := pair
      have hv := reference_site e p bin perm positive first q a v b z src hr
      have hf := fit v
      rw [relative_raw_ref e p bin perm positive first q a eID portID v b z src hr]
      apply Nat.lt_of_le_of_lt (Nat.add_le_add_left _ _) hf
      cases src
      · apply (Nat.le_add_right _ _).trans ((wireEnd_le G₀ eID portID _ ⟨.inr (.inr ⟨a,z⟩),.inr rfl⟩).trans_eq _)
        exact congrArg (incoming G₀) hv
      · apply (Nat.le_add_right _ _).trans ((wireEnd_le G₀ eID portID _ ⟨.inr (.inr ⟨a,z⟩),.inl rfl⟩).trans_eq _)
        exact congrArg (incoming G₀) hv

/-- One finite gate list gives all immutable origin, terminal and paid raw fields.
It is chosen before the pack, masks, accepted histogram and address interpretation. -/
theorem exists_relativeRawFrame :
    ∃ f : Frame σ (S × Raw e × Fin w), f.size ≤ counts.size+(Views.frame F).size+3+
      Fintype.card S*(adjustNodes e*(100*(w+1)^2)) ∧
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
      (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
      (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
      let G := (output e p bin perm positive first q).layout
      let site := siteRows e p oldSite seed
      let edge := outputRows e p bin perm positive first q oldEdge seed
      ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
        (∀ v, incoming G v < 2^w) → ∀ a,
          (∀ i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          (∀ v, intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
            incoming G (seedSite e p bin perm positive first q a v) < 2^w) →
          ∀ r, value (fun j => f.eval x (a,r,j)) = relativeRaw e p bin perm positive first q a edge portID r := by
  let ids := zeroIDs (σ := σ) (s := s) (n := n) (w := w) e
  let base := install e seed s k counts (Views.frame F) ids
  obtain ⟨f,hs,hf⟩ := exists_adjustFrame e w base
  refine ⟨f,?_,?_⟩
  · have hi : ids.size ≤ 1 := by
      change ((zero (σ := σ)).select _).size ≤ 1
      rw [Frame.select_size]
      exact zero_size
    have hb := install_size e seed s k counts (Views.frame F) ids
    change base.size ≤ _ at hb
    omega
  · intro P _ bits p bin perm positive first q oldSite oldEdge portID G site edge cell aux x rep room a hcount fit r
    have hr := source_adjust e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep room a hcount r
    have he := hf x a r
    dsimp only at hr he
    rw [funext (install_value e seed s k counts (Views.frame F) ids x a)] at he
    rw [hr] at he
    exact he (relative_fit e seed counts p bin perm positive first q oldEdge portID a hcount fit r)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedSeedPacket.lean
section

/-! # Compiled immutable seed packets with physical resource bounds

The public finite gate list first computes intrinsic addresses from the real
pointer and width registers. It then serializes the origin, terminal and paid
records. Every intermediate arithmetic fit follows from the common tile cap
and one binary word-width bound chosen before the geometry and histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open Inherited BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (first : Fin D × Bool) (hm : 0 < m) {S : Type} [Fintype S] {n s k u C d h w : ℕ}
    (seed : S ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

include hm in
/-- A single bounded gate list emits every intrinsic seed packet, using the
real histogram and cell pointer/width columns on every admissible input. -/
theorem exists_seedPackets :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
        (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
        (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
        let G := (output e p bin perm positive first q).layout
        let site := siteRows e p oldSite seed
        let edge := outputRows e p bin perm positive first q oldEdge seed
        ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
          (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          ∀ (prior payload : p.layout.Site → ℕ) (M : ℕ),
          (∀ c, localRecords G true (Sum.elim prior (fun _ => 0))
            (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (BankCharges.bound e * M + M + 1) < 2^w →
          ∀ a (z : Output e first),
            value (fun j => f.eval x (a,z,j)) =
              (Packet.fieldList Packet.record (emitted e first (relativeRaw e p bin perm positive first q a edge portID) z.1))[z.2.val]?.getD 0 := by
  obtain ⟨source,hs,he⟩ := exists_relativeRawFrame e seed F counts
  obtain ⟨f,hf,run⟩ := exists_packetFrame e first w source
  refine ⟨f,?_,?_⟩
  · simp only [Nat.add_mul,Nat.mul_add] at hf ⊢
    omega
  · intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hcount prior payload M cap room a z
    let U := BankCharges.bound e*M+M
    have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
    have hU : U < 2^w := (Nat.lt_succ_self U).trans_le (Nat.le_mul_of_pos_left _ hpos) |>.trans room
    have hi : ∀ v, incoming G v < 2^w := fun v =>
      (incoming_le_cap e p bin perm positive first q cell prior payload M cap v).trans_lt ((Nat.le_add_left _ _).trans_lt hU)
    have hv := he p bin perm positive first q oldSite oldEdge portID cell aux x rep hi a (hcount a)
      (fun v => (seed_slab_le e p bin perm positive first q cell prior payload M cap a v).trans_lt hU)
    let raw := relativeRaw e p bin perm positive first q a edge portID
    have wordRoom : addressCoefficient e first * (max (BankCharges.bound e*M) U+1) < 2^w := by
      rwa [max_eq_right (Nat.le_add_right _ _)]
    obtain ⟨hfit,words⟩ := fits_physical e first p bin perm positive q hm cell prior payload M cap a raw (fun _ => rfl)
      (relative_location_le e p bin perm positive first q cell prior payload M cap edge portID a) wordRoom
    have h := run x a
    dsimp only at h
    rw [funext hv] at h
    exact h hfit z (words z)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenBirthFields.lean
section

/-! # Scalar locations of the immutable main birth records

The count at word zero precedes the payload. A record's first scalar follows
all words of the preceding records, and its finite column selects the exact
relocation tag and expression from the immutable template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open BankPacket BankJoint Word CellSparse Shortening.StaticRows Crossing ParseBatchSort
open scoped Classical

private theorem tape_split {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) :
    tape rs = .const rs.length :: ((rs.take r.val).flatMap RecordCode.words ++
      (rs[r].words ++ (rs.drop (r.val+1)).flatMap RecordCode.words)) := by
  have h := congrArg (List.flatMap RecordCode.words) (List.take_append_drop r.val rs).symm
  rw [List.flatMap_append,List.drop_eq_getElem_cons r.isLt,List.flatMap_cons] at h
  exact congrArg (List.cons (.const rs.length)) h

/-- Word index of the indicated scalar in the full length-prefixed main-packet tape. -/
def wordIndex {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) (i : Fin rs[r].words.length) :
    Fin (tape rs).length :=
  ⟨((rs.take r.val).flatMap RecordCode.words).length+i.val+1,by
    rw [tape_split rs r]
    simp only [List.length_cons,List.length_append]
    have := i.isLt
    omega⟩

/-- This finite index reads the indicated word of that record, with every prefix and tag included. -/
theorem wordIndex_read {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) (i : Fin rs[r].words.length) :
    (tape rs)[wordIndex rs r i] = rs[r].words[i] := by
  apply Option.some.inj
  change some (tape rs)[(wordIndex rs r i).val] = some rs[r].words[i.val]
  rw [←List.getElem?_eq_getElem (wordIndex rs r i).isLt,←List.getElem?_eq_getElem i.isLt]
  change (tape rs)[((rs.take r.val).flatMap RecordCode.words).length+i.val+1]? = rs[r].words[i.val]?
  rw [tape_split rs r,List.getElem?_cons_succ,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left i.isLt]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    (S : Type*) [Fintype S]

/-- All record slots of the immutable main bank at each seed site. -/
noncomputable abbrev Row := Σ sv : S × TemplateSite e, Fin (rows e first sv.2).length

/-- The single stored record expression at its finite template row. -/
noncomputable def code (r : Row e first S) : RecordCode (Operands e r.1.2) := (rows e first r.1.2)[r.2]

/-- Enumeration of each site's main records in source order, within one complete seed rectangle. -/
noncomputable def rowList : List (Row e first S) :=
  (List.ofFn (Fintype.equivFin (S × TemplateSite e)).symm).flatMap
    (fun z => List.ofFn (fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Row e first S)))

/-- Relocation roles are fixed by the actual immutable seed schema. -/
noncomputable def fieldTags (r : Row e first S) : List Kind := (markedCode (code e first S r)).map Prod.fst

omit [Fintype S] in
private theorem columns (r : Row e first S) : (fieldTags e first S r).length = (code e first S r).words.length := by
  rw [← markedCode_words (code e first S r),List.length_map,fieldTags,List.length_map]

/-- Select exactly the emitted binary scalar of this immutable record. -/
noncomputable def scalar (r : Row e first S) (i : Fin (fieldTags e first S r).length) : Output e first :=
  ⟨r.1.2,wordIndex (rows e first r.1.2) r.2 (Fin.cast (columns e first S r) i)⟩

/-- The frozen record is stored at the exact original compiler word indices. -/
noncomputable def schema (w : ℕ) : Schema (Row e first S) (S × Output e first × Fin w) where
  rows := rowList e first S
  tags := fieldTags e first S
  width _ := w
  pin r i b := (r.1.1,scalar e first S r i,b)

/-- Every scalar selected from the public word frame has its correct fixed relocation role. -/
theorem read {w d : ℕ} (x : Pins (Row e first S) (S × Output e first × Fin w) d → Bool)
    (raw : S → Raw e → ℕ) (h : ∀ a z, value (fun j => x (.inr (a,z,j))) =
      (Packet.fieldList Packet.record (emitted e first (raw a) z.1))[z.2.val]?.getD 0)
    (r : Row e first S) :
    (schema e first S w).read x r =
      marked ((code e first S r).read (fun i => word e (raw r.1.1) (pin e r.1.2 i))) := by
  let vals := fun i => word e (raw r.1.1) (pin e r.1.2 i)
  let c := code e first S r
  let codes := markedCode c
  rw [← markedCode_eval]
  unfold Schema.read
  apply List.ext_getElem
  · simp [schema,fieldTags]
  · intro i hi hj
    let j : Fin (fieldTags e first S r).length := ⟨i,by simpa [schema] using hi⟩
    let k := Fin.cast (columns e first S r) j
    let z := scalar e first S r j
    have hh := (h r.1.1 z).trans (expr_packet e first (raw r.1.1) z).symm
    have hc : expr e first z = c.words[k] := wordIndex_read _ _ _
    have hw : c.words[k] = (codes[i]'(by simpa only [List.length_map,codes,c] using hj)).2 := by
      have hmap := markedCode_words c
      simpa [codes,k,j] using (List.getElem_of_eq hmap.symm (i := i) (by exact k.isLt))
    have hs : value (fun b => x (.inr (r.1.1,z,b))) = (codes[i]'(by simpa only [List.length_map,codes,c] using hj)).2.eval vals :=
      hh.trans (congrArg (WidthExpr.eval vals) (hc.trans hw))
    rw [List.getElem_ofFn,List.getElem_map]
    apply Prod.ext
    · simp [schema,fieldTags]
    · exact hs

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenBirthOwner.lean
section

/-! # Live and owner pins of the frozen main birth rows

Each native seed slot has a constant true enable and its actual stable physical
owner number. The payload side reuses the public packet word frame without
duplicating its gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Shortening.StaticRows Crossing ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork BankJoint
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S σ : Type*} [Fintype S] [Fintype σ] {n d w : ℕ} (seed : S ↪ Fin n) (old : ℕ)
    (packet : Frame σ (S × Output e first × Fin w))

/-- Integer owner in the physical rectangular site directory. -/
noncomputable def slot (z : S × TemplateSite e) : Fin (siteCapacity e old n) := siteSlot e old (seed z.1) z.2

/-- The fixed owner key and its shared always-live flag. -/
private noncomputable def literal (r : Row e first S) : Unit ⊕ Fin d → Bool
  | .inl _ => true
  | .inr b => (numberWords d).symm ⟨(slot e seed old r.1).val % 2^d,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ b

/-- Compiled immutable owner words and the original public packet bits. -/
noncomputable def frame : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d) :=
  let keys := (Frame.initial (id : σ → σ)).step fun r : Row e first S × (Unit ⊕ Fin d) =>
    .const (literal e first seed old r.1 r.2)
  parallelFrame keys packet

/-- Owner pins cost one constant gate per flag and per key bit. -/
theorem frame_size : (frame (d := d) e first seed old packet).size ≤
    Fintype.card (Row e first S)*(1+d)+packet.size := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ))
    (fun r : Row e first S × (Unit ⊕ Fin d) => StatementCircuit.Expr.const (literal e first seed old r.1 r.2))
    1 (fun _ => le_rfl)
  simp only [Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,mul_one] at h
  unfold frame
  rw [parallelFrame_size]
  exact Nat.add_le_add_right h _

/-- Every represented main row is enabled, including repeated zero-copy boxes. -/
theorem active (x : σ → Bool) (r : Row e first S) :
    (frame (d := d) e first seed old packet).eval x (.inl (r,.inl ())) = true := by
  simp [frame,literal,StatementCircuit.Expr.eval]

/-- The owner circuit names the exact public site, with no truncation at the chosen key width. -/
theorem owner_value (fit : siteCapacity e old n ≤ 2^d) (x : σ → Bool) (r : Row e first S) :
    owner ((frame (d := d) e first seed old packet).eval x) r = (slot e seed old r.1).val := by
  have h := (slot e seed old r.1).isLt.trans_le fit
  simp [owner,frame,literal,StatementCircuit.Expr.eval,Nat.mod_eq_of_lt h]
  exact value_encode ⟨(slot e seed old r.1).val,h⟩

/-- The public packet's scalar bits are forwarded directly to the immutable tape. -/
theorem payload (x : σ → Bool) (z : S × Output e first × Fin w) :
    (frame (d := d) e first seed old packet).eval x (.inr z) = packet.eval x z :=
  parallelFrame_eval_inr ..

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenBirthTape.lean
section

/-! # Exact main birth tape at every physical public owner

The frozen schema is stable across all histograms. Every occupied record of
one seed template is selected, in its original packet order. Every retained
old site is outside the new rectangle and receives no main birth records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Shortening Shortening.StaticRows Crossing BankPacket BankJoint CellSparse ParseBatchSort VPVNP.VerifierNetwork
open private flat_single from OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S : Type} {σ : Type*} [Fintype S] [Fintype σ] {n d w : ℕ} (seed : S ↪ Fin n) (old : ℕ)
    (packet : Frame σ (S × Output e first × Fin w)) (fit : siteCapacity e old n ≤ 2^d) (x : σ → Bool)
    (raw : S → Raw e → ℕ)
    (words : ∀ a z, value (fun j => packet.eval x (a,z,j)) =
      (Packet.fieldList Packet.record (emitted e first (raw a) z.1))[z.2.val]?.getD 0)

local notation3 "out₀" => (frame (d := d) e first seed old packet).eval x
local notation3 "schema₀" => schema e first S w

omit [Fintype S] in
private theorem slot_injective : Function.Injective (fun sv : S × TemplateSite e => (slot e seed old sv).val) := by
  rintro ⟨a,v⟩ ⟨b,t⟩ h
  have hh := Fin.ext h
  change finSumFinEquiv (.inr (finProdFinEquiv (seed a,Fintype.equivFin _ v))) =
    finSumFinEquiv (.inr (finProdFinEquiv (seed b,Fintype.equivFin _ t))) at hh
  have he := finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective hh))
  exact Prod.ext (seed.injective (congrArg Prod.fst he)) ((Fintype.equivFin _).injective (congrArg Prod.snd he))

include fit words in
private theorem piece (key : ℕ) (z : S × TemplateSite e) :
    (List.ofFn fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Row e first S)).filterMap
      (fun r => if out₀ (.inl (r,.inl ())) ∧ owner out₀ r = key then some ((schema₀).read out₀ r) else none) =
      if (slot e seed old z).val = key then (emitted e first (raw z.1) z.2).map marked else [] := by
  let R := rows e first z.2
  let select (i : Fin R.length) : Row e first S := ⟨z,i⟩
  let emit := fun r : RecordCode (Operands e z.2) => marked (r.read (fun i => word e (raw z.1) (pin e z.2 i)))
  have hr (i : Fin R.length) : (schema₀).read out₀ (select i) = emit R[i] :=
    read e first S out₀ raw (fun a t => by simpa only [payload] using words a t) (select i)
  rw [show (List.ofFn select) = (List.finRange R.length).map select from List.ofFn_eq_map,List.filterMap_map]
  by_cases h : (slot e seed old z).val = key
  · rw [ite_eq_left h]
    have hm : (fun i : Fin R.length => if out₀ (.inl (select i,.inl ())) ∧ owner out₀ (select i) = key
        then some ((schema₀).read out₀ (select i)) else none) = fun i => some (emit R[i]) := by
      funext i
      rw [active,owner_value e first seed old packet fit,hr]
      simp [select,h]
    simp only [Function.comp_def]
    rw [hm]
    change (List.finRange R.length).filterMap (some ∘ (fun i => emit R[i])) = _
    rw [List.filterMap_eq_map]
    simp only [List.finRange,List.map_ofFn,Function.comp_def,emitted,List.map_map,emit,R]
    exact List.ofFn_getElem_eq_map R emit
  · rw [ite_eq_right h,List.filterMap_eq_nil_iff]
    intro i _
    simp only [Function.comp_apply,active,owner_value e first seed old packet fit,true_and,select,ite_eq_right h]

include fit words in
/-- Every intrinsic main record appears at its genuine public seed owner, in the exact frozen template order. -/
theorem at_seed (a : S) (v : TemplateSite e) :
    (schema₀).atSite out₀ (siteSlot e old (seed a) v).val = (emitted e first (raw a) v).map marked := by
  let enum := (Fintype.equivFin (S × TemplateSite e)).symm
  let sites := List.ofFn enum
  have hd : sites.Nodup := List.nodup_ofFn.mpr enum.injective
  have hm : (a,v) ∈ sites := List.mem_ofFn.mpr ⟨enum.symm (a,v),enum.apply_symm_apply _⟩
  rw [Schema.atSite]
  change (sites.flatMap _).filterMap _ = _
  rw [List.filterMap_flatMap]
  simp_rw [piece e first seed old packet fit x raw words]
  change (sites.flatMap fun z => if (slot e seed old z).val = (slot e seed old (a,v)).val then
    (emitted e first (raw z.1) z.2).map marked else []) = _
  simp_rw [(slot_injective e seed old).eq_iff]
  simpa only [ite_eq_left hm] using flat_single sites (a,v) (fun z => (emitted e first (raw z.1) z.2).map marked) hd

include fit in
/-- A retained old site receives no rows from the main birth rectangle. -/
theorem at_old {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) (oldSite : p.layout.Site ↪ Fin old)
    (v : p.layout.Site) :
    (schema₀).atSite out₀ (siteRows e p oldSite seed (.inl v)).val = [] := by
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r _
  have hn : (slot e seed old r.1).val ≠ (siteRows e p oldSite seed (.inl v)).val := by
    intro h
    have he : siteRows e p oldSite seed (.inr ⟨r.1.1,r.1.2⟩) = siteRows e p oldSite seed (.inl v) := Fin.ext h
    have hc := (siteRows e p oldSite seed).injective he
    cases hc
  simp [active,owner_value e first seed old packet fit,hn]

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenBirthCompile.lean
section

/-! # Compiling the main birth records in one public frame

The same finite circuit serves every physical input and attained profile. It
computes the packet words once, emits the enable and public owner at every
frozen row, and selects the complete ordered main tape of each seed. The
scalar width is justified by the physical expanded tile bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (first : Fin D × Bool) {S : Type} [Fintype S] {n s k u C d h w b : ℕ}
    (seed : S ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- A uniform circuit with the actual marked main records at each newly
installed site. Its retained old sites receive the empty main birth tape. -/
theorem exists_mainFrame (hm : 0 < m) (fit : siteCapacity e s n ≤ 2^b) :
    ∃ f : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) b),
      f.size ≤ Fintype.card (Row e first S)*(1+b) + (counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2))) ∧
      (∀ (x : σ → Bool) (r : Row e first S),
        f.eval x (.inl (r,.inl ())) = true ∧ owner (f.eval x) r = (slot e seed s r.1).val) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
        (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
        (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
        let G := (output e p bin perm positive first q).layout
        let site := siteRows e p oldSite seed
        let edge := outputRows e p bin perm positive first q oldEdge seed
        ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
          (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          ∀ (prior payload : p.layout.Site → ℕ) (M : ℕ),
          (∀ c, localRecords G true (Sum.elim prior (fun _ => 0))
            (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (BankCharges.bound e * M + M + 1) < 2^w →
          (∀ a v, (schema e first S w).atSite (f.eval x) (site (.inr ⟨a,v⟩)).val =
            (emitted e first (relativeRaw e p bin perm positive first q a edge portID) v).map marked) ∧
          (∀ v, (schema e first S w).atSite (f.eval x) (site (.inl v)).val = []) := by
  obtain ⟨packets,hsize,hword⟩ := exists_seedPackets e first hm seed F counts
  refine ⟨frame (d := b) e first seed s packets,
    (frame_size e first seed s packets).trans (Nat.add_le_add_left hsize _),?_,?_⟩
  · exact fun x r => ⟨active e first seed s packets x r,owner_value e first seed s packets fit x r⟩
  · intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hist prior payload M cap room
    let raw := fun a => relativeRaw e p bin perm positive first q a edge portID
    have words := hword p bin perm positive q oldSite oldEdge portID cell aux x rep hist prior payload M cap room
    exact ⟨at_seed e first seed s packets fit x raw words,at_old e first seed s packets fit x p oldSite⟩

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryRead.lean
section

/-! # Recovering complete typed site programs from the actual frozen history image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse BankPacket Word ParseBatchSort
variable {R B V I : Type*} {d : ℕ}

/-- Native record slots selected by their actual enable and owner, in the
same chronological order as the immutable source rectangle. -/
def Schema.selected (S : Schema R B) (x : Pins R B d → Bool) (k : ℕ) : List R :=
  S.rows.filter fun r => x (.inl (r,.inl ())) && decide (owner x r=k)

/-- The selected real records are precisely the stored image of this site. -/
theorem Schema.selected_read (S : Schema R B) (x : Pins R B d → Bool) (k : ℕ) :
    (S.selected x k).map (S.read x) = S.atSite x k := by
  unfold Schema.selected Schema.atSite
  generalize S.rows = xs
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    cases h : x (.inl (r,.inl ())) <;> by_cases live : owner x r=k <;> simp [h,live,ih]

/-- One physical source scalar of the history's stored numerical tape. -/
def Schema.scalar (S : Schema R B) (x : Pins R B d → Bool) (r : R) (i : Fin (S.tags r).length) :=
  value fun j => x (.inr (S.pin r i j))

/-- The actual fixed typed record decoded on these numerical source operands. -/
def Schema.typed (S : Schema R B) (x : Pins R B d → Bool) (r : R) : Record :=
  (Stored.fromTags (S.tags r) id).read (S.scalar x r)

private theorem map_pair {A Q U : Type*} (f : R → A) (g : Q → A) (p : R → U) (q : Q → U)
    (h : ∀ a b, f a=g b → p a=q b) (xs : List R) (ys : List Q)
    (equal : xs.map f=ys.map g) : xs.map p=ys.map q := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at equal
    | cons b ys =>
      simp only [List.map_cons,List.cons.injEq] at equal ⊢
      exact ⟨h a b equal.1,ih ys equal.2⟩

/-- A true selected tagged row section determines its entire typed record list. -/
theorem Schema.typed_section (S : Schema R B) (x : Pins R B d → Bool) (key : ℕ) (rows : List Record)
    (physical : S.atSite x key = rows.map marked) : (S.selected x key).map (S.typed x) = rows := by
  have reads := (S.selected_read x key).trans physical
  simpa only [List.map_id] using
    map_pair (S.read x) marked (S.typed x) id
      (fun r a h => Stored.fromTags_read (S.tags r) id (S.scalar x r) a h) _ _ reads

/-- The complete program of every live site is read from the literal history
output, including all prior birth, terminal-hook, retained and subdivision rows.
The image assumption is the one proved inductively by the shared tape producer. -/
theorem Schema.typed_atSite (S : Schema R B) (x : Pins R B d → Bool) (names : V ↪ ℕ)
    (states : V → Site) (image : S.Image x names states) (v : V) :
    (S.selected x (names v)).map (S.typed x) = (states v).rows := by
  exact S.typed_section x (names v) _ (image.records v)

/-- The actual typed row section after final physical bit and merged-box prefixes
are applied to every historical row of this site. -/
theorem Schema.placed_atSite (S : Schema R B) (x : Pins R B d → Bool) (names : V ↪ ℕ)
    (states : V → Site) (image : S.Image x names states) (v : V) (off idx : ℕ) :
    (S.selected x (names v)).map (fun r => ((S.typed x r).shift off).rebaseBox idx) =
      (states v).placedRows off idx := by
  rw [Site.placedRows,←S.typed_atSite x names states image v]
  simp only [List.map_map,Function.comp_def]

/-- The per-row typed geometry formula may use any finite shared scalar alphabet.
Only true immutable numerical fields and the two final prefixes enter this computation. -/
theorem Schema.placed_code (S : Schema R B) (x : Pins R B d → Bool) (r : R) (pin : Fin (S.tags r).length → I)
    (args : I → ℕ) (off idx : WidthExpr I) (scalar : ∀ j, args (pin j)=S.scalar x r j)
    (a : Record) (trueRow : S.read x r = marked a) :
    ((Stored.fromTags (S.tags r) pin).placed off idx).read args = (a.shift (off.eval args)).rebaseBox (idx.eval args) := by
  rw [RecordCode.placed_read]
  have data : List.ofFn (fun j : Fin (S.tags r).length => ((S.tags r)[j.val],args (pin j))) = marked a := by
    simp only [scalar]
    exact trueRow
  rw [Stored.fromTags_read (S.tags r) pin args a data]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryStoredCost.lean
section

/-! # Public gate and word costs of the frozen row decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word
open private routeTags from OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
open private portAt routeAt from OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
open private portWords routeWords from OAI.Computability.BorderVNP.PackedBankPacket

variable {I : Type*}

private theorem shape_words_length (s : Shape) (f : ℕ → WidthExpr I) :
    (s.code f).words.length = s.tags.length := by
  cases s with
  | zero | equal | box => rfl
  | profile h r =>
    simp [Shape.code,RecordCode.words,Shape.tags,routeTags,portWords,routeWords,portAt,routeAt,
      List.length_flatMap,Function.comp_def]

/-- The original frozen scalar stream emits exactly one public word per legal
relocation tag, including both address words of every compact profile route. -/
theorem fromTags_length_legal (s : Shape) (pin : Fin s.tags.length → I) :
    (fromTags s.tags pin).words.length = s.tags.length := by
  rw [fromTags,decode_tags,shape_words_length]

/-- Even an inactive or malformed slot has a linear decoded word reservation.
The inferred route count is bounded by the number of supplied address tags. -/
theorem fromTags_length_le (ts : List Kind) (pin : Fin ts.length → I) :
    (fromTags ts pin).words.length ≤ 9*(ts.length+1) := by
  rw [fromTags,shape_words_length]
  unfold decodeShape
  split
  · change 5 ≤ _; omega
  · split
    · have hc := List.count_le_length (a := Kind.bitAddress) (l := ts)
      simp [Shape.tags,routeTags,Nat.mul_comm]
      omega
    · split <;> first | change 6 ≤ _; omega | change 9 ≤ _; omega

private theorem field_nodes (ts : List Kind) (pin : Fin ts.length → I) (j : ℕ) :
    (fieldOf ts pin j).nodes = 1 := by
  unfold fieldOf
  split <;> rfl

private theorem shape_nodes (s : Shape) (f : ℕ → WidthExpr I) (nodes : ∀ i, (f i).nodes=1) :
    ∀ e ∈ (s.code f).words, e.nodes=1 := by
  cases s <;>
    simp [Shape.code,RecordCode.words,portWords,routeWords,portAt,routeAt,WidthExpr.nodes,nodes]
  intro e he
  rcases he with ⟨i,rfl⟩ | rfl | ⟨i,hi⟩
  · exact nodes _
  · rfl
  · rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact nodes _

/-- Every original immutable scalar compiles to a single field or constant leaf. -/
theorem fromTags_nodes (ts : List Kind) (pin : Fin ts.length → I) :
    ∀ e ∈ (fromTags ts pin).words, e.nodes=1 :=
  shape_nodes _ _ (field_nodes ts pin)

/-- Placing the final bit and box offsets preserves the serialized row length. -/
theorem placed_words_length (r : RecordCode I) (off box : WidthExpr I) :
    (r.placed off box).words.length = r.words.length := by
  rw [RecordCode.placed_words,←markedCode_words r]
  simp only [List.length_map]

/-- Final placement uses at most one binary addition with a shared offset leaf
for each frozen scalar. This includes private-box identifiers and route ends. -/
theorem placed_fromTags_nodes (ts : List Kind) (pin : Fin ts.length → I) (off box : I) :
    ∀ e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words, e.nodes≤3 := by
  rw [RecordCode.placed_words]
  rintro e he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have mem : v ∈ (fromTags ts pin).words := by
    rw [←markedCode_words]
    exact List.mem_map_of_mem hm
  simpa only [fromTags_nodes ts pin v mem] using moved_nodes off box k v

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryStoredFits.lean
section

/-! # Arithmetic width of the positional frozen-row decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word
open private portAt routeAt from OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
open private portWords routeWords from OAI.Computability.BorderVNP.PackedBankPacket

variable {I : Type*} {w : ℕ}

private theorem nodes_pos (e : WidthExpr I) : 0<e.nodes := by cases e <;> simp [WidthExpr.nodes]

private theorem leaf_fits (e : WidthExpr I) (x : I → ℕ) (leaf : e.nodes=1) :
    e.Fits w x ↔ e.eval x < 2^w := by
  cases e with
  | const | field => rfl
  | binary op l r =>
    have := nodes_pos l
    simp only [WidthExpr.nodes] at leaf
    omega

private theorem shape_bounded (s : Shape) (f : ℕ → WidthExpr I) (x : I → ℕ)
    (operands : ∀ i, (f i).eval x < 2^w) (three : 3<2^w)
    (arities : ∀ h r, s=.profile h r → h<2^w ∧ r<2^w) :
    ∀ e ∈ (s.code f).words, e.eval x < 2^w := by
  have h₀ : 0 < 2^w := by omega
  have h₁ : 1 < 2^w := by omega
  have h₂ : 2 < 2^w := by omega
  cases s with
  | zero | equal | box =>
    simp [Shape.code,RecordCode.words,portAt,portWords,WidthExpr.eval,operands,h₁,h₂]
  | profile h r =>
    obtain ⟨hh,hr⟩ := arities h r rfl
    simp [Shape.code,RecordCode.words,portAt,portWords,routeAt,routeWords,WidthExpr.eval,three,operands,hh]
    intro e he
    rcases he with ⟨j,rfl⟩ | rfl | ⟨j,hj⟩
    · exact operands _
    · exact hr
    · rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact operands _

private theorem decoded_arities (ts : List Kind) (h r : ℕ) (eqn : decodeShape ts = .profile h r) :
    h ≤ ts.length ∧ r ≤ ts.length := by
  unfold decodeShape at eqn
  split at eqn
  · cases eqn
  · split at eqn
    · cases eqn
      have := List.count_le_length (a := Kind.bitAddress) (l := ts)
      omega
    · split at eqn <;> cases eqn

/-- Decoding any tag stream reads bounded input fields and bounded constructor
constants. The fallback for malformed tags has the same width bound. -/
theorem fromTags_bounded (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ)
    (inputs : ∀ j, x (pin j) < 2^w) (three : 3<2^w) (len : ts.length < 2^w) :
    ∀ e ∈ (fromTags ts pin).words, e.eval x < 2^w := by
  apply shape_bounded
  · intro i
    unfold fieldOf
    split
    · exact inputs _
    · exact Nat.two_pow_pos _
  · exact three
  · intro h r eqn
    obtain ⟨hh,hr⟩ := decoded_arities ts h r eqn
    exact ⟨hh.trans_lt len,hr.trans_lt len⟩

/-- An unplaced row consists of leaves, so its bounded evaluated words fit at
every intermediate arithmetic node. -/
theorem fromTags_word_fits (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ)
    (inputs : ∀ j, x (pin j) < 2^w) (three : 3<2^w) (len : ts.length < 2^w) :
    ∀ e ∈ (fromTags ts pin).words, e.Fits w x := fun e he =>
  (leaf_fits e x (fromTags_nodes ts pin e he)).mpr (fromTags_bounded ts pin x inputs three len e he)

/-- Each relocated word is a leaf or one addition of two nonnegative leaves.
A bound on its actual serialized value therefore bounds all of its intermediates. -/
theorem placed_word_fits (ts : List Kind) (pin : Fin ts.length → I) (off box : I) (x : I → ℕ)
    (e : WidthExpr I) (he : e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words)
    (output : e.eval x < 2^w) : e.Fits w x := by
  rw [RecordCode.placed_words] at he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have hv : v ∈ (fromTags ts pin).words := by rw [←markedCode_words]; exact List.mem_map_of_mem hm
  have leaf := leaf_fits (w := w) v x (fromTags_nodes ts pin v hv)
  cases k <;> simp only [moved,WidthExpr.eval,WidthExpr.Fits,Op.apply,leaf] at output ⊢ <;> omega

/-- Zero offsets leave every evaluated scalar at its unplaced value. Inactive
slots thus need only the original raw word and immutable schema widths. -/
theorem placed_zero_fits (ts : List Kind) (pin : Fin ts.length → I) (off box : I) (x : I → ℕ)
    (hz : x off=0) (hb : x box=0) (inputs : ∀ j, x (pin j)<2^w) (three : 3<2^w) (len : ts.length<2^w) :
    ∀ e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words, e.Fits w x := by
  intro e he
  apply placed_word_fits _ _ _ _ _ e he
  rw [RecordCode.placed_words] at he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have hv : v ∈ (fromTags ts pin).words := by rw [←markedCode_words]; exact List.mem_map_of_mem hm
  cases k <;> simpa only [moved,WidthExpr.eval,Op.apply,hz,hb,Nat.zero_add] using
    fromTags_bounded ts pin x inputs three len v hv

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnRecordEmitter.lean
section

/-! # Immutable numeric records of the exterior sewing stage

Each positive maximal interval enables exactly one six-word clamp or nine-word
equality. Both possibilities read the same scalar bank. Old input positions
are relative to the work prefix and successor inputs follow the whole old site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse
open private zero_value from OAI.Computability.BorderVNP.ShortenPublicRelative
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- An interval ordinal and a choice of the clamp or equality record. -/
abbrev Row (n : ℕ) := Fin n × Bool
/-- A bit in one of the nine record words reserved at an interval ordinal. -/
abbrev Payload (n w : ℕ) := Fin n × Fin 9 × Fin w
/-- The fragment pins and the work and total-size words supplied for each interval. -/
abbrev Input (n w : ℕ) := Fragment.Pin n w ⊕ (Fin n × Bool × Fin w)

private def count (sourced : Bool) := if sourced then 9 else 6

private theorem count_le (b : Bool) : count b ≤ 9 := by cases b <;> decide

private def tags (b : Bool) := List.ofFn fun k : Fin (count b) => Layer.kind (k.castLE (count_le b))

/-- The two fixed row shapes at each interval ordinal share their physical nine-word bank. -/
def schema (n w : ℕ) : Schema (Row n) (Payload n w) where
  rows := (List.finRange n).flatMap fun i => [(i,false),(i,true)]
  tags r := tags r.2
  width _ := w
  pin r i j := (r.1,⟨i.val,by have h : i.val < (tags r.2).length := i.isLt; simp only [tags,List.length_ofFn] at h; exact h.trans_le (count_le _)⟩,j)

variable {n w : ℕ}

private def lit (a : ℕ) (j : Fin w) : Expr (Input n w) := .const (a.testBit (w-1-j.val))

private def raw (i : Fin n) (k : Fin 4) (j : Fin w) : Expr (Input n w) := .input (.inl (i,.inr (k,j)))

private def plus (i : Fin n) (b : Bool) (k : Fin 4) :=
  addWord (fun j : Fin w => (.input (.inr (i,b,j)) : Expr (Input n w))) (raw i k)

private def scalar (i : Fin n) (k : Fin 9) (j : Fin w) : Expr (Input n w) :=
  ![.and (.input (.inl (i,.inl true))) (lit 1 j),lit 1 j,raw i 2 j,plus i false 1 j,
    lit 0 j,lit 1 j,plus i true 3 j,lit 0 j,lit 1 j] k

private def expr : Pins (Row n) (Payload n w) w → Expr (Input n w)
  | .inl ((i,b),.inl ()) => .and (.input (.inl (i,.inl false))) (if b then .input (.inl (i,.inl true))
      else .not (.input (.inl (i,.inl true))))
  | .inl ((i,_),.inr j) => raw i 0 j
  | .inr (i,k,j) => scalar i k j

/-- The actual Boolean field emitter on the interval frame and the two looked-up prefix words. -/
noncomputable def frame (n w : ℕ) := (Frame.initial (id : Input n w → _)).step (expr (n:=n) (w:=w))

private theorem eval_expr (x : Input n w → Bool) (r) : (frame n w).eval x r = (expr r).eval x := by
  have hid : (Frame.initial (id : Input n w → _)).eval x = x := funext (Frame.initial_eval id x)
  simp only [frame,Frame.step_eval,hid]

private theorem plus_size (i : Fin n) (b : Bool) (k : Fin 4) (j : Fin w) :
    (plus i b k j).size ≤ 16*w+22 := sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) _

/-- Every output has a direct bounded formula. Neither widths nor site capacities index gates. -/
theorem frame_size : (frame n w).size ≤ (2*n*(1+w)+9*n*w)*(16*w+22) := by
  have hb (r) : (expr (n:=n) (w:=w) r).size ≤ 16*w+22 := by
    rcases r with ⟨⟨i,b⟩,u | j⟩ | ⟨i,k,j⟩
    · cases u; cases b <;> simp [expr,StatementCircuit.Expr.size]
    · change 1 ≤ _; omega
    · fin_cases k <;> first | exact plus_size .. | (change 1 ≤ _; omega) | (change 3 ≤ _; omega)
  have h := Frame.step_size_le (Frame.initial (id : Input n w → _)) expr _ hb
  simpa only [frame,Frame.initial_size,zero_add,Pins,Row,Payload,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_unit,Nat.mul_comm 2 n,Nat.mul_comm 9 n,Nat.mul_assoc] using h

/-- The active slot has exactly the observed opcode. -/
theorem flag (x : Input n w → Bool) (i : Fin n) (b : Bool) :
    (frame n w).eval x (.inl ((i,b),.inl ())) = true ↔
      Fragment.active (x ∘ Sum.inl) i = true ∧ x (.inl (i,.inl true)) = b := by
  cases b <;> simp [eval_expr,expr,Fragment.active,StatementCircuit.Expr.eval]

/-- Both fixed opcode candidates carry the same actual physical site number. -/
theorem owner_eq (x : Input n w → Bool) (i : Fin n) (b : Bool) :
    owner ((frame n w).eval x) (i,b) = (Fragment.parse (x ∘ Sum.inl) i).site := by
  simp [owner,eval_expr,expr,raw,Fragment.parse,Fragment.parseRow,Fragment.word,StatementCircuit.Expr.eval]

private theorem raw_value (x : Input n w → Bool) (i : Fin n) (k : Fin 4) :
    wordValue x (raw i k) = Fragment.word (fun j => x (.inl (i,j))) k := rfl

private theorem lit_value (x : Input n w → Bool) (a : ℕ) (h : a < 2^w) : wordValue x (lit a) = a :=
  (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt h)

private def baseWord (x : Input n w → Bool) (i : Fin n) (b : Bool) := value fun j => x (.inr (i,b,j))

private theorem plus_value (x : Input n w → Bool) (i : Fin n) (b : Bool) (k : Fin 4)
    (fit : baseWord x i b + Fragment.word (fun j => x (.inl (i,j))) k < 2^w) :
    wordValue x (plus i b k) = baseWord x i b + Fragment.word (fun j => x (.inl (i,j))) k :=
  addWord_value _ _ _ fit

private theorem scalar_values (x : Input n w → Bool) (i : Fin n) (s : Site)
    (hw : baseWord x i false = s.work) (he : baseWord x i true = s.size)
    (one : 1 < 2^w) (oldFit : s.work + Fragment.word (fun j => x (.inl (i,j))) 1 < 2^w)
    (newFit : x (.inl (i,.inl true)) = true → s.size + Fragment.word (fun j => x (.inl (i,j))) 3 < 2^w)
    (c : Fin 9) (valid : c.val < count (x (.inl (i,.inl true)))) :
    let z := Fragment.word fun j => x (.inl (i,j))
    value (fun j => (frame n w).eval x (.inr (i,c,j))) =
      ![Bool.toNat (x (.inl (i,.inl true))),1,z 2,s.work+z 1,0,1,s.size+z 3,0,1] c := by
  intro z
  simp only [eval_expr,expr]
  have old := plus_value x i false 1 (by rwa [hw])
  rw [hw] at old
  have h0 := lit_value x 0 (Nat.two_pow_pos _)
  have h1 := lit_value x 1 one
  have op : wordValue x (fun j => scalar i 0 j) = (x (.inl (i,.inl true))).toNat := by
    cases h : x (.inl (i,.inl true)) with
    | false => simpa only [wordValue,scalar,Matrix.cons_val_zero,StatementCircuit.Expr.eval,h,
        Bool.false_and,Bool.toNat_false] using (zero_value w)
    | true => simpa only [wordValue,scalar,Matrix.cons_val_zero,StatementCircuit.Expr.eval,h,
        Bool.true_and,Bool.toNat_true] using h1
  cases hs : x (.inl (i,.inl true)) with
  | false =>
    have hk : c.val < 6 := by simpa [hs,count] using valid
    fin_cases c <;> first | exact op.trans (congrArg Bool.toNat hs) | exact h0 | exact h1 | exact old | rfl | (exfalso; exact (by decide : ¬ (6:ℕ) < 6) hk)
  | true =>
    have new := plus_value x i true 3 (by rw [he]; exact newFit hs)
    rw [he] at new
    fin_cases c <;> first | exact op.trans (congrArg Bool.toNat hs) | exact h0 | exact h1 | exact old | exact new | rfl

private theorem canonical (b : Bool) (s : Site) (start wid new : ℕ) :
    List.ofFn (fun k : Fin (count b) =>
      (Layer.kind (k.castLE (count_le b)),![b.toNat,1,wid,s.work+start,0,1,s.size+new,0,1] (k.castLE (count_le b)))) =
      marked (Interval.record s ⟨start,wid,if b then some new else none⟩) := by cases b <;> rfl

/-- The immutable six or nine words and both address relocation positions describe the
actual selected interval of the retained site's input. Only a live source needs a fitting target. -/
theorem read (x : Input n w → Bool) (i : Fin n) (s : Site) (one : 1 < 2^w)
    (hw : value (fun j => x (.inr (i,false,j))) = s.work)
    (he : value (fun j => x (.inr (i,true,j))) = s.size)
    (oldFit : s.work + (Fragment.parse (x ∘ Sum.inl) i).run.oldStart < 2^w)
    (newFit : ∀ j ∈ (Fragment.parse (x ∘ Sum.inl) i).run.source, s.size+j < 2^w) :
    (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) =
      marked ((Fragment.parse (x ∘ Sum.inl) i).run.record s) := by
  let b := x (.inl (i,.inl true))
  let z := Fragment.word (fun j => x (.inl (i,j)))
  have target : b = true → s.size + z 3 < 2^w := by
    intro h
    apply newFit
    change z 3 ∈ (if b then some (z 3) else none)
    simp [h]
  change _ = marked (Interval.record s ⟨z 1,z 2,if b then some (z 3) else none⟩)
  rw [← canonical b s,Schema.read]
  apply List.ext_getElem
  · simp [schema,tags,b]
  · intro j hj hj'
    simp only [schema,List.getElem_ofFn,tags] at *
    have hlt : j < count b := by simpa using hj'
    let c : Fin 9 := ⟨j,hlt.trans_le (count_le b)⟩
    apply Prod.ext
    · change (List.ofFn _)[j]' _ = _
      rw [List.getElem_ofFn]
    · exact scalar_values x i s hw he one oldFit target c hlt

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnRecordSection.lean
section

/-! # The exterior sewing records at each physical site

A site-keyed scan of the immutable output visits exactly the enabled opcode of
each interval. Appending this section to the predecessor tape produces the
full directory of the retained, sewn private site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse
open scoped Classical

variable {n w : ℕ} {V : Type*}

/-- Stable interval list at one sparse physical site number. -/
def runsAt (xs : List Fragment.Parsed) (key : ℕ) :=
  xs.filterMap fun p => if p.site=key then some p.run else none

private def decode {n w : ℕ} (x : Input n w → Bool) (i : Fin n) :=
  if Fragment.active (x ∘ Sum.inl) i then some (Fragment.parse (x ∘ Sum.inl) i) else none

private theorem mem_run (x : Input n w → Bool) (key : ℕ) (i : Fin n)
    (live : Fragment.active (x ∘ Sum.inl) i = true) (same : (Fragment.parse (x ∘ Sum.inl) i).site = key) :
    (Fragment.parse (x ∘ Sum.inl) i).run ∈ runsAt (Fragment.list (x ∘ Sum.inl)) key := by
  refine List.mem_filterMap.mpr ⟨Fragment.parse (x ∘ Sum.inl) i,List.mem_filterMap.mpr ⟨i,List.mem_finRange _,?_⟩,?_⟩
  · simp [live]
  · simp [same]

private theorem atKey (x : Input n w → Bool) (key : ℕ) (s : Site)
    (correct : ∀ i, Fragment.active (x ∘ Sum.inl) i = true → (Fragment.parse (x ∘ Sum.inl) i).site=key →
      (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) = marked ((Fragment.parse (x ∘ Sum.inl) i).run.record s)) :
    (schema n w).atSite ((frame n w).eval x) key =
      (runsAt (Fragment.list (x ∘ Sum.inl)) key).map (fun p => marked (p.record s)) := by
  let get (r : Row n) := if (frame n w).eval x (.inl (r,.inl ())) ∧ owner ((frame n w).eval x) r = key
    then some ((schema n w).read ((frame n w).eval x) r) else none
  have loop (xs : List (Fin n)) : (xs.flatMap (fun i => [(i,false),(i,true)])).filterMap get =
      (runsAt (xs.filterMap (decode x)) key).map (fun p => marked (p.record s)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,List.filterMap_append,ih]
      by_cases live : Fragment.active (x ∘ Sum.inl) i = true
      · by_cases same : (Fragment.parse (x ∘ Sum.inl) i).site = key
        · have word := correct i live same
          cases h : x (.inl (i,.inl true)) <;>
            simp [get,flag,owner_eq,live,same,h,decode,runsAt] at word ⊢ <;> exact word
        · simp [get,flag,owner_eq,live,same,decode,runsAt]
      · simp [get,flag,owner_eq,live,decode,runsAt]
  exact loop (List.finRange n)

/-- On a genuine ordered interval frame, all scalar words, row boundaries and attained
site owners of the physical section agree with the actual maximal reconstruction runs. -/
theorem frame_section (x : Input n w → Bool) (id : V ↪ ℕ) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
    (owners : ∀ i, Fragment.active (x ∘ Sum.inl) i = true → ∃ v, (Fragment.parse (x ∘ Sum.inl) i).site = id v)
    (rows : ∀ v, runsAt (Fragment.list (x ∘ Sum.inl)) (id v) = intervals (source v))
    (bases : ∀ i v, (Fragment.parse (x ∘ Sum.inl) i).site = id v → ∀ b,
      value (fun j => x (.inr (i,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size + size v < 2^w) (one : 1 < 2^w) :
    (schema n w).Section ((frame n w).eval x) id (fun v => (intervals (source v)).map (Interval.record (prior v))) := by
  constructor
  · rintro ⟨i,b⟩ _ en
    rw [owner_eq]
    exact owners i ((flag x i b).mp en).1
  · intro v
    have correct (i : Fin n) (live : Fragment.active (x ∘ Sum.inl) i = true) (same : (Fragment.parse (x ∘ Sum.inl) i).site = id v) :
        (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) =
          marked ((Fragment.parse (x ∘ Sum.inl) i).run.record (prior v)) := by
      let p := (Fragment.parse (x ∘ Sum.inl) i).run
      have hp : p ∈ intervals (source v) := rows v ▸ mem_run x (id v) i live same
      have bounds := intervals_cover (source v)
      have h₁ := bounds.oldFit p hp
      have h₂ := fit v
      apply read x i (prior v) one (bases i v same false) (bases i v same true)
      · change (prior v).work + p.oldStart < 2^w
        change (prior v).work+(prior v).incoming+size v < 2^w at h₂
        omega
      · intro j hj
        have h₃ := bounds.newFit p hp j (by simpa only [Option.mem_def] using hj)
        omega
    rw [atKey x (id v) (prior v) correct,rows,List.map_map]
    rfl

variable {R B σ : Type*} [Fintype R] [Fintype B] [Fintype σ]

/-- Appending the actual site-local interval payload gives exactly the new private
site history, including both older observations and every sewn stage descriptor. -/
theorem append_image (S : Schema R B) (hist : Frame σ (Pins R B w)) (src : Frame σ (Input n w))
    (x : σ → Bool) (id : V ↪ ℕ) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
    (old : S.Image (hist.eval x) id prior)
    (owners : ∀ i, Fragment.active (src.eval x ∘ Sum.inl) i = true → ∃ v, (Fragment.parse (src.eval x ∘ Sum.inl) i).site=id v)
    (rows : ∀ v, runsAt (Fragment.list (src.eval x ∘ Sum.inl)) (id v) = intervals (source v))
    (bases : ∀ i v, (Fragment.parse (src.eval x ∘ Sum.inl) i).site=id v → ∀ b,
      value (fun j => src.eval x (.inr (i,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size + size v < 2^w) (one : 1 < 2^w) :
    (S.append (schema n w)).Image ((appendFrame hist ((frame n w).subst src)).eval x) id
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have h := frame_section (src.eval x) id prior size source owners rows bases fit one
  have ev : ((frame n w).subst src).eval x = (frame n w).eval (src.eval x) := funext fun z => Frame.subst_eval _ _ _ _
  rw [←ev] at h
  have full := appendFrame_section S (schema n w) hist ((frame n w).subst src) x id _ _ (old.toSection S) h
  exact full.image _ _ (fun v => (stage_rows ..).symm)

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnRecordCompile.lean
section

/-! # Compiling sparse sewing intervals and their public site-local operands

The first pass orders and coalesces genuine geometric fragments. Two batched
lookups on the resulting owner words read the measured work and complete old
extent. The final pass freezes the interval descriptors on the same bus.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Index a bit of a source site’s work or total-size word. -/
abbrev Amounts (s w : ℕ) := Fin s × Bool × Fin w
/-- Input pins for the merged fragment together with its source-site amount table. -/
abbrev Columns (s n w : ℕ) := Fragment.Pin n w ⊕ Amounts s w

variable {s n w : ℕ} (code : Fin s ↪ Fin (2^w))

private noncomputable def amount (b : Bool) : Frame (Columns s n w) (Fin n × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (Fin n)) code (fun v j => .input (.inr (v,b,j))) (fun i j => .input (.inl (i,.inr (0,j))))

private def readPin : Input n w → Columns s n w ⊕ ((Fin n × Fin w) ⊕ (Fin n × Fin w))
  | .inl z => .inl (.inl z)
  | .inr (i,b,j) => .inr (if b then .inr (i,j) else .inl (i,j))

/-- Look up both true old site prefixes once per active owner in the maximal sparse rectangle. -/
noncomputable def addressFrame : Frame (Columns s n w) (Input n w) :=
  (parallelFrame (amount code false) (amount code true)).withInput.select readPin

private theorem amount_size (b : Bool) : (amount (n:=n) code b).size ≤ lookupCost s n w w := by
  have h := queries_size (layout (Fin s) (Fin n)) (fun v => fixed (σ:=Columns s n w) (code v))
    (fun v j => .input (.inr (v,b,j))) (fun i j => .input (.inl (i,.inr (0,j))))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [amount,PackedLookup.lookup,lookupCost,Fintype.card_fin,Nat.mul_one] using h

/-- Only the two physical sparse key searches contribute new gates in the address frame. -/
theorem addressFrame_size : (addressFrame (n:=n) code).size ≤ 2*lookupCost s n w w := by
  simp only [addressFrame,Frame.select_size,Frame.withInput_size,parallelFrame_size,two_mul]
  exact Nat.add_le_add (amount_size ..) (amount_size ..)

/-- The merged interval frame is forwarded without changing its enable or data words. -/
theorem addressFrame_fragment (x : Columns s n w → Bool) (z : Fragment.Pin n w) :
    (addressFrame code).eval x (.inl z) = x (.inl z) := by simp [addressFrame,readPin]

/-- A real site lookup reads the actual selected old scalar, including leading zeroes. -/
theorem addressFrame_value (x : Columns s n w → Bool) (i : Fin n) (v : Fin s) (b : Bool)
    (owner : (Fragment.parse (x ∘ Sum.inl) i).site = (code v).val) :
    value (fun j => (addressFrame code).eval x (.inr (i,b,j))) = value (fun j => x (.inr (v,b,j))) := by
  let table (a : Fin s) (j : Fin w) : Expr (Columns s n w) := .input (.inr (a,b,j))
  let query (r : Fin n) (j : Fin w) : Expr (Columns s n w) := .input (.inl (r,.inr (0,j)))
  have address : wordValue x (query i) = (code v).val := owner
  have h := PackedLookup.lookup_value (layout (Fin s) (Fin n)) code table query x i v address
  change value (fun j => (amount code b).eval x (i,j)) = value (fun j => x (.inr (v,b,j))) at h
  cases b <;> simpa only [addressFrame,readPin,Frame.select_eval,Frame.withInput_eval_inr,Bool.false_eq_true,
    ite_false,ite_true,parallelFrame_eval_inl,parallelFrame_eval_inr] using h

variable {σ : Type*} [Fintype σ] (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)

private noncomputable def together :=
  parallelFrame ((Fragment.maximal n w).subst raw) (Frame.initial col)

/-- The original state, its true geometry, maximal sparse sort, and two authenticated prefix reads. -/
noncomputable def sourceFrame := (addressFrame code).subst (together raw col)

/-- All public sewing words of the new immutable terminal site section. -/
noncomputable def tape := (frame n w).subst (sourceFrame code raw col)

/-- Gate count in terms of the physical fragment rectangle and real old site slots. -/
theorem tape_size : (tape code raw col).size ≤ raw.size + 3000*(n+1)*(w+Nat.clog 2 n+1)^3 +
    2*lookupCost s n w w + (2*n*(1+w)+9*n*w)*(16*w+22) := by
  simp only [tape,sourceFrame,together,Frame.subst_size,parallelFrame_size,Frame.initial_size,Nat.add_zero]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Fragment.maximal_size n w) _) (addressFrame_size code)) frame_size

/-- Real physical merged interval output inside the final encoder. -/
theorem source_fragment (x : σ → Bool) :
    (sourceFrame code raw col).eval x ∘ Sum.inl = (Fragment.maximal n w).eval (raw.eval x) := by
  funext z
  simp [sourceFrame,together,addressFrame_fragment]

/-- The work prefix and old extent are loaded from precisely the owner of the merged slot. -/
theorem source_base (x : σ → Bool) (i : Fin n) (v : Fin s) (b : Bool)
    (owner : (Fragment.parse ((Fragment.maximal n w).eval (raw.eval x)) i).site = (code v).val) :
    value (fun j => (sourceFrame code raw col).eval x (.inr (i,b,j))) = value (fun j => x (col (v,b,j))) := by
  let y := (together raw col).eval x
  have hy : y ∘ Sum.inl = (Fragment.maximal n w).eval (raw.eval x) := by
    funext z; simp [y,together]
  have h := addressFrame_value code y i v b (hy ▸ owner)
  simpa only [sourceFrame,Frame.subst_eval,y,together,parallelFrame_eval_inr,Frame.initial_eval] using h

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSiteTagRead.lean
section

/-! # Pointwise sparse observations of a tagged site, with its original choices fixed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site

open Diagonal.CellEntries
open scoped Classical

variable {Param Gadget : Type*}

/-- The actual observation fiber for one fixed input and the original
private choices belonging to this site. A successful occurrence of a zero
field scalar remains a passing tag with its true matrix identifier. -/
structure TagRead (site : Site) (input : Fin site.incoming → Bool)
    (compatible : (Fin site.work → Bool) → Prop) (tag : Entry Param Gadget) (number : Gadget ↪ ℕ) where
  /-- Canonical original choices followed by all forced staging bits. -/
  work : Fin site.work → Bool
  /-- Actual ordered observations of the sparse private program. -/
  observations : List (Bool × Option ℕ)
  /-- The selected work contains the prescribed independent private choices. -/
  chosen : compatible work
  /-- Passing is exactly this work vector and the nonzero tagged entry. -/
  read : ∀ g os, compatible g → (site.observe (bits g input) = some os ↔
    tag ≠ 0 ∧ g = work ∧ os = observations)
  /-- Native scalar-ID counts agree at every position, before specialization. -/
  count : tag ≠ 0 → ∀ g, (observations.filterMap Prod.snd).count (number g) = (counters tag).2 g

variable {site current : Site} {tag : Entry Param Gadget} {number : Gadget ↪ ℕ}
    {compatible : (Fin site.work → Bool) → Prop}

/-- Compare original private choices in the offset-zero birth region of
a retained site. -/
def Retention.original (r : site.Retention current) (w : Fin current.work → Bool) : Fin site.work → Bool :=
  fun i => w (i.castLE r.work_le)

/-- Appending the actual forced inputs preserves the complete tagged
observation fiber, including its order and each selected scalar count. -/
def TagRead.retained (r : site.Retention current) (loc : site.Local) (input : Fin current.incoming → Bool)
    (h : TagRead site (r.readInput input) compatible tag number) :
    TagRead current input (fun g => compatible (r.original g)) tag number where
  work := r.complete input h.work
  observations := h.observations
  chosen := by
    have old : r.original (r.complete input h.work) = h.work :=
      funext fun j => r.complete_prefix input h.work j
    exact old.symm ▸ h.chosen
  read g os hg := by
    rw [r.observe_iff loc input os g]
    constructor
    · rintro ⟨v,seen,hv⟩
      have old : r.original g = v := by
        rw [←hv]
        exact funext fun j => r.complete_prefix input v j
      obtain ⟨pass,eq,report⟩ := (h.read v os (old ▸ hg)).mp seen
      exact ⟨pass,hv.symm.trans (congrArg (r.complete input) eq),report⟩
    · rintro ⟨pass,rfl,rfl⟩
      exact ⟨h.work,(h.read _ _ h.chosen).mpr ⟨pass,rfl,rfl⟩,rfl⟩
  count := h.count

/-- A passing prescribed birth tag has exactly one compatible successful
work vector, even if many other independent bottom witnesses pass. -/
theorem TagRead.unique {input : Fin site.incoming → Bool} (h : TagRead site input compatible tag number)
    (passed : tag ≠ 0) : ∃! g, compatible g ∧ ∃ os, site.observe (bits g input) = some os := by
  refine ⟨h.work,⟨h.chosen,h.observations,(h.read _ _ h.chosen).mpr ⟨passed,rfl,rfl⟩⟩,?_⟩
  rintro g ⟨hg,os,seen⟩
  exact ((h.read g os hg).mp seen).2.1

end Packing.Inherited.Site

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalProfilePaidTags.lean
section

/-! # The paid box reports the selected tagged entries, before evaluating their scalars -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals PaidBox Diagonal.CellEntries
open private extendWires extendPorts from OAI.Computability.BorderVNP.PackedSewnTileColumnReads
open scoped Classical

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    {Param Gadget : Type*} (e : PaidIdentity K D m) (src : Pack D P bits (Entry Param Gadget))
    (field : src.layout.Tables K) {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : src.layout.Edge → Bool) (first : Fin D × Bool)
    (q : ProfileCounts e (blocks src.layout bin perm m)) (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
    (a : A) (i : Fin e.count) (v : (e.net i).Site)

local notation3 "p₀" => (⟨src.layout,field⟩ : Pack D P bits K)
local notation3 "G₀" => (output e p₀ bin perm positive first q).layout
local notation3 "here₀" => PaidPhysical.site e p₀ bin perm positive first q a i v

/-- Every local assignment has exactly one successful staging word and reports exactly
the scalar positions occurring in its tagged product, including repeated positions. -/
theorem tag_read (edgeID : (G₀).Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (z : ∀ c : Incident G₀ here₀, Fin ((G₀).width c.val) → Bool)
    (x : ∀ u : Attached G₀ here₀, Fin (bits u.val) → Bool) :
    Nonempty ((physical e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos)).TagRead (inputWords G₀ edgeID portID here₀ z x) (fun _ => True)
      ((roundTags src bin perm e pos positive first q).table here₀ z x) num) := by
  let wires := extendWires G₀ here₀ z
  let ext := extendPorts G₀ here₀ x
  have hz : (fun c : Incident G₀ here₀ => wires c.val) = z := by
    funext c k
    simp only [wires,extendWires,dite_eq_left c.property]
  have hx : (fun u : Attached G₀ here₀ => ext u.val) = x := by
    funext u k
    simp only [ext,extendPorts,dite_eq_left u.property]
  let selected (j : Fin ((q a).val i)) := pos (selectedEntry e i v (q a).val
    (PaidPhysical.profileWires e p₀ bin perm positive first q a wires) j)
  let words := inputWords G₀ edgeID portID here₀ z x
  let canon := canonicalWork ((q a).val i) (incoming G₀ here₀) e i v
    (starts e p₀ bin perm positive first q a i v edgeID portID) words
  let seen := List.ofFn fun j => (false,some (num (selected j)))
  let tagged : (G₀).Tables (Entry Param Gadget) := (roundTags src bin perm e pos positive first q).table
  have ht := PaidPhysical.tagged_read e src field bin perm positive first q pos a i v wires ext
  change tagged here₀ (fun c : Incident G₀ here₀ => wires c.val) (fun u : Attached G₀ here₀ => ext u.val) = ∏ j, gadget (Param := Param) (selected j) at ht
  rw [hz,hx] at ht
  change Nonempty ((physical e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos)).TagRead words
    (fun _ => True) (tagged here₀ z x) num)
  rw [ht]
  have pass : (∏ j, gadget (Param := Param) (selected j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => WithZero.coe_ne_zero
  refine ⟨⟨canon,seen,trivial,?_,fun _ => PaidPhysical.observed_count (Param := Param) selected num⟩⟩
  intro g os _
  have h := physical_work_iff e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos) wires ext g os
  rw [hz,hx] at h
  exact h.trans ⟨fun h => ⟨pass,h⟩,And.right⟩

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCompilerRows.lean
section

/-! # Public and private row bounds fixed by one paid crossing identity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The row shapes needed by the actual packet compiler. Their two size
constants depend only on the chosen paid identity. -/
def Site.CompilerRows (s : Site) : Prop :=
  s.Schema ∧ s.RowBound (16*(e.count+1)) ∧ s.TableBound (tableLimit e)

/-- The degree-three initial table and scalar bottom row bounds instantiate
the joint invariant for any fixed paid identity. -/
theorem Site.CompilerRows.of_initial {s : Site} (h : s.Schema) (hr : s.RowBound 9) (ht : s.TableBound 8) :
    s.CompilerRows e :=
  ⟨h,fun r hx => (hr r hx).trans (by omega),Site.TableBound.of_eight e ht⟩

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- One actual crossing transition preserves the joint compiler bounds,
including the histogram checks, the newly born paid sites, and all staged
old inputs. -/
theorem roundSites_compilerRows (h : ∀ v, (old v).CompilerRows e)
    (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).CompilerRows e :=
  ⟨roundSites_schema e p bin perm positive first q binName position siteID edgeID portID old cuts (fun j => (h j).1) v,
   roundSites_rowBound e p bin perm positive first q binName position siteID edgeID portID old cuts le_rfl
     (fun j => (h j).2.1) v,
   roundSites_tableBound e p bin perm positive first q binName position siteID edgeID portID old cuts
     (fun j => (h j).2.2) v⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
