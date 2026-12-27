-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ShortenPublicRelativeBatch
import OAI.Computability.BorderVNP.PackedBankEmitBound
import OAI.Computability.BorderVNP.PackedBankBoxOrdinal
import OAI.Computability.BorderVNP.BranchCurveComponentField
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.CellPacketEncodeRecord
import OAI.Computability.BorderVNP.RoutingISACallModel

-- OAI/Computability/BorderVNP/PackedBankInheritedTieCount.lean
section

/-! # Exact tie count at an inherited site of a selected crossing

Old incident cable–band pairs are in bijection with the live successor wires
read by the old table. A cut self-loop uses its source hook. Every attached
external port contributes one additional tie.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
  (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (v : p.layout.Site)

private noncomputable abbrev L := (output e p bin perm positive first q).layout
private noncomputable abbrev selected := (partition p.layout bin perm m).selected

/-- The live wire IDs tied to the inherited slab at this old site. -/
abbrev TiedWires := {c : (L e p bin perm positive first q).Edge //
  gathered e p bin perm positive first q (.inl v) c ∧
    ((L e p bin perm positive first q).src c = .inl v ∨ (L e p bin perm positive first q).dst c = .inl v)}

private noncomputable def toTie (z : Incident p.layout v × Band D) :
    TiedWires e p bin perm positive first q v :=
  let wire := oldBandWire e p bin perm positive first q v z.1 z.2
  ⟨wire.val,by
    dsimp only [wire]
    unfold oldBandWire
    split
    · split
      · exact trivial
      · assumption
    · exact trivial,wire.property⟩

/-- Every distinct old cable–band pair names exactly one tied physical successor
wire at this site, including empty bands and the source side of a cut loop. -/
noncomputable def tiedWiresEquiv : (Incident p.layout v × Band D) ≃ TiedWires e p bin perm positive first q v := by
  apply Equiv.ofBijective (toTie e p bin perm positive first q v)
  constructor
  · intro s t h
    apply oldBandWire_injective e p bin perm positive first q v
    exact Subtype.ext (congrArg (fun z : TiedWires e p bin perm positive first q v => z.val) h)
  · rintro ⟨wire,hok,hat⟩
    rcases wire with (c | c) | c | z
    · have hs : p.layout.src c.val.1 = v := by
        rcases hat with hs | hd
        · exact Sum.inl.inj hs
        · cases hd
      refine ⟨(⟨c.val.1,Or.inl hs⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∈ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_left hmem,dite_eq_left hs]
      rfl
    · have hd : p.layout.dst c.val.1 = v := by
        rcases hat with hd | h
        · exact Sum.inl.inj hd
        · cases h
      have hs : p.layout.src c.val.1 ≠ v := hok
      refine ⟨(⟨c.val.1,Or.inr hd⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∈ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_left hmem,dite_eq_right hs]
      rfl
    · have hinc : p.layout.src c.val.1 = v ∨ p.layout.dst c.val.1 = v :=
        hat.imp Sum.inl.inj Sum.inl.inj
      refine ⟨(⟨c.val.1,hinc⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∉ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_right hmem]
      rfl
    · exact False.elim hok

/-- Exact number of inherited band ties and external-port ties charged at the
old site, expressed in terms of its original local packet. -/
theorem old_tieRows [Fintype P] :
    tieRows (L e p bin perm positive first q) (gathered e p bin perm positive first q (.inl v)) (.inl v) =
      Fintype.card (Incident p.layout v) * Fintype.card (Band D) + Fintype.card {t : P // p.layout.attach t = v} := by
  let G := L e p bin perm positive first q
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  have hw := Fintype.card_congr (tiedWiresEquiv e p bin perm positive first q v)
  rw [Fintype.card_prod] at hw
  exact congrArg₂ (· + ·) hw.symm (Fintype.card_congr ports)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankBoxPhysical.lean
section

/-! # Actual cable bases of a sewn paid-term site

Each paid-site input row names either an original term edge or a feeder
from a physical terminal. Its public base is the shared internal or supplied
wire address of that cable in the owning cell. The resulting box reads the
same paid-table addresses as the actual sewn output factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Crossing.CellBox PaidBox CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals
open private bundleWidth from OAI.Computability.BorderVNP.BranchChartIndependent
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

variable (s : A) (a : Fin e.count) (v : (e.net a).Site)

/-- The sewn site's name in the actual combining-step output. -/
def site : (G e p bin perm positive first q).Site := .inr ⟨s,.inr (.inr ⟨a,v⟩)⟩

/-- Incidence of a physical internal term cable or feeder at this bank site. -/
def cable (r : PaidBox.Bundle (e.net a) v) :
    {u : (G e p bin perm positive first q).Edge // (G e p bin perm positive first q).src u =
      site e p bin perm positive first q s a v ∨ (G e p bin perm positive first q).dst u =
        site e p bin perm positive first q s a v} := by
  rcases r with ⟨u,hu⟩ | ⟨u,hu⟩
  · refine ⟨.inr (.inr ⟨s,.inr (.inr ⟨a,u⟩)⟩), hu.imp ?_ ?_⟩ <;> exact congrArg (site e p bin perm positive first q s a)
  · exact ⟨.inr (.inr ⟨s,.inr (.inl (a,u))⟩),Or.inr (congrArg (site e p bin perm positive first q s a) hu)⟩

omit [Fintype P] in
private theorem cable_width (r : PaidBox.Bundle (e.net a) v) :
    (G e p bin perm positive first q).width (cable e p bin perm positive first q s a v r).val =
      (q s).val a * bundleWidth (e.net a) v r := by cases r <;> rfl

/-- The actual profile-internal cable words as a restriction of the complete sewn assignment. -/
def profileWires (y : (G e p bin perm positive first q).Assignment) :
    (e.profile (blocks p.layout bin perm m s) (q s).val).Assignment :=
  fun u => y (.inr (.inr ⟨s,u⟩))

omit [Fintype P] in
/-- Exact local factor of the sewn pack, read directly at the old one-copy table addresses. -/
theorem site_read (y : (G e p bin perm positive first q).Assignment) (x : Ports bits) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x
      (site e p bin perm positive first q s a v) =
    ∏ i : Fin ((q s).val a), e.entry (selectedEntry e a v (q s).val (profileWires e p bin perm positive first q s y) i) :=
  rfl

private def oneLane (r : PaidBox.Bundle (e.net a) v) (k : Fin (bundleWidth (e.net a) v r)) :
    Lane (e.net a) v := Equiv.sumSigmaDistrib (fun r => Fin (bundleWidth (e.net a) v r)) ⟨r,k⟩

omit [NeZero D] in
private theorem orderedLane (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)))
    (k : Fin (widths (e.net a) v r)) :
    (laneOrder (e.net a) v).symm (finSigmaFinEquiv ⟨r,k⟩) =
      oneLane e a v ((Fintype.equivFin _).symm r) k := by
  let read (z : Σ t, Fin (widths (e.net a) v t)) := oneLane e a v ((Fintype.equivFin _).symm z.1) z.2
  exact congrArg read ((finSigmaFinEquiv (n := widths (e.net a) v)).symm_apply_apply ⟨r,k⟩)

omit [Fintype P] in
private theorem readLane (y : (G e p bin perm positive first q).Assignment) (i : Fin ((q s).val a))
    (r : PaidBox.Bundle (e.net a) v) (k : Fin (bundleWidth (e.net a) v r)) :
    y (cable e p bin perm positive first q s a v r).val
      (Fin.cast (cable_width e p bin perm positive first q s a v r).symm (finProdFinEquiv (i,k))) =
    bankLanes e.net antipodalPosition (fun u => by obtain ⟨i,b⟩ := u; cases b <;> simp [antipodalPosition])
      (q s).val (profileWires e p bin perm positive first q s y) a v i (oneLane e a v r k) := by
  cases r <;> rfl

variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
  {edges ports sites : ℕ} (edgeID : (G e p bin perm positive first q).Edge ↪ Fin edges)
  (portID : P ↪ Fin ports) (aux : (G e p bin perm positive first q).Site → ℕ)

private abbrev V := site e p bin perm positive first q s a v
private abbrev c := cell (V e p bin perm positive first q s a v)

/-- Canonical cable-base column for the site's frozen public packet. -/
noncomputable def bases (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) : ℕ :=
  CellAddresses.wireBase (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)
    edgeID portID aux ⟨V e p bin perm positive first q s a v,rfl⟩
      (cable e p bin perm positive first q s a v ((Fintype.equivFin _).symm r))

/-- With the actual shared cable bases installed, every copied lane is the
one selected by the paid profile network on the cell's physical wire assignment. -/
theorem physical_data
    (g : Fin (CellAddresses.guessedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
    (z : Fin (CellAddresses.siteSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell) aux) → Bool)
    (x : Fin (CellAddresses.suppliedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
    (i : Fin ((q s).val a)) (k : Fin (arity e a v)) :
    let G := G e p bin perm positive first q
    let c := cell (V e p bin perm positive first q s a v)
    let b := bases e p bin perm positive first q s a v cell edgeID portID aux
    let bank := lookup (CellAddresses.bank G cell c aux g z x)
    let y := CellAddresses.assignment G cell c edgeID portID g x
    PaidBinding.data (widths (e.net a) v) ((q s).val a) b bank i k =
      PaidBox.data e a v (q s).val (profileWires e p bin perm positive first q s y) i k := by
  dsimp only
  let G := G e p bin perm positive first q
  let u := V e p bin perm positive first q s a v
  let c := cell u
  let w := widths (e.net a) v
  let b := bases e p bin perm positive first q s a v cell edgeID portID aux
  let bank := lookup (CellAddresses.bank G cell c aux g z x)
  let y := CellAddresses.assignment G cell c edgeID portID g x
  obtain ⟨⟨r,k⟩,rfl⟩ := (finSigmaFinEquiv (n := w)).surjective k
  let u' := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  let edge := cable e p bin perm positive first q s a v u'
  let lane := Fin.cast (cable_width e p bin perm positive first q s a v u').symm (finProdFinEquiv (i,k))
  have hv := CellAddresses.assignment_at G cell c edgeID portID aux g z x ⟨u,rfl⟩ edge lane
  have hpos : lane.val = i.val*w r+k.val := by simp [lane,u',w,widths,Nat.mul_comm,Nat.add_comm]
  change PaidBinding.data w ((q s).val a) b bank i (finSigmaFinEquiv ⟨r,k⟩) = _
  rw [PaidBinding.data,(finSigmaFinEquiv (n := w)).symm_apply_apply ⟨r,k⟩, PaidBox.data,orderedLane]
  exact (by simpa only [hpos,Nat.add_assoc,b,bases,bank,u',edge] using hv :
    bank (b r + i.val*w r+k.val) = y edge.val lane).trans
    (readLane e p bin perm positive first q s a v y i u' k)

local notation3 "G₀" => G e p bin perm positive first q
local notation3 "v₀" => V e p bin perm positive first q s a v
local notation3 "c₀" => cell v₀
local notation3 "copies₀" => Subtype.val (q s) a
local notation3 "bases₀" => bases e p bin perm positive first q s a v cell edgeID portID aux
local notation3 "widths₀" => widths (e.net a) v

variable (g : Fin (CellAddresses.guessedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
  (z : Fin (CellAddresses.siteSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell) aux) → Bool)
  (x : Fin (CellAddresses.suppliedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)

local notation3 "bank₀" => lookup (CellAddresses.bank G₀ cell c₀ aux g z x)
local notation3 "y₀" => CellAddresses.assignment G₀ cell c₀ edgeID portID g x
local notation3 "profile₀" => profileWires e p bin perm positive first q s y₀

private theorem entry_eq (i : Fin copies₀) :
    PaidBinding.entryAt copies₀ e a v bases₀ bank₀ i = selectedEntry e a v (q s).val profile₀ i := by
  let encode (b : Lane (e.net a) v → Bool) : e.Entry :=
    ⟨a,v,(fun u k => b (.inl ⟨u,k⟩)),(fun u k => b (.inr ⟨u,k⟩))⟩
  let incoming := fun l => PaidBinding.data widths₀ copies₀ bases₀ bank₀ i (laneOrder (e.net a) v l)
  let exactBits := bankLanes e.net antipodalPosition (fun u => by obtain ⟨j,b⟩ := u; cases b <;> simp [antipodalPosition])
    (q s).val profile₀ a v i
  change encode incoming = encode exactBits
  apply congrArg encode
  funext l
  have h := physical_data e p bin perm positive first q s a v cell edgeID portID aux g z x i
    (laneOrder (e.net a) v l)
  exact h.trans (congrArg exactBits ((laneOrder (e.net a) v).symm_apply_apply l))

private theorem canonical_eq :
    PaidBinding.canonical widths₀ copies₀ bases₀ bank₀ = siteBank e a v (q s).val profile₀ := by
  have hd := funext fun i => funext fun k =>
    physical_data e p bin perm positive first q s a v cell edgeID portID aux g z x i k
  unfold PaidBinding.canonical siteBank
  rw [hd]

variable (siteID : (G e p bin perm positive first q).Site ↪ Fin sites) (id : ℕ) (boxes : List (List Factor))
local notation3 "off₀" => CellAddresses.siteBase G₀ cell c₀ siteID aux ⟨v₀,rfl⟩
local notation3 "dir₀" => PaidBinding.fragment widths₀ copies₀ off₀ id bases₀ boxes

/-- The emitted merged segment accepts exactly the intended private site word. Its
canonical value depends solely on the shared guessed and supplied cables, so it
can be used directly in the unique-staging sum for the entire cell. -/
theorem staging_iff (hsize : aux v₀ = copies₀*arity e a v + copies₀*arity e a v) :
    (∀ r ∈ (dir₀).records, r.Valid boxes bank₀) ↔ id < boxes.length ∧
      ∀ k : Fin (aux v₀), CellAddresses.siteWords G₀ cell c₀ siteID aux z ⟨v₀,rfl⟩ k =
        siteBank e a v (q s).val profile₀ k.val := by
  change (∀ r ∈ (BankPacket.Paid.rows widths₀).map
    (BankPacket.RecordCode.read (PaidBinding.fields widths₀ copies₀ off₀ id bases₀)), r.Valid boxes bank₀) ↔ _
  rw [PaidBinding.valid_iff, canonical_eq e p bin perm positive first q s a v cell edgeID portID aux g z x]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun k => ?_⟩
    exact (CellAddresses.site_at G₀ cell c₀ aux siteID g z x ⟨v₀,rfl⟩ k).symm.trans
      (h k.val (k.isLt.trans_le hsize.le))
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun t ht => ?_⟩
    let k : Fin (aux v₀) := ⟨t,ht.trans_le hsize.symm.le⟩
    exact (CellAddresses.site_at G₀ cell c₀ aux siteID g z x ⟨v₀,rfl⟩ k).trans (h k)

/-- The actual merged-ID packet reads precisely the entries whose product is the
physical paid-term table of the sewn pack on this cell's wire assignment. -/
theorem observations_and_read (position : e.Entry → ℕ)
    (hbox : boxes.getD id [] = [tableFactor e position a v])
    (hvalid : ∀ r ∈ (dir₀).records, r.Valid boxes bank₀) (ports : Ports bits) :
    let entries := fun i => selectedEntry e a v (q s).val profile₀ i
    (dir₀).observations bank₀ = some (List.ofFn fun i => (false,some (position (entries i)))) ∧
    (G₀).read (output e p bin perm positive first q).table y₀ ports v₀ = ∏ i, e.entry (entries i) := by
  refine ⟨?_,site_read e p bin perm positive first q s a v y₀ ports⟩
  rw [PaidBinding.observations _ _ _ _ _ _ _ _ _ _ hbox hvalid]
  congr 2
  funext i
  rw [entry_eq e p bin perm positive first q s a v cell edgeID portID aux g z x i]

omit [NeZero D] in
/-- The slot supplied by the stable merged-ordinal frame resolves to the paid
factor when the fixed one-copy site directory is installed at that public row. -/
theorem box_lookup {S k w : ℕ} (position : e.Entry → ℕ) (input : BankBoxOrdinal.Input S k w → Bool)
    (owner : Fin S → ℕ) (table : Fin S → List (List Factor)) (site : Fin S)
    (ho : ∀ i, BankBoxOrdinal.ownerWord input i = owner i)
    (hc : ∀ i, BankBoxOrdinal.countWord input i = (table i).length)
    (room : ∀ c, (BankBoxOrdinal.table owner table c).length < 2^w)
    (paid : table site = [[tableFactor e position a v]]) :
    (BankBoxOrdinal.table owner table (owner site)).getD
      (ParseBatchSort.value (fun b => (BankBoxOrdinal.frame S k w).eval input (site,b))) [] =
        [tableFactor e position a v] := by
  let j : Fin (table site).length := ⟨0,by simp [paid]⟩
  have h := BankBoxOrdinal.frame_getD input owner table ho hc room site j []
  have hj : (table site).get j = [tableFactor e position a v] := by
    change (table site)[0]'j.isLt = _
    simp [paid]
  change (BankBoxOrdinal.table owner table (owner site)).getD
    (ParseBatchSort.value (fun b => (BankBoxOrdinal.frame S k w).eval input (site,b)) + 0) [] = _ at h
  rw [Nat.add_zero] at h
  exact h.trans hj

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankBoxTags.lean
section

/-! # Exact paid-entry tags at a physical sewn site

The tagged polynomial-ring round carries an occurrence of the gadget label
of each selected one-copy matrix address. This is the same address that the
merged sparse box reports, irrespective of the value after specialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open Diagonal.CellEntries
open scoped Classical

variable {D m : ℕ} [NeZero D] {E : Type*} [Field E] (e : PaidIdentity E D m)
    {P : Type*} {bits : P → ℕ} {Param Gadget : Type*} (src : Pack D P bits (Entry Param Gadget))
    (field : src.layout.Tables E) {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : src.layout.Edge → Bool) (first : Fin D × Bool)
    (q : ProfileCounts e (blocks src.layout bin perm m))

/-- The true factor in the tagged combining step at this paid site is the product of
the gadget events at the actual addresses reported by the sparse-box directory. -/
theorem tagged_read (position : e.Entry → Gadget) (s : A) (a : Fin e.count) (v : (e.net a).Site)
    (y : (roundTags src bin perm e position positive first q).layout.Assignment) (ports : Ports bits) :
    let p : Pack D P bits E := ⟨src.layout,field⟩
    let out := roundTags src bin perm e position positive first q
    out.layout.read out.table y ports (site e p bin perm positive first q s a v) =
      ∏ i : Fin ((q s).val a), gadget (Param := Param) (position (PaidBox.selectedEntry e a v (q s).val
        (profileWires e p bin perm positive first q s y) i)) := rfl

/-- Expanding the paid-site observation list never toggles the assignment sign. -/
theorem observed_sign {n : ℕ} (ids : Fin n → ℕ) :
    ((List.ofFn fun i => (false,some (ids i))).map Prod.fst).foldl Bool.xor false = false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.ofFn_succ,List.map_cons,List.foldl_cons,Bool.xor_self] using ih (fun i => ids i.succ)

private theorem observed_ids {n : ℕ} (ids : Fin n → ℕ) :
    (List.ofFn fun i => (false,some (ids i))).filterMap Prod.snd = List.ofFn ids := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ,ih]

open private count_ofFn_sum from OAI.Computability.BorderVNP.ShortenEpochProfileRecords in
/-- The natural-ID tally of the actual sparse gadget events is the gadget component
of the tagged product at each original position. An injective numbering permits the
paid entries to be merged with other kinds of gadgets in the shared count namespace. -/
theorem observed_count {Param Gadget : Type*} {n : ℕ} (pos : Fin n → Gadget) (number : Gadget ↪ ℕ)
    (g : Gadget) :
    ((List.ofFn fun i => (false,some (number (pos i)))).filterMap Prod.snd).count (number g) =
      (counters (∏ i, gadget (Param := Param) (pos i))).2 g := by
  classical
  rw [observed_ids, count_ofFn_sum, counters_prod (fun i => gadget (Param := Param) (pos i))
    (fun _ => WithZero.coe_ne_zero), counters_passed, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [gadget,counters_passed,Finsupp.single_apply,number.injective.eq_iff]

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAExternalSeedModel.lean
section

/-!
# Seeding the sparse cell descriptor from live boundary words

Registers three, four, and five name the source base, bit count, and destination base.
The source index decreases as the output address advances. The ordinary contiguous
store routine uses register twenty as its cursor, so the program saves and restores
the caller's value of that register.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExternalSeed

open VPVNP.BurstRAM Packing.Directory.ISA CompactMachine DiagonalResidueRAM

/-- Save the caller's cursor and initialize the bounded scan. -/
def setup : Code := .block [.copy 7 20, .constant 0 0, .constant 1 1, .copy 6 0, .copy 20 5]

/-- Read the next source in reverse address order, check its binary value, and advance the count. -/
def read : Code := .block [.binary .sub 8 4 6, .binary .sub 8 8 1, .binary .add 8 3 8,
  .load 9 8, .ifEq 9 0 .nop (requireEq 9 1), .binary .add 6 6 1]

/-- Source registers of the fixed twelve sparse record digits. -/
def recordRegs : List Reg := [1,0,0,0,0,0,0,0,0,0,9,1]

/-- One checked boundary read followed by its twelve actual RAM writes. -/
def step : Code := .seq read (pushWords recordRegs)

/-- Native seed prefix, ending at the caller's original register twenty. -/
def writer : Code := .seq setup (.seq (.whileLt 6 4 step) (.copy 20 7))

/-- Boundary record prefix after processing the first `i` chronological inputs. -/
def recordPrefix (w : ℕ) (xs : List Bool) (i : ℕ) : List (Word w) :=
  ((xs.reverse.take i).flatMap literalRecord).map (fun b => word w b.toNat)

/-- Each processed bit occupies exactly twelve consecutive word addresses. -/
theorem length_prefix {w : ℕ} (xs : List Bool) {i : ℕ} (hi : i ≤ xs.length) :
    (recordPrefix w xs i).length = 12*i := by
  let ys := xs.reverse.take i
  have h := length_externalRecords ys.reverse
  simpa [recordPrefix, externalRecords, ys, Nat.min_eq_left hi] using h

/-- Advancing the scan appends precisely one literal record for the reverse-addressed bit. -/
theorem prefix_succ {w : ℕ} (xs : List Bool) {i : ℕ} (hi : i < xs.length) :
    recordPrefix w xs (i+1) = recordPrefix w xs i ++
      (literalRecord xs[xs.length-i-1]).map (fun b => word w b.toNat) := by
  have hr : i < xs.reverse.length := by simpa using hi
  simp only [recordPrefix, ← List.take_concat_get' xs.reverse i hr, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.getElem_reverse]
  simp only [show xs.length-1-i = xs.length-i-1 by omega]

/-- The register value assigned to each emitted bit equals the prescribed literal record word. -/
theorem recordRegs_map {w : ℕ} (s : Bank w) (b : Bool) (hz : s 0 = word w 0)
    (ho : s 1 = word w 1) (hb : s 9 = word w b.toNat) :
    recordRegs.map s = (literalRecord b).map (fun v => word w v.toNat) := by
  simp [recordRegs, literalRecord, hz, ho, hb]

end RoutingISA.ExternalSeed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactBatchModel.lean
section

/-! # Batch preparation of signed private cell arguments

Each five-word task descriptor names the live boundary inputs, the scratch region with its
private program suffix, and the output word interval. The fixed loop reads those fields,
materializes the boundary literal records, then packs the complete descriptor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM Packing.Directory.ISA

/-- One cell's live external wires, serialized suffix, and placement addresses. -/
structure Task where
  /-- Address of the first live external wire. -/
  extBase : ℕ
  /-- Base of the one-bit-per-word temporary payload. -/
  scratch : ℕ
  /-- Address of the compact word burst. -/
  dest : ℕ
  /-- Boundary wire bits in their stack order. -/
  external : List Bool
  /-- The generator's previously placed serialized body. -/
  suffix : List Bool

/-- Complete compact-generator payload. -/
def Task.payload (t : Task) := CompactMachine.externalRecords t.external ++ t.suffix

/-- Result of the native boundary prefix stores. -/
def Task.seed {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  putWords m t.scratch ((CompactMachine.externalRecords t.external).map (fun b => DiagonalResidueRAM.word w b.toNat))

/-- Result of the two actual consecutive output stages for this cell. -/
def Task.write {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  putWords (t.seed m) t.dest (CompactFrame.pack w t.payload)

/-- Physical memory after the prefix of the cell task table. -/
def written {w : ℕ} (original : Memory w) (tasks : ℕ → Task) : ℕ → Memory w
  | 0 => original
  | i+1 => (tasks i).write (written original tasks i)

/-- Live public pointer and length fields of one fixed-format task. -/
def Task.Stored {w : ℕ} (t : Task) (m : Memory w) (table i : ℕ) : Prop :=
  (m (table+5*i)).val = t.extBase ∧ (m (table+5*i+1)).val = t.external.length ∧
    (m (table+5*i+2)).val = t.scratch ∧ (m (table+5*i+3)).val = t.payload.length ∧
    (m (table+5*i+4)).val = t.dest

/-- Both the actual external bits and the serialized body suffix are present at row entry. -/
def Task.Input {w : ℕ} (t : Task) (m : Memory w) : Prop :=
  CompactWrite.Source m t.extBase t.external ∧
    CompactWrite.Source m (t.scratch + 12*t.external.length) t.suffix

/-- Numeric and separation bounds for the two single-cell native writers. -/
structure Task.Fits (t : Task) (w : ℕ) : Prop where
  /-- All external wire addresses fit. -/
  ext : t.extBase + t.external.length ≤ 2^w
  /-- The prefix writer's final address increment fits. -/
  prefixFit : t.scratch + 12*t.external.length < 2^w
  /-- The complete source payload fits in the address space. -/
  scratch : t.scratch + t.payload.length ≤ 2^w
  /-- The compact output words fit. -/
  dest : t.dest + (CompactFrame.pack w t.payload).length ≤ 2^w
  /-- Source wires survive all prefix writes. -/
  extSeparate : CompactWrite.Disjoint t.extBase t.external.length t.scratch (12*t.external.length)
  /-- The serializer's input survives its packed output stores. -/
  packSeparate : CompactWrite.Disjoint t.scratch t.payload.length t.dest (CompactFrame.pack w t.payload).length

/-- Initialize the scan cursor and the constant row stride. -/
def setup : Code := .block [.constant 39 1, .constant 34 0, .constant 35 5]

/-- Fetch the five words of the live task descriptor. -/
def fetch : Code := .block [.binary .mul 36 35 34, .binary .add 36 32 36, .load 3 36,
  .binary .add 36 36 39, .load 4 36, .binary .add 36 36 39, .load 5 36,
  .binary .add 36 36 39, .load 37 36, .binary .add 36 36 39, .load 38 36]

/-- After seed writes, prepare the source, full length and destination of the packer. -/
def move : Code := .block [.copy 3 5, .copy 4 37, .copy 5 38]

/-- One native row, from fetch to completed packed burst. -/
def body : Code := .block [fetch, ExternalSeed.writer, move, CompactWrite.writer, .binary .add 34 34 39]

/-- The fixed batch table, returning after the last descriptor. -/
def scan : Code := .seq setup (.whileLt 34 33 body)

/-- Per-row instruction allowance excluding its loop guard. -/
def Task.cost (t : Task) := fetch.slots + ExternalSeed.setup.slots +
  (ExternalSeed.step.slots+1)*t.external.length+2 + move.slots + CompactWrite.setup.slots +
  (CompactWrite.step.slots+1)*t.payload.length+2 + 1

/-- Width, table base, row count, cursor and stride maintained across the two writers. -/
def Ready {w : ℕ} (table count i : ℕ) (s : Bank w) : Prop :=
  (s 39).val = 1 ∧ (s 2).val = w ∧ (s 32).val = table ∧ (s 33).val = count ∧
  (s 34).val = i ∧ (s 35).val = 5

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactWriteBurst.lean
section

/-! # Fetching the packed descriptor written by the outer RAM

A directory entry names the first written word and the actual compact word count.
When its pointer and length fields are separate from the output interval, both
survive the stores and the native burst delivers exactly the new descriptor words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM CellDispatch Packing.Directory.ISA

variable {w : ℕ}

/-- A contiguous native read of a word interval recovers the data written into that interval. -/
theorem previous_putWords (m : Memory w) (dst : ℕ) (xs : List (Word w)) :
    TeamRAM.previous (putWords m dst xs) (.burst dst xs.length) = xs := by
  change List.ofFn (fun j : Fin xs.length => putWords m dst xs (dst+j.val)) = xs
  simp_rw [putWords_read]
  exact List.ofFn_getElem ..

/-- The actual physical argument read of the specified directory row yields the canonical
packed payload. Only the pointer and word count need to be outside the write interval. -/
theorem row_burst_written (f : Frame) (m : Memory w) (i dst : ℕ) (xs : List Bool)
    (pointer : (m (f.address i+1)).val = dst)
    (count : (m (f.address i+2)).val = (CompactFrame.pack w xs).length)
    (apart : ∀ a ∈ [f.address i+1, f.address i+2], a < dst ∨ dst+(CompactFrame.pack w xs).length ≤ a) :
    let mt := putWords m dst (CompactFrame.pack w xs)
    TeamRAM.previous mt (f.burst mt i) = CompactFrame.pack w xs := by
  dsimp only
  rw [Frame.burst, putWords_outside _ _ _ _ (apart _ (by simp)),
    putWords_outside _ _ _ _ (apart _ (by simp)), pointer, count, previous_putWords]

/-- A live writer execution prepares the argument consumed by the actual indexed cell
call, keeping the public frame and the row's recorded owner intact. -/
theorem writer_row {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {src dst : ℕ}
    (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w)
    (i : ℕ) (pointer : (m ((Frame.ofMemory pub m).address i+1)).val = dst)
    (count : (m ((Frame.ofMemory pub m).address i+2)).val = (CompactFrame.pack w xs).length)
    (apart : ∀ a ∈ [(pub 0).val,(pub 0).val+14,(pub 0).val+15,(Frame.ofMemory pub m).address i,
      (Frame.ofMemory pub m).address i+1,(Frame.ofMemory pub m).address i+2],
      a < dst ∨ dst+(CompactFrame.pack w xs).length ≤ a) :
    ∃ es t mt, Runs pub macros writer s m es t mt ∧
      traceCost es ≤ setup.slots+(step.slots+1)*xs.length+2 ∧
      Frame.ofMemory pub mt = Frame.ofMemory pub m ∧
      mt ((Frame.ofMemory pub mt).address i) = m ((Frame.ofMemory pub m).address i) ∧
      TeamRAM.previous mt ((Frame.ofMemory pub mt).burst mt i) = CompactFrame.pack w xs := by
  let f := Frame.ofMemory pub m
  let mt := putWords m dst (CompactFrame.pack w xs)
  have stay (a : ℕ) (ha : a ∈ [(pub 0).val,(pub 0).val+14,(pub 0).val+15,
      f.address i,f.address i+1,f.address i+2]) : mt a = m a :=
    putWords_outside _ _ _ _ (apart a ha)
  have frame : Frame.ofMemory pub mt = f := by
    unfold f Frame.ofMemory
    rw [stay _ (by simp), stay _ (by simp), stay _ (by simp)]
  obtain ⟨es,t,run,cost⟩ := writer_runs (pub := pub) (macros := macros) s m xs hw width
    base length destination source separate srcFit dstFit
  refine ⟨es,t,mt,run,cost,frame,?_,?_⟩
  · rw [frame]
    exact stay _ (by simp)
  · rw [frame]
    apply row_burst_written f m i dst xs pointer count
    intro a ha
    exact apart a (by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using
      (Or.inr (Or.inr (Or.inr (Or.inr ha)))))

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactBatchMemory.lean
section

/-!
# Preservation of live data across a batch of compact cell writers

Earlier tasks can share read-only source words. They may reuse scratch storage once
a row is complete. Only future inputs, directory fields, and previously delivered
burst words must survive the writes that can still reach them.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

/-- Both write intervals of the task are disjoint from the indicated protected span. -/
def Task.Apart (t : Task) (w start len : ℕ) : Prop :=
  CompactWrite.Disjoint start len t.scratch (12*t.external.length) ∧
    CompactWrite.Disjoint start len t.dest (CompactFrame.pack w t.payload).length

/-- A physical address inside a protected interval retains its previous word through both stores. -/
theorem Task.write_keeps {w start len : ℕ} (t : Task) (m : Memory w) (apart : t.Apart w start len)
    (a : ℕ) (lo : start ≤ a) (hi : a < start+len) : t.write m a = m a := by
  obtain ⟨pre,pack⟩ := apart
  unfold CompactWrite.Disjoint at pre pack
  rw [Task.write, putWords_outside _ _ _ _ (by omega), Task.seed, putWords_outside]
  simp only [List.length_map, CompactMachine.length_externalRecords]
  omega

/-- After any contiguous sequence of task executions disjoint from a given read address,
the value is exactly the word at the start of the sequence. -/
private theorem preserve {w : ℕ} (m : Memory w) (tasks : ℕ → Task) {start finish base len : ℕ}
    (range : start ≤ finish) (apart : ∀ j, start ≤ j → j < finish → (tasks j).Apart w base len)
    (a : ℕ) (lo : base ≤ a) (hi : a < base+len) :
    written m tasks finish a = written m tasks start a := by
  induction finish with
  | zero => have := Nat.eq_zero_of_le_zero range; subst start; rfl
  | succ k ih =>
    by_cases h : start = k+1
    · rw [h]
    · rw [written, (tasks k).write_keeps _ (apart k (by omega) (by omega)) a lo hi]
      exact ih (by omega) (fun j hj hk => apart j hj (by omega))

/-- The physically allocated batch table stays intact, future input words are retained
until their task starts, and completed compact bursts are preserved through later rows. -/
structure Allocation (w table count : ℕ) (tasks : ℕ → Task) : Prop where
  /-- The task pointer table is read-only during the scan. -/
  tableWords : ∀ i < count, (tasks i).Apart w table (5*count)
  /-- Future external bit arrays survive both write intervals of any earlier task. -/
  external : ∀ i j, i < j → j < count → (tasks i).Apart w (tasks j).extBase (tasks j).external.length
  /-- Future serialized program suffixes survive earlier writes. -/
  suffix : ∀ i j, i < j → j < count → (tasks i).Apart w
    ((tasks j).scratch+12*(tasks j).external.length) (tasks j).suffix.length
  /-- An earlier packed word burst cannot be overwritten by a later task. -/
  outputs : ∀ i j, i < j → j < count → (tasks j).Apart w (tasks i).dest
    (CompactFrame.pack w (tasks i).payload).length

/-- A statically stored, fitted batch layout supplies its live register and input
preconditions throughout the native scan. -/
theorem Allocation.ready {w table count : ℕ} {tasks : ℕ → Task} (a : Allocation w table count tasks)
    (m : Memory w) (init : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).Input m ∧ (tasks i).Fits w) :
    ∀ i < count, (tasks i).Stored (written m tasks i) table i ∧
      (tasks i).Input (written m tasks i) ∧ (tasks i).Fits w := by
  intro i hi
  obtain ⟨row,⟨input,body⟩,fit⟩ := init i hi
  have field (k : ℕ) (hk : k < 5) : written m tasks i (table+5*i+k) = m (table+5*i+k) :=
    preserve m tasks (start := 0) (Nat.zero_le i) (fun j _ hj => a.tableWords j (hj.trans hi)) _
      (by omega) (by omega)
  refine ⟨?_,⟨?_,?_⟩,fit⟩
  · unfold Task.Stored
    simp only [show written m tasks i (table+5*i) = m (table+5*i) from field 0 (by decide),
      field 1 (by decide), field 2 (by decide), field 3 (by decide), field 4 (by decide)]
    exact row
  · intro k hk
    rw [preserve m tasks (start := 0) (Nat.zero_le i) (fun j _ hj => a.external j i hj hi) _ (by omega) (by omega)]
    exact input k hk
  · intro k hk
    rw [preserve m tasks (start := 0) (Nat.zero_le i) (fun j _ hj => a.suffix j i hj hi) _ (by omega) (by omega)]
    exact body k hk

/-- The output burst of any completed task has exactly its canonical descriptor words,
even after all other tasks have finished. -/
theorem Allocation.result {w table count : ℕ} {tasks : ℕ → Task} (a : Allocation w table count tasks)
    (m : Memory w) (i : ℕ) (hi : i < count) :
    TeamRAM.previous (written m tasks count) (.burst (tasks i).dest (CompactFrame.pack w (tasks i).payload).length) =
      CompactFrame.pack w (tasks i).payload := by
  let xs := CompactFrame.pack w (tasks i).payload
  change List.ofFn (fun k : Fin xs.length => written m tasks count ((tasks i).dest+k.val)) = xs
  have val (k : Fin xs.length) : written m tasks count ((tasks i).dest+k.val) = xs[k] := by
    rw [preserve m tasks (start := i+1) hi (fun j hj hk => a.outputs i j (by omega) hk) _
      (Nat.le_add_right ..) (Nat.add_lt_add_left k.isLt _), written, Task.write]
    exact putWords_read ..
  simp_rw [val]
  exact List.ofFn_getElem ..

/-- Stores in the batch preserve the common frame and all three words of each public cell row. -/
theorem preserve_directory {w count : ℕ} {tasks : ℕ → Task} (m : Memory w) (pub : Arg → Word w)
    (frame : ∀ j < count, (tasks j).Apart w (pub 0).val 16)
    (rows : ∀ j < count, (tasks j).Apart w (Frame.ofMemory pub m).base (3*(Frame.ofMemory pub m).count)) :
    Frame.ofMemory pub (written m tasks count) = Frame.ofMemory pub m ∧
      ∀ i < (Frame.ofMemory pub m).count, ∀ k < 3,
        written m tasks count ((Frame.ofMemory pub m).address i+k) = m ((Frame.ofMemory pub m).address i+k) := by
  have field (k : ℕ) (hk : k < 16) : written m tasks count ((pub 0).val+k) = m ((pub 0).val+k) :=
    preserve m tasks (start := 0) (Nat.zero_le _) (fun j _ hj => frame j hj) _ (by omega) (by omega)
  constructor
  · simp only [Frame.ofMemory, show written m tasks count (pub 0).val = m (pub 0).val from field 0 (by decide),
      field 14 (by decide), field 15 (by decide)]
  · intro i hi k hk
    apply preserve m tasks (start := 0) (Nat.zero_le _) (fun j _ hj => rows j hj)
    all_goals unfold Frame.address; omega

/-- A physical row may refer to any task of its owner. After the batch its actual
call interval supplies exactly the external literal prefix followed by the compact suffix. -/
theorem Allocation.row_result {w table count : ℕ} {tasks : ℕ → Task} (a : Allocation w table count tasks)
    (m : Memory w) (pub : Arg → Word w)
    (frame : ∀ j < count, (tasks j).Apart w (pub 0).val 16)
    (rows : ∀ j < count, (tasks j).Apart w (Frame.ofMemory pub m).base (3*(Frame.ofMemory pub m).count))
    {i j : ℕ} (hi : i < (Frame.ofMemory pub m).count) (hj : j < count)
    (ptr : (m ((Frame.ofMemory pub m).address i+1)).val = (tasks j).dest)
    (len : (m ((Frame.ofMemory pub m).address i+2)).val = (CompactFrame.pack w (tasks j).payload).length) :
    TeamRAM.previous (written m tasks count) ((Frame.ofMemory pub (written m tasks count)).burst (written m tasks count) i) =
      CompactFrame.pack w (tasks j).payload := by
  obtain ⟨hf,hr⟩ := preserve_directory m pub frame rows
  rw [hf, Frame.burst, hr i hi 1 (by decide), hr i hi 2 (by decide), ptr, len]
  exact a.result m j hj

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketCopy.lean
section

/-! # Native copies of bit slices into the private-call packet

The opaque-field mode writes a zero tag before every bit. The external-input mode
writes the bits themselves. The enclosing encoder appends the opaque-field terminator
using the same destination cursor. Source and output may occur in either address order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

/-- Load and advance the input cursor, then write one raw or zero-prefixed bit. -/
def step (framed : Bool) : Code :=
  .seq (.block [.load 16 14, .binary .add 14 14 1]) (emit framed 16)

/-- Scan the half-open interval in registers 14 and 15. -/
def copy (framed : Bool) : Code := .whileLt 14 15 (step framed)

/-- End marker for an opaque field, emitted at the same cursor as its data. -/
def appendOne : Code := emit false 1

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Append the one-bit terminator in two ordinary instructions. -/
theorem appendOne_run (s : Bank w) (m : Memory w) (c : Constants (readings s))
    (fit : readings s 20 + 1 < 2^w) :
    BoundedRun pub macros appendOne s m 2 (Written (.ofWords s m) [true]) := by
  have safe : appendOne.fixedSafe w (readings pub) (.ofWords s m) := by
    simpa [appendOne, emit, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, addressOpFits,
      NatState.ofWords, c.2.1] using fit
  apply (appendOne.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j hj => ?_, ?_, ?_⟩ <;>
    simp_all [appendOne, emit, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, putDigits, c.2.1]

private theorem step_run (e : Bool) (s : Bank w) (m : Memory w) (b : Bool)
    (c : Constants (readings s)) (value : readings m (readings s 14) = b.toNat)
    (srcFit : readings s 14 + 1 < 2^w) (dstFit : readings s 20 + (tags e [b]).length < 2^w) :
    BoundedRun pub macros (step e) s m 6 (fun z => Fixed (readings s) z.reg ∧
      z.reg 14 = readings s 14 + 1 ∧ z.reg 20 = readings s 20 + (tags e [b]).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e [b])) := by
  let fetch := Code.block [.load 16 14, .binary .add 14 14 1]
  have safe : fetch.fixedSafe w (readings pub) (.ofWords s m) := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, NatState.ofWords, c.2.1] using srcFit
  apply (fetch.runFixed pub macros s m safe).seq (t := 4)
  intro t mt he
  have ht := congrArg NatState.reg he
  have hmem := congrArg NatState.mem he
  change readings mt = readings m at hmem
  have regs (j : Reg) (ha : j ≠ 14) (hb : j ≠ 16) : readings t j = readings s j := by
    simpa [fetch, Code.block, Code.fixedEval, Code.evalNat, ha, hb, NatState.ofWords] using congrFun ht j
  have hs : readings t 14 = readings s 14 + 1 := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, c.2.1] using congrFun ht 14
  have hb : readings t 16 = b.toNat := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, value] using congrFun ht 16
  have hd := regs 20 (by decide) (by decide)
  have hfixed : Fixed (readings s) (readings t) := fun j a b _ _ => regs j a b
  apply (emit_run (pub := pub) (macros := macros) e t mt 16 (by decide) b hb
    (hfixed.constants c) (by rwa [hd])).mono le_rfl
  intro z hz
  exact ⟨fun j a b _ d => (hz.regs j d).trans (regs j a b),
    (hz.regs 14 (by decide)).trans hs, hz.cursor.trans (congrArg (· + _) hd),
    hz.mem.trans (by change putDigits (readings mt) (readings t 20) _ = _; rw [hd,hmem])⟩

/-- The actual copy fills its entire output interval with the requested digits, advances both
cursors to their exclusive ends, and preserves the protected register bank. -/
theorem copy_run (e : Bool) (s : Bank w) (m : Memory w) (xs : List Bool)
    (c : Constants (readings s)) (stop : readings s 15 = readings s 14 + xs.length)
    (source : ∀ i : Fin xs.length, readings m (readings s 14 + i.val) = xs[i].toNat)
    (apart : readings s 14 + xs.length ≤ readings s 20 ∨ readings s 20 + (tags e xs).length ≤ readings s 14)
    (fit : readings s 20 + (tags e xs).length < 2^w) :
    BoundedRun pub macros (copy e) s m (7*xs.length+1) (fun z => Fixed (readings s) z.reg ∧
      z.reg 14 = readings s 15 ∧ z.reg 20 = readings s 20 + (tags e xs).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e xs)) := by
  induction xs generalizing s m with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at stop
    refine ⟨_,s,m,.whileDone (show ¬ (s 14).val < (s 15).val from not_lt_of_ge stop.le),le_rfl,
      fun _ _ _ _ _ => rfl, stop.symm, ?_, ?_⟩ <;> simp [NatState.ofWords, putDigits]
  | cons b xs ih =>
    have splitTags : tags e (b::xs) = tags e [b] ++ tags e xs := tags_append e [b] xs
    simp only [splitTags, List.length_append] at fit apart ⊢
    simp only [List.length_cons] at stop apart
    have srcBound : readings s 15 < 2^w := (s 15).isLt
    have head : readings m (readings s 14) = b.toNat := by simpa using source ⟨0,by simp⟩
    obtain ⟨es,t,mt,first,hcost,fixed,hs,hd,hm⟩ :=
      step_run (pub := pub) (macros := macros) e s m b c head (by omega) (by omega)
    change readings t 14 = readings s 14 + 1 at hs
    change readings t 20 = readings s 20 + (tags e [b]).length at hd
    change readings mt = putDigits (readings m) (readings s 20) (tags e [b]) at hm
    have he : readings t 15 = readings s 15 := fixed 15 (by decide) (by decide) (by decide) (by decide)
    have tail (i : Fin xs.length) : readings mt (readings t 14 + i.val) = xs[i].toNat := by
      have hi := i.isLt
      rw [hm, putDigits_outside _ _ _ _ (by rcases apart with h|h <;> omega), hs,
        Nat.add_assoc, Nat.add_comm 1 i.val]
      exact source i.succ
    obtain ⟨fs,z,mz,last,hcost',fixed',hs',hd',hm'⟩ := ih t mt (fixed.constants c)
      (by omega) tail (by rcases apart with h|h <;> omega) (by omega)
    refine ⟨_,z,mz,.whileStep (show (s 14).val < (s 15).val from (show readings s 14 < readings s 15 by omega))
      first last, ?_, fixed.trans fixed', hs'.trans he, ?_, ?_⟩
    · change 1 + traceCost (es ++ fs) ≤ 7*(xs.length+1)+1
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      omega
    · change readings z 20 = readings t 20 + (tags e xs).length at hd'
      change readings z 20 = _
      omega
    · rw [putDigits_append, ← hd, ← hm]; exact hm'

/-- The natural-state postcondition is also an exact equality of physical word memories. -/
theorem putWords_of_putDigits {m m' : Memory w} (dst : ℕ) (bs : List Bool) (positive : 1 < 2^w)
    (h : readings m' = putDigits (readings m) dst bs) :
    m' = Packing.Directory.ISA.putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat) := by
  suffices aux : ∀ (m : Memory w) (dst : ℕ),
      readings (Packing.Directory.ISA.putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat)) =
      putDigits (readings m) dst bs by
    funext j; exact Fin.ext (congrFun (h.trans (aux m dst).symm) j)
  clear h m m' dst
  induction bs with
  | nil => exact fun _ _ => rfl
  | cons b bs ih =>
    intro m dst
    simp only [List.map_cons, Packing.Directory.ISA.putWords, putDigits, ih]
    congr 1
    funext j
    by_cases hj : j = dst
    · subst j; simp only [readings, Function.update_self]
      exact DiagonalResidueRAM.word_val _ _ (by cases b <;> simp_all)
    · simp [readings, hj]

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketCopyHeaderLoop.lean
section

/-! # Reading a little-endian length field on the physical team machine

The descending source cursor addresses the most significant unread digit. The
accumulator at that cursor is the length divided by the corresponding power of two.
Thus every intermediate integer is at most the final payload length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

/-- One backwards step reads the next bit and appends it to the accumulator. -/
def headerStep : Code := .block [.binary .sub 21 21 1, .load 16 21,
  .binary .add 22 22 22, .binary .add 22 22 16]

/-- A length scan writes only the data temporary, backwards cursor and accumulator. -/
def HeaderFixed (s t : Reg → ℕ) : Prop := ∀ j, j ≠ 16 → j ≠ 21 → j ≠ 22 → t j = s j

private theorem next_digit (n k : ℕ) :
    n / 2^(k+1) + n / 2^(k+1) + (n.testBit k).toNat = n / 2^k := by
  have bit : (n.testBit k).toNat = n / 2^k % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : n / 2^k % 2 = 1 <;> simp [h]
    omega
  rw [bit, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem headerStep_run (s : Bank w) (m : Memory w) (n k : ℕ)
    (c : readings s 1 = 1) (cursor : readings s 21 = readings s 14 + (k+1))
    (acc : readings s 22 = n / 2^(k+1))
    (source : readings m (readings s 14 + k) = (n.testBit k).toNat) (fit : n < 2^w) :
    BoundedRun pub macros headerStep s m 4 (fun z => HeaderFixed (readings s) z.reg ∧
      z.reg 21 = readings s 14 + k ∧ z.reg 22 = n / 2^k ∧ z.mem = readings m) := by
  have cur : readings s 21 - readings s 1 = readings s 14 + k := by omega
  have subfit : readings s 1 ≤ readings s 21 := by omega
  have add := next_digit n k
  have small := (Nat.div_le_self n (2^k)).trans_lt fit
  have safe : headerStep.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [headerStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, NatState.ofWords,
      cur, subfit, acc, source, add, small]
    omega
  apply (headerStep.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j h16 h21 h22 => ?_, ?_, ?_, rfl⟩ <;>
    simp (config := {decide := true}) [headerStep, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, addressOp, *]

/-- Starting at offset `k` with the upper digits already read, the loop loads precisely
those `k` remaining digits and returns the full length without modifying memory. -/
theorem headerLoop_run (s : Bank w) (m : Memory w) (n k : ℕ)
    (one : readings s 1 = 1) (cursor : readings s 21 = readings s 14 + k)
    (acc : readings s 22 = n / 2^k) (fit : n < 2^w)
    (source : ∀ i : Fin k, readings m (readings s 14 + i.val) = (n.testBit i.val).toNat) :
    BoundedRun pub macros (.whileLt 14 21 headerStep) s m (5*k+1) (fun z =>
      HeaderFixed (readings s) z.reg ∧ z.reg 22 = n ∧ z.mem = readings m) := by
  induction k generalizing s m with
  | zero =>
    have same : readings s 21 = readings s 14 := by simpa using cursor
    apply loop_done (show ¬ s 14 < s 21 from not_lt_of_ge same.le)
    exact ⟨fun _ _ _ _ => rfl, by simpa [NatState.ofWords] using acc, rfl⟩
  | succ k ih =>
    obtain ⟨es,t,mt,body,cost,regs,cur,acc',hm⟩ := headerStep_run (pub := pub) (macros := macros)
      s m n k one cursor acc (source ⟨k, by omega⟩) fit
    have hs : readings t 14 = readings s 14 := regs 14 (by decide) (by decide) (by decide)
    change readings t 21 = readings s 14 + k at cur
    change readings mt = readings m at hm
    obtain ⟨fs,z,mz,loop,cost',regs',total,mem⟩ := ih t mt
      ((regs 1 (by decide) (by decide) (by decide)).trans one) (by rw [hs,cur]) acc'
      (fun i => by rw [hm,hs]; exact source i.castSucc)
    refine ⟨_,z,mz,.whileStep (show readings s 14 < readings s 21 by omega) body loop, ?_,
      fun j a b c => (regs' j a b c).trans (regs j a b c), total, mem.trans hm⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketCopyHeader.lean
section

/-! # Native opaque-payload header decoder

The two output registers delimit precisely the payload whose length was encoded
in the preceding field. They can be passed directly to the bit-slice copier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

private def headerInit : Code := .seq (.copy 21 15) (.copy 22 0)
private def headerFinish : Code := .seq (.copy 14 15) (.binary .add 15 15 22)

/-- Parse a little-endian length field and replace its address pair by the payload address pair. -/
def header : Code := .seq headerInit (.seq (.whileLt 14 21 headerStep) headerFinish)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Every address in the header is a physical Boolean-valued word. With the exclusive
payload end fitting the bank width, this fragment reads the length and installs both
payload cursors. It leaves the destination, protected frame registers and memory intact. -/
theorem headerRun (s : Bank w) (m : Memory w) (H n : ℕ) (c : Constants (readings s))
    (stop : readings s 15 = readings s 14 + H)
    (source : ∀ i : Fin H, readings m (readings s 14 + i.val) = (n.testBit i.val).toNat)
    (fitsHeader : n < 2^H) (fit : readings s 15 + n < 2^w) :
    BoundedRun pub macros header s m (10*H+6) (fun z =>
      (∀ j, j ≠ 14 → j ≠ 15 → j ≠ 16 → j ≠ 21 → j ≠ 22 → z.reg j = readings s j) ∧
      z.reg 14 = readings s 15 ∧ z.reg 15 = readings s 15 + n ∧ z.mem = readings m) := by
  obtain ⟨es,t,mt,init,cost,he⟩ := headerInit.runFixed pub macros s m ⟨trivial,trivial⟩
  have ht := congrArg NatState.reg he
  have hm := congrArg NatState.mem he
  change readings mt = readings m at hm
  have fixed (j : Reg) (a : j ≠ 21) (b : j ≠ 22) : readings t j = readings s j := by
    simpa [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords, a,b] using congrFun ht j
  have hsrc := fixed 14 (by decide) (by decide)
  have h21 : readings t 21 = readings s 15 := by
    simpa (config := {decide := true}) [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords] using congrFun ht 21
  have h22 : readings t 22 = 0 := by
    simpa (config := {decide := true}) [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords, c.1] using congrFun ht 22
  obtain ⟨fs,u,mu,loop,cost',regs,hu,mem⟩ := headerLoop_run (pub := pub) (macros := macros) t mt n H
    ((fixed 1 (by decide) (by decide)).trans c.2.1) (by rw [hsrc,h21,stop])
    (by rw [Nat.div_eq_of_lt fitsHeader,h22]) (by omega)
    (fun i => by rw [hm,hsrc]; exact source i)
  change readings u 22 = n at hu
  have hu15 : readings u 15 = readings s 15 := (regs 15 (by decide) (by decide) (by decide)).trans
    (fixed 15 (by decide) (by decide))
  have safe : headerFinish.fixedSafe w (readings pub) (.ofWords u mu) := by
    simpa (config := {decide := true}) [headerFinish, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly,
      Code.evalNat, addressOpFits, NatState.ofWords, hu15,hu] using fit
  obtain ⟨gs,z,mz,finish,cost'',hz⟩ := headerFinish.runFixed pub macros u mu safe
  have rz := congrArg NatState.reg hz
  refine ⟨_,z,mz,init.seq (loop.seq finish), ?_, fun j a b d e f => ?_, ?_, ?_, ?_⟩
  · rw [show traceCost (es ++ (fs ++ gs)) = traceCost es + traceCost (fs ++ gs) from VPVNP.RAMBuckets.cost_append ..,
      show traceCost (fs ++ gs) = traceCost fs + traceCost gs from VPVNP.RAMBuckets.cost_append ..]
    change traceCost es ≤ 2 at cost
    change traceCost gs ≤ 2 at cost''
    omega
  · have r : readings z j = readings u j := by
      simpa [headerFinish, Code.fixedEval, Code.evalNat, NatState.ofWords, a,b] using congrFun rz j
    exact (r.trans (regs j d e f)).trans (fixed j e f)
  · simpa (config := {decide := true}) [headerFinish, Code.fixedEval, Code.evalNat,
      NatState.ofWords, hu15] using congrFun rz 14
  · simpa (config := {decide := true}) [headerFinish, Code.fixedEval, Code.evalNat,
      NatState.ofWords, addressOp, hu15,hu] using congrFun rz 15
  · exact (congrArg NatState.mem hz).trans (mem.trans hm)

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketEncode.lean
section

/-! # End-to-end native serialization of the sparse generator input

The complete counted word loop accepts any contiguous source interval. It preserves
all surrounding memory and protected registers and returns the exact encoded bit
length in its destination cursor. Its cost is linear in the source word count
times the physical word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Physical source words, in the order in which the sparse generator parses them. -/
def Source (m : Memory w) (src : ℕ) (xs : List ℕ) : Prop :=
  ∀ i (hi : i < xs.length), readings m (src+i) = xs[i]

private theorem encoder_exact (e : Bool) (xs : List ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (endReg : readings s 15 = readings s 14 + xs.length)
    (input : Source m (readings s 14) xs)
    (separate : CompactWrite.Disjoint (readings s 14) xs.length (readings s 20) (tags e (packet xs)).length)
    (fit : readings s 20 + (tags e (packet xs)).length < 2^w) :
    BoundedRun pub macros (encoder e) s m ((11*w+12)*xs.length+1)
      (Effect (.ofWords s m) xs.length (tags e (packet xs))) := by
  induction xs generalizing s m with
  | nil =>
    have guard : ¬ s 14 < s 15 := show ¬ readings s 14 < readings s 15 by simp [endReg]
    rw [show packet [] = [] by rfl, tags_nil]
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    apply loop_done guard
    exact ⟨fun _ _ _ _ _ => rfl, (Nat.add_zero _).symm,
      (Nat.add_zero _).symm,rfl⟩
  | cons a xs ih =>
    let src := readings s 14
    let dst := readings s 20
    let part := recordBits e a
    let suffix := tags e (packet xs)
    have total := packet_chunk e a xs
    rw [total,List.length_append] at fit separate
    change dst+(part.length+suffix.length) < 2^w at fit
    have read : readings m src = a := by
      have h := input 0 (by simp)
      change readings m (src+0) = a at h
      simpa only [Nat.add_zero] using h
    have fitSrc : src+xs.length+1 < 2^w := by
      have h := (endReg.symm.trans_lt (s 15).isLt)
      simpa [src,List.length_cons,Nat.add_assoc] using h
    have hguard : s 14 < s 15 := show readings s 14 < readings s 15 by rw [endReg]; simp
    have word := record_run (pub := pub) (macros := macros) e s m a read c
      (by change src+1 < 2^w; omega) (by change dst+part.length < 2^w; omega)
    have ha : a.bits.length ≤ w := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (read ▸ (m src).isLt)
    apply (loop_step (f := (11*w+12)*xs.length+1) hguard word
      (Q := Effect (.ofWords s m) (1+xs.length) (part++suffix)) ?_).mono
    · rw [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    · intro z h
      simpa only [total,List.length_cons,Nat.add_comm 1,part,suffix] using h
    · intro t mt h
      have src' : readings t 14 = src+1 := h.source
      have dst' : readings t 20 = dst+part.length := h.destination
      have mem : readings mt = putDigits (readings m) dst part := h.memory
      have sep : src+(xs.length+1) ≤ dst ∨ dst+(part.length+suffix.length) ≤ src := separate
      have sep' : CompactWrite.Disjoint (readings t 14) xs.length (readings t 20) suffix.length := by
        unfold CompactWrite.Disjoint
        omega
      have input' : Source mt (readings t 14) xs := by
        intro i hi
        have bound : readings t 14+i < dst ∨ dst+part.length ≤ readings t 14+i := by omega
        have a' := input (i+1) (by simpa using hi)
        rw [mem,putDigits_outside _ _ _ _ bound,src']
        simpa [src,Nat.add_assoc,Nat.add_comm 1] using a'
      have end' : readings t 15 = readings t 14+xs.length := by
        have h15 := h.fixed 15 (by decide) (by decide) (by decide) (by decide)
        change readings t 15 = readings s 15 at h15
        rw [h15,endReg,src']
        simp [src,Nat.add_assoc,Nat.add_comm 1]
      apply (ih t mt (h.fixed.constants c) end' input' sep' (by change readings t 20+suffix.length < 2^w; omega)).mono le_rfl
      intro z g
      exact h.append g

/-- The physical RAM encodes every scalar once with one bit iteration per canonical
binary digit. The enclosing form can be concatenated across chunks before emitting
the enclosing terminator and external-wire suffix. -/
theorem encoder_run (e : Bool) (xs : List ℕ) (src dst : ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (source : readings s 14 = src)
    (endReg : readings s 15 = src+xs.length) (destination : readings s 20 = dst)
    (input : Source m src xs)
    (separate : CompactWrite.Disjoint src xs.length dst (tags e (packet xs)).length)
    (fit : dst + (tags e (packet xs)).length < 2^w) :
    BoundedRun pub macros (encoder e) s m (40*(xs.length+1)*(w+1))
      (Effect (.ofWords s m) xs.length (tags e (packet xs))) := by
  subst src dst
  exact (encoder_exact e xs s m c endReg input separate fit).mono (by nlinarith) fun _ h => h

/-- The natural memory effect is the physical writer's consecutive word image,
using one machine word of value zero or one per scratch digit. -/
theorem putDigits_eq_putWords (m : Memory w) (dst : ℕ) (bs : List Bool) (hw : 0 < w) :
    putDigits (readings m) dst bs =
      readings (putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat)) := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b bs ih =>
    simp only [putDigits,List.map_cons,putWords]
    have hb : b.toNat < 2^w := by
      have h := Nat.one_lt_two_pow hw.ne'
      cases b <;> simp_all
    have update : Function.update (readings m) dst b.toNat =
        readings (Function.update m dst (DiagonalResidueRAM.word w b.toNat)) := by
      funext i
      by_cases h : i = dst
      · subst i; simp [readings, DiagonalResidueRAM.word_val w _ hb]
      · simp [readings,h]
    rw [update,ih]

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketFinishSuffix.lean
section

/-! # Terminating the sparse descriptor and appending the external input bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- After the final field marker, copy the separately addressed external bits verbatim. -/
def writeSuffix : Code := .seq CellPacketCopy.appendOne
  (.seq (.block [.copy 14 4, .binary .add 15 4 5]) (CellPacketCopy.copy false))

/-- Registers used by the enclosing cell dispatcher survive preparation of the external suffix. -/
def Controls (s t : Reg → ℕ) := ∀ i : Reg, i.val ≤ 9 → t i = s i

private theorem controls_of_fixed {s t : Reg → ℕ} (h : Fixed s t) : Controls s t := by
  intro i hi
  apply h <;> intro e <;> subst i <;> norm_num at hi

private theorem copy_setup (s : Bank w) (m : Memory w) (fit : readings s 4+readings s 5 < 2^w) :
    BoundedRun pub macros (.block [.copy 14 4, .binary .add 15 4 5]) s m 2 (fun z =>
      z.reg 14 = readings s 4 ∧ z.reg 15 = readings s 4+readings s 5 ∧
      (∀ j, j ≠ 14 → j ≠ 15 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let setup := Code.block [.copy 14 4, .binary .add 15 4 5]
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, NatState.ofWords, fit]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
    addressOp, NatState.ofWords]
  intro j h14 h15
  simp [h14,h15]

/-- The source read is preserved across the terminator store. The native bit-copy loop
then leaves the enclosing marker and every external bit consecutively in shared memory. -/
theorem writeSuffix_run (s : Bank w) (m : Memory w) (ext : List Bool) (base cursor : ℕ)
    (c : Constants (readings s)) (sourceReg : readings s 4 = base)
    (lengthReg : readings s 5 = ext.length) (destReg : readings s 20 = cursor)
    (input : CompactWrite.Source m base ext)
    (apart : CompactWrite.Disjoint base ext.length cursor ([true]++ext).length)
    (srcFit : base+ext.length < 2^w) (dstFit : cursor+([true]++ext).length < 2^w) :
    BoundedRun pub macros writeSuffix s m (7*ext.length+5) (fun z =>
      Controls (readings s) z.reg ∧ z.reg 20 = cursor+([true]++ext).length ∧
      z.mem = putDigits (readings m) cursor ([true]++ext)) := by
  have length : ([true]++ext).length = 1+ext.length := by simp [Nat.add_comm]
  rw [length] at apart dstFit
  have init := CellPacketCopy.appendOne_run (pub := pub) (macros := macros) s m c (by omega)
  have run := init.seq (b := .seq (.block [.copy 14 4,.binary .add 15 4 5]) (CellPacketCopy.copy false))
    (t := 2+(7*ext.length+1)) (Q := fun z => Controls (readings s) z.reg ∧
      z.reg 20 = cursor+([true]++ext).length ∧ z.mem = putDigits (readings m) cursor ([true]++ext)) (by
      intro t mt h
      have base' : readings t 4 = base := (h.regs 4 (by decide)).trans sourceReg
      have len' : readings t 5 = ext.length := (h.regs 5 (by decide)).trans lengthReg
      have cur' : readings t 20 = cursor+1 := h.cursor.trans (congrArg (· + 1) destReg)
      have mem' : readings mt = putDigits (readings m) cursor [true] := by
        rw [← destReg]; exact h.mem
      have c' := h.effect.fixed.constants c
      apply (copy_setup (pub := pub) (macros := macros) t mt (by omega)).seq
        (b := CellPacketCopy.copy false) (t := 7*ext.length+1)
      rintro u mu ⟨h14,h15,regs,mem⟩
      have src : readings u 14 = base := h14.trans base'
      have cursor' : readings u 20 = cursor+1 := (regs 20 (by decide) (by decide)).trans cur'
      have stop : readings u 15 = readings u 14+ext.length := by
        change readings u 15 = readings t 4+readings t 5 at h15; omega
      have cu : Constants (readings u) :=
        ⟨(regs 0 (by decide) (by decide)).trans c'.1, (regs 1 (by decide) (by decide)).trans c'.2.1,
         (regs 18 (by decide) (by decide)).trans c'.2.2⟩
      have input' (i : Fin ext.length) : readings mu (readings u 14+i.val) = ext[i].toNat := by
        change readings mu = readings mt at mem
        rw [mem,mem',src,putDigits_outside]
        · exact input i i.isLt
        · have hi := i.isLt
          rcases apart with ha | ha <;> change _ < _ ∨ _ + 1 ≤ _ <;> omega
      have disj : readings u 14+ext.length ≤ readings u 20 ∨ readings u 20+ext.length ≤ readings u 14 := by
        rcases apart with ha | ha <;> omega
      apply (CellPacketCopy.copy_run (pub := pub) (macros := macros) false u mu ext cu stop input' disj
        (by change readings u 20+ext.length < 2^w; omega)).mono le_rfl
      rintro z ⟨fixed,_,dest,mz⟩
      constructor
      · intro i hi
        have n14 : i ≠ 14 := by intro eq; subst i; norm_num at hi
        have n15 : i ≠ 15 := by intro eq; subst i; norm_num at hi
        exact ((controls_of_fixed fixed i hi).trans (regs i n14 n15)).trans
          (controls_of_fixed h.effect.fixed i hi)
      constructor
      · change z.reg 20 = readings u 20+ext.length at dest
        rw [length]; omega
      · change z.mem = putDigits (readings mu) (readings u 20) ext at mz
        change readings mu = readings mt at mem
        rw [putDigits_append, ← mem', ← mem, show [true].length = 1 by rfl, ← cursor', mz])
  exact run.mono (by omega) fun _ h => h

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketDispatch.lean
section

/-! # Dispatch of sparse cell sources in the physical word machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A public word range is encoded in place. A private box length is decoded from
the actual received header before copying the opaque payload. -/
def dispatch : Code := .ifEq 10 0 (encoder true) (.seq CellPacketCopy.header (CellPacketCopy.copy true))

/-- The full native iteration first obtains its three-word descriptor. -/
def oneChunk : Code := .seq loadChunk dispatch

/-- Shared postcondition of the public encoder and private box reader. -/
def emitted (s : Bank w) (m : Memory w) (bits : List Bool) (z : NatState) : Prop :=
  Persistent (readings s) z.reg ∧ z.reg 2 = readings s 2 ∧
  z.reg 20 = readings s 20 + bits.length ∧ z.mem = putDigits (readings m) (readings s 20) bits

private theorem branch_run {s : Bank w} {m : Memory w} {x y : Reg} {a b : Code}
    {d : ℕ} {P : NatState → Prop}
    (run : BoundedRun pub macros (if s x = s y then a else b) s m d P) :
    BoundedRun pub macros (.ifEq x y a b) s m (1+d) P := by
  obtain ⟨es,t,mt,h,hr,hp⟩ := run
  exact ⟨_,t,mt,.ifEq h,Nat.add_le_add_left hr 1,hp⟩

private theorem header_persistent {r t : Reg → ℕ}
    (h : ∀ j, j≠14 → j≠15 → j≠16 → j≠21 → j≠22 → t j = r j) :
    Persistent r t := by
  intro i hi
  have small : i.val ≤ 9 ∨ i=18 := hi.imp And.left id
  apply h <;> intro he <;> subst i <;> norm_num at small

/-- Execute one selected encoder, deriving the source length of a private range
entirely from its RAM contents. -/
theorem dispatch_run (c : Chunk) (s : Bank w) (m : Memory w) (hc : Constants (readings s))
    (kind : readings s 10 = c.kind) (base : readings s 14 = c.base)
    (stop : readings s 15 = c.base + c.count) (input : c.Stored (readings m))
    (apart : c.endSource ≤ readings s 20) (fit : readings s 20 + (tags true c.bits).length < 2^w) :
    BoundedRun pub macros dispatch s m (c.work w) (emitted s m (tags true c.bits)) := by
  cases c with
  | words a xs =>
    have eq : s 10 = s 0 := Fin.ext (kind.trans hc.1.symm)
    have run := encoder_run (pub := pub) (macros := macros) true xs a (readings s 20) s m hc base stop rfl
      (fun i hi => input ⟨i,hi⟩) (.inl apart) fit
    unfold dispatch
    apply (branch_run (x := 10) (y := 0) (b := .seq CellPacketCopy.header (CellPacketCopy.copy true))
      (by simpa [eq] using run)).mono
    · simp only [Chunk.work]; nlinarith
    · intro z h
      exact ⟨persistent_of_fixed h.fixed, h.fixed 2 (by decide) (by decide) (by decide) (by decide),
        h.destination,h.memory⟩
  | box a H bs =>
    have neq : s 10 ≠ s 0 := fun he => Nat.one_ne_zero (kind.symm.trans ((congrArg Fin.val he).trans hc.1))
    have s14 : readings s 14 = a := base
    have s15 : readings s 15 = a+H := stop
    change readings s 20 + (tags true bs).length < 2^w at fit
    have endLe : a+H+bs.length ≤ readings s 20 := apart
    obtain ⟨fitHeader,head,body⟩ := input
    have run := CellPacketCopy.headerRun (pub := pub) (macros := macros) s m H bs.length hc
      (by rw [s14,s15]) (by simpa only [s14] using head) fitHeader
      (by have h := (s 20).isLt; change readings s 20 < 2^w at h; omega)
    have both := run.seq (Q := emitted s m (tags true bs)) (t := 7*bs.length+1) (b := CellPacketCopy.copy true)
      (fun t mt ⟨fix,t14,t15,mem⟩ => by
        change readings mt = readings m at mem
        change readings t 14 = readings s 15 at t14
        change readings t 15 = readings s 15 + bs.length at t15
        have per := header_persistent fix
        have t20 : readings t 20 = readings s 20 := fix 20 (by decide) (by decide) (by decide) (by decide) (by decide)
        have copy := CellPacketCopy.copy_run (pub := pub) (macros := macros) true t mt bs (per.constants hc)
          (by rw [t15,t14]) (by simpa only [mem,t14,s15] using body)
          (.inl (by simpa only [t14,s15,t20] using endLe)) (by simpa only [t20] using fit)
        apply copy.mono le_rfl
        rintro z ⟨fixed,_,dst,out⟩
        refine ⟨per.trans (persistent_of_fixed fixed),?_,?_,?_⟩
        · exact (fixed 2 (by decide) (by decide) (by decide) (by decide)).trans
            (fix 2 (by decide) (by decide) (by decide) (by decide) (by decide))
        · simpa only [t20] using dst
        · simpa only [mem,t20] using out)
    unfold dispatch
    apply (branch_run (x := 10) (y := 0) (a := encoder true) (by simpa [neq] using both)).mono
    · simp only [Chunk.work]; omega
    · exact fun _ h => h

/-- Actual RAM descriptor load and both data-source cases under one cost bound. -/
theorem oneChunk_run (c : Chunk) (s : Bank w) (m : Memory w) (a : ℕ)
    (cursor : readings s 2 = a) (hc : Constants (readings s)) (row : WordsAt (readings m) a c.descriptor)
    (input : c.Stored (readings m)) (endDesc : a+3 < 2^w) (apart : c.endSource ≤ readings s 20)
    (fit : readings s 20 + (tags true c.bits).length < 2^w) :
    BoundedRun pub macros oneChunk s m (7+c.work w) (fun z =>
      Persistent (readings s) z.reg ∧ z.reg 2 = a+3 ∧ z.reg 20 = readings s 20 + (tags true c.bits).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags true c.bits)) := by
  apply (loadChunk_run pub macros s m c a cursor hc row endDesc (apart.trans_lt (s 20).isLt)).seq
  rintro t mt ⟨per,cur,kind,src,stop,dst,mem⟩
  change readings t 20 = readings s 20 at dst
  change readings mt = readings m at mem
  apply (dispatch_run (pub := pub) (macros := macros) c t mt (per.constants hc) kind src stop
    (mem ▸ input) (dst ▸ apart) (dst ▸ fit)).mono le_rfl
  rintro z ⟨hp,hc,hd,hm⟩
  exact ⟨per.trans hp,hc.trans cur,by simpa only [dst] using hd,by simpa only [mem,dst] using hm⟩

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end
