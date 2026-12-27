-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.PackedGridPadding
import OAI.Computability.BorderVNP.FiniteCellEvaluation
import OAI.Computability.BorderVNP.CellPacketDispatch
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import Mathlib.Data.List.FinRange
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.ShortenPublicParallelNames
import OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.CoverDeckPackRunData

-- OAI/Computability/BorderVNP/PackedInheritedCovers.lean
section

/-! # Exact coverage by the inherited sparse layer

The real interval starts stay inside both generations of incidence words,
every emitted lane reads its specified physical successor, and every old
input bit belongs to a row. This discharges the coverage premise of the
unique-staging calculation for the concrete combining operation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (v : p.layout.Site)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old) (nextID : (G e p bin perm positive first q).Edge ↪ Fin next) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "rows₀" => layerSlice e p bin perm binName positive first q v oldID nextID portID
local notation3 "cuts₀" => layerCuts e p bin perm binName positive first q v oldID nextID portID
local notation3 "read₀" => layerRead e p bin perm positive first q v oldID nextID portID
local notation3 "old₀" => sourceOrder p.layout oldID portID v
local notation3 "new₀" => sourceOrder G₀ nextID portID (.inl v)
local notation3 "d₀" => priorDescriptor (m := m) p bin perm binName

private theorem row_limits (r : LayerRow p v) :
    (rows₀ r).oldStart + (rows₀ r).width ≤ incoming p.layout v ∧
      (rows₀ r).newStart + (rows₀ r).width ≤ incoming G₀ (.inl v) := by
  rcases r with ⟨z,b⟩ | u
  · let z' := oldBandWire e p bin perm positive first q v z b
    have h := priorEnd (m := m) p bin perm binName v z b
    have ho := wireEnd_le p.layout oldID portID v z
    have hn := wireEnd_le G₀ nextID portID (.inl v) z'
    have hw : (G₀).width z'.val = (d₀ z.val b).span :=
      (oldBandWire_width e p bin perm positive first q v z b).trans (priorSpan (m := m) p bin perm binName v z b)
    change wireStart p.layout oldID portID v z + (d₀ z.val b).localStart + (d₀ z.val b).span ≤ _ ∧
      wireStart G₀ nextID portID (.inl v) z' + (d₀ z.val b).span ≤ _
    refine ⟨?_, hw ▸ hn⟩
    exact (Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left h _).trans ho)
  · exact ⟨portEnd_le p.layout oldID portID v u,portEnd_le G₀ nextID portID (.inl v)
      (portOfOld e p bin perm positive first q v u)⟩

private theorem band_ordinal (z : Incident p.layout v) (b : Band D)
    (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    let kOld := old₀ (.inl ⟨z,(p.layout.bandOrder (label p.layout bin perm m) z.val b k).val⟩)
    kOld.val = (rows₀ (.inl (z,b))).oldStart+k.val ∧
      (read₀ kOld).val = (rows₀ (.inl (z,b))).newStart+k.val := by
  intro kOld
  constructor
  · rw [show kOld.val = _ from wireOrdinal p.layout oldID portID v z _,priorOrdinal (m := m) p bin perm binName]
    exact (Nat.add_assoc _ _ _).symm
  · change (new₀ (laneOfOld e p bin perm positive first q v ((old₀).symm (old₀ _)))).val = _
    rw [Equiv.symm_apply_apply,lane_band]
    exact wireOrdinal G₀ nextID portID (.inl v) (oldBandWire e p bin perm positive first q v z b)
      (Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k)

private theorem row_lane (r : LayerRow p v) (i : Fin ((rows₀ r).width)) :
    ∃ k : Fin (incoming p.layout v), k.val = (rows₀ r).oldStart+i.val ∧
      (read₀ k).val = (rows₀ r).newStart+i.val := by
  rcases r with ⟨z,b⟩ | u
  · let j := Fin.cast (priorSpan (m := m) p bin perm binName v z b).symm i
    exact ⟨_,band_ordinal e p bin perm binName positive first q v oldID nextID portID z b j⟩
  · let k := old₀ (.inr ⟨u,i⟩)
    refine ⟨k,portOrdinal p.layout oldID portID v u i,?_⟩
    change (new₀ (laneOfOld e p bin perm positive first q v ((old₀).symm (old₀ (.inr ⟨u,i⟩))))).val = _
    rw [Equiv.symm_apply_apply]
    exact portOrdinal G₀ nextID portID (.inl v) (portOfOld e p bin perm positive first q v u) i

/-- The genuine sparse intervals of this retained site cover exactly its named old
incidence lanes in the two virtual address arrays, for every histogram branch. -/
theorem layer_covers : Covers (incoming p.layout v) (incoming G₀ (.inl v)) cuts₀ read₀ := by
  have hm {x : Slice} : x ∈ cuts₀ ↔ ∃ r, x = rows₀ r :=
    mem_layerCuts e p bin perm binName positive first q v oldID nextID portID
  have lim := row_limits e p bin perm binName positive first q v oldID nextID portID
  have hold : ∀ s ∈ cuts₀, s.oldStart+s.width ≤ incoming p.layout v := by
    intro s hs
    obtain ⟨r,rfl⟩ := hm.mp hs
    exact (lim r).1
  have hnew : ∀ s ∈ cuts₀, s.newStart+s.width ≤ incoming G₀ (.inl v) := by
    intro s hs
    obtain ⟨r,rfl⟩ := hm.mp hs
    exact (lim r).2
  refine ⟨hold,hnew,?_,?_⟩
  · intro s hs i
    obtain ⟨r,rfl⟩ := (hm.mp hs)
    obtain ⟨k,hk,hn⟩ := row_lane e p bin perm binName positive first q v oldID nextID portID r i
    exact (congrArg (fun x => (read₀ x).val) (Fin.ext hk).symm).trans hn
  · intro k
    obtain ⟨(⟨z,i⟩ | ⟨u,i⟩),rfl⟩ := (old₀).surjective k
    · obtain ⟨⟨b,j⟩,rfl⟩ := (p.layout.bandIndex (label p.layout bin perm m) z.val).surjective i
      let r : LayerRow p v := .inl (z,b)
      refine ⟨rows₀ r,hm.mpr ⟨r,rfl⟩,Fin.cast (priorSpan (m := m) p bin perm binName v z b) j,?_⟩
      exact (band_ordinal e p bin perm binName positive first q v oldID nextID portID z b j).1.symm
    · let r : LayerRow p v := .inr u
      exact ⟨rows₀ r,hm.mpr ⟨r,rfl⟩,i,(portOrdinal p.layout oldID portID v u i).symm⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedRoundValue.lean
section

/-! # Persistent inherited tables at an actual combining round

For the concrete list of clipped bands, hook rows and external-port rows,
the retained private program contracts to the old site's entry of the sewn
pack on every possible local input. Its local extent and representation
invariant can therefore be reused at the next round.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (name : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site)

local notation3 "G₀" => (output e p bin perm positive first q).layout
variable (oldID : p.layout.Edge ↪ Fin old) (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)
    (portID : P ↪ Fin np)
local notation3 "cuts₀" => layerCuts e p bin perm name positive first q v oldID nextID portID
local notation3 "read₀" => layerRead e p bin perm positive first q v oldID nextID portID

/-- The old-site state installed in this concrete successor branch. -/
noncomputable def retained (s : Site) : Site := s.retain (incoming G₀ (.inl v)) cuts₀

variable (s : Site) (hs : s.incoming = incoming p.layout v) (loc : s.Local)
    (weight : List (Bool × Option ℕ) → K) (models : s.Models p.layout oldID portID v hs weight p.table)

include hs loc in
/-- Every observable choice in the retained state depends only on the enlarged site bank. -/
theorem retained_local : (retained e p bin perm name positive first q v oldID nextID portID s).Local :=
  s.local_retain loc cuts₀ (read₀ ∘ Fin.cast hs)
    ((layer_covers e p bin perm name positive first q v oldID nextID portID).castOld hs)

include loc models in
/-- The value of the retained program, with its physical successor inputs, is the
exact local factor of the field-valued sewn pack. All old private work is summed. -/
theorem retained_read (y : (G₀).Assignment) (x : Ports bits) :
    let state := retained e p bin perm name positive first q v oldID nextID portID s
    state.value weight (successorInput e p bin perm positive first q v nextID portID y x) =
      (G₀).read (output e p bin perm positive first q).table y x (.inl v) := by
  exact value_retain_read e p bin perm positive first q v oldID portID s hs loc weight models
    cuts₀ (read₀ ∘ Fin.cast hs) ((layer_covers e p bin perm name positive first q v oldID nextID portID).castOld hs)
    _ y x (fun k => congrFun (layerRead_inputs e p bin perm positive first q v oldID nextID portID y x) (Fin.cast hs k))

private noncomputable def extendWires {D : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (words : ∀ z : Incident N v, Fin (N.width z.val) → Bool) :
    N.Assignment := fun z k => if h : N.src z = v ∨ N.dst z = v then words ⟨z,h⟩ k else false

private noncomputable def extendPorts {D : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (words : ∀ u : Attached N v, Fin (bits u.val) → Bool) :
    Ports bits := fun u k => if h : N.attach u = v then words ⟨u,h⟩ k else false

include loc models in
/-- The physically constructed successor program realizes the new table on every
local input, including all choices of loop words and zero-width rows. -/
theorem retained_models :
    let state := retained e p bin perm name positive first q v oldID nextID portID s
    state.Models G₀ nextID portID (.inl v) rfl weight (output e p bin perm positive first q).table := by
  intro state z x
  let v' : (G₀).Site := .inl v
  let y := extendWires G₀ v' z
  let ports := extendPorts G₀ v' x
  have hz : (fun u : Incident G₀ v' => y u.val) = z := by
    funext u k
    simp only [y,extendWires,dite_eq_left u.property]
  have hx : (fun u : Attached G₀ v' => ports u.val) = x := by
    funext u k
    simp only [ports,extendPorts,dite_eq_left u.property]
  have hr := retained_read e p bin perm name positive first q v oldID nextID portID s hs loc weight models y ports
  change state.value weight (inputWords G₀ nextID portID v' (fun u => y u.val) (fun u => ports u.val)) =
    (output e p bin perm positive first q).table v' (fun u => y u.val) (fun u => ports u.val) at hr
  rw [hz,hx] at hr
  exact hr

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedPaidModel.lean
section

/-! # Paid-site birth on the sewn combining-step layout

The private fragment uses actual cable ordinals in the site's intrinsic input bank.
Its unique accepting staging word produces the genuine paid entry at each copy,
including zero-valued entries. Consequently the site can be saved, rebinned and
sewn again using the persistent local-table invariant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Crossing.CellBox Shortening Shortening.CombiningStep PaidBox
open scoped Classical

namespace PaidSite

open private cable_width orderedLane readLane from OAI.Computability.BorderVNP.CellPacketDispatch
open private bits_right from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

open private observed_ids from OAI.Computability.BorderVNP.CellPacketDispatch

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : A) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "here₀" => PaidPhysical.site e p bin perm positive first q s a v
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "inc₀" => incoming G₀ here₀

/-- Intrinsic incoming base of each physical term cable or feeder, in stable public edge order. -/
noncomputable def starts (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) : ℕ :=
  wireStart G₀ edgeID portID here₀
    (PaidPhysical.cable e p bin perm positive first q s a v ((Fintype.equivFin _).symm r))

local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID
local notation3 "source₀" => source ws cp₀ start₀

/-- The true copied bundle occupies its full intrinsic interval, even when the width is zero. -/
theorem physical_room : Room ws cp₀ inc₀ start₀ := by
  intro r
  let b := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  have h := wireEnd_le G₀ edgeID portID here₀ (PaidPhysical.cable e p bin perm positive first q s a v b)
  rw [cable_width] at h
  exact h

variable (position : e.Entry → ℕ)

/-- The persistent intrinsic birth program of an actual newly inserted paid site. -/
noncomputable def physical : Site := born ws cp₀ inc₀ start₀ (tableFactor e position a v)

local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

/-- The birth program reads only its declared work and physical incident words. -/
theorem physical_local : (state₀).Local :=
  local_born cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)

variable (y : (output e p bin perm positive first q).layout.Assignment) (x : Ports bits)

local notation3 "input₀" => inputWords G₀ edgeID portID here₀ (fun u => y u.val) (fun u => x u.val)
local notation3 "bank₀" => Inherited.bits (fun _ : Fin (work ws cp₀) => false) input₀
local notation3 "profile₀" => PaidPhysical.profileWires e p bin perm positive first q s y

/-- Each intrinsic cable lane is the bit selected by the original bank's exact copy order. -/
theorem physical_data (i : Fin cp₀) (k : Fin (arity e a v)) :
    PaidBinding.data ws cp₀ source₀ bank₀ i k = PaidBox.data e a v (q s).val profile₀ i k := by
  obtain ⟨⟨r,k⟩,rfl⟩ := (finSigmaFinEquiv (n := ws)).surjective k
  let b := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  let z := PaidPhysical.cable e p bin perm positive first q s a v b
  let lane := Fin.cast (cable_width e p bin perm positive first q s a v b).symm (finProdFinEquiv (i,k))
  let t := sourceOrder G₀ edgeID portID here₀ (.inl ⟨z,lane⟩)
  have pos : lane.val = i.val*ws r+k.val := by simp [lane,b,PaidBox.widths,Nat.mul_comm,Nat.add_comm]
  have hpos : t.val = start₀ r + (i.val*ws r+k.val) :=
    (wireOrdinal G₀ edgeID portID here₀ z lane).trans (congrArg (start₀ r + ·) pos)
  have h := (bits_right (fun _ : Fin (work ws cp₀) => false) input₀ t).trans
    (inputWords_wire G₀ edgeID portID here₀ _ _ z lane)
  change PaidBinding.data ws cp₀ source₀ bank₀ i (finSigmaFinEquiv ⟨r,k⟩) = _
  rw [PaidBinding.data,(finSigmaFinEquiv (n := ws)).symm_apply_apply ⟨r,k⟩,PaidBox.data,orderedLane]
  exact (by simpa only [hpos,source,Nat.add_assoc] using h :
    bank₀ (source₀ r + i.val*ws r+k.val) = y z.val lane).trans
    (readLane e p bin perm positive first q s a v y i b k)

/-- Intrinsic and physical observations address the same paid entry, before specialization. -/
theorem physical_entry (i : Fin cp₀) :
    PaidBinding.entryAt cp₀ e a v source₀ bank₀ i = selectedEntry e a v (q s).val profile₀ i := by
  let encode (b : Lane (e.net a) v → Bool) : e.Entry :=
    ⟨a,v,(fun u k => b (.inl ⟨u,k⟩)),(fun u k => b (.inr ⟨u,k⟩))⟩
  let localBits := fun l => PaidBinding.data ws cp₀ source₀ bank₀ i (laneOrder (e.net a) v l)
  let exactBits := bankLanes e.net antipodalPosition (fun u => by obtain ⟨j,b⟩ := u; cases b <;> simp [antipodalPosition])
    (q s).val profile₀ a v i
  change encode localBits = encode exactBits
  apply congrArg encode
  funext l
  have h := physical_data e p bin perm positive first q s a v edgeID portID y x i (laneOrder (e.net a) v l)
  exact h.trans (congrArg exactBits ((laneOrder (e.net a) v).symm_apply_apply l))

/-- The exact list of original paid-entry identifiers appears for precisely one
complete work vector. All other choices fail, regardless of the specialized scalars. -/
theorem physical_observe (g : Fin (work ws cp₀) → Bool) :
    (state₀).observe (Inherited.bits g input₀) =
      if g = canonicalWork cp₀ inc₀ e a v start₀ input₀ then
        some (List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i)))) else none := by
  change (born ws cp₀ inc₀ start₀ (tableFactor e position a v)).observe (Inherited.bits g input₀) = _
  rw [observe_work cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)]
  simp_rw [physical_entry e p bin perm positive first q s a v edgeID portID y x]

/-- Equality to any requested sequence identifies both the unique work and every
pre-specialization event. This form is convenient for composing observation fibers. -/
theorem physical_work_iff (g : Fin (work ws cp₀) → Bool) (obs : List (Bool × Option ℕ)) :
    (state₀).observe (Inherited.bits g input₀) = some obs ↔
      g = canonicalWork cp₀ inc₀ e a v start₀ input₀ ∧
        obs = List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i))) := by
  rw [physical_observe]
  by_cases h : g = canonicalWork cp₀ inc₀ e a v start₀ input₀
  · simp only [h,ite_true,Option.some.injEq,true_and,eq_comm]
  · simp [h]

/-- Summing the birth site's work gives exactly the physical list of selected paid-entry IDs,
for every additive interpretation of the sparse observation rows. -/
theorem physical_value {R : Type*} [AddCommMonoid R] (weight : List (Bool × Option ℕ) → R) :
    (state₀).value weight input₀ =
      weight (List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i)))) := by
  change (born ws cp₀ inc₀ start₀ (tableFactor e position a v)).value weight input₀ = _
  rw [value_born cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)]
  simp_rw [physical_entry e p bin perm positive first q s a v edgeID portID y x]

variable (values : ℕ → K) (hvals : ∀ i, values (position i) = e.entry i)

include hvals in
/-- The actual field-valued table at the inserted term site equals the full sparse-site contraction. -/
theorem physical_read : (state₀).value (fieldWeight values) input₀ =
    (G₀).read (output e p bin perm positive first q).table y x here₀ := by
  rw [physical_value,PaidPhysical.site_read]
  unfold fieldWeight
  rw [PaidPhysical.observed_sign,observed_ids,List.map_ofFn,List.prod_ofFn]
  simpa only [Bool.false_eq_true,ite_false,one_mul,Function.comp_apply] using
    Finset.prod_congr rfl fun i _ => hvals (selectedEntry e a v (q s).val profile₀ i)

include hvals in
/-- Universal persistent-table invariant at birth, suitable for the next dense save and combining round. -/
theorem models_birth : (state₀).Models G₀ edgeID portID here₀ rfl (fieldWeight values)
    (output e p bin perm positive first q).table := by
  intro z x
  let y := extendWires G₀ here₀ z
  let ports := extendPorts G₀ here₀ x
  have hz : (fun u : Incident G₀ here₀ => y u.val) = z := by
    funext u k
    simp only [y,extendWires,dite_eq_left u.property]
  have hx : (fun u : Attached G₀ here₀ => ports u.val) = x := by
    funext u k
    simp only [ports,extendPorts,dite_eq_left u.property]
  have h := physical_read e p bin perm positive first q s a v edgeID portID position y ports values hvals
  change (state₀).value (fieldWeight values)
    (inputWords G₀ edgeID portID here₀ (fun u => y u.val) (fun u => ports u.val)) =
    (output e p bin perm positive first q).table here₀ (fun u => y u.val) (fun u => ports u.val) at h
  rw [hz,hx] at h
  exact h

/-- With any injective address numbering the canonical scalar lookup realizes the
paid table directly. Addresses outside the paid table may be supplied by other gadget families. -/
theorem models_numbered (number : e.Entry ↪ ℕ) (other : ℕ → K) :
    (physical e p bin perm positive first q s a v edgeID portID number).Models G₀ edgeID portID here₀ rfl
      (fieldWeight (Function.extend number e.entry other)) (output e p bin perm positive first q).table :=
  models_birth e p bin perm positive first q s a v edgeID portID number _ (number.injective.extend_apply _ _)

end PaidSite
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedObservationFiber.lean
section

/-! # Exact fibers of inherited sparse observations

The interval rows stage the prior incident words uniquely for each old private
guess. This gives a bijection of accepting guesses for every fixed list of
observed entries, without specializing any scalar in the field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

/-- The private guesses at a fixed site input that produce the specified complete
sequence of observed signs and gadget identifiers. -/
abbrev Site.Fiber (s : Site) (input : Fin s.incoming → Bool) (obs : List (Bool × Option ℕ)) :=
  {g : Fin s.work → Bool // s.observe (bits g input) = some obs}

variable (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ))

/-- Append the forced former cable and port words to each old successful guess. -/
def extendFiber (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ))
    (g : s.Fiber (input ∘ read) obs) : (s.retain n cuts).Fiber input obs :=
  ⟨Fin.append g.val (input ∘ read),by
    exact (observe_layer s loc cuts read cover g.val (input ∘ read) input).trans
      ((ite_eq_left rfl).trans g.property)⟩

/-- Retention gives a bijection on each individual observation fiber. Every valid
new guess arises by appending exactly the forced input to its unique old work prefix. -/
noncomputable def retainFiberEquiv (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ)) : s.Fiber (input ∘ read) obs ≃ (s.retain n cuts).Fiber input obs := by
  apply Equiv.ofBijective (extendFiber s loc cuts read cover input obs)
  constructor
  · intro x y he
    apply Subtype.ext
    funext i
    have h := congrArg (fun u : (s.retain n cuts).Fiber input obs => u.val (i.castAdd s.incoming)) he
    exact (Fin.append_left x.val (input ∘ read) i).symm.trans (h.trans (Fin.append_left y.val (input ∘ read) i))
  · intro u
    obtain ⟨⟨g,old⟩,h⟩ := (Fin.appendEquiv (α := Bool) s.work s.incoming).surjective u.val
    change Fin.append g old = u.val at h
    have hu := (observe_layer s loc cuts read cover g old input).symm.trans
      ((congrArg (fun w : Fin (s.work+s.incoming) → Bool => (s.retain n cuts).observe (bits w input)) h).trans u.property)
    by_cases ho : old = input ∘ read
    · subst old
      rw [ite_eq_left rfl] at hu
      exact ⟨⟨g,hu⟩,Subtype.ext h⟩
    · rw [ite_eq_right ho] at hu
      contradiction

/-- The bijection preserves every original guessed bit at its original index. -/
theorem retainFiber_prefix (g : s.Fiber (input ∘ read) obs) (i : Fin s.work) :
    (retainFiberEquiv s loc cuts read cover input obs g).val (i.castAdd s.incoming) = g.val i :=
  Fin.append_left g.val _ i

/-- Its appended suffix is the forced input, including lanes at either kind of cut hook. -/
theorem retainFiber_suffix (g : s.Fiber (input ∘ read) obs) (i : Fin s.incoming) :
    (retainFiberEquiv s loc cuts read cover input obs g).val (i.natAdd s.work) = input (read i) :=
  Fin.append_right g.val _ i

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (name : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin old)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)
    (hs : s.incoming = incoming p.layout v)
    (y : (output e p bin perm positive first q).layout.Assignment) (x : Ports bits)

/-- Observation fibers of the concrete sewn site are equivalent to the former site's
fibers on the physically reconstructed whole cable and port words. -/
noncomputable def retainedObservationFiber (s : Site) (hs : s.incoming = incoming p.layout v) (loc : s.Local) :
    s.Fiber (fun k => inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hs k)) obs ≃
    (retained e p bin perm name positive first q v oldID nextID portID s).Fiber
      (successorInput e p bin perm positive first q v nextID portID y x) obs := by
  let new := successorInput e p bin perm positive first q v nextID portID y x
  let projection := layerRead e p bin perm positive first q v oldID nextID portID ∘ Fin.cast hs
  have h : new ∘ projection = (fun k => inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hs k)) := by
    funext k
    exact congrFun (layerRead_inputs e p bin perm positive first q v oldID nextID portID y x) (Fin.cast hs k)
  rw [← h]
  exact retainFiberEquiv s loc _ projection ((layer_covers e p bin perm name positive first q v oldID nextID portID).castOld hs) new obs

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRetainedSewingFiber.lean
section

/-! # Complete observation fibers of the sparse zero-or-copy exterior sewing stage

The physical interval tests set absent old lanes to false and copy every live old
lane from its true sewn input. The same old independent choices occur once in
each successful observation fiber, at exactly their original addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Inherited
open scoped Classical

variable (s : Site) (loc : s.Local) {n : ℕ} (read : Fin s.incoming → Option (Fin n))
    (x : Fin n → Bool) (obs : List (Bool × Option ℕ))

/-- Original input reconstructed from the current sparse cable and free-port words. -/
def oldInput (i : Fin s.incoming) : Bool := (read i).elim false x

/-- Write the old work and its uniquely restored old incidence array. -/
def extendObservation (g : s.Fiber (oldInput s read x) obs) :
    (stage s n (intervals read)).Fiber x obs :=
  ⟨Fin.append g.val (oldInput s read x),by
    exact (stage_observe_bits s loc _ read (intervals_cover read) g.val (oldInput s read x) x).trans
      ((ite_eq_left rfl).trans g.property)⟩

/-- Invert the complete physical stage tape on the exact list of observed signs and
IDs. The absent lanes have a single legal zero filling. -/
noncomputable def stageFiberEquiv :
    s.Fiber (oldInput s read x) obs ≃ (stage s n (intervals read)).Fiber x obs :=
  Equiv.ofBijective (extendObservation s loc read x obs) <| by
    constructor
    · intro a b eq
      apply Subtype.ext
      funext i
      have h := congrArg (fun u : (stage s n (intervals read)).Fiber x obs => u.val (i.castAdd s.incoming)) eq
      exact (Fin.append_left a.val _ i).symm.trans (h.trans (Fin.append_left b.val _ i))
    · intro u
      obtain ⟨⟨g,o⟩,he⟩ := (Fin.appendEquiv (α := Bool) s.work s.incoming).surjective u.val
      change Fin.append g o = u.val at he
      have hu := (stage_observe_bits s loc (intervals read) read (intervals_cover read) g o x).symm.trans
        ((congrArg (fun w => (stage s n (intervals read)).observe (bits w x)) he).trans u.property)
      by_cases hh : o = oldInput s read x
      · subst o
        have pass : s.observe (bits g (oldInput s read x)) = some obs :=
          (ite_eq_left (show oldInput s read x = (fun k => (read k).elim false x) from rfl)).symm.trans hu
        exact ⟨⟨g,pass⟩,Subtype.ext he⟩
      · have hn : o ≠ fun k => (read k).elim false x := hh
        have bad : (none : Option (List (Bool × Option ℕ))) = some obs := (ite_eq_right hn).symm.trans hu
        contradiction

/-- The fiber map acts on actual private bits by appending the restored incidence array. -/
theorem stageFiberEquiv_val (g : s.Fiber (oldInput s read x) obs) :
    (stageFiberEquiv s loc read x obs g).val = Fin.append g.val (oldInput s read x) := rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedRowNames.lean
section

/-! # Stable public names of inherited incidence rows

Each old cable reserves two endpoint rows per band. A loop uses only its source
row. Ports use their unique attached site. A site's ordered history block is
obtained by restricting this single rectangular public order to that site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

/-- Sparse slots reserved for the clipped endpoint rows and the attached port rows. -/
abbrev Row (old D np : ℕ) := ((Fin old × Band D) × Bool) ⊕ Fin np

variable {D m old np : ℕ} {K : Type*} {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (edgeID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (v : p.layout.Site)

/-- Name one site's intervals in the public rectangle; loops select the source column. -/
noncomputable def name : LayerRow p v ↪ Row old D np where
  toFun
    | .inl (z,b) => .inl ((edgeID z.val,b),decide (p.layout.src z.val = v))
    | .inr u => .inr (portID u.val)
  inj' := by
    rintro (⟨z,b⟩|u) (⟨z',b'⟩|u') h
    · simp only [Sum.inl.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨h₁,rfl⟩,_⟩ := h
      obtain rfl := Subtype.ext (edgeID.injective h₁)
      rfl
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (portID.injective (Sum.inr.inj h)))

/-- Integer indexing of the entire fixed rectangle, independent of all labels and widths. -/
noncomputable def order : Row old D np ≃ Fin (Fintype.card (Row old D np)) := Fintype.equivFin _

variable [Fintype P]

/-- Increasing order of this site's actual sparse source names. -/
noncomputable def index : Fin (Fintype.card (LayerRow p v)) ≃ LayerRow p v :=
  let r := (name p edgeID portID v).trans order.toEmbedding
  letI := LinearOrder.lift' r r.injective
  (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv

/-- Comparing local indices is precisely comparing their public rectangle names. -/
theorem index_lt (i j : Fin (Fintype.card (LayerRow p v))) :
    order (name p edgeID portID v (index p edgeID portID v i)) <
      order (name p edgeID portID v (index p edgeID portID v j)) ↔ i < j := by
  let r := (name p edgeID portID v).trans order.toEmbedding
  let _ := LinearOrder.lift' r r.injective
  exact (Fintype.orderIsoFinOfCardEq (LayerRow p v) rfl).lt_iff_lt

variable [NeZero D] [Field K] (e : PaidIdentity K D m) {S : Type} [Fintype S]
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (binName : S → ℕ)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {next : ℕ} (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)

local notation3 "sl" => layerSlice e p bin perm binName positive first q v edgeID nextID portID

/-- Actual emitted list of clipped rows for a retained site's history block. -/
noncomputable def orderedCuts : List Slice := List.ofFn (sl ∘ index p edgeID portID v)

/-- Sorting the rows of a site by public names preserves their exact multiplicities. -/
theorem ordered_perm : (orderedCuts p edgeID portID v e bin perm binName positive first q nextID).Perm
    (layerCuts e p bin perm binName positive first q v edgeID nextID portID) := by
  let a := Fintype.equivFin (LayerRow p v)
  let σ := (index p edgeID portID v).trans a
  have h := Equiv.Perm.ofFn_comp_perm σ (sl ∘ a.symm)
  simpa [orderedCuts,layerCuts,σ,a,Function.comp_def] using h

/-- Coverage of the old incidence words is independent of the order of the sparse ties. -/
theorem covers_perm {n m : ℕ} {read : Fin n → Fin m} {a b : List Slice}
    (p : a.Perm b) (h : Covers n m b read) : Covers n m a read where
  oldFit r hr := h.oldFit r (p.mem_iff.mp hr)
  newFit r hr := h.newFit r (p.mem_iff.mp hr)
  agrees r hr i := h.agrees r (p.mem_iff.mp hr) i
  covers k := by
    obtain ⟨r,hr,i,hi⟩ := h.covers k
    exact ⟨r,p.mem_iff.mpr hr,i,hi⟩

/-- Stable public execution realizes the same physical lane reconstruction as the geometric cut. -/
theorem ordered_covers : Covers (incoming p.layout v) (incoming (output e p bin perm positive first q).layout (.inl v))
    (orderedCuts p edgeID portID v e bin perm binName positive first q nextID)
    (layerRead e p bin perm positive first q v edgeID nextID portID) :=
  covers_perm (ordered_perm p edgeID portID v e bin perm binName positive first q nextID)
    (layer_covers e p bin perm binName positive first q v edgeID nextID portID)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRetainedWork.lean
section

/-! # Private choices through successive retained site programs

Each cut appends the old incidence array to the private work. Along an arbitrary
sequence of cuts the original choices keep their numerical addresses, and every
complete list of observed signs and entries has the same fiber at its birth site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

/-- The successive installed interval programs on the route of an old site. -/
inductive Site.Retention : Site → Site → Type
  | refl (s : Site) : Site.Retention s s
  | layer {a s : Site} (prev : Site.Retention a s) {n : ℕ}
      (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read) :
      Site.Retention a (s.retain n cuts)
  | forced {a s : Site} (prev : Site.Retention a s) {n : ℕ} (read : Fin s.incoming → Option (Fin n)) :
      Site.Retention a (SewnField.stage s n (SewnField.intervals read))

namespace Site.Retention

variable {a s t : Site}

/-- Join a history of prior cuts to the cuts of the next epoch. -/
def trans (p : a.Retention s) : {t : Site} → s.Retention t → a.Retention t
  | _, .refl _ => p
  | _, .layer q cuts read cover => .layer (p.trans q) cuts read cover
  | _, .forced q read => .forced (p.trans q) read

/-- Read the original incidence lanes from the actual terminal input. -/
def readInput : {s : Site} → a.Retention s → (Fin s.incoming → Bool) → (Fin a.incoming → Bool)
  | _, .refl _, x => x
  | _, .layer p _ read _, x => p.readInput (x ∘ read)
  | _, .forced p read, x => p.readInput (SewnField.oldInput _ read x)

/-- Write precisely the forced incidence suffix for each successive cut. -/
def complete : {s : Site} → a.Retention s → (Fin s.incoming → Bool) → (Fin a.work → Bool) → (Fin s.work → Bool)
  | _, .refl _, _, g => g
  | _, .layer p _ read _, x, g => Fin.append (p.complete (x ∘ read) g) (x ∘ read)
  | _, .forced p read, x, g =>
    let old := SewnField.oldInput _ read x
    Fin.append (p.complete old g) old

/-- The entire original work area is allocated at every later cut. -/
theorem work_le (p : a.Retention s) : a.work ≤ s.work := by
  induction p with
  | refl => rfl
  | layer p cuts read cover ih => exact ih.trans (Nat.le_add_right ..)
  | forced p read ih => exact ih.trans (Nat.le_add_right ..)

/-- Every original private bit, including each independent bottom wire choice,
is still stored at exactly its birth address. -/
theorem complete_prefix (p : a.Retention s) (x : Fin s.incoming → Bool)
    (g : Fin a.work → Bool) (j : Fin a.work) :
    p.complete x g (j.castLE p.work_le) = g j := by
  induction p with
  | refl => rfl
  | layer q cuts read cover ih =>
    exact (Fin.append_left (q.complete (x ∘ read) g) (x ∘ read) (j.castLE q.work_le)).trans (ih _)
  | forced q read ih =>
    let old := SewnField.oldInput _ read x
    exact (Fin.append_left (q.complete old g) old (j.castLE q.work_le)).trans (ih _)

/-- The inherited program remains local on its whole allocated bank. -/
theorem locality (p : a.Retention s) (loc : a.Local) : s.Local := by
  induction p with
  | refl => exact loc
  | layer p cuts read cover ih => exact Site.local_retain _ ih cuts read cover
  | forced p read ih => exact SewnField.stage_local _ ih _ read (SewnField.intervals_cover read)

/-- Complete observation fibers along a history of genuine physical interval tests. -/
noncomputable def fiberEquiv : {s : Site} → (p : a.Retention s) → (loc : a.Local) → (x : Fin s.incoming → Bool) →
    (obs : List (Bool × Option ℕ)) → a.Fiber (p.readInput x) obs ≃ s.Fiber x obs
  | _, .refl _, _, _, _ => Equiv.refl _
  | _, .layer q cuts read cover, loc, x, obs => (q.fiberEquiv loc (x ∘ read) obs).trans
      (retainFiberEquiv _ (q.locality loc) cuts read cover x obs)
  | _, .forced q read, loc, x, obs => (q.fiberEquiv loc (SewnField.oldInput _ read x) obs).trans
      (SewnField.stageFiberEquiv _ (q.locality loc) read x obs)

/-- The fiber equivalence acts on the actual physical tape by suffix installation. -/
theorem fiberEquiv_val (p : a.Retention s) (loc : a.Local) (x : Fin s.incoming → Bool)
    (obs : List (Bool × Option ℕ)) (g : a.Fiber (p.readInput x) obs) :
    (p.fiberEquiv loc x obs g).val = p.complete x g.val := by
  induction p with
  | refl => rfl
  | layer p cuts read cover ih =>
    exact congrArg (fun f => Fin.append f (x ∘ read)) (ih _ _)
  | forced p read ih =>
    exact congrArg (fun f => Fin.append f (SewnField.oldInput _ read x)) (ih _ _)

/-- An arbitrary accepted terminal tape contains the unique completion of its birth
private work, even when multiple birth assignments give the same observations. -/
theorem observe_iff (p : a.Retention s) (loc : a.Local) (x : Fin s.incoming → Bool)
    (obs : List (Bool × Option ℕ)) (raw : Fin s.work → Bool) :
    s.observe (bits raw x) = some obs ↔
      ∃ g : Fin a.work → Bool, a.observe (bits g (p.readInput x)) = some obs ∧ p.complete x g = raw := by
  constructor
  · intro h
    let u : s.Fiber x obs := ⟨raw,h⟩
    let v := (p.fiberEquiv loc x obs).symm u
    exact ⟨v.val,v.property,(p.fiberEquiv_val loc x obs v).symm.trans
      (congrArg Subtype.val ((p.fiberEquiv loc x obs).apply_symm_apply u))⟩
  · rintro ⟨g,h,rfl⟩
    let v : a.Fiber (p.readInput x) obs := ⟨g,h⟩
    exact (congrArg (fun z => s.observe (bits z x)) (p.fiberEquiv_val loc x obs v).symm).trans
      (p.fiberEquiv loc x obs v).property

end Site.Retention

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (edgeID : p.layout.Edge ↪ Fin old)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)

local notation3 "cut" => Layer.orderedCuts p edgeID portID v e bin perm binName positive first q nextID

/-- Append the actual stable-order interval program of a selected physical sewing step. -/
noncomputable def orderedRetention {birth s : Site} (past : birth.Retention s)
    (size : s.incoming = incoming p.layout v) :
    birth.Retention (s.retain (incoming (output e p bin perm positive first q).layout (.inl v)) cut) :=
  .layer past cut (layerRead e p bin perm positive first q v edgeID nextID portID ∘ Fin.cast size)
    ((Layer.ordered_covers p edgeID portID v e bin perm binName positive first q nextID).castOld size)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionOriginal.lean
section

/-! # Observation fibers of a retained subdivided site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide route
variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

variable (wire : ∀ e : Incident (N.subdivide route) (.inl v), Fin ((N.subdivide route).width e.val) → Bool)
    (port : ∀ p : Attached (N.subdivide route) (.inl v), Fin (bits p.val) → Bool)

/-- Restrict arbitrary successor cable words to the endpoints selected by the original site. -/
noncomputable def oldWires (e : Incident N v) (j : Fin (N.width e.val)) : Bool :=
  if h : N.src e.val = v then wire ⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩ j
  else wire ⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩ j

/-- Restrict attached exterior ports to the same original words. -/
def oldPorts (p : Attached N v) := port (attached N route v p)

omit [Fintype P] in
private theorem wire_congr {a b : Incident G (.inl v)} {width : ℕ} (eqn : a=b)
    (ha : width=(G).width a.val) (hb : width=(G).width b.val) (j : Fin width) :
    wire a (Fin.cast ha j) = wire b (Fin.cast hb j) := by subst b; rfl

omit [Fintype P] in
private theorem endpoint_read (e : Incident N v) (j : Fin (N.width e.val)) :
    wire (endpoint N route v e) (Fin.cast (endpoint_width N route v e).symm j) = oldWires N route v wire e j := by
  by_cases h : N.src e.val = v
  · rw [oldWires,dite_eq_left h]
    let a : Incident G (.inl v) := ⟨⟨e.val,0⟩,.inl (congrArg Sum.inl h)⟩
    have eqn : endpoint N route v e = a := dite_eq_left h
    exact wire_congr N route v wire eqn (endpoint_width N route v e).symm rfl j
  · rw [oldWires,dite_eq_right h]
    let a : Incident G (.inl v) := ⟨⟨e.val,Fin.last _⟩,.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩
    have eqn : endpoint N route v e = a := dite_eq_right h
    exact wire_congr N route v wire eqn (endpoint_width N route v e).symm rfl j

/-- The incidence-vector projection reads exactly the chosen first/last hop
and the original exterior ports at their canonical physical addresses. -/
theorem read_inputs :
    inputWords G newID portID (.inl v) wire port ∘ read N route v oldID newID portID =
      inputWords N oldID portID v (oldWires N route v wire) (oldPorts N route v port) := by
  funext k
  obtain ⟨a,rfl⟩ := (sourceOrder N oldID portID v).surjective k
  rcases a with ⟨e,j⟩ | ⟨p,j⟩ <;> simp only [Function.comp_apply,read,Equiv.symm_apply_apply,nextLane]
  · exact (inputWords_wire G newID portID (.inl v) wire port (endpoint N route v e) _).trans
      ((endpoint_read N route v wire e j).trans (inputWords_wire N oldID portID v _ _ e j).symm)
  · exact (inputWords_port G newID portID (.inl v) wire port (attached N route v p) j).trans
      (inputWords_port N oldID portID v (oldWires N route v wire) (oldPorts N route v port) p j).symm

omit [Fintype P] in
/-- Direct evaluation of the subdivision definition, including a loop returning
to a different final hop. Only the source copy of that loop feeds the original table. -/
theorem original_table {R : Type*} [Zero R] [One R] (t : N.Tables R) :
    N.subdivideTables route t (.inl v) wire port =
      t v (oldWires N route v wire) (oldPorts N route v port) := by
  apply congrArg₂ (t v) _ rfl
  funext e j
  by_cases h : N.src e.val = v <;> simp [oldWires,h]

/-- The actual sparse original-site program after endpoint subdivision. -/
noncomputable def originalProgram (s : Site) : Site :=
  s.retain (incoming G (.inl v)) (cuts N route v oldID newID portID)

/-- Extending a real previously installed history through the new endpoint layer. -/
noncomputable def originalRetention {birth s : Site} (past : birth.Retention s)
    (size : s.incoming = incoming N v) :
    birth.Retention (originalProgram N route v oldID newID portID s) :=
  .layer past _ (read N route v oldID newID portID ∘ Fin.cast size)
    ((covers N route v oldID newID portID).castOld size)

/-- Any fixed complete sequence of signed observations has precisely the same
private multiplicity when its chosen endpoint words are staged by the new rows. -/
noncomputable def originalFiber (s : Site) (size : s.incoming = incoming N v) (loc : s.Local)
    (obs : List (Bool × Option ℕ)) :
    s.Fiber (inputWords N oldID portID v (oldWires N route v wire) (oldPorts N route v port) ∘ Fin.cast size) obs ≃
      (originalProgram N route v oldID newID portID s).Fiber (inputWords G newID portID (.inl v) wire port) obs := by
  rw [←read_inputs N route v oldID newID portID wire port]
  exact retainFiberEquiv s loc _ (read N route v oldID newID portID ∘ Fin.cast size)
    ((covers N route v oldID newID portID).castOld size) _ obs

/-- The sparse private program realizes the paper's actual subdivided local table for
arbitrary entries in the original program and all supplied physical input assignments. -/
theorem original_models {R : Type*} [AddCommMonoid R] [One R] (t : N.Tables R)
    (s : Site) (size : s.incoming = incoming N v) (loc : s.Local) (weight : List (Bool × Option ℕ) → R)
    (model : s.Models N oldID portID v size weight t) :
    (originalProgram N route v oldID newID portID s).Models G newID portID (.inl v) rfl weight
      (N.subdivideTables route t) := by
  intro wire port
  change (s.retain _ _).value weight (inputWords G newID portID (.inl v) wire port) = _
  refine (value_retain s loc _ (read N route v oldID newID portID ∘ Fin.cast size)
    ((covers N route v oldID newID portID).castOld size) weight (inputWords G newID portID (.inl v) wire port)).trans ?_
  rw [original_table N route v wire port t,←model (oldWires N route v wire) (oldPorts N route v port)]
  apply congrArg (s.value weight)
  funext j
  exact congrFun (read_inputs N route v oldID newID portID wire port) (Fin.cast size j)

/-- The old private choices and every prior record occur once, followed by
at most one sparse endpoint tie per old cable or exterior port. -/
theorem original_resources (s : Site) :
    let t := originalProgram N route v oldID newID portID s
    t.work = s.size ∧ t.incoming = incoming G (.inl v) ∧ t.boxes = s.boxes ∧
      t.rows.length ≤ s.rows.length + (Fintype.card (Incident N v) + Fintype.card (Attached N v)) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  exact (s.retain_count ..).le.trans (Nat.add_le_add_left (cuts_count N route v oldID newID portID) _)

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedLayerFilter.lean
section

/-! # Stable filtering of the inherited-layer rectangle at a real site

The static source rectangle enumerates all candidate edge-side and port slots.
Selecting exactly the names incident at a site yields the precise chronological
order used in its installed program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m old np : ℕ} {K : Type*} {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable (edgeID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (v : p.layout.Site)

/-- Reading all live names in ascending rectangular ordinal produces exactly the
ordered local row list, including all zero-width real bands. -/
theorem filtered_names (keep : Row old D np → Bool)
    (real : ∀ r, keep r = true ↔ ∃ a, name p edgeID portID v a = r) :
    ((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm =
      List.ofFn (fun i => name p edgeID portID v (index p edgeID portID v i)) := by
  let M := Fintype.card (Row old D np)
  let n := Fintype.card (LayerRow p v)
  let ids := fun i : Fin n => order (name p edgeID portID v (index p edgeID portID v i))
  let left := (List.finRange M).filter fun i => keep (order.symm i)
  have mono : StrictMono ids := fun i j h => (index_lt p edgeID portID v i j).2 h
  have mem (i : Fin M) : i ∈ left ↔ i ∈ List.ofFn ids := by
    simp only [left,List.mem_filter,List.mem_finRange,true_and,real,List.mem_ofFn]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨(index p edgeID portID v).symm a,by
        simp only [ids,Equiv.apply_symm_apply,ha]⟩
    · rintro ⟨a,ha⟩
      exact ⟨index p edgeID portID v a,by rw [←ha]; simp [ids]⟩
  have dup : (List.ofFn ids).Nodup := List.nodup_ofFn.mpr mono.injective
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) dup).mpr mem
  have sortedFin : (List.finRange M).Pairwise (· ≤ ·) :=
    List.ofFn_id M ▸ (monotone_id : Monotone (id : Fin M → Fin M)).sortedLE_ofFn.pairwise
  have eqn : left = List.ofFn ids := perm.eq_of_pairwise' (sortedFin.filter _) mono.monotone.sortedLE_ofFn.pairwise
  change left.map order.symm = _
  rw [eqn,List.map_ofFn]
  simp only [ids,Function.comp_def,Equiv.symm_apply_apply]
  rfl

variable [NeZero D] [Field K] (e : PaidIdentity K D m) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {next : ℕ} (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)

/-- If each surviving physical row decodes its own slice, the dense section reads
exactly the entire layer of the site's private retained program. -/
theorem filtered_cuts (keep : Row old D np → Bool)
    (real : ∀ r, keep r = true ↔ ∃ a, name p edgeID portID v a = r) (read : Row old D np → Slice)
    (correct : ∀ a, read (name p edgeID portID v a) = layerSlice e p bin perm binName positive first q v edgeID nextID portID a) :
    (((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm).map read =
      orderedCuts p edgeID portID v e bin perm binName positive first q nextID := by
  rw [filtered_names p edgeID portID v keep real,List.map_ofFn]
  simp only [Function.comp_def,correct,orderedCuts]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedPaidPins.lean
section

/-! # Intrinsic seed-packet pins of each paid site

Each bundle's static reference selects its own endpoint in the sewn layout.
The virtual endpoint prefix is measured with zero auxiliary storage, so adding
the site's work places the complete incoming cable in intrinsic coordinates.
The frozen packet expressions then give precisely the site's birth rows and
their relocation marks, for internal edges, self-loops and terminal feeders.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint BankPacket
open scoped Classical
open private paidReference from OAI.Computability.BorderVNP.PackedBankEmitBound

private theorem atOwner {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (v : N.Site) (z : Incident N v) (edge : N.Edge) (hz : z.val = edge) (side : Bool)
    (hs : (if side then N.src edge else N.dst edge) = v) :
    (if side then wireStart N edgeID portID (N.src edge) ⟨edge,.inl rfl⟩
     else wireStart N edgeID portID (N.dst edge) ⟨edge,.inr rfl⟩) = wireStart N edgeID portID v z := by
  subst edge
  rcases z with ⟨z,hz⟩
  cases side <;> dsimp only [Bool.false_eq_true,ite_false,ite_true] at hs ⊢ <;> subst v <;> rfl

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : S) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "tag₀" => (Sum.inr (Sum.inr ⟨a,v⟩) : TemplateSite e)
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID

/-- The selected end of every paid template bundle is the actual incident cable
used by the local sparse program. The source is selected at a paid self-loop. -/
theorem referenced_start (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    ∃ u side, reference e tag₀ r = some (u,side) ∧
      let edge : (G₀).Edge := .inr (.inr ⟨s,u⟩)
      (if side then wireStart G₀ edgeID portID ((G₀).src edge) ⟨edge,.inl rfl⟩
       else wireStart G₀ edgeID portID ((G₀).dst edge) ⟨edge,.inr rfl⟩) = start₀ r := by
  let B := PaidBox.Bundle (e.net a) v
  let code (z : B) : TemplateEdge e × Bool := match z with
    | .inl z => (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
    | .inr z => (.inr (.inl (a,z.val)),false)
  let z := (Fintype.equivFin B).symm r
  let cable := PaidPhysical.cable e p bin perm positive first q s a v z
  have href : reference e tag₀ r = some (code z) := by
    change paidReference e a v z = some (code z)
    cases z <;> rfl
  have hz : cable.val = .inr (.inr ⟨s,(code z).1⟩) := by
    change (PaidPhysical.cable e p bin perm positive first q s a v z).val = _
    cases z <;> rfl
  have hs := reference_site e p bin perm positive first q s tag₀ r (code z).1 (code z).2 href
  exact ⟨(code z).1,(code z).2,href,atOwner G₀ edgeID portID _ cable _ hz _ hs⟩

variable (position : e.Entry → ℕ)
local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

/-- The common seed-packet emitter returns exactly the private persistent rows
when fed the site's zero offsets, physical histogram and intrinsic cable bases. -/
theorem emitted_rows (raw : Raw e → ℕ) (hc : raw (.inl (some a)) = cp₀)
    (ho : raw (.inr ⟨tag₀,none⟩) = 0) (hi : raw (.inr ⟨tag₀,some none⟩) = 0)
    (hb : ∀ r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)),
      raw (.inr ⟨tag₀,some (some r)⟩) = work ws cp₀ + start₀ r) :
    emitted e first raw tag₀ = (state₀).rows := by
  let f := PaidBox.tableFactor e position a v
  have fields : (fun i : Operands e tag₀ => word e raw (pin e tag₀ i)) =
      PaidBinding.fields ws cp₀ 0 0 (source ws cp₀ start₀) := by
    funext i
    rcases i with _ | _ | h | r
    · exact ho
    · exact hi
    · exact congrArg (fun c => PaidBox.header ws c h) hc
    · exact hb r
  have hrows : (state₀).rows = (PaidBinding.fragment ws cp₀ 0 0 (source ws cp₀ start₀) [[f]]).records := by
    exact congrArg CellSparse.Directory.records (directory ws cp₀ (incoming G₀ (PaidPhysical.site e p bin perm positive first q s a v)) start₀ f)
  rw [hrows]
  change (BankPacket.Paid.rows ws).map (RecordCode.read (fun i : Operands e tag₀ => word e raw (pin e tag₀ i))) = _
  rw [fields]
  rfl

/-- The relocation marks belong to precisely the words of those same stored rows. -/
theorem emitted_marks (raw : Raw e → ℕ) (h : emitted e first raw tag₀ = (state₀).rows) :
    ((rows e first tag₀).flatMap markedCode).map
      (fun z => (z.1,z.2.eval (fun i => word e raw (pin e tag₀ i)))) = (state₀).markedWords := by
  rw [Site.markedWords,← h]
  simp only [emitted,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  exact markedCode_eval r _

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedLayerCircuit.lean
section

/-! # Public source fields of every inherited equality row

Two static successor hook candidates and the retained candidate are available
at known slots. The live hook flag chooses which address to read. The old
source and destination pointer comparison suppresses the second row of a loop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit
open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord eqWord_eval eqWord_size from OAI.Computability.BorderVNP.GeometryFrameEncoding
open scoped Classical

/-- Six numeric operands needed by an inherited equality command. -/
inductive Arg where | work | extent | oldBase | clip | newBase | width
  deriving DecidableEq

instance : Fintype Arg := ⟨{.work,.extent,.oldBase,.clip,.newBase,.width},by intro x; cases x <;> simp⟩

/-- A public row carries its enable bit, the owning site pointer, and six scalar operands. -/
abbrev Column (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Arg × Fin w))

variable {D m old np seeds d w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Pointers to the actual preceding and successor sparse circuit fields. -/
structure Fields (σ : Type*) where
  /-- Presence of an old cable row, including live cables of width zero. -/
  occupied : Fin old → σ
  /-- Static occupancy of the exterior argument directory. -/
  portUsed : Fin np → Bool
  /-- Presence of each sewn successor row. -/
  successor : Fin (edgeCapacity e old seeds) → σ
  /-- Old source, destination and attachment names. -/
  pointer : End old np → Fin d → σ
  /-- Old canonical incidence starts, from the singleton-cell view pass. -/
  oldView : End old np → Fin w → σ
  /-- New canonical incidence starts, from the successor view pass. -/
  newView : End (edgeCapacity e old seeds) np → Fin w → σ
  /-- Actual clipped old starts and spans from the band cutting circuit. -/
  cut : Fin old × Band D → CutCircuit.Result → Fin w → σ
  /-- Current exterior word widths, unchanged by the cut pass. -/
  portWidth : Fin np → Fin w → σ
  /-- Lookup of the owning site's old private work prefix. -/
  work : End old np → Fin w → σ
  /-- Lookup of the owning site's full old extent (work plus old incoming). -/
  extent : End old np → Fin w → σ

/-- Select source or destination of an old endpoint row. -/
def edgeEnd {M n : ℕ} (r : Fin M) (side : Bool) : End M n :=
  .inl (if side then .inl r else .inr r)

/-- The endpoint supplying a public row's pointer and old local address. -/
def endpoint : Row old D np → End old np
  | .inl ((r,_),side) => edgeEnd r side
  | .inr p => .inr p

variable {σ : Type*} [Fintype σ] (F : Fields (old := old) (np := np) (seeds := seeds) (d := d) (w := w) e σ)

private def chosen (r : Fin old) (b : Band D) : Expr σ :=
  .input (F.successor (bandCandidate e seeds 0 r b))

private def distinctEnds (r : Fin old) : Expr σ :=
  .not (eqWord (fun j => .input (F.pointer (.inl (.inl r)) j)) (fun j => .input (F.pointer (.inl (.inr r)) j)))

private def enabled : Row old D np → Expr σ
  | .inr p => .const (F.portUsed p)
  | .inl ((r,_),true) => .input (F.occupied r)
  | .inl ((r,_),false) => .and (.input (F.occupied r)) (distinctEnds e F r)

private def next (r : Fin old) (b : Band D) (side : Bool) (j : Fin w) : Expr σ :=
  mux (chosen e F r b) (.input (F.newView (edgeEnd (bandCandidate e seeds (if side then 0 else 1) r b) true) j))
    (.input (F.newView (edgeEnd (bandCandidate e seeds 2 r b) side) j))

private def operand (row : Row old D np) (j : Fin w) : Arg → Expr σ
  | .work => .input (F.work (endpoint row) j)
  | .extent => .input (F.extent (endpoint row) j)
  | .oldBase => .input (F.oldView (endpoint row) j)
  | .clip => row.elim (fun u => .input (F.cut u.1 .start j)) (fun _ => .const false)
  | .newBase => row.elim (fun u => next e F u.1.1 u.1.2 u.2 j) (fun p => .input (F.newView (.inr p) j))
  | .width => row.elim (fun u => .input (F.cut u.1 .span j)) (fun p => .input (F.portWidth p j))

private def expression : Row old D np × Column d w → Expr σ
  | (r,.inl ()) => enabled e F r
  | (r,.inr (.inl j)) => .input (F.pointer (endpoint r) j)
  | (r,.inr (.inr (a,j))) => operand e F r j a

/-- A single fixed sparse pass supplying the fields of every possible old endpoint/port tie. -/
noncomputable def source : Frame σ (Row old D np × Column d w) := (Frame.initial id).step (expression e F)

/-- Gate bound of the source/retained mux pass, allowing arbitrary endpoint and width word sizes. -/
theorem source_size : (source e F).size ≤ Fintype.card (Row old D np) * (1+d+6*w)*(30*d+16) := by
  have he (r : Fin old) : (distinctEnds e F r).size ≤ 30*d+4 := by
    have h := eqWord_size (fun j => (StatementCircuit.Expr.input (F.pointer (.inl (.inl r)) j)))
      (fun j => (StatementCircuit.Expr.input (F.pointer (.inl (.inr r)) j))) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [distinctEnds,StatementCircuit.Expr.size]
    omega
  have bound (i : Row old D np × Column d w) : (expression e F i).size ≤ 30*d+16 := by
    rcases i with ⟨row,col⟩
    rcases row with ⟨⟨r,b⟩,side⟩ | p
    all_goals rcases col with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals first | cases side <;> cases a | cases side | cases a | skip
    all_goals simp only [expression,enabled,operand,Sum.elim_inl,Sum.elim_inr,next,
      mux,chosen,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := he r; omega)
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expression e F) (30*d+16) bound
  have hA : Fintype.card Arg = 6 := by decide
  simpa [source,Fintype.card_prod,Fintype.card_sum,hA,Nat.add_assoc] using h

/-- The source flag reads old row presence and suppresses precisely the duplicated destination of a loop. -/
theorem source_live (x : σ → Bool) (r : Fin old) (b : Band D) (side : Bool) :
    (source e F).eval x (.inl ((r,b),side),.inl ()) = true ↔ x (F.occupied r) = true ∧
    (side = true ∨ value (x ∘ F.pointer (.inl (.inl r))) ≠ value (x ∘ F.pointer (.inl (.inr r)))) := by
  cases side
  · simp only [source,Frame.step_eval,expression,enabled,distinctEnds,StatementCircuit.Expr.eval,
      Bool.and_eq_true,Bool.not_eq_true',Bool.false_eq_true,false_or]
    have h := eqWord_eval (fun j => StatementCircuit.Expr.input (F.pointer (.inl (.inl r)) j))
      (fun j => StatementCircuit.Expr.input (F.pointer (.inl (.inr r)) j)) ((Frame.initial id).eval x)
    simp only [wordValue,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq] at *
    rw [Bool.eq_false_iff]
    exact and_congr_right' (not_congr h)
  · simp [source,expression,enabled,StatementCircuit.Expr.eval]

/-- Exterior row presence comes directly from the fixed argument layout. -/
theorem source_port_live (x : σ → Bool) (p : Fin np) :
    (source e F).eval x (.inr p,.inl ()) = F.portUsed p := by
  simp [source,expression,enabled,StatementCircuit.Expr.eval]

/-- The stored owner is the actual pointer of this endpoint or argument. -/
theorem source_owner (x : σ → Bool) (r : Row old D np) (j : Fin d) :
    (source e F).eval x (r,.inr (.inl j)) = x (F.pointer (endpoint r) j) := by
  simp [source,expression,StatementCircuit.Expr.eval]

/-- Values selected from the previously computed old and new physical directory columns. -/
def argValue (x : σ → Bool) (row : Row old D np) : Arg → ℕ
  | .work => value (x ∘ F.work (endpoint row))
  | .extent => value (x ∘ F.extent (endpoint row))
  | .oldBase => value (x ∘ F.oldView (endpoint row))
  | .clip => row.elim (fun u => value (x ∘ F.cut u.1 .start)) (fun _ => 0)
  | .newBase => row.elim (fun u =>
      if x (F.successor (bandCandidate e seeds 0 u.1.1 u.1.2)) then
        value (x ∘ F.newView (edgeEnd (bandCandidate e seeds (if u.2 then 0 else 1) u.1.1 u.1.2) true))
      else value (x ∘ F.newView (edgeEnd (bandCandidate e seeds 2 u.1.1 u.1.2) u.2)))
    (fun p => value (x ∘ F.newView (.inr p)))
  | .width => row.elim (fun u => value (x ∘ F.cut u.1 .span)) (fun p => value (x ∘ F.portWidth p))

open private zero_value from OAI.Computability.BorderVNP.ShortenPublicRelative

/-- Each returned field has its prescribed scalar value on every actual assignment. -/
theorem source_value (x : σ → Bool) (row : Row old D np) (a : Arg) :
    value (fun j => (source e F).eval x (row,.inr (.inr (a,j)))) = argValue e F x row a := by
  cases row with
  | inl u =>
    cases hx : x (F.successor (bandCandidate e seeds 0 u.1.1 u.1.2)) <;> cases a <;>
      simp [source,expression,operand,argValue,chosen,next,mux_eval,StatementCircuit.Expr.eval,hx,Function.comp_def]
  | inr p => cases a <;>
      simp [source,expression,operand,argValue,StatementCircuit.Expr.eval,Function.comp_def,zero_value]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedEndpointViews.lean
section

/-! # Site-incidence scans before persistent work widths are known

Singleton-cell scans use only endpoint names and live widths. Their output
therefore computes the new incoming sizes from which the actual stage widths
are subsequently formed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews
open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open private literals eval_literals capacity from OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
open private zero_value from OAI.Computability.BorderVNP.ShortenPublicRelative
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The physical endpoint pins, including zero-width holes. All site staging and
placement columns are ignored by this virtual scan. -/
structure EndpointData (x : σ → Bool) : Prop where
  /-- The named source of a present cable. -/
  src : ∀ z, value (x ∘ F.ptr (.inl (.inl (edgeID z)))) = (F.sites (siteID (N.src z))).val
  /-- The named destination of a present cable. -/
  dst : ∀ z, value (x ∘ F.ptr (.inl (.inr (edgeID z)))) = (F.sites (siteID (N.dst z))).val
  /-- The site to which an exterior port is attached. -/
  attach : ∀ p, value (x ∘ F.ptr (.inr (portID p))) = (F.sites (siteID (N.attach p))).val
  /-- Cable word width. -/
  edge : ∀ z, value (x ∘ F.edgeWidth (edgeID z)) = N.width z
  /-- Exterior argument width. -/
  port : ∀ p, value (x ∘ F.portWidth (portID p)) = bits p
  /-- Unoccupied old cable slots contribute no lanes. -/
  edgeHole : ∀ i, i ∉ Set.range edgeID → value (x ∘ F.edgeWidth i) = 0
  /-- Unoccupied exterior port slots contribute no lanes. -/
  portHole : ∀ i, i ∉ Set.range portID → value (x ∘ F.portWidth i) = 0

omit [Fintype σ] in
/-- A complete physical directory supplies every field consumed by the virtual scan. -/
theorem EndpointData.of_rep {cell : N.Site → Fin C} {aux : N.Site → ℕ} {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) : EndpointData N F siteID edgeID portID x :=
  ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

variable {x : σ → Bool} (h : EndpointData N F siteID edgeID portID x)

include h in
private theorem virtual_rep : Represents N siteID (fun _ => 0) siteID edgeID portID (fields F) (literals.eval x) := by
  constructor
  · intro v
    simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using value_encode (F.sites (siteID v))
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.src e
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.dst e
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.attach p
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edge e
  · intro _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.port p
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edgeHole i hi
  · intro i _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.portHole i hi

variable [Fintype P] (fit : ∀ v, incoming N v < 2^w)
include h fit

/-- Read the exact beginning of any incident word, selecting the source for a loop. -/
theorem incident_value (v : N.Site) (z : Incident N v) :
    value (fun j => (Views.frame F).eval x (.inl (Layer.edgeEnd (edgeID z.val) (decide (N.src z.val = v))),j)) =
    wireStart N edgeID portID v z := by
  obtain ⟨z,hz⟩ := z
  have hv := virtual_rep N F siteID edgeID portID h
  by_cases hs : N.src z = v
  · subst v
    simp only [decide_true,Layer.edgeEnd,ite_true,Views.frame,Frame.subst_eval]
    exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F) hv
      (capacity N siteID fit) z).trans (wire_relabel N siteID edgeID portID _ _)
  · have hd := hz.resolve_left hs
    subst v
    simp only [hs,decide_false,Layer.edgeEnd,Views.frame,Frame.subst_eval]
    exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F) hv
      (capacity N siteID fit) z).trans (wire_relabel N siteID edgeID portID _ _)

/-- Every exterior port can be read directly from the endpoint directory. -/
theorem attached_value (v : N.Site) (p : Attached N v) :
    value (fun j => (Views.frame F).eval x (.inl (.inr (portID p.val)),j)) = portStart N edgeID portID v p := by
  obtain ⟨p,rfl⟩ := p
  simp only [Views.frame,Frame.subst_eval]
  exact (CellAddressViews.port_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) p).trans (port_relabel N siteID edgeID portID _ _)

/-- The exact incoming width is available before any per-site auxiliary width has been installed. -/
theorem input_size (v : N.Site) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,siteID v)),j)) = incoming N v := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) (siteID v) 2
  simpa [Views.frame,incoming,siteSize,guessed_relabel,supplied_relabel] using hv

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnTileColumnReads.lean
section

/-! # Both physical endpoints of a sewn cable in the virtual singleton-site address scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews ParseBatchSort VPVNP.VerifierNetwork

open private capacity from OAI.Computability.BorderVNP.PackedSewnFragmentPairSize

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) {x : σ → Bool}
variable (h : EndpointData N F siteID edgeID portID x) (fit : ∀ v, incoming N v < 2^w)

include h fit in
/-- The source column of the endpoint-only frame gives the exact site-local wire start. -/
theorem source_from_endpoints (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (Layer.edgeEnd (edgeID e) true),j)) =
      wireStart N edgeID portID (N.src e) ⟨e,Or.inl rfl⟩ := by
  change value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) = _
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) e).trans (wire_relabel N siteID edgeID portID _ _)

include h fit in
/-- The destination column also reads the shared input on a self-loop. -/
theorem dest_from_endpoints (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (Layer.edgeEnd (edgeID e) false),j)) =
      wireStart N edgeID portID (N.dst e) ⟨e,Or.inr rfl⟩ := by
  change value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) = _
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) e).trans (wire_relabel N siteID edgeID portID _ _)

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end
