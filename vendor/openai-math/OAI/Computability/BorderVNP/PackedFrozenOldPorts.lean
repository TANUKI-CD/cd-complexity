-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.CoverLorentzSiteLoad
import OAI.Computability.BorderVNP.PackedHistogram
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedHistoryRectangleRange
import OAI.Computability.BorderVNP.BranchChart
import OAI.Computability.BorderVNP.PackedSubdivisionGateRows
import OAI.Computability.BorderVNP.PackedInheritedWorkPortPath

-- OAI/Computability/BorderVNP/PackedInheritedProfileLocal.lean
section

/-! # Intrinsic locality of born origin and terminal sites

The full public records at a new profile site use only its finite work and
input area. They produce an empty observation list on acceptance, since these
sites have no paid factors. This establishes the locality invariant needed to
carry these blocks through subsequent interval layers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit BankPacket CellSparse
open scoped Classical

/-- A site with an empty private box directory returns only its record validity bit. -/
theorem observe_empty_boxes (s : Site) (empty : s.boxes = []) (f : ℕ → Bool) :
    s.observe f = if ∀ r ∈ s.rows,r.Valid [] f then some [] else none := by
  have ho : s.directory.occurrences = [] := by
    simp only [Site.directory,Directory.occurrences,empty]
    apply List.flatMap_eq_nil_iff.mpr
    intro r _
    cases r <;> simp
  have hobs : s.directory.observations f = some [] := by simp [Directory.observations,ho]
  simp [Site.observe,empty,hobs]

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (a : S)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "raw₀" => raw e p bin perm positive first q a siteID edgeID portID
local notation3 "orig₀" => originSite e p bin perm positive first q a siteID edgeID portID

/-- The origin's single block remains a local site program on arbitrary bank functions. -/
theorem origin_local : (orig₀).Local := by
  intro f g h
  let x := originWords e raw₀
  have hx : localHeader x = headerWord m (fun i => i.elim j₀ (q a).val) := rfl
  have ho : x none = 0 := profile_start e p bin perm positive first q a siteID (.inl ())
  have hr := origin_congr m j₀ (q a).val x hx [] f g first
    (fun k => by rw [ho,zero_add]; exact h _ (k.isLt.trans_le (Nat.le_add_right (orig₀).work _)))
    (fun t i k => h _ (origin_room e p bin perm positive first q a siteID edgeID portID t i k))
  have ht : (∀ r ∈ (orig₀).rows,r.Valid [] f) ↔ ∀ r ∈ (orig₀).rows,r.Valid [] g := by
    simp only [Site.rows,originSite,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    exact hr
  rw [observe_empty_boxes _ rfl,observe_empty_boxes _ rfl]
  by_cases hv : ∀ r ∈ (orig₀).rows,r.Valid [] f
  · rw [ite_eq_left hv,ite_eq_left (ht.mp hv)]
  · rw [ite_eq_right hv,ite_eq_right (mt ht.mpr hv)]

variable (binName : S → ℕ)
local notation3 "term₀" => terminalSite e p bin perm positive first q a siteID edgeID portID binName

/-- A new terminal's header, feeders, padding, and all incoming clipped hooks
use only the finite intrinsic bank, for arbitrary choices of its staged input. -/
theorem terminal_local (t : Fin D × Bool) : (term₀ t).Local := by
  intro f g h
  let x := terminalWords e raw₀ t
  have hx : localHeader x = headerWord m (fun i => i.elim j₀ (q a).val) := rfl
  have ho : x none = 0 := profile_start e p bin perm positive first q a siteID (.inr t)
  have hr := terminal_congr m j₀ (q a).val x hx [] f g (profileCounts_total e _ q a)
    (fun k => by rw [ho,zero_add]; exact h _ (k.isLt.trans_le (Nat.le_add_right (term₀ t).work _)))
    (fun i k => h _ (terminal_spoke_room e p bin perm positive first q a siteID edgeID portID binName t i k))
    (fun u i k => h _ (terminal_feeder_room e p bin perm positive first q a siteID edgeID portID binName t u i k))
  have hh : (∀ r ∈ hookRows e p bin perm positive first q a siteID edgeID portID binName t,r.Valid [] f) ↔
      ∀ r ∈ hookRows e p bin perm positive first q a siteID edgeID portID binName t,r.Valid [] g := by
    simp only [hookRows,List.forall_mem_map]
    apply forall_congr'; intro z
    apply imp_congr_right; intro _
    exact hook_local e p bin perm positive first q a siteID edgeID portID binName t z f g h
  have ht : (∀ r ∈ (term₀ t).rows,r.Valid [] f) ↔ ∀ r ∈ (term₀ t).rows,r.Valid [] g := by
    simp only [Site.rows,terminalSite,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.forall_mem_append]
    exact and_congr hr hh
  rw [observe_empty_boxes _ rfl,observe_empty_boxes _ rfl]
  by_cases hv : ∀ r ∈ (term₀ t).rows,r.Valid [] f
  · rw [ite_eq_left hv,ite_eq_left (ht.mp hv)]
  · rw [ite_eq_right hv,ite_eq_right (mt ht.mpr hv)]

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionRelay.lean
section

/-! # Intrinsic private program of an inserted subdivision relay

An interior site reads only the two physical words on its predecessor and successor
hops. Its sole sparse record equates their lanes at the intrinsic incidence addresses.
A successful relay has one work assignment and contributes the empty observation list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse
open scoped Classical
open private bits_right from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (routes : N.WireRoutes)
local notation "G" => N.subdivide routes
variable (edgeID : (N.subdivide routes).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (j : (e : N.Edge) × Fin (routes.interior e))

/-- Incoming hop at an interior subdivision site. -/
def leftHop : Incident G (.inr j) := ⟨⟨j.1,j.2.castSucc⟩,.inr (by simp [Network.subdivide])⟩

/-- Outgoing hop at the same subdivision site. -/
def rightHop : Incident G (.inr j) := ⟨⟨j.1,j.2.succ⟩,.inl (by simp [Network.subdivide])⟩

private noncomputable def first := wireStart G edgeID portID (.inr j) (leftHop N routes j)
private noncomputable def second := wireStart G edgeID portID (.inr j) (rightHop N routes j)

/-- Single compressed equality row for all bits of both adjacent hop words. -/
noncomputable def relayRecord : Record :=
  .equal 1 (N.width j.1) ⟨first N routes edgeID portID j,0,1⟩ ⟨second N routes edgeID portID j,0,1⟩

/-- Relay at birth, with no work or opaque tables and one compressed equality command. -/
noncomputable def relaySite : Site :=
  ⟨0,incoming G (.inr j),[],[[relayRecord N routes edgeID portID j]]⟩

/-- Complete intrinsic lineage of a subdivision relay, prior to any further retention. -/
noncomputable def relayLineage : Site.Lineage (incoming G (.inr j)) :=
  Site.Lineage.start (relaySite N routes edgeID portID j) rfl

/-- One public row, zero private boxes, and zero work slots per inserted site. -/
theorem relay_counts :
    (relayLineage N routes edgeID portID j).program.rows.length = 1 ∧
    (relayLineage N routes edgeID portID j).program.boxes.length = 0 ∧
    (relayLineage N routes edgeID portID j).program.work = 0 := by exact ⟨rfl,rfl,rfl⟩

/-- The finite scalar bank passes exactly when the two addressed hop words agree. -/
theorem relay_valid (bank : ℕ → Bool) :
    (relayRecord N routes edgeID portID j).Valid [] bank ↔
      ∀ k : Fin (N.width j.1),
        bank (wireStart G edgeID portID (.inr j) (leftHop N routes j)+k.val) =
        bank (wireStart G edgeID portID (.inr j) (rightHop N routes j)+k.val) := by
  simp only [relayRecord,Record.Valid,equalValid,Port.atBit,mul_zero,add_zero,mul_one,first,second]
  exact ⟨fun h k => h 0 (by decide) k.val k.isLt,fun h _ _ k hk => h ⟨k,hk⟩⟩

/-- A successful equality check contributes the empty observation. -/
theorem relay_observe (bank : ℕ → Bool) :
    (relaySite N routes edgeID portID j).observe bank =
      if (relayRecord N routes edgeID portID j).Valid [] bank then some [] else none := by
  rw [InheritedProfile.observe_empty_boxes _ rfl]
  simp [relaySite,Site.rows]

/-- Every accessed lane lies inside the intrinsic relay bank. -/
theorem relay_local : (relaySite N routes edgeID portID j).Local := by
  intro f g agree
  have hf := wireEnd_le G edgeID portID (.inr j) (leftHop N routes j)
  have hs := wireEnd_le G edgeID portID (.inr j) (rightHop N routes j)
  change first N routes edgeID portID j + N.width j.1 ≤ incoming G (.inr j) at hf
  change second N routes edgeID portID j + N.width j.1 ≤ incoming G (.inr j) at hs
  have eqn : (relayRecord N routes edgeID portID j).Valid [] f ↔ (relayRecord N routes edgeID portID j).Valid [] g := by
    rw [relay_valid,relay_valid]
    apply forall_congr'
    intro k
    have a : f (first N routes edgeID portID j+k.val) = g (first N routes edgeID portID j+k.val) := by
      apply agree; change _ < 0+incoming G (.inr j); have := k.isLt; omega
    have b : f (second N routes edgeID portID j+k.val) = g (second N routes edgeID portID j+k.val) := by
      apply agree; change _ < 0+incoming G (.inr j); have := k.isLt; omega
    exact (congrArg₂ (·=·) a b).to_iff
  rw [relay_observe,relay_observe,propext eqn]

variable (z : ∀ h : Incident (N.subdivide routes) (.inr j), Fin ((N.subdivide routes).width h.val) → Bool)
variable (x : ∀ p : Attached (N.subdivide routes) (.inr j), Fin (bits p.val) → Bool)

/-- Intrinsic word validity coincides with the old tensor's exact physical equality
factor, with all zero-width cases included. -/
theorem relay_valid_inputs (work : Fin 0 → Bool) :
    (relayRecord N routes edgeID portID j).Valid []
        (Inherited.bits work (inputWords G edgeID portID (.inr j) z x)) ↔
      z (leftHop N routes j) = z (rightHop N routes j) := by
  let input := inputWords G edgeID portID (.inr j) z x
  have reads (h : Incident G (.inr j)) (k : Fin ((N.subdivide routes).width h.val)) :
      Inherited.bits work input (wireStart G edgeID portID (.inr j) h+k.val) = z h k := by
    let ord := sourceOrder G edgeID portID (.inr j) (.inl ⟨h,k⟩)
    rw [←wireOrdinal G edgeID portID (.inr j) h k]
    have a : Inherited.bits work input ord.val = input ord := by simpa only [zero_add] using bits_right work input ord
    exact a.trans (inputWords_wire G edgeID portID (.inr j) z x h k)
  rw [relay_valid]
  constructor
  · intro good
    funext k
    exact (reads (leftHop N routes j) k).symm.trans ((good k).trans (reads (rightHop N routes j) k))
  · intro same k
    exact (reads (leftHop N routes j) k).trans ((congrFun same k).trans (reads (rightHop N routes j) k).symm)

/-- Each successful observation fiber is inhabited precisely for the empty sequence
on equal physical hops. Its work type has exactly one element. -/
theorem relay_fiber_nonempty (obs : List (Bool × Option ℕ)) :
    Nonempty ((relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs) ↔
      z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = [] := by
  constructor
  · rintro ⟨g⟩
    have hg := g.property
    rw [relay_observe] at hg
    split at hg
    · exact ⟨(relay_valid_inputs N routes edgeID portID j z x g.val).mp (by assumption),(Option.some.inj hg).symm⟩
    · contradiction
  · rintro ⟨he,rfl⟩
    refine ⟨⟨fun i => Fin.elim0 i,?_⟩⟩
    rw [relay_observe]
    apply ite_eq_left
    exact (relay_valid_inputs N routes edgeID portID j z x _).mpr he

/-- The native relay table equals the physical subdivision table, for arbitrary
original entries and any weight assigning one to the empty observation. -/
theorem relay_models {R : Type*} [AddCommMonoid R] [One R] (weight : List (Bool × Option ℕ) → R)
    (one : weight [] = 1) (table : N.Tables R) :
    (relaySite N routes edgeID portID j).Models G edgeID portID (.inr j) rfl weight
      (N.subdivideTables routes table) := by
  intro a p
  let input := inputWords G edgeID portID (.inr j) a p
  have term (g : Fin 0 → Bool) : ((relaySite N routes edgeID portID j).observe (Inherited.bits g input)).elim 0 weight =
      if a (leftHop N routes j) = a (rightHop N routes j) then (1 : R) else 0 := by
    rw [relay_observe]
    change (if (relayRecord N routes edgeID portID j).Valid [] (Inherited.bits g (inputWords G edgeID portID (.inr j) a p))
        then some [] else none).elim 0 weight = _
    rw [propext (relay_valid_inputs N routes edgeID portID j a p g)]
    split <;> simp [one]
  change (∑ g : Fin 0 → Bool, ((relaySite N routes edgeID portID j).observe (Inherited.bits g input)).elim 0 weight) = _
  rw [Fintype.sum_unique]
  exact term _

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionRelayCounts.lean
section

/-! # Exact input and fiber cardinalities of an interior relay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (routes : N.WireRoutes)
local notation "G" => N.subdivide routes
variable (edgeID : (N.subdivide routes).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (j : (e : N.Edge) × Fin (routes.interior e))

omit [Fintype P] in
private theorem from_relay (e : N.Edge) (t : Fin (routes.interior e+1)) :
    (N.subdivide routes).src ⟨e,t⟩ = .inr j → (⟨e,t⟩ : (N.subdivide routes).Edge) = (rightHop N routes j).val := by
  induction t using Fin.cases with
  | zero => intro h; cases h
  | succ u =>
    intro h
    have eq : (⟨e,u⟩ : (e : N.Edge) × Fin (routes.interior e)) = j := Sum.inr.inj (by
      simpa only [Network.subdivide,Fin.cases_succ] using h)
    subst j
    rfl

omit [Fintype P] in
private theorem to_relay (e : N.Edge) (t : Fin (routes.interior e+1)) :
    (N.subdivide routes).dst ⟨e,t⟩ = .inr j → (⟨e,t⟩ : (N.subdivide routes).Edge) = (leftHop N routes j).val := by
  induction t using Fin.lastCases with
  | last => intro h; simp [Network.subdivide] at h
  | cast u =>
    intro h
    have eq : (⟨e,u⟩ : (e : N.Edge) × Fin (routes.interior e)) = j := Sum.inr.inj (by
      simpa only [Network.subdivide,Fin.lastCases_castSucc] using h)
    subst j
    rfl

omit [Fintype P] in
private theorem incident (h : Incident G (.inr j)) :
    h = leftHop N routes j ∨ h = rightHop N routes j := by
  rcases h.property with hs | hd
  · exact .inr (Subtype.ext (from_relay N routes j h.val.1 h.val.2 hs))
  · exact .inl (Subtype.ext (to_relay N routes j h.val.1 h.val.2 hd))

omit [Fintype P] in
private theorem apart : leftHop N routes j ≠ rightHop N routes j := by
  intro same
  have h := congrArg (fun c : Incident G (.inr j) => c.val.2.val) same
  change j.2.val = j.2.val+1 at h
  omega

private def inputLane (h : Fin (N.width j.1) ⊕ Fin (N.width j.1)) : InputLane G (.inr j) :=
  h.elim (fun k => .inl ⟨leftHop N routes j,k⟩) (fun k => .inl ⟨rightHop N routes j,k⟩)

/-- An interior relay has exactly two incident width-w words and no attached ports,
even if the original routed edge is a self-loop. -/
theorem relay_incoming : incoming G (.inr j) = 2*N.width j.1 := by
  classical
  have bij : Function.Bijective (inputLane N routes j) := by
    constructor
    · rintro (a|a) (b|b) h
      · apply congrArg Sum.inl
        exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
      · exact (apart N routes j (Sigma.mk.inj (Sum.inl.inj h)).1).elim
      · exact (apart N routes j (Sigma.mk.inj (Sum.inl.inj h)).1.symm).elim
      · apply congrArg Sum.inr
        exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
    · rintro (⟨h,k⟩ | ⟨p,k⟩)
      · rcases incident N routes j h with rfl | rfl
        · exact ⟨.inl k,rfl⟩
        · exact ⟨.inr k,rfl⟩
      · cases p.property
  have card := Fintype.card_congr ((Equiv.ofBijective _ bij).trans (sourceOrder G (Fintype.equivFin _).toEmbedding (Fintype.equivFin _).toEmbedding (.inr j)))
  simp only [Fintype.card_sum,Fintype.card_fin] at card
  omega

/-- Count the work assignments in every fiber: one exactly for equal words and the
empty observation list, zero otherwise. -/
theorem relay_fiber_card (z : ∀ h : Incident G (.inr j), Fin ((N.subdivide routes).width h.val) → Bool)
    (x : ∀ p : Attached G (.inr j), Fin (bits p.val) → Bool) (obs : List (Bool × Option ℕ)) :
    Nat.card ((relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs) =
      if z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = [] then 1 else 0 := by
  let S := (relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs
  have sub : Subsingleton S := by
    change Subsingleton {g : Fin 0 → Bool // _}
    infer_instance
  by_cases h : z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = []
  · rw [ite_eq_left h]
    let _ : Nonempty S := (relay_fiber_nonempty N routes edgeID portID j z x obs).mpr h
    change Nat.card S = 1
    exact Nat.card_of_subsingleton (Classical.choice (inferInstance : Nonempty S))
  · rw [ite_eq_right h]
    let _ : IsEmpty S := not_nonempty_iff.mp (fun e => h ((relay_fiber_nonempty N routes edgeID portID j z x obs).mp e))
    change Nat.card S = 0
    exact Nat.card_of_isEmpty

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionPrivatePrograms.lean
section

/-! # Installing every physical private program of an equality-subdivided pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Carry the earlier birth program and its complete observation fibers across the
actual first-hop, last-hop and exterior-port copies at this site. -/
noncomputable def originalLineage (prior : Site.Lineage (incoming N v)) :
    Site.Lineage (incoming (N.subdivide route) (.inl v)) :=
  ⟨prior.birth,originalProgram N route v oldID newID portID prior.program,
    originalRetention N route v oldID newID portID prior.retention prior.size,rfl⟩

/-- The subdivided pack installs the original endpoint programs at retained sites
and the one-row equality program at every actual intermediate hop. -/
noncomputable def subdividePrivatePrograms (prior : Site.Programs N) : Site.Programs (N.subdivide route)
  | .inl v => originalLineage N route v oldID newID portID (prior v)
  | .inr j => relayLineage N route newID portID j

/-- Every retained original site still points to its own original birth program. -/
theorem subdivide_birth (prior : Site.Programs N) :
    (subdividePrivatePrograms N route oldID newID portID prior (.inl v)).birth = (prior v).birth := rfl

/-- Both the inherited birth program and each new equality relay are local. -/
theorem subdivide_birth_local (prior : Site.Programs N) (locality : ∀ v, (prior v).birth.Local)
    (z : (N.subdivide route).Site) :
    (subdividePrivatePrograms N route oldID newID portID prior z).birth.Local := by
  rcases z with v | j
  · exact locality v
  · exact relay_local N route newID portID j

/-- Every new program models exactly its site in the genuine subdivided network,
including the signed and tagged observations of each retained prior program. -/
theorem subdivide_models {R : Type*} [AddCommMonoid R] [One R] (t : N.Tables R)
    (weight : List (Bool × Option ℕ) → R) (unit : weight [] = 1) (prior : Site.Programs N)
    (locality : ∀ v, (prior v).birth.Local)
    (models : ∀ v, (prior v).program.Models N oldID portID v (prior v).size weight t)
    (z : (N.subdivide route).Site) :
    let next := subdividePrivatePrograms N route oldID newID portID prior z
    next.program.Models (N.subdivide route) newID portID z next.size weight (N.subdivideTables route t) := by
  rcases z with v | j
  · exact original_models N route v oldID newID portID t (prior v).program (prior v).size
      ((prior v).retention.locality (locality v)) weight (models v)
  · exact relay_models N route newID portID j weight unit t

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionCharges.lean
section

/-! # Regional load of the actual private programs installed by subdivision

The geometric subdivision count reserves the prior program at every retained site
and one empty box at every relay. This bound also pays for the public equality rows
and the private work tapes used to implement these boxes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening InheritedBank CellAddresses
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

set_option maxRecDepth 4096 in
/-- One serialized equality, its guard, and the two packet count prefixes. The
relay has neither private choices nor factor visits in its intrinsic program. -/
theorem relay_charges (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).staticNodes = 1036 ∧
    (relaySite N routes newID portID j).expandedLoad = 0 := ⟨rfl,rfl⟩

private theorem input_rows (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    Fintype.card (Incident N v) + Fintype.card (Attached N v) ≤
      localRecords N ex prior payload (fun u => u = v) := by
  let equiv : Incident N v ≃ {c : N.Edge // True ∧ (N.src c = v ∨ N.dst c = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  rw [Fintype.card_congr equiv]
  have h := tieRows_le N ex prior payload (fun _ => True) v
  unfold tieRows at h
  convert! h using 1
  congr! 2

/-- The raw physical subdivision charge at an old site equals that of the
original site, counting both endpoint records of a loop. -/
theorem raw_records_original (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) (fun u => u = .inl v) =
      localRecords N ex prior payload (fun u => u = v) := by
  let test : (G).Site → Prop := Sum.elim (fun u => u = v) (fun _ => False)
  have eq : test = fun u => u = .inl v := by
    funext u
    apply propext
    rcases u with u | j
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact ⟨False.elim,fun h => by cases h⟩
  rw [←eq]
  simpa [test] using subdivision_records_eq N routes ex prior payload test

/-- Uniform charge on any tile region of the actual installed endpoint and relay
programs. The constant covers the equality packet and guard and, in expanded
mode, the forced old incidence suffix. -/
theorem privatePrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.staticNodes ≤ prior v ∧ (old v).program.expandedLoad ≤ payload v)
    (ex : Bool) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.staticNodes) (fun v => (next v).program.expandedLoad) test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test := by
  intro next
  let hist : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let data : (G).Site → ℕ := Sum.elim payload (fun _ => 0)
  let pub := fun v => (next v).program.staticNodes
  let work := fun v => (next v).program.expandedLoad
  apply localRecords_of_singletons G ex hist data pub work
  intro v
  let M := localRecords G ex hist data (fun u => u = v)
  have hM : 1 ≤ M := one_le_siteRecords G ex hist data v
  have hx := exchange_site_records G ex hist data pub work v
  change _ + boxCost ex (hist v) (data v) = M + boxCost ex (pub v) (work v) at hx
  change _ ≤ 1040 * M
  rcases v with v | j
  · have hc := original_program_charges N routes v oldID newID portID (old v).program
    have hs : pub (.inl v) ≤ prior v + 1034 * (Fintype.card (Incident N v) + Fintype.card (Attached N v)) :=
      hc.1.trans (Nat.add_le_add_right (cap v).1 _)
    have he : work (.inl v) ≤ payload v + incoming N v := by
      change (originalProgram N routes v oldID newID portID (old v).program).expandedLoad ≤ _
      rw [hc.2, (old v).size]
      exact Nat.add_le_add_right (cap v).2 _
    have hm := raw_records_original N routes ex prior payload v
    change M = _ at hm
    have hr := (input_rows N ex prior payload v).trans hm.symm.le
    cases ex with
    | false =>
      change _ + (prior v + 1) = M + (pub (.inl v) + 1) at hx
      omega
    | true =>
      have hin : incoming N v ≤ M := (wireCapacity_le N id v prior payload).trans hm.symm.le
      change _ + (prior v + (1 + payload v)) = M + (pub (.inl v) + (1 + work (.inl v))) at hx
      omega
  · have hs : pub (.inr j) = 1036 := (relay_charges N routes newID portID j).1
    have he : work (.inr j) = 0 := (relay_charges N routes newID portID j).2
    cases ex with
    | false =>
      change _ + 1 = M + (pub (.inr j) + 1) at hx
      omega
    | true =>
      change _ + 1 = M + (pub (.inr j) + (1 + work (.inr j))) at hx
      omega

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPublicSubdivision.lean
section

/-! # Public records on a realized wire subdivision

Each retained program appends the equalities for its nonempty input words.
Each inserted relay contributes its own equality packet. The public tile
estimate counts these records through the placement of the physical leaf.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening Epoch.Round InheritedBank
open scoped Classical


variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

/-- Charge the serialized public part of each installed lineage to its own site. -/
def publicProgramData {Q : Type} [Fintype Q] {widths : Q → ℕ} {layout : Network D Q widths}
    (programs : Site.Programs layout) : RecordData layout :=
  ⟨fun v => (programs v).program.publicNodes,fun v => (programs v).program.expandedLoad⟩

/-- Public charge of the new whole-word endpoint rows, in the order used by the installed program. -/
theorem original_publicNodes (v : N.Site) (s : Site) :
    (originalProgram N routes v oldID newID portID s).publicNodes =
      s.publicNodes + 1034 * (cuts N routes v oldID newID portID).length :=
  s.publicNodes_retain ..

/-- Public word fields and guard nodes of the relay's single compressed equality. -/
theorem relay_publicNodes (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).publicNodes = 1035 := by
  simp [Site.publicNodes, relaySite, Site.rows, relayRecord, CellSparse.Packet.fieldList,
    CellSparse.Packet.record, CellSparse.Packet.port, CellSparse.Directory.recordNodes, CellSparse.Record.guardMassBound]

private theorem programs_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ payload v) (nextPayload : (G).Site → ℕ)
    (used : ex = true → ∀ v, nextPayload v ≤
      (subdividePrivatePrograms N routes oldID newID portID old v).program.expandedLoad) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.publicNodes) nextPayload test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test := by
  intro next
  let hist : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let data : (G).Site → ℕ := Sum.elim payload (fun _ => 0)
  let pub := fun v => (next v).program.publicNodes
  apply localRecords_of_singletons G ex hist data pub nextPayload
  intro z
  let M := localRecords G ex hist data (fun u => u = z)
  have exchange := exchange_site_records G ex hist data pub nextPayload z
  change _ + boxCost ex (hist z) (data z) = M + boxCost ex (pub z) (nextPayload z) at exchange
  change _ ≤ 1040 * M
  cases z with
  | inl v =>
    have raw := raw_records_original N routes ex prior payload v
    change M = _ at raw
    have rows := (cuts_count N routes v oldID newID portID).trans
      ((input_rows N ex prior payload v).trans raw.symm.le)
    have cost : pub (.inl v) ≤ prior v + 1034*M :=
      (original_publicNodes N routes oldID newID portID v (old v).program).le.trans
        (Nat.add_le_add (cap v) (Nat.mul_le_mul_left _ rows))
    cases ex with
    | false =>
      change _ + (prior v + 1) = M + (pub (.inl v) + 1) at exchange
      omega
    | true =>
      have size := (original_program_charges N routes v oldID newID portID (old v).program).2
      rw [(old v).size] at size
      have extra : nextPayload (.inl v) ≤ (old v).program.expandedLoad + incoming N v :=
        (used rfl (.inl v)).trans size.le
      have inc : incoming N v ≤ M := (CellAddresses.wireCapacity_le N id v prior payload).trans raw.symm.le
      have paid := work rfl v
      change _ + (prior v + (1 + payload v)) = M + (pub (.inl v) + (1 + nextPayload (.inl v))) at exchange
      omega
  | inr j =>
    have unit : 1 ≤ M := one_le_siteRecords G ex hist data (.inr j)
    have cost : pub (.inr j) = 1035 := relay_publicNodes N routes newID portID j
    cases ex with
    | false =>
      change _ + 1 = M + (pub (.inr j) + 1) at exchange
      omega
    | true =>
      have extra : nextPayload (.inr j) ≤ 0 := (used rfl (.inr j)).trans (relay_charges N routes newID portID j).2.le
      change _ + 1 = M + (pub (.inr j) + (1 + nextPayload (.inr j))) at exchange
      omega

/-- A regional public bound on the actual installed programs, assuming a public bound
on the earlier programs. The same estimate applies for every choice of private tables. -/
theorem publicPrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (nextPayload : (G).Site → ℕ) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G false (fun v => (next v).program.publicNodes) nextPayload test ≤
      1040 * localRecords G false (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test :=
  programs_load_le N routes oldID newID portID old prior payload cap false (by simp) nextPayload (by simp) test

/-- Both record modes on the actual subdivision charge the old descriptors. Expanded
records additionally charge the staged incidence suffix and the old private visits. -/
theorem bankPrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ payload v) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.publicNodes) (fun v => (next v).program.expandedLoad) test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test :=
  programs_load_le N routes oldID newID portID old prior payload cap ex work _ (fun _ _ => le_rfl) test

end Packing.Inherited.Subdivision

namespace Epoch.Round.InitialSites

open Cover Crossing Shortening Packing.Inherited Packing.Inherited.Subdivision
open scoped Classical

variable {D d m n np : ℕ} {P I : Type} [Fintype P] [Fintype I] {R : Type*} [CommSemiring R]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {p : PlacedPack D P bits R I d} (s : InitialSites p L hδ)
    (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Install the actual old and relay programs at the sites of the realized physical leaf. -/
noncomputable def installedPublicPrograms (old : Site.Programs s.pack.layout) : Site.Programs p.pack.layout :=
  cast (congrArg (fun q : PlacedPack D P bits R I d => Site.Programs q.pack.layout) s.realizes.symm)
    (subdividePrivatePrograms s.pack.layout (s.routes.routes δ) oldID newID portID old)

/-- Both local record modes count the actual installed public words. Expanded mode also
accounts for the forced old incidence suffix at each retained site. -/
theorem installedBankPrograms_within (old : Site.Programs s.pack.layout) (data : RecordData s.pack.layout)
    (cap : ∀ v, (old v).program.publicNodes ≤ data.prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ data.payload v) (M : ℕ)
    (hm : ∀ t, localRecords s.pack.layout ex data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (publicProgramData (s.installedPublicPrograms oldID newID portID old)) ex
      (1040*((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M))) := by
  rcases s with ⟨input,r,rfl⟩
  intro tile
  have region := bankPrograms_load_le input.layout (r.routes δ) oldID newID portID old data.prior data.payload cap ex work
    (fun v => productAddress d (r.physical δ v) = tile)
  have raw := (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex M hm tile
  change 1 + localRecords (input.layout.subdivide (r.routes δ)) ex _ _ _ ≤ _ at raw ⊢
  have scale (k : ℕ) : 1040 + 1040*k = 1040*(1+k) := by omega
  exact (Nat.add_le_add (by decide : 1 ≤ 1040) region).trans
    ((scale _).le.trans (Nat.mul_le_mul_left 1040 raw))

/-- Each tile of the realized leaf satisfies the subdivision multiplier for its installed
public words, including every new endpoint tie and every relay equality. -/
theorem installedPublicPrograms_within (old : Site.Programs s.pack.layout) (data : RecordData s.pack.layout)
    (cap : ∀ v, (old v).program.publicNodes ≤ data.prior v) (M : ℕ)
    (hm : ∀ t, localRecords s.pack.layout false data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (publicProgramData (s.installedPublicPrograms oldID newID portID old)) false
      (1040*((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M))) :=
  s.installedBankPrograms_within oldID newID portID old data cap false (by simp) M hm

/-- A cap at the input's certified route depth transfers across the exact pack and route
identifications and bounds the programs installed on the realized leaf. -/
theorem installedPublicPrograms_reindex_within {a : ℕ} {input : Pack D P bits R} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : Site.Programs input.layout) (data : RecordData input.layout)
    (cap : ∀ v, (old v).program.publicNodes ≤ data.prior v) (M : ℕ)
    (hm : ∀ t, localRecords input.layout false data.prior data.payload
      (fun v => reduceMove a (route.origin v) = t) ≤ M) :
    let source := cast (congrArg (fun q : Pack D P bits R => Site.Programs q.layout) hp.symm) old
    RecordsWithin p (publicProgramData (s.installedPublicPrograms oldID newID portID source)) false
      (1040*((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M))) := by
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  exact s.installedPublicPrograms_within oldID newID portID old data cap M hm

end Epoch.Round.InitialSites

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionBoxRoster.lean
section

/-! # Box descriptors at reserved initial subdivision rows

Every original site keeps the same row number and stored box list. The
extra relay rectangle contributes empty box lists at both occupied and
vacant hop slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing Shortening.PublicCapacity CellSparse
open scoped Classical

/-- Extend the static padded site array to the new relay rectangle. -/
def subdivided {s : Shape} {α : Type*} (extra : ℕ) (known : Fin s.sites → List α)
    (i : Fin (s.subdivide extra).sites) :=
  if h : i.val < s.sites then known ⟨i.val,h⟩ else []

variable {D np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {s : Shape} (rows : Rows s N) (route : N.WireRoutes) (extra : ℕ) (fits : ∀ e, route.interior e ≤ extra)
    (ports : P ↪ Fin np) (prior : Site.Programs N) (known : Fin s.sites → List (List Factor))

/-- The genuine initial private program bank realizes the fixed extended roster. -/
theorem subdividePrivatePrograms_roster (old : Realizes rows.site (fun v => (prior v).program.boxes) known) :
    let dir := rows.subdivide route extra fits
    let prog := Subdivision.subdividePrivatePrograms N route rows.edge dir.edge ports prior
    Realizes dir.site (fun v => (prog v).program.boxes) (subdivided extra known) := by
  intro dir prog
  constructor
  · rintro (v|⟨e,j⟩)
    · have id : (dir.site (.inl v)).val = (rows.site v).val := rfl
      rw [subdivided,dite_eq_left (id.trans_lt (rows.site v).isLt)]
      exact old.live v
    · have large : ¬(dir.site (.inr ⟨e,j⟩)).val < s.sites := by
        dsimp only [dir]
        rw [Rows.subdivide_inner]
        omega
      rw [subdivided,dite_eq_right large]
      rfl
  · intro i hi
    unfold subdivided
    split
    · next h =>
      apply old.hole
      rintro ⟨v,hv⟩
      have eqn : (rows.site v).val = i.val := congrArg Fin.val hv
      exact hi ⟨.inl v,Fin.ext eqn⟩
    · rfl

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBoxRosterSupport.lean
section

/-! # Which rows of the fixed physical roster depend on the original factors

Only a copy of a true original site can change when an original factor
array changes. The copy is at its actual cumulative physical offset. This
allows the public one-copy table directory to be built with empty original
bodies and the opaque entries filled separately at the true original rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicCapacity CellSparse
open Diagonal.ExternalSew.RowTrace
open scoped Classical

/-- Distinct results of the extended subdivision array come from a changed
original entry at exactly the same numeric address. -/
theorem subdivided_difference {s : Shape} {α : Type*} (extra : ℕ) (a b : Fin s.sites → List α)
    (i : Fin (s.subdivide extra).sites) (h : subdivided extra a i ≠ subdivided extra b i) :
    ∃ v, i.val = v.val ∧ a v ≠ b v := by
  by_cases hi : i.val < s.sites
  · exact ⟨⟨i.val,hi⟩,rfl,by simpa [subdivided,hi] using h⟩
  · simp [subdivided,hi] at h

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)
variable {k rounds : ℕ} {V : ℕ → ℕ} (seeds : Fin rounds → ℕ)
    (rect : ∀ j : Fin rounds, V (j.val+1) = siteCapacity e (k*V j.val) (seeds j))
    (a b : Fin (V 0) → List (List Factor))

/-- Distinct bodies in the two complete inner rosters identify a genuine
changed input slot and its actual public row-major bundle address. -/
theorem steps_difference (j : ℕ) (hj : j ≤ rounds) (r : Fin (V j))
    (h : steps e number seeds rect a j r ≠ steps e number seeds rect b j r) :
    ∃ (u : Fin (k^j)) (v : Fin (V 0)),
      r.val = flatOffset (fun l (z : Fin k) => z.val*V l) j u + v.val ∧ a v ≠ b v := by
  induction j with
  | zero => exact ⟨0,r,by simp [flatOffset],h⟩
  | succ j ih =>
    have lt : j < rounds := Nat.lt_of_succ_le hj
    let idx : Fin rounds := ⟨j,lt⟩
    let cast := finCongr (rect idx)
    obtain ⟨r',rr⟩ := cast.symm.surjective r
    obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective r'
    subst r
    rcases z with z | z
    · obtain ⟨⟨child,row⟩,rfl⟩ := finProdFinEquiv.surjective z
      have diff : steps e number seeds rect a j row ≠ steps e number seeds rect b j row := by
        simpa only [steps,dite_eq_left lt,cast,finCongr_symm,finCongr_apply,Fin.cast_cast,Fin.cast_refl,id_eq,sewn,parallel,Equiv.symm_apply_apply]
          using h
      obtain ⟨u,v,hr,hv⟩ := ih (Nat.le_of_succ_le hj) row diff
      refine ⟨copyIndex k j (child,u),v,?_,hv⟩
      rw [flatOffset_succ]
      change row.val+V j*child.val = child.val*V j + flatOffset _ j u + v.val
      rw [hr,Nat.mul_comm (V j) child.val]
      omega
    · have same : steps e number seeds rect a (j+1) (cast.symm (finSumFinEquiv (.inr z))) =
          steps e number seeds rect b (j+1) (cast.symm (finSumFinEquiv (.inr z))) := by
        simp only [steps,dite_eq_left lt,cast,finCongr_symm,finCongr_apply,Fin.cast_cast,Fin.cast_refl,id_eq,sewn,Equiv.symm_apply_apply]
      exact (h same).elim

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionGateNames.lean
section

/-! # Public endpoint selectors of the subdivision writer

Each raw cable slot has a stripe of reserved hop IDs. Occupancy of the
last reserved hop distinguishes a full-length route from a direct cable.
At an original loop the old table reads the source hop. At a new equality
site the predecessor and successor use their destination and source views.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Cover Shortening Shortening.PublicCapacity CellAddressCircuit PackedHistoryCircuit.RouteRows
open scoped Classical
open private src_at_old from OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows


variable {D np extra : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {s : Shape}
    (old : Rows s N) (routes : N.WireRoutes) (fit : ∀ e, routes.interior e ≤ extra)
local notation "G" => N.subdivide routes

private theorem hop_name (e : N.Edge) (k : Fin (routes.interior e+1)) :
    (old.subdivide routes extra fit).edge ⟨e,k⟩ = hop (old.edge e) (k.castLE (Nat.succ_le_succ (fit e))) := Fin.ext rfl

/-- Precisely the first through last actual hops are occupied, including hop zero
of a frozen cable. A hole in the old directory has an entirely empty stripe. -/
theorem hop_live_iff (u : Fin s.edges) (k : Fin (extra+1)) :
    hop u k ∈ Set.range (old.subdivide routes extra fit).edge ↔ ∃ e : N.Edge, old.edge e = u ∧ k.val ≤ routes.interior e := by
  constructor
  · rintro ⟨⟨e,j⟩,h⟩
    have eq := (edgeIndex _ _).injective ((hop_name old routes fit e j).symm.trans h)
    have hj : j.val = k.val := congrArg (fun t => t.2.val) eq
    exact ⟨e,congrArg Prod.fst eq,hj ▸ Nat.le_of_lt_succ j.isLt⟩
  · rintro ⟨e,rfl,hle⟩
    let j : Fin (routes.interior e+1) := ⟨k.val,Nat.lt_succ_of_le hle⟩
    exact ⟨⟨e,j⟩,(hop_name old routes fit e j).trans (congrArg (hop (old.edge e)) (Fin.ext rfl))⟩

/-- The gate for a relay checks its successor cable's occupancy. -/
theorem relay_live_iff (u : Fin s.edges) (j : Fin extra) :
    hop u j.succ ∈ Set.range (old.subdivide routes extra fit).edge ↔ ∃ e : N.Edge, old.edge e = u ∧ j.val < routes.interior e := by
  exact hop_live_iff old routes fit u j.succ

/-- On a real cable, the public final-hop bit measures whether the entire stripe is occupied. -/
theorem last_live_iff (e : N.Edge) :
    hop (old.edge e) (Fin.last extra) ∈ Set.range (old.subdivide routes extra fit).edge ↔ routes.interior e = extra := by
  rw [hop_live_iff]
  constructor
  · rintro ⟨a,he,hle⟩
    obtain rfl := old.edge.injective he
    exact Nat.le_antisymm (fit a) hle
  · intro h
    exact ⟨e,rfl,h.ge⟩

/-- The geodesic subdivision's number of inserted sites is either zero or the
entire public stripe width, including the case of a zero-width stripe. -/
theorem siteRoutes_length {K I : Type*} [Fintype I] {d : ℕ} {L : ℝ} {p : Pack D P bits K}
    (r : SiteRoutes p I d L) (h : ℝ) (e : p.layout.Edge) :
    (r.routes h).interior e = 0 ∨ (r.routes h).interior e = ⌈L/h⌉₊ := by
  by_cases ha : r.active e = true <;> simp [SiteRoutes.routes,ha]

/-- The retained cable row selects the very same end used by the intrinsic
canonical incidence view. This also covers an inactive cable with no interior sites. -/
theorem old_target_eq (v : N.Site) (e : Incident N v) (long : Bool)
    (shape : routes.interior e.val = 0 ∨ routes.interior e.val = extra)
    (present : long = true ↔ hop (old.edge e.val) (Fin.last extra) ∈ Set.range (old.subdivide routes extra fit).edge) :
    oldTarget (np := np) (.inl (old.edge e.val,decide (N.src e.val = v))) long =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (endpoint N routes v e).val)
        (decide ((G).src (endpoint N routes v e).val = .inl v)) := by
  have length : routes.interior e.val = if long then extra else 0 := by
    have both := present.trans (last_live_iff old routes fit e.val)
    cases long with
    | false => exact shape.resolve_right (fun h => Bool.false_ne_true (both.mpr h))
    | true => exact both.mp rfl
  by_cases hs : N.src e.val = v
  · have hnew : (G).src (endpoint N routes v e).val = .inl v := by simp [endpoint,hs,Network.subdivide]
    rw [decide_eq_true hnew,decide_eq_true hs]
    simp only [hs,oldTarget,ite_true,endpoint,dite_true]
    exact congrArg (fun r => Layer.edgeEnd (n := np) r true) (hop_name old routes fit e.val 0).symm
  · have hnew : (G).src (endpoint N routes v e).val ≠ .inl v := by
      rw [endpoint,dite_eq_right hs]
      intro h
      exact hs ((src_at_old N routes v _ _).mp h).2
    rw [decide_eq_false hnew,decide_eq_false hs]
    simp only [hs,oldTarget,ite_false,Bool.false_eq_true,endpoint,dite_false]
    rw [hop_name]
    apply congrArg (fun r => Layer.edgeEnd r false)
    apply congrArg (hop (old.edge e.val))
    apply Fin.ext
    cases long <;> exact length.symm

/-- Exterior arguments preserve their public names on the old and new sites. -/
theorem old_target_port (portID : P ↪ Fin np) (v : N.Site) (p : Attached N v) (long : Bool) :
    oldTarget (m := s.edges) (extra := extra) (.inr (portID p.val)) long =
      .inr (portID (attached N routes v p).val) := rfl

variable (j : (e : N.Edge) × Fin (routes.interior e))

/-- The relay's first word comes from the destination view of the predecessor hop. -/
theorem relay_left_eq :
    relayLeft (np := np) (old.edge j.1) (j.2.castLE (fit j.1)) =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (leftHop N routes j).val) (decide ((G).src (leftHop N routes j).val = .inr j)) := by
  have h : (G).src (leftHop N routes j).val ≠ .inr j := by
    intro he
    exact apart N routes j (Subtype.ext (from_relay N routes j _ _ he))
  rw [decide_eq_false h]
  exact congrArg (fun i => Layer.edgeEnd i false) (hop_name old routes fit j.1 j.2.castSucc).symm

/-- The relay's second word comes from the source view of the successor hop. -/
theorem relay_right_eq :
    relayRight (np := np) (old.edge j.1) (j.2.castLE (fit j.1)) =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (rightHop N routes j).val) (decide ((G).src (rightHop N routes j).val = .inr j)) := by
  have h : (G).src (rightHop N routes j).val = .inr j := by simp [rightHop,Network.subdivide]
  rw [decide_eq_true h]
  exact congrArg (fun i => Layer.edgeEnd i true) (hop_name old routes fit j.1 j.2.succ).symm

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionGateActive.lean
section

/-! # Exact live row names of the physical subdivision frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- Public slot of one old whole-word copy, using the unique source-side slot for an old loop. -/
noncomputable def nameOld (v : N.Site) : Placement.Row N v ↪ Old s.edges np where
  toFun
    | .inl z => .inl (old.edge z.val,decide (N.src z.val=v))
    | .inr p => .inr (portID p.val)
  inj' := by
    rintro (e | p) (f | q) h
    · exact congrArg Sum.inl (Subtype.ext (old.edge.injective (congrArg Prod.fst (Sum.inl.inj h))))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (portID.injective (Sum.inr.inj h)))

omit [Fintype P] in
/-- A present old endpoint candidate belongs to precisely its incident site. -/
theorem nameOld_site {v u : N.Site} (r : Placement.Row N v) (t : Placement.Row N u)
    (h : nameOld old portID v r = nameOld old portID u t) : v = u := by
  rcases r with e | p <;> rcases t with f | q
  · obtain ⟨he,side⟩ := Prod.mk.inj (Sum.inl.inj h)
    have eqn : e.val = f.val := old.edge.injective he
    by_cases hs : N.src e.val = v
    · have hu : N.src f.val = u := of_decide_eq_true (side.symm.trans (decide_eq_true hs))
      exact hs.symm.trans ((congrArg N.src eqn).trans hu)
    · have hu : N.src f.val ≠ u := of_decide_eq_false (side.symm.trans (decide_eq_false hs))
      exact (e.property.resolve_left hs).symm.trans ((congrArg N.dst eqn).trans (f.property.resolve_left hu))
  · contradiction
  · contradiction
  · exact p.property.symm.trans ((congrArg N.attach (portID.injective (Sum.inr.inj h))).trans q.property)

variable {C C' d d' k k' w : ℕ} {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
variable {x : σ → Bool} (oldData : Views.EndpointData N oldF old.site old.edge portID x)

local notation3 "input" => inputs oldF newF work extent present

private theorem active_old (r : Old s.edges np) :
    (input).eval x (.inl r,.inl ()) = true ↔
      r.elim (fun p => 0 < value (x ∘ oldF.edgeWidth p.1) ∧ (p.2=true ∨
        value (x ∘ oldF.ptr (Layer.edgeEnd p.1 true)) ≠ value (x ∘ oldF.ptr (Layer.edgeEnd p.1 false))))
        (fun p => 0 < value (x ∘ oldF.portWidth p)) := by
  rw [inputs,Frame.subst_eval,source_enable]
  cases r <;> simp [widthPins,tableFields,table,Function.comp_def]

include oldData in
/-- There are no spurious old commands. Every enabled candidate is the unique
stable name of a true nonempty old incidence, and every such incidence is enabled. -/
theorem old_enabled_iff (a : Old s.edges np) :
    (input).eval x (.inl a,.inl ()) = true ↔
      ∃ v, ∃ r : Placement.Row N v, 0 < Placement.width N v r ∧ nameOld old portID v r = a := by
  rw [active_old oldF newF work extent present]
  constructor
  · intro live
    rcases a with ⟨i,side⟩ | i
    · obtain ⟨hw,hs⟩ := live
      obtain ⟨e,rfl⟩ : i ∈ Set.range old.edge := by
        by_contra h
        exact (Nat.ne_of_gt hw) (oldData.edgeHole i h)
      have width : 0 < N.width e := (oldData.edge e) ▸ hw
      cases side with
      | true =>
        exact ⟨N.src e,.inl ⟨e,.inl rfl⟩,width,by change Sum.inl (old.edge e,decide (N.src e=N.src e)) = _; simp⟩
      | false =>
        have diff := hs.resolve_left (by simp)
        have ne : N.src e ≠ N.dst e := by
          intro same
          exact diff ((oldData.src e).trans ((congrArg (fun v => (oldF.sites (old.site v)).val) same).trans (oldData.dst e).symm))
        exact ⟨N.dst e,.inl ⟨e,.inr rfl⟩,width,by change Sum.inl (old.edge e,decide (N.src e=N.dst e)) = _; rw [decide_eq_false ne]⟩
    · obtain ⟨p,rfl⟩ : i ∈ Set.range portID := by
        by_contra h
        exact (Nat.ne_of_gt live) (oldData.portHole i h)
      refine ⟨N.attach p,.inr ⟨p,rfl⟩,?_,rfl⟩
      change 0 < value (x ∘ oldF.portWidth (portID p)) at live
      exact live.trans_eq (oldData.port p)
  · rintro ⟨v,(e|p),hw,rfl⟩
    · change 0 < value (x ∘ oldF.edgeWidth (old.edge e.val)) ∧ _
      refine ⟨(oldData.edge e.val).symm ▸ hw,?_⟩
      by_cases h : N.src e.val=v
      · exact Or.inl (decide_eq_true h)
      · refine Or.inr (fun eqn => h ?_)
        change value (x ∘ oldF.ptr (Layer.edgeEnd (old.edge e.val) true)) =
          value (x ∘ oldF.ptr (Layer.edgeEnd (old.edge e.val) false)) at eqn
        have same := (oldData.src e.val).symm.trans (eqn.trans (oldData.dst e.val))
        exact (old.site.injective (oldF.sites.injective (Fin.ext same))).trans (e.property.resolve_left h)
    · change 0 < value (x ∘ oldF.portWidth (portID p.val))
      exact hw.trans_eq (oldData.port p.val).symm

variable (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
omit [Fintype P] in
include live in
/-- Every occupied new equality site produces its single relay command, with no
row at an unused position of a short or entirely absent stripe. -/
theorem relay_enabled_iff (i : Fin s.edges) (j : Fin extra) :
    (input).eval x (.inr (i,j),.inl ()) = true ↔
      ∃ e, old.edge e = i ∧ j.val < route.interior e := by
  rw [inputs,Frame.subst_eval,source_enable]
  simp only [tableFields,table,Frame.withInput_eval_inl,Sum.elim_inr]
  exact (live (hop i j.succ)).trans (relay_live_iff old route fit i j)

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionGateOrder.lean
section

/-! # Physical row order of original endpoint copies and inserted equality relays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity Placement
open scoped Classical

/-- First all cable-side candidates in old ID order, then ports, then the interior relay rectangle. -/
def ordinal {m np extra : ℕ} : Row m np extra ≃ Fin ((m*2+np)+m*extra) :=
  let side := ((Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finProdFinEquiv)
  (((side.sumCongr (Equiv.refl (Fin np))).trans finSumFinEquiv).sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- Source list in static physical rectangle order. -/
def selected {m np extra : ℕ} (keep : Row m np extra → Bool) : List (Row m np extra) :=
  ((List.finRange ((m*2+np)+m*extra)).filter fun i => keep (ordinal.symm i)).map ordinal.symm

variable {D np extra : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- The publicly ordered nonempty old incidences, prior to encoding their strided copies. -/
noncomputable def oldRows (v : N.Site) : List (Placement.Row N v) :=
  (ordered N old.edge portID v).filter fun r => decide (0 < width N v r)

omit [Fintype P] in
private theorem increasing (v : N.Site) (a b : Placement.Row N v)
    (h : rowID N old.edge portID v a < rowID N old.edge portID v b) :
    ordinal (extra:=extra) (.inl (nameOld old portID v a)) < ordinal (.inl (nameOld old portID v b)) := by
  rcases a with e|p <;> rcases b with f|q
  · change (old.edge e.val).val < (old.edge f.val).val at h
    change (finTwoEquiv.symm (decide (N.src e.val=v))).val+2*(old.edge e.val).val <
      (finTwoEquiv.symm (decide (N.src f.val=v))).val+2*(old.edge f.val).val
    have := (finTwoEquiv.symm (decide (N.src e.val=v))).isLt
    omega
  · change (finTwoEquiv.symm (decide (N.src e.val=v))).val+2*(old.edge e.val).val < s.edges*2+(portID q.val).val
    have := (old.edge e.val).isLt
    have := (finTwoEquiv.symm (decide (N.src e.val=v))).isLt
    omega
  · change s.edges+(portID p.val).val < (old.edge f.val).val at h
    have := (old.edge f.val).isLt
    omega
  · change s.edges+(portID p.val).val < s.edges+(portID q.val).val at h
    change s.edges*2+(portID p.val).val < s.edges*2+(portID q.val).val
    omega

private theorem order_facts (v : N.Site) :
    (ordered N old.edge portID v).Nodup ∧
      (ordered N old.edge portID v).Pairwise (fun a b => rowID N old.edge portID v a < rowID N old.edge portID v b) ∧
      ∀ a : Placement.Row N v, a ∈ ordered N old.edge portID v := by
  let _ := LinearOrder.lift' (rowID N old.edge portID v) (rowID N old.edge portID v).injective
  exact ⟨Finset.sort_nodup ..,(Finset.sortedLT_sort (Finset.univ : Finset (Placement.Row N v))).pairwise,fun a => (Finset.mem_sort _).mpr (Finset.mem_univ a)⟩

/-- The finite source filter on a retained site gives the old endpoints in precisely
the stable sparse ID order used by its intrinsic copy program. -/
theorem selected_old (v : N.Site) (keep : Row s.edges np extra → Bool)
    (correct : ∀ t, keep t = true ↔ ∃ r : Placement.Row N v, 0 < width N v r ∧ .inl (nameOld old portID v r) = t) :
    selected keep = (oldRows old portID v).map (fun r => .inl (nameOld old portID v r)) := by
  let xs := (List.finRange ((s.edges*2+np)+s.edges*extra)).filter fun i => keep (ordinal.symm i)
  let ns := fun r : Placement.Row N v => (Sum.inl (nameOld old portID v r) : Row s.edges np extra)
  let f := ordinal ∘ ns
  obtain ⟨dup,order,all⟩ := order_facts old portID v
  have inject : Function.Injective f := fun _ _ h =>
    (nameOld old portID v).injective (Sum.inl.inj (ordinal.injective h))
  have mem (i) : i ∈ xs ↔ i ∈ (oldRows old portID v).map f := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_map,oldRows,decide_eq_true_eq,all,true_and]
    constructor
    · rintro ⟨r,live,hr⟩
      exact ⟨r,live,(congrArg ordinal hr).trans (ordinal.apply_symm_apply i)⟩
    · rintro ⟨r,live,hr⟩
      exact ⟨r,live,((ordinal.symm_apply_apply (ns r)).symm.trans (congrArg ordinal.symm hr))⟩
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((dup.filter _).map inject)).mpr mem
  have first : (List.finRange ((s.edges*2+np)+s.edges*extra)).Pairwise (· ≤ ·) :=
    List.ofFn_id _ ▸ (monotone_id : Monotone (id : Fin ((s.edges*2+np)+s.edges*extra) → _)).sortedLE_ofFn.pairwise
  have last : ((oldRows old portID v).map f).Pairwise (· ≤ ·) :=
    List.Pairwise.map f (fun a b h => (increasing old portID v a b h).le) (order.filter _)
  have he : xs = (oldRows old portID v).map f := perm.eq_of_pairwise' (first.filter _) last
  change xs.map ordinal.symm = _
  rw [he,List.map_map]
  simp only [f,ns,Function.comp_def,Equiv.symm_apply_apply]

/-- A relay's unique marked candidate occupies one row independently of its two hop widths. -/
theorem selected_relay {m : ℕ} (keep : Row m np extra → Bool) (r : Row m np extra)
    (correct : ∀ t, keep t = true ↔ t = r) : selected keep = [r] := by
  let xs := (List.finRange ((m*2+np)+m*extra)).filter fun i => keep (ordinal.symm i)
  have mem (i) : i ∈ xs ↔ i ∈ [ordinal r] := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_singleton]
    exact ordinal.symm_apply_eq
  have eqn := List.perm_singleton.mp
    ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton _)).mpr mem)
  change xs.map ordinal.symm = _
  change xs = [ordinal r] at eqn
  rw [eqn]
  simp

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionGatePhysical.lean
section

/-! # Actual ownership and nine physical scalar fields of each live subdivision command -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
open private limits from OAI.Computability.BorderVNP.PackedSewnFragmentScanImage

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool}
local notation3 "st" => (table oldF newF work extent).eval x
local notation3 "F" => tableFields oldF newF present
variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

omit [Fintype σ] in
private theorem ptr {S M n V a t u : ℕ} {T : Type*} {pbits : T → ℕ} (A : Network D T pbits)
    (f : CellAddressCircuit.Fields S M n V a t u σ) (sites : A.Site ↪ Fin S) (edges : A.Edge ↪ Fin M)
    (ports : T ↪ Fin n) (data : Views.EndpointData A f sites edges ports x) (v : A.Site) (z : Incident A v) :
    value (x ∘ f.ptr (Layer.edgeEnd (edges z.val) (decide (A.src z.val=v)))) = (f.sites (sites v)).val := by
  by_cases hs : A.src z.val=v
  · simpa [Layer.edgeEnd,hs] using data.src z.val
  · simpa [Layer.edgeEnd,hs,z.property.resolve_left hs] using data.dst z.val

omit [Fintype P] in
include live shape in
private theorem target (v : N.Site) (e : Incident N v) :
    oldTarget (nameOld old portID v (.inl e)) (long F st (nameOld old portID v (.inl e))) =
      Layer.edgeEnd ((rows).edge (endpoint N route v e).val) (decide ((G).src (endpoint N route v e).val = .inl v)) := by
  apply old_target_eq old route fit v e _ (shape e.val)
  change st (.inl (present (hop (old.edge e.val) (Fin.last extra)))) = true ↔ _
  simpa only [table,Frame.withInput_eval_inl] using live (hop (old.edge e.val) (Fin.last extra))

omit [Fintype P] [Fintype σ] in
include oldData in
private theorem old_ptr (v : N.Site) (r : Placement.Row N v) :
    value (x ∘ oldF.ptr (oldEnd (nameOld old portID v r))) = (oldF.sites (old.site v)).val := by
  cases r with
  | inl e => exact ptr N oldF old.site old.edge portID oldData v e
  | inr p => exact (oldData.attach p.val).trans (congrArg (fun u => (oldF.sites (old.site u)).val) p.property)

private theorem oldViewRead (a : CellAddressCircuit.End s.edges np) :
    value (st ∘ (F).oldView a) = value (fun j => (Views.frame oldF).eval x (.inl a,j)) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inl]

private theorem newViewRead (a : CellAddressCircuit.End ((extra+1)*s.edges) np) :
    value (st ∘ (F).newView a) = value (fun j => (Views.frame newF).eval x (.inl a,j)) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inr,parallelFrame_eval_inl]

private theorem newPtrRead (a : CellAddressCircuit.End ((extra+1)*s.edges) np) :
    value (st ∘ (F).newPtr a) = value (x ∘ newF.ptr a) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inl]

set_option maxHeartbeats 800000 in
omit [Fintype P] in
include oldData in
private theorem widthRead (v : N.Site) (r : Placement.Row N v) :
    value (st ∘ widthPins F (nameOld old portID v r)) = Placement.width N v r := by
  cases r with
  | inl e =>
    change value (st ∘ (F).edgeWidth (old.edge e.val)) = N.width e.val
    simpa only [tableFields,table,Frame.withInput_eval_inl,Function.comp_def] using oldData.edge e.val
  | inr p =>
    change value (st ∘ (F).portWidth (portID p.val)) = bits p.val
    simpa only [tableFields,table,Frame.withInput_eval_inl,Function.comp_def] using oldData.port p.val

set_option maxHeartbeats 1800000 in
include oldData newData oldFit newFit live shape hw he in
/-- The circuit's retained command is exactly the original site's sparse copy,
with the true work prefixes and chosen endpoint starts in its immutable local bank. -/
theorem old_command (v : N.Site) (r : Placement.Row N v) :
    Layer.command (values F st (.inl (nameOld old portID v r))) =
      (slice N route v old.edge (rows).edge portID r).record (prior v) := by
  let u := oldEnd (nameOld old portID v r)
  have addr := old_ptr old portID oldF oldData v r
  have workAt := (Layer.prefix_value oldF work x (old.site v) u addr).trans (hw v)
  have extentAt := (Layer.prefix_value oldF extent x (old.site v) u addr).trans (he v)
  have sizes : values F st (.inl (nameOld old portID v r)) .work = (prior v).work ∧
      values F st (.inl (nameOld old portID v r)) .extent = (prior v).size := by
    simpa only [values,tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inr,
      parallelFrame_eval_inl,u] using And.intro workAt extentAt
  have oldAt : value (st ∘ (F).oldView (oldEnd (nameOld old portID v r))) =
      (slice N route v old.edge (rows).edge portID r).oldStart := by
    rw [oldViewRead]
    cases r with
    | inl e => exact Views.incident_value N oldF old.site old.edge portID oldData oldFit v e
    | inr p => exact Views.attached_value N oldF old.site old.edge portID oldData oldFit v p
  have newAt : value (st ∘ (F).newView (oldTarget (nameOld old portID v r) (long F st (nameOld old portID v r)))) =
      (slice N route v old.edge (rows).edge portID r).newStart := by
    rw [newViewRead]
    cases r with
    | inl e =>
      rw [target old route fit portID oldF newF work extent present live shape v e]
      exact Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inl v) (endpoint N route v e)
    | inr p => exact Views.attached_value G newF (rows).site (rows).edge portID newData newFit (.inl v) (attached N route v p)
  rw [Layer.command,sizes.1,sizes.2]
  simp only [values,add_zero,widthRead old portID oldF newF work extent present oldData,
    oldAt,newAt,Slice.record]
  rfl

set_option maxHeartbeats 800000 in
omit [Fintype P] in
include newData live shape in
/-- The owner of a retained command is the new directory code of its true retained site. -/
theorem old_owner (v : N.Site) (r : Placement.Row N v) :
    owner F st (.inl (nameOld old portID v r)) = (newF.sites ((rows).site (.inl v))).val := by
  change value (st ∘ (F).newPtr (oldTarget (nameOld old portID v r) (long F st (nameOld old portID v r)))) = _
  rw [newPtrRead]
  cases r with
  | inl z =>
    rw [target old route fit portID oldF newF work extent present live shape v z]
    exact ptr G newF (rows).site (rows).edge portID newData (.inl v) (endpoint N route v z)
  | inr p =>
    exact (newData.attach p.val).trans (congrArg (fun a => (newF.sites ((rows).site (.inl a))).val) p.property)

variable (j : (e : N.Edge) × Fin (route.interior e))
local notation3 "slot" => (Sum.inr (old.edge j.1,j.2.castLE (fit j.1)) : Row s.edges np extra)
omit [Fintype P] in
include newData in
/-- A relay is owned by the destination of its physical predecessor hop. -/
theorem relay_owner : owner F st slot = (newF.sites ((rows).site (.inr j))).val := by
  have ht := relay_left_eq (np := np) old route fit j
  simp only [owner,Sum.elim_inr,ht,tableFields,table,Function.comp_def,Frame.withInput_eval_inl]
  exact ptr G newF (rows).site (rows).edge portID newData (.inr j) (leftHop N route j)

include oldData newData newFit in
/-- Both strided port fields of the emitted relay row are the adjacent hop views.
Its one-copy program has no private prefix and no opaque factor. -/
theorem relay_command : Layer.command (values F st slot) = relayRecord N route (rows).edge portID j := by
  have hl := Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inr j) (leftHop N route j)
  have hr := Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inr j) (rightHop N route j)
  have wl : value (st ∘ (F).edgeWidth (old.edge j.1)) = N.width j.1 := by
    simpa only [tableFields,table,Function.comp_def,Frame.withInput_eval_inl] using oldData.edge j.1
  have left : value (st ∘ (F).newView (relayLeft (old.edge j.1) (j.2.castLE (fit j.1)))) =
      wireStart G (rows).edge portID (.inr j) (leftHop N route j) := by
    rw [newViewRead,relay_left_eq (np := np) old route fit j]; exact hl
  have right : value (st ∘ (F).newView (relayRight (old.edge j.1) (j.2.castLE (fit j.1)))) =
      wireStart G (rows).edge portID (.inr j) (rightHop N route j) := by
    rw [newViewRead,relay_right_eq (np := np) old route fit j]; exact hr
  simp only [Layer.command,values,add_zero,zero_add,wl,left,right]
  rfl

private def starts : CellSparse.Record → ℕ × ℕ
  | .equal _ _ l r => (l.base,r.base)
  | _ => (0,0)

include oldData newData oldFit newFit live shape hw he in
/-- Every encoded address at an original site fits its declared word as soon as
the whole installed slab does. No additional per-record range premise is needed. -/
theorem old_room (v : N.Site) (r : Placement.Row N v) (size : (prior v).incoming = incoming N v)
    (fits : (prior v).size + incoming G (.inl v) < 2^w) :
    let arg := values F st (.inl (nameOld old portID v r))
    arg .work+(arg .oldBase+arg .clip) < 2^w ∧ arg .extent+arg .newBase < 2^w := by
  intro arg
  have cmd := old_command old route fit portID oldF newF work extent present prior
    oldData newData oldFit newFit live shape hw he v r
  let sl := slice N route v old.edge (rows).edge portID r
  have bases : (arg .work+(arg .oldBase+arg .clip),arg .extent+arg .newBase) =
      ((prior v).work+sl.oldStart,(prior v).size+sl.newStart) := congrArg starts cmd
  have lim := limits N route v old.edge (rows).edge portID r
  have l : sl.oldStart ≤ (prior v).incoming := size.symm ▸ ((Nat.le_add_right ..).trans lim.1)
  have rr : sl.newStart ≤ incoming G (.inl v) := (Nat.le_add_right ..).trans lim.2
  exact ⟨(congrArg Prod.fst bases).trans_lt (((Nat.add_le_add_left l _).trans (Nat.le_add_right (prior v).size _)).trans_lt fits),
    (congrArg Prod.snd bases).trans_lt ((Nat.add_le_add_left rr _).trans_lt fits)⟩

include oldData newData newFit in
/-- At a relay both published addresses lie inside its actual incidence array. -/
theorem relay_room :
    let arg := values F st slot
    arg .work+(arg .oldBase+arg .clip) < 2^w ∧ arg .extent+arg .newBase < 2^w := by
  intro arg
  have cmd := relay_command old route fit portID oldF newF work extent present oldData newData newFit j
  have l := wireEnd_le G (rows).edge portID (.inr j) (leftHop N route j)
  have r := wireEnd_le G (rows).edge portID (.inr j) (rightHop N route j)
  have bases : (arg .work+(arg .oldBase+arg .clip),arg .extent+arg .newBase) =
      (wireStart G (rows).edge portID (.inr j) (leftHop N route j),
       wireStart G (rows).edge portID (.inr j) (rightHop N route j)) := congrArg starts cmd
  exact ⟨(congrArg Prod.fst bases).trans_lt (((Nat.le_add_right ..).trans l).trans_lt (newFit _)),
    (congrArg Prod.snd bases).trans_lt (((Nat.le_add_right ..).trans r).trans_lt (newFit _))⟩

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenOldPorts.lean
section

/-! # Grouped port pointers on the actual parallel source, before shortening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Cover Crossing Shortening Shortening.PublicParallel PackedHistoryCircuit.Normalized
open scoped Classical

variable {D k V np lev w : ℕ} {P I K : Type} [Fintype I] {bits : P → ℕ}
    (children : Fin k → PlacedPack D P bits K I lev) (sites : ∀ j,(children j).pack.layout.Site ↪ Fin V)
    (port : P ↪ Fin np) (header : Ports np)

/-- Every original argument occupies its fixed parallel port slot. Its physical
host is the child's host displaced by the full child site rectangle. -/
theorem Ports.raw_parallel (old : ∀ j,header.Reads (children j).pack.layout (sites j) port)
    (width : (PortTable.mk np port header).Widths bits w) :
    (header.parallel k V).Reads (raw children).layout (parallelName sites) (Parallel.portRows k port) := by
  have full := width.parallel k V
  refine ⟨?_,full.live,full.holes⟩
  rintro ⟨j,p⟩
  change (finProdFinEquiv.symm (finProdFinEquiv (j,port p))).1.val*V+
    header.host (finProdFinEquiv.symm (finProdFinEquiv (j,port p))).2 =
      (parallelName sites ⟨j,(children j).pack.layout.attach p⟩).val
  rw [finProdFinEquiv.symm_apply_apply,(old j).attach]
  change _+_ = _+V*j.val
  ac_rfl

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end
