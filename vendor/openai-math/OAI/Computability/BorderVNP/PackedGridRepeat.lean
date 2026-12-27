-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
import Mathlib.Data.Sigma.Order
import OAI.Computability.BorderVNP.ShortenEpochLocality
import OAI.Computability.BorderVNP.DiagonalPostInputMap
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.BorderVNP.CrossingProfileValue

-- OAI/Computability/BorderVNP/ShortenNetworkBundle.lean
section

/-!
# Inserting a paid crossing at a matched group of cable intervals

At every axis, the chosen old cable intervals contain exactly one terminal
word's worth of bits. Their public order is used at both ends. The wiring below
reads these words at the physical histogram network's terminals, then sews
one hook to each retained old slot. The reversal flag can vary per cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

/-- A matched group, with a common public order for the bits on both ends of each axis. -/
structure Bundle (N : Network D P bits) (S : Finset N.Edge) (w : ℕ) where
  /-- The canonical crossing direction of a matched interval. -/
  axis : ↥S → Fin D
  /-- Whether the source endpoint hooks to the positive terminal. -/
  positive : ↥S → Bool
  /-- Public concatenation order on all matched interval bits of a direction. -/
  order : ∀ d, (Σ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)) ≃ Fin w

namespace Bundle

variable {S : Finset N.Edge} {w : ℕ} (b : Bundle N S w)

/-- Canonical terminal to which each old slot is connected. -/
def terminal : N.CutPorts S → Fin D × Bool :=
  Sum.elim (fun e => (b.axis e, b.positive e)) (fun e => (b.axis e, !b.positive e))

private def locatePart (p : Fin D × Bool) (t : Σ e : {e : ↥S // b.axis e = p.1}, Fin (N.width e.val.val)) :
    Σ q : {q : N.CutPorts S // b.terminal q = p}, Fin (N.cutWidths S q.val) := by
  let e := t.1.val
  have hd : b.axis e = p.1 := t.1.property
  by_cases h : b.positive e = p.2
  · exact ⟨⟨.inl e, Prod.ext hd h⟩, t.2⟩
  · have hn : (!b.positive e) = p.2 := by
      cases he : b.positive e <;> cases hp : p.2 <;> simp_all
    exact ⟨⟨.inr e, Prod.ext hd hn⟩, t.2⟩

/-- Locate a particular bit at a canonical terminal among its incident old slots. -/
def locate (p : Fin D × Bool) (k : Fin w) :
    Σ q : {q : N.CutPorts S // b.terminal q = p}, Fin (N.cutWidths S q.val) :=
  b.locatePart p ((b.order p.1).symm k)

/-- Gather old interval words into the ordered words read by the histogram network. -/
def gather (s : Ports (N.cutWidths S)) (p : Fin D × Bool) (k : Fin w) : Bool :=
  let loc := b.locate p k
  s loc.1.val loc.2

/-- Reading the common ordinal at a terminal retrieves the correctly oriented old slot. -/
theorem gather_order (s : Ports (N.cutWidths S)) (e : ↥S) (k : Fin (N.width e.val))
    (side : Bool) :
    b.gather s (b.axis e, side) (b.order (b.axis e) ⟨⟨e, rfl⟩, k⟩) =
      if b.positive e = side then s (.inl e) k else s (.inr e) k := by
  let t : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) := ⟨⟨e,rfl⟩, k⟩
  let read := fun z : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) =>
    let loc := b.locatePart (b.axis e, side) z
    s loc.1.val loc.2
  change read ((b.order (b.axis e)).symm ((b.order (b.axis e)) t)) = _
  refine (congrArg read ((b.order (b.axis e)).symm_apply_apply t)).trans ?_
  let readSlot := fun z : Σ q : {q : N.CutPorts S // b.terminal q = (b.axis e, side)},
        Fin (N.cutWidths S q.val) => s z.1.val z.2
  by_cases hs : b.positive e = side
  · rw [ite_eq_left hs]
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inl e, Prod.ext rfl hs⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc
  · rw [ite_eq_right hs]
    have hn : (!b.positive e) = side := by cases he : b.positive e <;> cases side <;> simp_all
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inr e, Prod.ext rfl hn⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc

/-- Equality of the gathered antipodal words tests exactly the joint equality
on all cut ends, irrespective of the orientation of their intervals. -/
theorem cutEquality_gather {K : Type*} [Field K] (s : Ports (N.cutWidths S)) :
    N.cutEquality S s = antipodalTensor K D w (b.gather s) := by
  have hiff : ((fun e : ↥S => s (.inl e)) = fun e : ↥S => s (.inr e)) ↔
      ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true) := by
    constructor
    · intro h i
      funext k
      obtain ⟨⟨⟨e, he⟩, t⟩, rfl⟩ := (b.order i).surjective k
      subst i
      have hbit := congrFun (congrFun h e) t
      simp only [gather_order]
      cases b.positive e
      · simpa using hbit
      · simpa using hbit.symm
    · intro h
      funext e k
      have hbit := congrFun (h (b.axis e)) (b.order (b.axis e) ⟨⟨e,rfl⟩, k⟩)
      have eq := (b.gather_order s e k false).symm.trans
        (hbit.trans (b.gather_order s e k true))
      cases he : b.positive e
      · simpa [he] using eq
      · simpa [he] using eq.symm
  unfold Network.cutEquality antipodalTensor
  by_cases h : ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Give every selected old slot its own port at the corresponding physical
terminal of the profile network. All its internal edges and tables stay local. -/
def expose (G : Network D (Fin D × Bool) (fun _ => w)) : Network D (N.CutPorts S) (N.cutWidths S) where
  Site := G.Site
  Edge := G.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := G.src
  dst := G.dst
  width := G.width
  attach := G.attach ∘ b.terminal
  position := G.position
  in_ball := G.in_ball

/-- The terminal table concatenates the words at its attached slots. -/
def exposeTables {K : Type*} (G : Network D (Fin D × Bool) (fun _ => w))
    (table : G.Tables K) : (b.expose G).Tables K := fun v a x =>
  table v a (fun p k =>
    let z := b.locate p.val k
    x ⟨z.1.val, (congrArg G.attach z.1.property).trans p.property⟩ z.2)

/-- Gathering changes only the numbering of the free bits. -/
theorem value_expose {K : Type*} [CommSemiring K] (G : Network D (Fin D × Bool) (fun _ => w))
    (table : G.Tables K) (s : Ports (N.cutWidths S)) :
    (b.expose G).value (b.exposeTables G table) s = G.value table (b.gather s) := rfl

end Bundle

/-- The actual paid identity of Definition 3.1 produces a pack replacement.
Only attained histograms are included, once each. -/
noncomputable def paidReplacement {K : Type*} [Field K] {m j : ℕ} (p : Pack D P bits K)
    (e : PaidIdentity K D m) (first : Fin D × Bool) (S : Finset p.layout.Edge)
    (b : Bundle p.layout S (j*m)) : Replacement p := by
  let H := Finset.univ.image (@Profile.histogram e.count j)
  let index := (Fintype.equivFin ↥H).symm
  exact {
    cables := S
    count := Fintype.card ↥H
    profile := fun i => b.expose (e.profile j (index i).val)
    entry := fun i => b.exposeTables _ (e.profileTables j (index i).val first)
    joint := fun s => by
      rw [b.cutEquality_gather]
      simp only [Bundle.value_expose]
      rw [index.sum_comp (fun h => (e.profile j h.val).value (e.profileTables j h.val first)
        (b.gather s))]
      exact (e.profile_sum j first (b.gather s)).symm.trans (Finset.sum_coe_sort H _).symm }

/-- Every matched group of intervals can be replaced in any pack, with no
algebraic hypothesis beyond the paid crossing identity itself. -/
theorem paidReplacement_sum {K : Type*} [Field K] {m j : ℕ} (p : Pack D P bits K)
    (e : PaidIdentity K D m) (first : Fin D × Bool) (S : Finset p.layout.Edge)
    (b : Bundle p.layout S (j*m)) (x : Ports bits) :
    p.tensor x = ∑ i, ((paidReplacement p e first S b).branch i).tensor x :=
  (paidReplacement p e first S b).sum_branches x

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenAddressPartition.lean
section

/-!
# Simultaneous replacements at disjoint seed addresses

A seed partition tags each matched interval at both its old endpoints. The
tensor of a disjoint union of profile networks is their ordinary product,
including when their widths and port sets differ from seed to seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A]

/-- Selected cables grouped by seed address. -/
structure AddressPartition (N : Network D P bits) (A : Type) where
  /-- Matched intervals for each seed. -/
  part : A → Finset N.Edge
  /-- A matched interval belongs to just one seed. -/
  unique : ∀ {a b c}, c ∈ part a → c ∈ part b → a = b

namespace AddressPartition

variable (t : AddressPartition N A)

/-- All matched intervals in a combining step. -/
noncomputable def selected : Finset N.Edge := Finset.univ.biUnion t.part

/-- Regard one seed's selected interval as a globally selected interval. -/
def includeEdge (a : A) (e : ↥(t.part a)) : ↥t.selected :=
  ⟨e.val, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, e.property⟩⟩

/-- Including all tagged interval names gives a bijection onto the global names. -/
noncomputable def edgeIndex : (Σ a, ↥(t.part a)) ≃ ↥t.selected :=
  Equiv.ofBijective (fun e => t.includeEdge e.1 e.2) <| by
    constructor
    · rintro ⟨a,e⟩ ⟨b,f⟩ h
      have hval : e.val = f.val := congrArg Subtype.val h
      obtain rfl := t.unique e.property (hval ▸ f.property)
      congr 1; exact Subtype.ext hval
    · rintro ⟨e, he⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp he
      exact ⟨⟨a, e, ha⟩, rfl⟩

/-- A port at one seed retains its old source/destination slot. -/
def includePort (a : A) : N.CutPorts (t.part a) → N.CutPorts t.selected :=
  Sum.map (t.includeEdge a) (t.includeEdge a)

/-- The union of local slot names gives a bijection onto all the cut ends. -/
noncomputable def portIndex : (Σ a, N.CutPorts (t.part a)) ≃ N.CutPorts t.selected :=
  Equiv.ofBijective (fun q => t.includePort q.1 q.2) <| by
    constructor
    · rintro ⟨a, u | u⟩ ⟨b, v | v⟩ h
      · have he : (⟨a,u⟩ : Σ a, ↥(t.part a)) = ⟨b,v⟩ :=
          t.edgeIndex.injective (Sum.inl.inj h)
        cases he
        rfl
      · cases h
      · cases h
      · have he : (⟨a,u⟩ : Σ a, ↥(t.part a)) = ⟨b,v⟩ :=
          t.edgeIndex.injective (Sum.inr.inj h)
        cases he
        rfl
    · rintro (e | e) <;> obtain ⟨⟨a,u⟩, he⟩ := t.edgeIndex.surjective e
      · exact ⟨⟨a,.inl u⟩, congrArg Sum.inl he⟩
      · exact ⟨⟨a,.inr u⟩, congrArg Sum.inr he⟩

/-- Read a seed's interval words from the joint vector of cut slots. -/
def inputs (s : Ports (N.cutWidths t.selected)) (a : A) : Ports (N.cutWidths (t.part a))
  | .inl e => s (.inl (t.includeEdge a e))
  | .inr e => s (.inr (t.includeEdge a e))

/-- The joint wire tensor is exactly the product of the wire equalities at the seeds. -/
theorem equality_product {R : Type*} [CommSemiring R] (s : Ports (N.cutWidths t.selected)) :
    N.cutEquality t.selected s = ∏ a, (N.cutEquality (t.part a) (t.inputs s a) : R) := by
  unfold Network.cutEquality
  rw [Fintype.prod_boole]
  have he : ((fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)) ↔
      ∀ a, (fun e : ↥(t.part a) => t.inputs s a (.inl e)) = fun e => t.inputs s a (.inr e) := by
    constructor
    · intro h a; funext e; exact congrFun h (t.includeEdge a e)
    · intro h; funext e
      obtain ⟨⟨a,u⟩, rfl⟩ := t.edgeIndex.surjective e
      exact congrFun (h a) u
  by_cases h : (fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))

/-- Disjoint union of the seed gadgets, exposing ports indexed by the global cut. -/
noncomputable def parallel : Network D (N.CutPorts t.selected) (N.cutWidths t.selected) where
  Site := Σ a, (G a).Site
  Edge := Σ a, (G a).Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨e.1, (G e.1).src e.2⟩
  dst e := ⟨e.1, (G e.1).dst e.2⟩
  width e := (G e.1).width e.2
  attach q := let z := t.portIndex.symm q; ⟨z.1, (G z.1).attach z.2⟩
  position v := (G v.1).position v.2
  in_ball v := (G v.1).in_ball v.2

/-- The global port for a local endpoint still attaches at that endpoint's chosen site. -/
theorem attach_include (a : A) (q : N.CutPorts (t.part a)) :
    (t.parallel G).attach (t.includePort a q) = ⟨a, (G a).attach q⟩ := by
  let attach := fun z : Σ a, N.CutPorts (t.part a) => (⟨z.1, (G z.1).attach z.2⟩ : Σ a, (G a).Site)
  exact congrArg attach (t.portIndex.symm_apply_apply ⟨a,q⟩)

variable {R : Type*} [CommSemiring R]

/-- Tables on the disjoint union read only the tagged local cables and old endpoint slots. -/
noncomputable def parallelTables (table : ∀ a, (G a).Tables R) : (t.parallel G).Tables R := by
  intro v z x
  rcases v with ⟨a,v⟩
  apply table a v
  · intro e; exact z ⟨⟨a,e.val⟩, e.property.imp (congrArg (Sigma.mk a)) (congrArg (Sigma.mk a))⟩
  · rintro ⟨q | q, h⟩
    · exact x ⟨t.includePort a (.inl q), (t.attach_include G a _).trans (congrArg (Sigma.mk a) h)⟩
    · exact x ⟨t.includePort a (.inr q), (t.attach_include G a _).trans (congrArg (Sigma.mk a) h)⟩

/-- Actual independent assignments at each seed factor the tensor of their parallel union. -/
theorem parallel_value (table : ∀ a, (G a).Tables R) (s : Ports (N.cutWidths t.selected)) :
    (t.parallel G).value (t.parallelTables G table) s =
      ∏ a, (G a).value (table a) (t.inputs s a) := by
  let e : (t.parallel G).Assignment ≃ ∀ a, (G a).Assignment :=
    Equiv.piCurry fun a (c : (G a).Edge) => Fin ((G a).width c) → Bool
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro z
  refine (Fintype.prod_sigma (fun v : Σ a, (G a).Site =>
    (t.parallel G).read (t.parallelTables G table) z s v)).trans ?_
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (table a v _)
  funext q
  rcases q with ⟨q | q, h⟩ <;> rfl

end AddressPartition
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenAddressReplacement.lean
section

/-!
# Exact combining step for all seed addresses

One public profile is a tuple of attained histograms, one per seed. The
combined profile network has one physical copy of the appropriate selector
wiring at each seed; its internal wire assignments remain private.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)

/-- Public counts at each seed: the histogram must be attained by a word of
the matched block length, including the unique empty word at an empty match. -/
abbrev ProfileCounts := ∀ a : A, ↥(Finset.univ.image (@Profile.histogram e.count (j a)))

omit [Fintype A] in
/-- Counts in an attained histogram sum to the number of matched blocks. -/
theorem profileCounts_total (q : ProfileCounts e j) (a : A) :
    ∑ u, (q a).val u = j a := by
  obtain ⟨word, _, hw⟩ := Finset.mem_image.mp (q a).property
  rw [← hw]
  simpa using (Profile.cableWidth word rfl (fun _ => 1)).symm

variable {p : Pack D P bits K} (t : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (t.part a) (j a * m))

/-- Concrete local histogram network on the slots exposed by this seed. -/
noncomputable def seedNetwork (q : ProfileCounts e j) (a : A) :=
  (b a).expose (e.profile (j a) (q a).val)

/-- Local tables that enforce the histogram and the order of the selected old slots. -/
noncomputable def seedTables (first : Fin D × Bool) (q : ProfileCounts e j) (a : A) :
    (seedNetwork e j t b q a).Tables K :=
  (b a).exposeTables _ (e.profileTables (j a) (q a).val first)

/-- Product of all physical seed networks realizes the joint wire equality
when summed over all public profile tuples. -/
theorem sum_seedNetworks (first : Fin D × Bool) (s : Ports (p.layout.cutWidths t.selected)) :
    p.layout.cutEquality t.selected s = ∑ q : ProfileCounts e j,
      (t.parallel (seedNetwork e j t b q)).value
        (t.parallelTables (seedNetwork e j t b q) (seedTables e j t b first q)) s := by
  rw [t.equality_product]
  simp only [AddressPartition.parallel_value]
  let H := fun a => Finset.univ.image (@Profile.histogram e.count (j a))
  let val := fun a (q : ↥(H a)) =>
    (e.profile (j a) q.val).value (e.profileTables (j a) q.val first) ((b a).gather (t.inputs s a))
  have hsum (a : A) : p.layout.cutEquality (t.part a) (t.inputs s a) = ∑ q : ↥(H a), val a q := by
    rw [(b a).cutEquality_gather]
    exact (e.profile_sum (j a) first _).symm.trans (Finset.sum_coe_sort (H a) _).symm
  simp_rw [hsum, Fintype.prod_sum]
  rfl

/-- One simultaneous shortening operation. Its choices depend only on the
public tuple of histogram counts. -/
noncomputable def combineSeeds (first : Fin D × Bool) : Replacement p := by
  let ix := (Fintype.equivFin (ProfileCounts e j)).symm
  exact {
    cables := t.selected
    count := Fintype.card (ProfileCounts e j)
    profile i := t.parallel (seedNetwork e j t b (ix i))
    entry i := t.parallelTables _ (seedTables e j t b first (ix i))
    joint s := (sum_seedNetworks e j t b first s).trans (ix.sum_comp (fun q =>
      (t.parallel (seedNetwork e j t b q)).value
        (t.parallelTables _ (seedTables e j t b first q)) s)).symm }

/-- The concrete output pack indexed directly by its public histogram tuple. -/
noncomputable def seedOutput (first : Fin D × Bool) (q : ProfileCounts e j) : Pack D P bits K :=
  let G := t.parallel (seedNetwork e j t b q)
  let T := t.parallelTables (seedNetwork e j t b q) (seedTables e j t b first q)
  ⟨(p.layout.cut t.selected).sew G, (p.layout.cut t.selected).sewTables G
    (p.layout.cutTables t.selected p.table) T⟩

/-- The direct histogram indexing gives exactly the summands of the adaptive step. -/
theorem branch_eq_seedOutput (first : Fin D × Bool) (i : Fin (Fintype.card (ProfileCounts e j))) :
    (combineSeeds e j t b first).branch i =
      seedOutput e j t b first ((Fintype.equivFin (ProfileCounts e j)).symm i) := rfl

/-- The pointwise pack identity, summed over the public count tuples themselves. -/
theorem sum_seedOutputs (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ q : ProfileCounts e j, (seedOutput e j t b first q).tensor x :=
  p.layout.value_replace t.selected p.table _ _ (sum_seedNetworks e j t b first) x

/-- Independent simultaneous profile choices give an exact sum of actual
full packs, valid under every assignment to the original free connections. -/
theorem combineSeeds_exact (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ i, ((combineSeeds e j t b first).branch i).tensor x :=
  (combineSeeds e j t b first).sum_branches x

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenBundleCost.lean
section

/-!
# The saving of the physical histogram network after insertion

A bundle can be assembled from any finite set of intervals with the
required width in each direction. Sorting the public cable names and
then the within-cable indices gives the common order used at both ends.
After placement, the saving includes each interval's individual hooks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Bundle

open Crossing Epoch
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {S : Finset N.Edge} {w : ℕ}

/-- Sort matched intervals by cable name, then by the bit index within a cable.
Matching the width in each axis suffices to construct a bundle. -/
noncomputable def sorted [LinearOrder N.Edge] (axis : ↥S → Fin D) (positive : ↥S → Bool)
    (hw : ∀ d, (∑ e : {e : ↥S // axis e = d}, N.width e.val.val) = w) : Bundle N S w where
  axis := axis
  positive := positive
  order d :=
    let W := Σₗ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)
    (Fintype.orderIsoFinOfCardEq W (by
      change Fintype.card (Σ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)) = w
      simpa using hw d)).symm.toEquiv

/-- Width in each matched direction is the common terminal width. -/
theorem axisWidth (b : Bundle N S w) (d : Fin D) :
    (∑ e : {e : ↥S // b.axis e = d}, N.width e.val.val) = w := by
  simpa using Fintype.card_congr (b.order d)

/-- Matched bit width, with one copy per old cable. -/
theorem totalWidth (b : Bundle N S w) : (∑ e : ↥S, N.width e.val) = D * w := by
  rw [← Fintype.sum_fiberwise b.axis (fun e : ↥S => N.width e.val)]
  simp [b.axisWidth]

/-- Width delivered to the replacement, counting both endpoint hooks. -/
theorem hookWidth (b : Bundle N S w) :
    (∑ p : N.CutPorts S, (N.cutWidths S p : ℝ)) = 2 * (D : ℝ) * w := by
  rw [Fintype.sum_sum_type]
  have h : (∑ e : ↥S, (N.width e.val : ℝ)) = (D : ℝ) * w := by exact_mod_cast b.totalWidth
  change (∑ e : ↥S, (N.width e.val : ℝ)) + (∑ e : ↥S, (N.width e.val : ℝ)) = _
  linarith only [h]

/-- For equal-length old segments the matched length is exactly half the
segment length times the sum of the widths of the individual endpoint hooks. -/
theorem selectedLength_eq {H : Type*} [PseudoMetricSpace H] (b : Bundle N S w) (place : N.Site → H) (s : ℝ)
    (hlen : ∀ e : ↥S, dist (place (N.src e.val)) (place (N.dst e.val)) = 2*s) :
    selectedLength N place S = s * ∑ p : N.CutPorts S, (N.cutWidths S p : ℝ) := by
  unfold selectedLength
  simp_rw [hlen]
  rw [← Finset.sum_mul, b.hookWidth]
  have h : (∑ e : ↥S, (N.width e.val : ℝ)) = (D : ℝ) * w := by exact_mod_cast b.totalWidth
  rw [h]; ring

variable {I : Type*} [Fintype I]

/-- Each paid identity admits a single strictly positive saving and radius
for every group of matched intervals and every attained histogram. The charged
output is the sewn network on the original external ports. -/
theorem paid_host_saving {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ s ∈ Set.Icc (0 : ℝ) h,
      ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits)
        (place : N.Site → HyperbolicHost I) (charged : N.Edge → Bool) (S : Finset N.Edge),
      (∀ c ∈ S, charged c = true) → ∀ j (b : Bundle N S (j*m))
        (hist : Fin e.count → ℕ), (∑ a, hist a) = j →
      ∀ (axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))
        (center : HyperbolicHost I),
      (∀ c : ↥S, dist (place (N.src c.val)) (place (N.dst c.val)) = 2*s) →
      (∀ q : N.CutPorts S, dist (oldEndpoint N S place q)
        (shiftTo center (productLine (axes (antipodalPosition (b.terminal q))) s)) ≤ ν/4*s) →
      let G := b.expose (e.profile j hist)
      let sites := fun v => shiftTo center (productChart (s • axes (G.position v)))
      chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) ≤
        chargedLength N place charged - (ν/2) * selectedLength N place S := by
  obtain ⟨ν, hν, hbudget⟩ := e.profile_uniform_saving hD hm
  obtain ⟨h, hh, hscale⟩ := place_profile_saving (I := I) hν
  refine ⟨ν, hν, h, hh, ?_⟩
  intro s hs P bits N place charged S hc j b hist hj axes center hlen hnear G sites
  apply chargedLength_replace_le N place charged S hc G sites
  have hcost : G.cost ≤ (1-ν) * ∑ q : N.CutPorts S, (N.cutWidths S q : ℝ) := by
    rw [b.hookWidth, Nat.cast_mul]
    change (e.profile j hist).cost ≤ _
    convert hbudget j hist hj using 1
    ring
  have hnear' (q : N.CutPorts S) : dist (oldEndpoint N S place q)
      (shiftTo center (productLine (axes (G.position (G.attach q))) s)) ≤ ν/4*s := by
    change dist _ (shiftTo center (productLine
      (axes ((e.profile j hist).position ((e.profile j hist).attach (b.terminal q)))) s)) ≤ _
    rw [e.profile_placedAt j hist (b.terminal q)]
    exact hnear q
  have hactual := hscale s hs G axes center (oldEndpoint N S place) hcost hnear'
  rw [b.selectedLength_eq place s hlen]
  simpa only [mul_assoc] using hactual

end Shortening.Bundle

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenAddressCost.lean
section

/-!
# Charged length of a simultaneous profile replacement

The joint profile retains the unselected part of the exterior once. Its
other cables partition into hooks and internal profile cables at the
individual seed addresses, including their selector wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A] {H : Type*} [PseudoMetricSpace H] (t : AddressPartition N A)
variable (place : N.Site → H)
variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
variable (sites : ∀ a, (G a).Site → H)

/-- Independent seed networks keep their own site placements. -/
def AddressPartition.parallelSites : (t.parallel G).Site → H :=
  fun v => sites v.1 v.2

/-- The selected old length is the sum over seeds. -/
theorem AddressPartition.selectedLength_sum :
    selectedLength N place t.selected = ∑ a, selectedLength N place (t.part a) := by
  let f := fun c : ↥t.selected => (N.width c.val : ℝ) * dist (place (N.src c.val)) (place (N.dst c.val))
  exact (t.edgeIndex.sum_comp f).symm.trans (Fintype.sum_sigma _)

/-- Internal charged cost of the joint profile is the sum over seed gadgets. -/
theorem AddressPartition.placedCost_parallel :
    placedCost (t.parallel G) (t.parallelSites G sites) = ∑ a, placedCost (G a) (sites a) :=
  Fintype.sum_sigma _

/-- Each endpoint hook belongs to the unique seed that selected its interval. -/
theorem AddressPartition.hookCost_parallel :
    hookCost (t.parallel G) (t.parallelSites G sites) (oldEndpoint N t.selected place) =
      ∑ a, hookCost (G a) (sites a) (oldEndpoint N (t.part a) place) := by
  let f := fun q : N.CutPorts t.selected => (N.cutWidths t.selected q : ℝ) *
    dist (oldEndpoint N t.selected place q) (t.parallelSites G sites ((t.parallel G).attach q))
  refine (t.portIndex.sum_comp f).symm.trans ((Fintype.sum_sigma _).trans ?_)
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro q _
  change f (t.includePort a q) = _
  dsimp only [f]
  rw [t.attach_include G a q]
  cases q <;> rfl

/-- One profile's actual charged output: it loses all matched old wires and
pays for all hooks and profile interiors. -/
theorem AddressPartition.chargedLength_parallel (charged : N.Edge → Bool)
    (hc : ∀ a c, c ∈ t.part a → charged c = true) :
    chargedLength ((N.cut t.selected).sew (t.parallel G))
        (Sum.elim place (t.parallelSites G sites)) (profileCharges N t.selected _ charged) =
      chargedLength N place charged - (∑ a, selectedLength N place (t.part a)) +
        ∑ a, (placedCost (G a) (sites a) + hookCost (G a) (sites a) (oldEndpoint N (t.part a) place)) := by
  have hall (c : N.Edge) (hc' : c ∈ t.selected) : charged c = true := by
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hc'
    exact hc a c ha
  rw [chargedLength_replace N place charged t.selected hall, t.selectedLength_sum place,
    t.placedCost_parallel, t.hookCost_parallel, Finset.sum_add_distrib]

/-- Geometric data selected by the motion and bin at a single seed. -/
structure SeedChart (I : Type*) [Fintype I] (D : ℕ) where
  /-- Half the common length of matched segments. -/
  radius : ℝ
  /-- Directions of the representative orthogonal crossing. -/
  axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ)
  /-- Representative center in the lifted host. -/
  center : HyperbolicHost I

variable {I : Type*} [Fintype I]

/-- Actual host position of an inserted site. -/
noncomputable def SeedChart.atSite (c : SeedChart I D) (z : EuclideanSpace ℝ (Fin D)) :=
  shiftTo c.center (productChart (c.radius • c.axes z))

/-- Canonical endpoint toward which an old slot is hooked. -/
noncomputable def SeedChart.atTerminal (c : SeedChart I D) (q : Fin D × Bool) :=
  shiftTo c.center (productLine (c.axes (antipodalPosition q)) c.radius)

variable {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) (j : A → ℕ)
variable (p : Pack D P bits K) (u : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (u.part a) (j a * m))

/-- Total charged length of the actual network for a joint histogram tuple. -/
noncomputable def combinedLength (oldSites : p.layout.Site → HyperbolicHost I)
    (charged : p.layout.Edge → Bool) (charts : A → SeedChart I D) (q : ProfileCounts e j) : ℝ :=
  let nets := seedNetwork e j u b q
  let host := fun a v => (charts a).atSite ((nets a).position v)
  chargedLength ((p.layout.cut u.selected).sew (u.parallel nets))
    (Sum.elim oldSites (u.parallelSites nets host)) (profileCharges p.layout u.selected _ charged)

/-- For every simultaneous profile, the sewn pack saves a fixed fraction
of the sum of the actually matched old lengths. The constants precede
the pack, seed addresses, subdivisions, and public counts. -/
theorem combinedLength_saving (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {A : Type} [Fintype A] (u : AddressPartition p.layout A)
      (j : A → ℕ) (b : ∀ a, Bundle p.layout (u.part a) (j a * m))
      (oldSites : p.layout.Site → HyperbolicHost I) (charged : p.layout.Edge → Bool)
      (charts : A → SeedChart I D),
      (∀ a, (charts a).radius ∈ Set.Icc (0 : ℝ) h) →
      (∀ a c, c ∈ u.part a → charged c = true) →
      (∀ a (c : ↥(u.part a)), dist (oldSites (p.layout.src c.val)) (oldSites (p.layout.dst c.val)) =
        2*(charts a).radius) →
      (∀ a (q : p.layout.CutPorts (u.part a)), dist (oldEndpoint p.layout (u.part a) oldSites q)
        ((charts a).atTerminal ((b a).terminal q)) ≤ ν/4*(charts a).radius) →
      ∀ q : ProfileCounts e j, combinedLength e j p u b oldSites charged charts q ≤
        chargedLength p.layout oldSites charged - (ν/2) * ∑ a, selectedLength p.layout oldSites (u.part a) := by
  obtain ⟨ν, hν, h, hh, save⟩ := Bundle.paid_host_saving (I := I) e hD hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro P bits p A _ u j b oldSites charged charts hr hc hl hn q
  let nets := seedNetwork e j u b q
  let sites := fun a v => (charts a).atSite ((nets a).position v)
  have hlocal (a : A) : placedCost (nets a) (sites a) +
      hookCost (nets a) (sites a) (oldEndpoint p.layout (u.part a) oldSites) ≤
      selectedLength p.layout oldSites (u.part a) - ν/2 * selectedLength p.layout oldSites (u.part a) := by
    have h' := save (charts a).radius (hr a) p.layout oldSites charged (u.part a) (hc a)
      (j a) (b a) (q a).val (profileCounts_total e j q a) (charts a).axes (charts a).center (hl a) (hn a)
    have hx := chargedLength_replace p.layout oldSites charged (u.part a) (hc a) (nets a) (sites a)
    change chargedLength ((p.layout.cut (u.part a)).sew (nets a)) (Sum.elim oldSites (sites a))
      (profileCharges p.layout (u.part a) (nets a) charged) ≤ _ at h'
    linarith only [hx, h']
  unfold combinedLength
  rw [u.chargedLength_parallel oldSites nets sites charged hc]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ => hlocal a
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
  linarith only [ht]

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochProfileWidth.lean
section

/-!
# Width entering a tile after sewing the selected profile

The sum below is over actual physical edges of the replacement pack. Each
selected interval contributes two endpoint hooks, each seed contributes its
finite profile network, and each unselected interval is retained just once.
Thus the weighted output count in a tile is bounded by the input count in
its neighboring donor addresses times a constant fixed before the pack
size, widths or histogram choices are given.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A]

/-- Total hook and internal-profile width created per matched block, uniformly
over every attainable histogram of every size. -/
noncomputable def profileWidthBound (e : PaidIdentity K D m) : ℕ :=
  2*D*m + Fintype.card (Fin D × Bool) * Nat.clog 2 e.count +
    (∑ _ : Fin D × Bool, m) + ∑ a, ∑ x, (e.net a).width x

omit [Fintype A] in
/-- Hook widths and actual profile-internal widths at one seed are at most the
matched block count times the fixed width bound. -/
theorem seed_width_le (e : PaidIdentity K D m) (j : A → ℕ) {p : Pack D P bits K}
    (t : AddressPartition p.layout A) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
    (q : ProfileCounts e j) (a : A) :
    (∑ k, p.layout.cutWidths (t.part a) k) +
      (∑ x, (seedNetwork e j t b q a).width x) ≤ profileWidthBound e * j a := by
  have hhook : (∑ k, p.layout.cutWidths (t.part a) k) = 2 * D * (j a*m) := by
    exact_mod_cast (b a).hookWidth
  have hsum := profileCounts_total e j q a
  have terminal_ball (port : Fin D × Bool) : ‖antipodalPosition port‖ ≤ 1 := by
    rcases port with ⟨i,v⟩; cases v <;> simp [antipodalPosition]
  have hnet := Profile.totalWidth e.net antipodalPosition terminal_ball (j a) (q a).val hsum
  have hfactor (i : Fin e.count) : (q a).val i ≤ j a :=
    (single_le_sum (f := (q a).val) (fun k _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum
  have hbound : (∑ i, (q a).val i * ∑ x, (e.net i).width x) ≤
      j a * (∑ i, ∑ x, (e.net i).width x) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hfactor i)
  change _ + (∑ x, (Profile.network e.net antipodalPosition terminal_ball (j a) (q a).val).width x) ≤ _
  rw [hhook,hnet]
  unfold profileWidthBound
  linarith only [hbound]

/-- Width of edges selected by a test, such as positive-length charged
midpoint incidences in one output tile. -/
noncomputable def testedWidth {E : Type*} [Fintype E] (width : E → ℕ) (test : E → Prop) : ℕ :=
  ∑ e, if test e then width e else 0

/-- Width of active old intervals at each actual address. -/
noncomputable def addressWidth {E : Type*} [Fintype E] (width : E → ℕ)
    (active : E → Prop) (addr : E → A) (a : A) : ℕ :=
  testedWidth width (fun x => active x ∧ addr x = a)

omit [Fintype A] in
private theorem testedWidth_near {E : Type*} [Fintype E] (width : E → ℕ) (active : E → Prop)
    (addr : E → A) (near : Finset A) :
    testedWidth width (fun e => active e ∧ addr e ∈ near) =
      ∑ a ∈ near, addressWidth width active addr a := by
  unfold addressWidth testedWidth
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases he : active e <;> simp [he]

variable (e : PaidIdentity K D m) (j : A → ℕ) {p : Pack D P bits K}
  (t : AddressPartition p.layout A) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
  (q : ProfileCounts e j)

/-- The concrete sewn output layout of a joint histogram choice. -/
noncomputable abbrev sewnProfile := (p.layout.cut t.selected).sew (t.parallel (seedNetwork e j t b q))

/-- Each old retained cable and each new charged hook or profile edge is
charged to a nearby donor address. In particular a single occupied bin with
a large bundle is counted at its full width. -/
theorem sewnProfile_width_le
    (active : p.layout.Edge → Prop) (addr : p.layout.Edge → A) (donor : Equiv.Perm A)
    (near : Finset A) (post : (sewnProfile e j t b q).Edge → Prop)
    (hretain : ∀ x : {x : p.layout.Edge // x ∉ t.selected}, post (.inr (.inl x)) →
      active x.val ∧ addr x.val ∈ near)
    (hhook : ∀ a k, post (.inl (t.includePort a k)) → donor a ∈ near)
    (hnew : ∀ a x, post (.inr (.inr ⟨a,x⟩)) → donor a ∈ near)
    (hwidth : ∀ a, j a ≤ addressWidth p.layout.width active addr (donor a)) :
    testedWidth (sewnProfile e j t b q).width post ≤
      (1 + profileWidthBound e) * ∑ a ∈ near, addressWidth p.layout.width active addr a := by
  classical
  let count := addressWidth p.layout.width active addr
  let nets := seedNetwork e j t b q
  let keep (x : {x : p.layout.Edge // x ∉ t.selected}) :=
    if post (.inr (.inl x)) then p.layout.width x.val else 0
  let hook (k : p.layout.CutPorts t.selected) :=
    if post (.inl k) then p.layout.cutWidths t.selected k else 0
  let new (a : A) (x : (nets a).Edge) :=
    if post (.inr (.inr ⟨a,x⟩)) then (nets a).width x else 0
  have hdecomp : testedWidth (sewnProfile e j t b q).width post =
      (∑ x, keep x) + ∑ a, ((∑ k, hook (t.includePort a k)) + ∑ x, new a x) := by
    change (∑ x : p.layout.CutPorts t.selected ⊕
      ({x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge)),
      if post x then (sewnProfile e j t b q).width x else 0) = _
    rw [Fintype.sum_sum_type]
    change (∑ k, hook k) + (∑ x : {x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge),
      if post (.inr x) then (sewnProfile e j t b q).width (.inr x) else 0) = _
    rw [Fintype.sum_sum_type (fun x : {x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge) =>
      if post (.inr x) then (sewnProfile e j t b q).width (.inr x) else 0)]
    change (∑ k, hook k) + ((∑ x, keep x) + ∑ x : Σ a, (nets a).Edge, new x.1 x.2) = _
    rw [← Equiv.sum_comp t.portIndex hook, Fintype.sum_sigma, Fintype.sum_sigma, sum_add_distrib]
    change (∑ a, ∑ k, hook (t.includePort a k)) + ((∑ x, keep x) + ∑ a, ∑ x, new a x) = _
    omega
  have hkeep : (∑ x, keep x) ≤ ∑ a ∈ near, count a := by
    let f (x : p.layout.Edge) := if active x ∧ addr x ∈ near then p.layout.width x else 0
    have hp (x : {x : p.layout.Edge // x ∉ t.selected}) : keep x ≤ f x.val := by
      dsimp [keep, f]
      by_cases h : post (.inr (.inl x))
      · simp [h,hretain x h]
      · simp [h]
    calc
      _ ≤ ∑ x : {x : p.layout.Edge // x ∉ t.selected}, f x.val := sum_le_sum fun x _ => hp x
      _ ≤ ∑ x, f x := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ t.selected) f]
        exact Nat.le_add_right _ _
      _ = ∑ a ∈ near, count a := by
        rw [← testedWidth_near p.layout.width active addr near]
        apply sum_congr rfl
        intro x _
        by_cases hx : active x ∧ addr x ∈ near <;> simp [f,hx]
  have hparts (a : A) :
      (∑ k, hook (t.includePort a k)) + (∑ x, new a x) ≤
        if donor a ∈ near then profileWidthBound e * count (donor a) else 0 := by
    by_cases hn : donor a ∈ near
    · rw [ite_eq_left hn]
      apply le_trans _ (le_trans (seed_width_le e j t b q a) (Nat.mul_le_mul_left _ (hwidth a)))
      apply Nat.add_le_add
      · apply sum_le_sum
        intro k _
        have hk : p.layout.cutWidths t.selected (t.includePort a k) = p.layout.cutWidths (t.part a) k :=
          by cases k <;> rfl
        dsimp only [hook]
        rw [hk]
        split_ifs <;> omega
      · apply sum_le_sum
        intro x _
        change (if post (.inr (.inr ⟨a,x⟩)) then (nets a).width x else 0) ≤ (nets a).width x
        split_ifs <;> omega
    · have hh (k) : ¬post (.inl (t.includePort a k)) := fun h => hn (hhook a k h)
      have hN (x : (nets a).Edge) : ¬post (.inr (.inr ⟨a,x⟩)) := fun h => hn (hnew a x h)
      simp [hn,hook,new,hh,hN]
  have hsum := sum_le_sum (s := univ) fun a _ => hparts a
  have hdonor : (∑ a, if donor a ∈ near then profileWidthBound e * count (donor a) else 0) =
      profileWidthBound e * ∑ a ∈ near, count a := by
    rw [Equiv.sum_comp donor (fun a => if a ∈ near then profileWidthBound e * count a else 0)]
    rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter, mul_sum]
  rw [hdecomp, add_mul, one_mul]
  exact Nat.add_le_add hkeep (hsum.trans_eq hdonor)

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochLocalRecords.lean
section

/-!
# Local descriptor and expanded counts

Each local box, cable end, and external interval occupies a public record.
The expanded count adds the widths read there, private payloads and individual
uses of term tables. Additional prior records and their associated payloads
can be charged to their retained sites. Counting the ends separately is
essential: a long uncharged wire need not have its other end nearby.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {T : Type*}

/-- Charge of a descriptor carrying the given number of extra words or bits.
The public mode ignores all payloads. -/
def recordCost (expanded : Bool) (width : ℕ) := 1 + if expanded then width else 0

/-- A box contains any previous local histories and data attributed to this
site, in addition to its own mandatory public descriptor. -/
def boxCost (expanded : Bool) (prior payload : ℕ) := prior + recordCost expanded payload

/-- Total cost of all the physical records whose incident site passes the
tile test. Separate tests on the two ends support nonlocal uncharged wires. -/
noncomputable def localRecords (N : Network D P bits) (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) : ℕ :=
  testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
  testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (N.src e)) +
  testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (N.dst e)) +
  testedWidth (fun i => recordCost expanded (bits i)) (fun i => test (N.attach i))

private theorem aggregate_testedWidth {E : Type*} [Fintype E] (weight : E → ℕ) (addr : E → T) (near : Finset T) :
      testedWidth weight (fun x => addr x ∈ near) = ∑ o ∈ near, testedWidth weight (fun x => addr x = o) := by
  classical
  unfold testedWidth
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

/-- Cost on any set of input tiles is the sum of the separate tile costs,
including all retained boxes and both physical cable ends. -/
theorem localRecords_near (N : Network D P bits) (expanded : Bool) (prior payload : N.Site → ℕ)
    (tile : N.Site → T) (near : Finset T) :
    localRecords N expanded prior payload (fun v => tile v ∈ near) =
      ∑ o ∈ near, localRecords N expanded prior payload (fun v => tile v = o) := by
  classical
  simp only [localRecords, sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (aggregate_testedWidth _ tile near) (aggregate_testedWidth _ (fun e => tile (N.src e)) near))
    (aggregate_testedWidth _ (fun e => tile (N.dst e)) near))
    (aggregate_testedWidth _ (fun i => tile (N.attach i)) near)

/-- Passing from a parent cable to its `J` ordered bands charges its widths
exactly once, even when the table materializes records for empty bands. -/
theorem bands_localRecords {J : Type} [Fintype J] [Nonempty J] (N : Network D P bits)
    (label : ∀ e : N.Edge, Fin (N.width e) → J) (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords (N.bands label) expanded prior payload test ≤
      Fintype.card J * localRecords N expanded prior payload test := by
  classical
  let C := Fintype.card J
  have hC : 1 ≤ C := Fintype.card_pos
  have he (get : N.Edge → N.Site) :
      (∑ eb : N.Edge × J, if test (get eb.1) then recordCost expanded ((N.bands label).width eb) else 0) ≤
        C * testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (get e)) := by
    rw [Fintype.sum_prod_type, testedWidth, mul_sum]
    apply sum_le_sum
    intro e _
    by_cases ht : test (get e)
    · simp only [ht,ite_true]
      cases expanded with
      | false => simp [recordCost,C]
      | true =>
        simp only [recordCost, ite_true, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
          mul_one, N.sum_bands_width label e, mul_add]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hC) C
    · simp [ht]
  let boxes := testedWidth (fun v => boxCost expanded (prior v) (payload v)) test
  let ports := testedWidth (fun i => recordCost expanded (bits i)) (fun i => test (N.attach i))
  have hbox := Nat.le_mul_of_pos_left boxes hC
  have hport := Nat.le_mul_of_pos_left ports hC
  have hs := he N.src
  have hd := he N.dst
  change boxes + _ + _ + ports ≤ C * (boxes + _ + _ + ports)
  simp only [mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbox hs) hd) hport

/-- All public box and cable-end records introduced by one fixed profile. -/
noncomputable def profileDescriptorBound {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) :=
  Fintype.card ((e.profile 0 (fun _ => 0)).Site) +
    2 * Fintype.card ((e.profile 0 (fun _ => 0)).Edge)

/-- Local factor uses implicit at the banks. The same profile table is used
once per occurrence in its term subsequence. -/
def bankUses {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).Site → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr ⟨i,_⟩) => p i

/-- Uniform bound on expanded individual bank uses at one seed. -/
theorem sum_bankUses_le {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (j : ℕ) (q : Fin e.count → ℕ) (hq : ∑ i, q i = j) :
    ∑ v, bankUses e j q v ≤ j * ∑ i, Fintype.card (e.net i).Site := by
  change (∑ v : Unit ⊕ ((Fin D × Bool) ⊕ (Σ i, (e.net i).Site)), bankUses e j q v) ≤ _
  rw [Fintype.sum_sum_type (fun v : Unit ⊕ ((Fin D × Bool) ⊕ (Σ i, (e.net i).Site)) => bankUses e j q v),
    Fintype.sum_sum_type (fun v : (Fin D × Bool) ⊕ (Σ i, (e.net i).Site) =>
    bankUses e j q (.inr v)), Fintype.sum_sigma]
  simp only [bankUses, sum_const_zero, zero_add, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  exact sum_le_sum fun i _ => (Nat.mul_le_mul_left _ ((single_le_sum (f := q) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq hq)).trans_eq (Nat.mul_comm _ _)

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridCells.lean
section

/-! # Public Cayley cells for the private routes of Proposition 7.2

A cell and a generator index determine each channel and its two endpoints, whether or
not a private route uses the channel. Packing uses the private hop directions and their
congestion bound. The local record count charges both ends separately, including loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] [Fintype J]
variable (cell : N.Site → G) (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (H : ℕ)

/-- The directed cable numbered `(g,j)` runs from `g` to `g * step j`. -/
noncomputable abbrev cayleyGrid : Network D P bits :=
  (N.cellNetwork cell position).uniformGrid (fun q : G × J => q.1) (fun q => q.1 * step q.2) H

/-- Load counted at a cell's source ends on the distinct-cell wires. -/
noncomputable def crossingLoad (g : G) : ℕ :=
  ∑ e : N.CrossingEdge cell, if cell (N.src e.val) = g then N.width e.val else 0

/-- Choose a neighbor label privately for each crossing hop. A bound on the outgoing
width at a cell bounds the load of every one of its directed cables. -/
noncomputable def cayleyPacking
    (neighbor : ∀ e : N.CrossingEdge cell, ∃ j, cell (N.src e.val) * step j = cell (N.dst e.val))
    (congestion : ∀ g, N.crossingLoad cell g ≤ H) :
    (N.cellNetwork cell position).ChannelPacking (fun q : G × J => q.1)
      (fun q => q.1 * step q.2) H := by
  let ch (e : N.CrossingEdge cell) : G × J := (cell (N.src e.val), (neighbor e).choose)
  refine ⟨ch, fun _ => rfl, fun e => (neighbor e).choose_spec, fun q => ?_⟩
  have hsum : (∑ e : {e : N.CrossingEdge cell // ch e = q}, N.width e.val.val) =
      ∑ e : N.CrossingEdge cell, if ch e = q then N.width e.val else 0 := by
    rw [← sum_filter, sum_subtype (p := fun e => ch e = q) _ (fun _ => by simp)]
  apply le_trans (b := ∑ e : {e : N.CrossingEdge cell // ch e = q}, N.width e.val.val)
  · exact (sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl).le
  rw [hsum]
  apply le_trans _ (congestion q.1)
  apply sum_le_sum
  intro e _
  by_cases he : ch e = q
  · simp [he, show cell (N.src e.val) = q.1 from congrArg Prod.fst he]
  · simp [he]

/-- The cell boxes and all public neighbor cables together compute the original fine
network on the same external input. -/
theorem value_cayleyGrid {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports bits)
    (neighbor : ∀ e : N.CrossingEdge cell, ∃ j, cell (N.src e.val) * step j = cell (N.dst e.val))
    (congestion : ∀ g, N.crossingLoad cell g ≤ H) :
    (N.cayleyGrid cell position step H).value
      ((N.cayleyPacking cell position step H neighbor congestion).tables
        (N.cellTables cell position table)) x = N.value table x :=
  ((N.cayleyPacking cell position step H neighbor congestion).value_uniformGrid _ x).trans
    (N.value_cellNetwork cell position table x)

/-- Subdivide the original routes, retain same-cell hops in their boxes, and pack the
remaining wires into the public grid. The output tensor is unchanged for every input. -/
theorem exists_grid_of_routes {R : Type*} [CommSemiring R] (table : N.Tables R)
    (routes : N.WireRoutes) (cells : (N.subdivide routes).Site → G)
    (neighbor : ∀ e : (N.subdivide routes).CrossingEdge cells,
      ∃ j, cells ((N.subdivide routes).src e.val) * step j = cells ((N.subdivide routes).dst e.val))
    (congestion : ∀ g, (N.subdivide routes).crossingLoad cells g ≤ H) :
    ∃ table' : ((N.subdivide routes).cayleyGrid cells position step H).Tables R,
      ∀ x, ((N.subdivide routes).cayleyGrid cells position step H).value table' x = N.value table x :=
  ⟨_, fun x => ((N.subdivide routes).value_cayleyGrid cells position step H
    (N.subdivideTables routes table) x neighbor congestion).trans (N.value_subdivide routes table x)⟩

/-- Exact descriptor count at any public grid cell. In expanded mode, a cable record
also charges all its bits. Each generator has one initial and one final end at the cell. -/
theorem cayleyGrid_records [Fintype P] (expanded : Bool) (prior payload : G → ℕ) (g : G) :
    localRecords (N.cayleyGrid cell position step H) expanded prior payload (· = g) =
      boxCost expanded (prior g) (payload g) + 2 * Fintype.card J * recordCost expanded H +
        testedWidth (fun i => recordCost expanded (bits i)) (fun i => cell (N.attach i) = g) := by
  let w := recordCost expanded H
  have src : (∑ q : G × J, if q.1 = g then w else 0) = Fintype.card J * w := by
    rw [Fintype.sum_prod_type_right]
    simp
  have dst : (∑ q : G × J, if q.1 * step q.2 = g then w else 0) = Fintype.card J * w := by
    rw [Fintype.sum_prod_type_right]
    have leg (j : J) : (∑ s : G, if s * step j = g then w else 0) = w := by
      calc
        _ = ∑ s : G, if s = g then w else 0 :=
          Equiv.sum_comp (Equiv.mulRight (step j)) (fun s => if s = g then w else 0)
        _ = _ := by simp
    simp [leg]
  unfold localRecords
  change (∑ i : G, if i = g then boxCost expanded (prior i) (payload i) else 0) +
    (∑ q : G × J, if q.1 = g then w else 0) + (∑ q : G × J, if q.1 * step q.2 = g then w else 0) +
    _ = _
  rw [src, dst]
  simp only [sum_ite_eq', mem_univ, ite_true]
  dsimp only [w]
  ring

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalInitialGridCells.lean
section

/-! # Private assignments inside the boxes of the initial grid

Fix one word on each private fine edge of a cell. The public entry then has a
single tagged term. Summing these terms recovers the actual polynomial cell
table, including all fine assignments that fail a local check.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Restriction of a fine table to one fine site in one public box, with
its private wires fixed and its crossing wires read from the public boundary. -/
noncomputable def fineFactor {A : Type*} (table : N.Tables A) (c : Cell)
    (z : N.InsideAssignment cell c) (v : {v : N.Site // cell v = c}) :
    (∀ e : {e : N.CrossingEdge cell //
      cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}, Fin (N.width e.val.val) → Bool) →
    (∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) → A :=
  fun a x => table v.val (fun e =>
    if h : cell (N.src e.val) = cell (N.dst e.val) then
      z ⟨e.val, by
        rcases e.property with hs | ht
        · have hs' := (congrArg cell hs).trans v.property
          exact ⟨hs', h.symm.trans hs'⟩
        · have ht' := (congrArg cell ht).trans v.property
          exact ⟨h.trans ht', ht'⟩⟩
    else
      a ⟨⟨e.val,h⟩, e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun ht => (congrArg cell ht).trans v.property)⟩)
    (fun p => x ⟨p.val, (congrArg cell p.property).trans v.property⟩)

variable {Param Gadget E : Type*} [CommSemiring E] (tags : N.Tables (Entry Param Gadget))

/-- The local term before summing the hidden assignments of the fine edges. -/
noncomputable def conditionedCellTags (hidden : ∀ c, N.InsideAssignment cell c) :
    (N.cellNetwork cell position).Tables (Entry Param Gadget) :=
  fun c a x => ∏ v : {v : N.Site // cell v = c}, fineFactor cell tags c (hidden c) v a x

/-- The cell's polynomial table sums the interpreted tagged product over its
own hidden assignment once, independently of the assignments in other boxes. -/
theorem cellTables_eq_local_sum (value : Gadget → E) (c : Cell) (a x) :
    N.cellTables cell position (fun v z y => interpret value (tags v z y)) c a x =
      ∑ h : N.InsideAssignment cell c,
        interpret value (∏ v : {v : N.Site // cell v = c}, fineFactor cell tags c h v a x) := by
  simp only [map_prod]
  rfl

omit [Fintype Cell] [DecidableEq Cell] in
private theorem hidden_read (h : ∀ c, N.InsideAssignment cell c) (e : N.Edge)
    {c d : Cell} (he : c = d) (hc : cell (N.src e) = c ∧ cell (N.dst e) = c)
    (hd : cell (N.src e) = d ∧ cell (N.dst e) = d) :
    h c ⟨e,hc⟩ = h d ⟨e,hd⟩ := by subst d; rfl

/-- The fixed fine assignments give the same local product read using the
physical reassembly of the private wires and the actual crossing assignment. -/
theorem conditionedCellTags_read (z : N.CrossingAssignment cell)
    (h : ∀ c, N.InsideAssignment cell c) (x : Ports bits) (c : Cell) :
    (N.cellNetwork cell position).read (conditionedCellTags cell position tags h) z x c =
      cellEntry N cell tags z h x c := by
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (fun a => tags v.val a (fun p => x p.val))
  funext e
  by_cases same : cell (N.src e.val) = cell (N.dst e.val)
  · have hc : cell (N.src e.val) = c := by
      rcases e.property with hsrc | hdst
      · exact (congrArg cell hsrc).trans v.property
      · exact same.trans ((congrArg cell hdst).trans v.property)
    simp only [Network.cellAssignmentEquiv, Equiv.coe_fn_symm_mk, dite_eq_left same]
    exact hidden_read cell h _ hc.symm _ _
  · simp only [Network.cellAssignmentEquiv, Equiv.coe_fn_symm_mk, dite_eq_right same]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalInitialGrid.lean
section

/-! # Tagged terms at the publicly addressed grid boxes

A private assignment of every fine in-cell wire gives one term on the uniform
grid. Padding of the public channels is a local zero-one test. Summing over all
private assignments gives the original fine contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Q : Type} [Fintype Q] {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

section Uniform
variable {M : Network D P bits} {origin finish : Q → M.Site} {S : ℕ}
    (c : M.ChannelPacking origin finish S)

/-- Restrict a local public cable word to the private subword used by each
incident edge. The site reads only its own ends, even at a loop. -/
noncomputable def unpackFactor {A : Type*} (f : M.Tables A) :
    (M.uniformGrid origin finish S).Tables A :=
  fun v a x => f v (fun e i => a ⟨c.channel e.val,
    e.property.imp ((c.src_eq e.val).trans) ((c.dst_eq e.val).trans)⟩ (c.address ⟨e.val,i⟩).2) x

/-- The per-box padding check at its actual public channel incidences. -/
def padOK : (M.uniformGrid origin finish S).Tables Prop :=
  fun _ a _ => ∀ q, c.ZeroPad q.val (a q)

/-- A private tagged term read from the public padded words, or zero at a failed pad check. -/
noncomputable def paddedFactor {A : Type*} [Zero A] (f : M.Tables A) :
    (M.uniformGrid origin finish S).Tables A :=
  fun v a x => if padOK c v a x then unpackFactor c f v a x else 0

variable {Param Gadget E : Type*} [CommSemiring E] (values : Gadget → E)

/-- Interpreting a single padded tagged term commutes with the public channel decoder. -/
theorem interpret_paddedFactor (f : M.Tables (Entry Param Gadget)) (v a x) :
    interpret values (paddedFactor c f v a x) =
      c.tables (fun i z y => interpret values (f i z y)) v a x := by
  by_cases h : padOK c v a x
  · rw [paddedFactor, ite_eq_left h, Network.ChannelPacking.tables]
    unfold padOK at h
    rw [ite_eq_left h]
    rfl
  · rw [paddedFactor, ite_eq_right h, Network.ChannelPacking.tables]
    unfold padOK at h
    rw [ite_eq_right h, map_zero]

end Uniform

variable {Param Gadget E : Type*} [CommSemiring E] (tags : N.Tables (Entry Param Gadget))
    (values : Gadget → E)

/-- For a whole vector of fixed private assignments the retained cell table
is one tagged local term in the actual physical, uniformly padded grid. -/
noncomputable def conditionedGridTags (hidden : ∀ i, N.InsideAssignment cell i) :
    ((N.cellNetwork cell position).uniformGrid src dst H).Tables (Entry Param Gadget) :=
  paddedFactor packing (conditionedCellTags cell position tags hidden)

/-- The packed polynomial entry at one public box sums only the hidden
assignments of that box. Other boxes' private wires need no guess here. -/
theorem gridTables_eq_local_sum (v : Cell) (a x) :
    packing.tables (N.cellTables cell position (fun i z y => interpret values (tags i z y))) v a x =
    ∑ h : N.InsideAssignment cell v, interpret values (conditionedGridTags cell position packing tags
      (Function.update (fun _ _ _ => false) v h) v a x) := by
  simp only [conditionedGridTags, interpret_paddedFactor, Network.ChannelPacking.tables]
  split
  · rw [cellTables_eq_local_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp only [conditionedCellTags, Function.update_self]
  · simp

/-- Sum over the independent fine assignments of each box after fixing all
crossing words. There is one fine assignment for each such vector and boundary. -/
theorem sum_conditioned_cell_value (x : Ports bits) :
    (∑ h : ∀ i, N.InsideAssignment cell i, (N.cellNetwork cell position).value
      (fun v z y => interpret values (conditionedCellTags cell position tags h v z y)) x) =
    N.value (fun v z y => interpret values (tags v z y)) x := by
  unfold Network.value
  rw [Finset.sum_comm]
  let term (q : N.CrossingAssignment cell × (∀ i, N.InsideAssignment cell i)) :=
    ∏ v, (N.cellNetwork cell position).read
      (fun u z y => interpret values (conditionedCellTags cell position tags q.2 u z y)) q.1 x v
  trans ∑ q, term q
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  symm
  apply Fintype.sum_equiv (N.cellAssignmentEquiv cell)
  intro a
  change (∏ v, interpret values (N.read tags a x v)) = _
  rw [← map_prod (interpret values)]
  trans interpret values (∏ c, cellEntry N cell tags ((N.cellAssignmentEquiv cell a).1)
    ((N.cellAssignmentEquiv cell a).2) x c)
  · rw [prod_cellEntry, Equiv.symm_apply_apply]
    rfl
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro c _
    exact congrArg (interpret values) (conditionedCellTags_read cell position tags _ _ x c).symm

/-- Expanding all private cell assignments gives exactly the fine polynomial
network, with every public channel read from its assigned slot and every
unused position forced to zero. -/
theorem sum_conditioned_grid_value (x : Ports bits) :
    (∑ h : ∀ i, N.InsideAssignment cell i, ((N.cellNetwork cell position).uniformGrid src dst H).value
      (fun v z y => interpret values (conditionedGridTags cell position packing tags h v z y)) x) =
    N.value (fun v z y => interpret values (tags v z y)) x := by
  simp only [conditionedGridTags, interpret_paddedFactor, Network.ChannelPacking.value_uniformGrid]
  exact sum_conditioned_cell_value cell position tags values x

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridRepeat.lean
section

/-! # Keeping the bottom bundle on the same public grid

All copies of a cell occupy the same physical box. On each directed host channel the
copy-number slices of one wide cable carry the independent indices of the copies.
External slots remain individually addressable for the original exterior contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Shortening
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (b : ℕ)

/-- Repeat every cable width in the physical grid while keeping one cable per direction
and cell. External ports carry the original copy labels. -/
abbrev repeatGrid : Network D (Fin b × P) (fun p => bits p.2) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width e := b * N.width e
  attach p := N.attach p.2
  position := N.position
  in_ball := N.in_ball

/-- Split every physical cable word into its consecutive one-copy words. -/
def repeatWords : (N.repeatGrid b).Assignment ≃ (Fin b → N.Assignment) where
  toFun z i e := Profile.blocks (z e) i
  invFun a e := Profile.blocks.symm (fun i => a i e)
  left_inv z := funext fun e => Profile.blocks.symm_apply_apply (z e)
  right_inv a := by funext i e; exact congrFun (Profile.blocks.apply_symm_apply (fun j => a j e)) i

variable {R : Type*} [CommSemiring R]

/-- The one private box reads its table on each cable slice, multiplying the independent
copy factors. The same private table and slice convention are used throughout the bundle. -/
noncomputable def repeatTables (table : N.Tables R) : (N.repeatGrid b).Tables R :=
  fun v a x => ∏ i : Fin b, table v (fun e => Profile.blocks (a e) i)
    (fun p => x ⟨(i,p.val),p.property⟩)

/-- The contracted repeated box computes the pointwise product on independent external
assignments. No copy's edge assignment is tied to the assignment of any other copy. -/
theorem value_repeatGrid (table : N.Tables R) (x : Ports (fun p : Fin b × P => bits p.2)) :
    (N.repeatGrid b).value (N.repeatTables b table) x =
      ∏ i : Fin b, N.value table (fun p => x (i,p)) := by
  classical
  unfold value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (N.repeatWords b)
  intro z
  change (∏ v : N.Site, ∏ i : Fin b, N.read table (N.repeatWords b z i) (fun p => x (i,p)) v) =
    ∏ i : Fin b, ∏ v : N.Site, N.read table (N.repeatWords b z i) (fun p => x (i,p)) v
  rw [Finset.prod_comm]

/-- In the paper's pack tree the physical bottom grid may replace the disjoint copies
without changing the tensor on its copy-indexed external slots. -/
theorem repeatGrid_tensor_parallel (table : N.Tables R) :
    (Pack.mk (N.repeatGrid b) (N.repeatTables b table)).tensor =
      (parallelPacks (fun _ : Fin b => (⟨N,table⟩ : ValuedPack R D bits))).tensor := by
  funext x
  exact (N.value_repeatGrid b table x).trans
    (parallel_value (fun _ : Fin b => N) (fun _ => table) x).symm

/-- Each local box and its directed neighbor records are charged once. The widths of
internal words are multiplied by `b`, and the external records repeat for every copy. -/
theorem repeatGrid_records [Fintype P] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords (N.repeatGrid b) expanded prior payload test =
      testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
      testedWidth (fun e => recordCost expanded (b * N.width e)) (fun e => test (N.src e)) +
      testedWidth (fun e => recordCost expanded (b * N.width e)) (fun e => test (N.dst e)) +
      b * testedWidth (fun p => recordCost expanded (bits p)) (fun p => test (N.attach p)) := by
  unfold localRecords
  congr 1
  unfold testedWidth
  rw [Fintype.sum_prod_type]
  simp

/-- On the Cayley grid, the exact charge per site is one box, two ends per direction,
and the copy-indexed external records. Every end is a single record of width `b*H`. -/
theorem repeatCayley_records {G J : Type} [Group G] [Fintype G] [Fintype J] [Fintype P]
    (cell : N.Site → G) (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (step : J → G) (H : ℕ) (expanded : Bool) (prior payload : G → ℕ) (g : G) :
    localRecords ((N.cayleyGrid cell position step H).repeatGrid b) expanded prior payload (· = g) =
      boxCost expanded (prior g) (payload g) + 2 * Fintype.card J * recordCost expanded (b * H) +
        b * testedWidth (fun i => recordCost expanded (bits i)) (fun i => cell (N.attach i) = g) := by
  rw [repeatGrid_records]
  have hc := N.cayleyGrid_records cell position step (b*H) expanded prior payload g
  unfold localRecords at hc
  exact congrArg (· + b * _) (Nat.add_right_cancel hc)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end
