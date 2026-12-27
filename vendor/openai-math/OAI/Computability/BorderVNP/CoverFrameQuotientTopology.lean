-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ShortenEpochLocality
import OAI.Computability.BorderVNP.PackedGridRepeat
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.BorderVNP.CrossingProfileValue
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import OAI.Computability.BorderVNP.ParseBooleanPhysical
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Algebra.Group.Quotient
import OAI.Computability.BorderVNP.CoverLorentzFrames
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

-- OAI/Computability/BorderVNP/DiagonalPaidReplacement.lean
section

/-!
# Paying for a crossing over the formal parameter ring

The shortening tables have entries in the gadget field. The old network
can have parameter monomials as entries. Replacing a group of its wires
keeps all the old local tables, records the positions selected in the new
gadget tables, and preserves the contracted polynomial after interpreting
the gadget counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D m j : ℕ} {P : Type*} {bits : P → ℕ} {E Param Gadget : Type*} [Field E]

/-- Interpret every local counter record as a parameter-ring polynomial. -/
noncomputable def interpretPack (values : Gadget → E) (p : Pack D P bits (Entry Param Gadget)) :
    Pack D P bits (MvPolynomial Param E) :=
  ⟨p.layout, fun v a x => interpret values (p.table v a x)⟩

/-- Local profile tables retain the *one-copy entry addresses*, even when
many equal entries occur or an entry happens to vanish after specialization. -/
noncomputable def profileTags (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) :
    (e.profile j p).Tables (Entry Param Gadget) :=
  Profile.tables e.net antipodalPosition
    (fun v => by obtain ⟨i,b⟩ := v; cases b <;> simp [antipodalPosition]) j p first
    (fun a v z x => gadget (position ⟨a,v,z,x⟩))

/-- The interpreted tagged profile is the original field-valued profile
extended as constants to the polynomial ring. -/
theorem interpret_profileTags (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) (v : (e.profile j p).Site) (z x) :
    interpret values (profileTags (Param := Param) e position j p first v z x) =
      C (e.profileTables j p first v z x) := by
  let bound (v : Fin D × Bool) : ‖antipodalPosition v‖ ≤ 1 := by
    obtain ⟨i,b⟩ := v; cases b <;> simp [antipodalPosition]
  let tags (a) : (e.net a).Tables (Entry Param Gadget) := fun v z x => gadget (position ⟨a,v,z,x⟩)
  have h₁ := Profile.map_tables e.net antipodalPosition bound j p first tags
    (interpret values) v z x
  have h₂ := Profile.map_tables e.net antipodalPosition bound j p first e.table
    (C : E →+* MvPolynomial Param E).toMonoidWithZeroHom v z x
  refine h₁.trans (?_ : _ = _)
  apply Eq.trans _ h₂.symm
  have he (a) (v : (e.net a).Site) (z x) :
      interpret values (tags a v z x) = C (e.table a v z x) := by
    change interpret values (gadget (position ⟨a,v,z,x⟩)) = _
    rw [interpret_gadget, lookup]; rfl
  simp only [he]
  rfl

/-- All public histogram choices and each corresponding tagged output.
The original site's tagged factor remains at the exterior of the cut. -/
noncomputable def replace (src : Pack D P bits (Entry Param Gadget))
    (S : Finset src.layout.Edge) (bundle : Bundle src.layout S (j*m))
    (e : PaidIdentity E D m) (position : e.Entry → Gadget) (hist : Fin e.count → ℕ)
    (first : Fin D × Bool) : Pack D P bits (Entry Param Gadget) :=
  let O := src.layout.cut S
  let G := bundle.expose (e.profile j hist)
  ⟨O.sew G, O.sewTables G (src.layout.cutTables S src.table)
    (bundle.exposeTables _ (profileTags e position j hist first))⟩

/-- The concrete cable replacement is an ordinary sum over the attained
histograms *in the polynomial ring*. It therefore remains valid for
substituted batches containing original unary powers with poles. -/
theorem value_replacements (src : Pack D P bits (Entry Param Gadget))
    (S : Finset src.layout.Edge) (bundle : Bundle src.layout S (j*m))
    (e : PaidIdentity E D m) (position : e.Entry → Gadget) (first : Fin D × Bool)
    (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i) (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ h ∈ Finset.univ.image (@Profile.histogram e.count j),
        (interpretPack values (replace src S bundle e position h first)).tensor x := by
  let H := Finset.univ.image (@Profile.histogram e.count j)
  let prof (h : ↥H) := bundle.expose (e.profile j h.val)
  let scalar (h : ↥H) := bundle.exposeTables (e.profile j h.val) (e.profileTables j h.val first)
  let inner (h : ↥H) : (prof h).Tables (MvPolynomial Param E) := fun v a z => C (scalar h v a z)
  have fieldJoint (s : Ports (src.layout.cutWidths S)) :
      src.layout.cutEquality (R := E) S s = ∑ h : ↥H, (prof h).value (scalar h) s := by
    rw [bundle.cutEquality_gather]
    simp only [prof, scalar, Bundle.value_expose]
    exact (e.profile_sum j first (bundle.gather s)).symm.trans (Finset.sum_coe_sort H _).symm
  have joint (s : Ports (src.layout.cutWidths S)) :
      src.layout.cutEquality (R := MvPolynomial Param E) S s = ∑ h : ↥H, (prof h).value (inner h) s := by
    have eq := congrArg (C : E →+* MvPolynomial Param E) (fieldJoint s)
    simpa only [Network.cutEquality, apply_ite C, map_one, map_zero, map_sum, map_prod,
      Network.value, Network.read, inner] using eq
  have h := src.layout.value_replace S (interpretPack values src).table prof inner joint x
  rw [← Finset.sum_coe_sort H]
  refine h.trans (Finset.sum_congr rfl fun t _ => ?_)
  let O := src.layout.cut S
  apply congrArg (fun tab : (O.sew (prof t)).Tables (MvPolynomial Param E) =>
    (O.sew (prof t)).value tab x)
  funext v z a
  cases v with
  | inl v => rfl
  | inr v =>
    change C (e.profileTables j t.val first v _ _) = interpret values (profileTags e position j t.val first v _ _)
    exact (interpret_profileTags e position values lookup j t.val first v _ _).symm

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPowerSites.lean
section

/-! # Reading the unique unary power positions of an expanded pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {Param Gadget Team E : Type*}

/-- Read back the two counter arrays of a passing factor. On a failed factor
the readback is immaterial and is set to zero. -/
def counters (z : Entry Param Gadget) : (Param →₀ ℕ) × (Gadget →₀ ℕ) :=
  WithZero.recZeroCoe 0 Multiplicative.toAdd z

@[simp] theorem counters_passed (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    counters (passed μ δ) = (μ, δ) := rfl

private theorem passed_counters {z : Entry Param Gadget} (hz : z ≠ 0) :
    passed (counters z).1 (counters z).2 = z := by
  induction z using WithZero.recZeroCoe with
  | zero => contradiction
  | coe z => rfl

/-- A product of passing entries retains the sum of both independent tallies. -/
theorem counters_prod {A : Type*} [Fintype A] (f : A → Entry Param Gadget)
    (hp : ∀ i, f i ≠ 0) :
    (∏ i, f i) = passed (∑ i, (counters (f i)).1) (∑ i, (counters (f i)).2) := by
  let g := fun i => Multiplicative.ofAdd (counters (f i))
  have hfg (i) : f i = WithZero.coeMonoidHom (g i) := (passed_counters (hp i)).symm
  simp_rw [hfg]
  rw [← map_prod, ← ofAdd_sum]
  change WithZero.coeMonoidHom (Multiplicative.ofAdd (∑ i, counters (f i))) = _
  apply congrArg (fun z : (Param →₀ ℕ) × (Gadget →₀ ℕ) => WithZero.coeMonoidHom (Multiplicative.ofAdd z))
  apply Prod.ext
  · exact map_sum (AddMonoidHom.fst _ _) _ _
  · exact map_sum (AddMonoidHom.snd _ _) _ _

/-- The original unary positions survive as distinct sites. Outside those
sites no parameter exponent is accumulated, even inside a grouped gadget. -/
structure PowerSites (Team Param Gadget : Type*) (b : ℕ) (N : Network D P bits)
    (tags : N.Tables (Entry Param Gadget)) where
  /-- One physical site per batch, parameter and place in the count word. -/
  site : Team × Param × Fin b ↪ N.Site
  /-- At that site the exponent is zero or the specified power of two. -/
  named : ∀ w z x, (counters (tags (site w) z x)).1 = 0 ∨
    (counters (tags (site w) z x)).1 = Finsupp.single w.2.1 (2 ^ w.2.2.val)
  /-- Every other site is a Boolean or gadget factor with zero parameter tally. -/
  other : ∀ v, v ∉ Set.range site → ∀ z x, (counters (tags v z x)).1 = 0

variable {N : Network D P bits} {tags : N.Tables (Entry Param Gadget)}
variable (sites : PowerSites Team Param Gadget b N tags)

/-- The actual unary selections recovered from a complete network assignment. -/
noncomputable def PowerSites.use (a : N.Assignment) (x : Ports bits) (t : Team)
    (p : Param) (j : Fin b) : Bool :=
  decide ((counters (N.read tags a x (sites.site (t,p,j)))).1 ≠ 0)

variable [Fintype Param] [Fintype Team]

/-- The local tallies at every vertex equal the sum of the readback words
at the surviving unary factors. -/
theorem PowerSites.sum_exponents (a : N.Assignment) (x : Ports bits) :
    (∑ v, (counters (N.read tags a x v)).1) = ∑ t, batchExponent (sites.use a x t) := by
  let F := fun v => (counters (N.read tags a x v)).1
  have hnamed (w : Team × Param × Fin b) : F (sites.site w) =
      Finsupp.single w.2.1 (if sites.use a x w.1 w.2.1 w.2.2 then 2 ^ w.2.2.val else 0) := by
    obtain ⟨t,p,j⟩ := w
    rcases sites.named (t,p,j) (fun e => a e.val) (fun i => x i.val) with hz | hbit
    · change F (sites.site _) = 0 at hz
      simpa only [PowerSites.use, show (counters (N.read tags a x (sites.site (t,p,j)))).1 = 0 from hz,
        ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, Finsupp.single_zero] using hz
    · change F (sites.site _) = Finsupp.single p (2 ^ j.val) at hbit
      have hn : F (sites.site (t,p,j)) ≠ 0 := by simp [hbit]
      change F (sites.site _) = Finsupp.single p (if decide (F (sites.site _) ≠ 0) then _ else _)
      rw [ite_eq_left (decide_eq_true hn)]
      exact hbit
  have hred : (∑ v, F v) = ∑ v ∈ Finset.univ.map sites.site, F v := by
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro v _ hv
    have h : v ∉ Set.range sites.site := fun ⟨w,hw⟩ => hv (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,hw⟩)
    exact sites.other v h _ _
  rw [hred, Finset.sum_map]
  simp only [hnamed, Fintype.sum_prod_type, batchExponent, Finsupp.single_finsetSum]

/-- Every passing assigned term is literally one monomial of degree within
the residue bound, and its coefficient is the product of gadget entries
raised to their counted multiplicities. -/
theorem PowerSites.interpret_assignment [CommSemiring E] (values : Gadget → E)
    (a : N.Assignment) (x : Ports bits) (hpass : assignmentEntry N tags a x ≠ 0) :
    interpret values (assignmentEntry N tags a x) =
      monomial (∑ t, batchExponent (sites.use a x t))
        ((∑ v, (counters (N.read tags a x v)).2).prod fun g n => values g ^ n) := by
  have hv := Finset.prod_ne_zero_iff.mp hpass
  rw [assignmentEntry, counters_prod _ (fun v => hv v (Finset.mem_univ _)),
    interpret_passed, sites.sum_exponents]

/-- The exponents are grouped by original batch; scalar multiplicities
are grouped by the team to which the corresponding site was assigned. -/
noncomputable def PowerSites.tally (owner : N.Site → Team) (a : N.Assignment)
    (x : Ports bits) : Tally Team Param Gadget b where
  powers := sites.use a x
  counts t g := ∑ v : {v : N.Site // owner v = t}, (counters (N.read tags a x v.val)).2 g

omit [Fintype Param] in
/-- The counts sent to the other teams recover every gadget multiplicity. -/
theorem PowerSites.sum_counts (owner : N.Site → Team) (a : N.Assignment)
    (x : Ports bits) (g : Gadget) :
    (∑ t, (sites.tally owner a x).counts t g) = (∑ v, (counters (N.read tags a x v)).2) g := by
  rw [Finsupp.finsetSum_apply]
  exact Fintype.sum_fiberwise owner (fun v => (counters (N.read tags a x v)).2 g)

/-- Interpret all passing assignments in the input format of the residue
reader. Each path is a genuine assignment of every internal cable. -/
theorem PowerSites.value_eq_passing_tallies [Field E] [Fintype Gadget]
    (owner : N.Site → Team) (values : Gadget → E) (x : Ports bits) :
    N.value (fun v a y => interpret values (tags v a y)) x =
      ∑ z : {z : N.Assignment // assignmentEntry N tags z x ≠ 0},
        monomial (sites.tally owner z.val x).exponents
          ((sites.tally owner z.val x).coefficient values) := by
  rw [value_eq_passing_sum]
  rw [Finset.sum_subtype (p := fun z => assignmentEntry N tags z x ≠ 0) _
    (fun z => by simp)]
  apply Finset.sum_congr rfl
  intro z _
  rw [sites.interpret_assignment values z.val x z.property, Finsupp.prod_pow]
  congr 1
  unfold Tally.coefficient
  simp_rw [sites.sum_counts]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLocalTallies.lean
section

/-! # Reading per-team tallies after the two ends of a packet are separated -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerSites

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} {tags : N.Tables (Entry Param Gadget)}
    (sites : PowerSites Team Param Gadget b N tags)

/-- The independent incident cable words read by every original site. -/
abbrev LocalEdges (N : Network D P bits) :=
  (v : N.Site) → (e : {e : N.Edge // N.src e = v ∨ N.dst e = v}) → Fin (N.width e.val) → Bool

/-- The external port words read by every original site. -/
abbrev LocalPorts (N : Network D P bits) :=
  (v : N.Site) → (i : {i : P // N.attach i = v}) → Fin (bits i.val) → Bool

variable (edges : LocalEdges N) (ports : LocalPorts N)

/-- The bit at an original weighted unary site after its cable word has been supplied. -/
noncomputable def localUse (t : Team) (p : Param) (j : Fin b) : Bool :=
  let v := sites.site (t,p,j)
  decide ((counters (tags v (edges v) (ports v))).1 ≠ 0)

variable [Fintype Team] [Fintype Param]

/-- The binary powers still form exactly one word per parameter and batch
when different sites receive independent words at former wire ends. -/
theorem sum_local_exponents :
    (∑ v, (counters (tags v (edges v) (ports v))).1) =
      ∑ t, batchExponent (sites.localUse edges ports t) := by
  let localTags : N.Tables (Entry Param Gadget) := fun v _ _ => tags v (edges v) (ports v)
  let frozen : PowerSites Team Param Gadget b N localTags :=
    ⟨sites.site, fun w _ _ => sites.named w _ _, fun v h _ _ => sites.other v h _ _⟩
  exact frozen.sum_exponents (fun _ _ => false) (fun _ _ => false)

variable {Extra E : Type*} [Fintype Extra]
    (extra : Extra → Entry Param Gadget) (owner : N.Site ⊕ Extra → Team)

/-- Assign host and cube entries to their actual owner teams before taking
scalar subtotals. Only the original weighted sites supply parameter bits. -/
noncomputable def localTally : Tally Team Param Gadget b where
  powers := sites.localUse edges ports
  counts t g := ∑ v : {v : N.Site ⊕ Extra // owner v = t},
    (counters (v.val.elim (fun w => tags w (edges w) (ports w)) extra)).2 g

/-- Interpret a passing assigned term, including all the scalar factors
chosen by the independent cube selectors. This formula uses the same
per-team counters read by the entry processor. -/
theorem interpret_local_product [Field E] [Fintype Gadget] (values : Gadget → E)
    (hscalar : ∀ i, (counters (extra i)).1 = 0)
    (hpass : (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) ≠ 0) :
    interpret values ((∏ v, tags v (edges v) (ports v)) * (∏ i, extra i)) =
      monomial (sites.localTally edges ports extra owner).exponents
        ((sites.localTally edges ports extra owner).coefficient values) := by
  let factors : N.Site ⊕ Extra → Entry Param Gadget :=
    Sum.elim (fun v => tags v (edges v) (ports v)) extra
  have hsplit : (∏ v, factors v) = (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) :=
    Fintype.prod_sum_type factors
  rw [← hsplit] at hpass ⊢
  have hp := Finset.prod_ne_zero_iff.mp hpass
  rw [counters_prod factors (fun i => hp i (Finset.mem_univ _)), interpret_passed]
  have hμ : (∑ v, (counters (factors v)).1) = (sites.localTally edges ports extra owner).exponents := by
    rw [Fintype.sum_sum_type]
    simp only [factors, Sum.elim_inl, Sum.elim_inr, hscalar, Finset.sum_const_zero, add_zero]
    exact sites.sum_local_exponents edges ports
  rw [hμ, Finsupp.prod_pow]
  apply congrArg (monomial _)
  unfold Tally.coefficient
  apply Finset.prod_congr rfl
  intro g _
  apply congrArg (fun i : ℕ => values g ^ i)
  rw [Finsupp.finsetSum_apply]
  exact (Fintype.sum_fiberwise owner (fun v => (counters (factors v)).2 g)).symm

/-- The coarse degree budget remains valid for every row of the final packet expansion. -/
theorem local_degree_le :
    (sites.localTally edges ports extra owner).exponents.degree ≤
      Fintype.card Team * Fintype.card Param * (2 ^ b - 1) :=
  exponent_degree_le _

end Diagonal.CellEntries.PowerSites

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPowerWords.lean
section

/-!
# Unary count words inside packed local boxes

Several weighted unary factors can occupy one public cell. A local assignment
of that cell's fine variables determines their individual use bits. Grouping
several copies into a shared cable changes these use bits only by slicing the
word read at the public vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

/-- A unary power occurrence, indexed by its original batch, parameter, and bit. -/
abbrev PowerSlot (Team Param : Type*) (b : ℕ) := Team × Param × Fin b

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)}

/-- Formal exponent contributed by one unary use bit. -/
noncomputable def slotPower (w : PowerSlot Team Param b) (bit : Bool) : Param →₀ ℕ :=
  Finsupp.single w.2.1 (if bit then 2 ^ w.2.2.val else 0)

omit [Fintype Team] [Fintype Param] in
@[simp] theorem slotPower_false (w : PowerSlot Team Param b) : slotPower w false = 0 := by
  simp [slotPower]

/-- Selected powers at a cell, with one unique physical owner for every
original occurrence. The owner map need not be injective. -/
structure PowerWords (Team Param Gadget : Type*) [Fintype Team] [Fintype Param] (b : ℕ)
    (N : Network D P bits) (tags : N.Tables (Entry Param Gadget)) where
  /-- Current host site of each original unary factor. -/
  site : PowerSlot Team Param b → N.Site
  /-- Read the selected original bits from the current local words. -/
  selected : N.Tables (PowerSlot Team Param b → Bool)
  /-- Only the owning host can activate an occurrence. -/
  located : ∀ v z x w, selected v z x w = true → site w = v
  /-- The sum of all recorded contributions is the local parameter exponent. -/
  exact : ∀ v z x, (counters (tags v z x)).1 = ∑ w, slotPower w (selected v z x w)

namespace PowerWords

variable (words : PowerWords Team Param Gadget b N tags)
    (edges : PowerSites.LocalEdges N) (ports : PowerSites.LocalPorts N)

/-- Extract each selected bit at its one physical owner. -/
noncomputable def localUse (t : Team) (p : Param) (j : Fin b) : Bool :=
  let v := words.site (t,p,j)
  words.selected v (edges v) (ports v) (t,p,j)

/-- Even if a single box contains many unary occurrences and opposite
endpoints receive different words, every parameter power is tallied once. -/
theorem sum_local_exponents :
    (∑ v, (counters (tags v (edges v) (ports v))).1) =
      ∑ t, batchExponent (words.localUse edges ports t) := by
  simp_rw [words.exact]
  rw [Finset.sum_comm]
  have h (w : PowerSlot Team Param b) :
      (∑ v, slotPower w (words.selected v (edges v) (ports v) w)) =
        slotPower w (words.selected (words.site w) (edges _) (ports _) w) := by
    apply Finset.sum_eq_single (words.site w)
    · intro v _ hv
      have hfalse : words.selected v (edges v) (ports v) w = false := by
        cases hbit : words.selected v (edges v) (ports v) w with
        | false => rfl
        | true => exact False.elim (hv (words.located v _ _ w hbit).symm)
      simp [hfalse]
    · simp
  simp_rw [h]
  simp only [PowerSlot, Fintype.sum_prod_type, slotPower, batchExponent,
    Finsupp.single_finsetSum, localUse]
  rfl

variable {Extra E : Type*} [Fintype Extra] (extra : Extra → Entry Param Gadget)
    (owner : N.Site ⊕ Extra → Team)

/-- The subtotals of the actual grouped host factors and the extra cube positions. -/
noncomputable def localTally : Tally Team Param Gadget b where
  powers := words.localUse edges ports
  counts t g := ∑ v : {v : N.Site ⊕ Extra // owner v = t},
    (counters (v.val.elim (fun w => tags w (edges w) (ports w)) extra)).2 g

/-- Every passing grouped host and packet term evaluates to the monomial
specified by the subtotals of the respective cells and cube vertices. -/
theorem interpret_local_product [Field E] [Fintype Gadget] (values : Gadget → E)
    (hscalar : ∀ i, (counters (extra i)).1 = 0)
    (hpass : (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) ≠ 0) :
    interpret values ((∏ v, tags v (edges v) (ports v)) * (∏ i, extra i)) =
      monomial (words.localTally edges ports extra owner).exponents
        ((words.localTally edges ports extra owner).coefficient values) := by
  let factors : N.Site ⊕ Extra → Entry Param Gadget :=
    Sum.elim (fun v => tags v (edges v) (ports v)) extra
  have hsplit : (∏ v, factors v) = (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) :=
    Fintype.prod_sum_type factors
  rw [← hsplit] at hpass ⊢
  have hp := Finset.prod_ne_zero_iff.mp hpass
  rw [counters_prod factors (fun i => hp i (Finset.mem_univ _)), interpret_passed]
  have hμ : (∑ v, (counters (factors v)).1) = (words.localTally edges ports extra owner).exponents := by
    rw [Fintype.sum_sum_type]
    simp only [factors, Sum.elim_inl, Sum.elim_inr, hscalar, Finset.sum_const_zero, add_zero]
    exact words.sum_local_exponents edges ports
  rw [hμ, Finsupp.prod_pow]
  apply congrArg (monomial _)
  unfold Tally.coefficient
  apply Finset.prod_congr rfl
  intro g _
  apply congrArg (fun i : ℕ => values g ^ i)
  rw [Finsupp.finsetSum_apply]
  exact (Fintype.sum_fiberwise owner (fun v => (counters (factors v)).2 g)).symm

/-- Transport grouped words across cutting and sewing. New local boxes
may contain arbitrarily many scalar gadget factors. -/
noncomputable def cutSew (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (inner : G.Tables (Entry Param Gadget))
    (hzero : ∀ v z x, (counters (inner v z x)).1 = 0) :
    PowerWords Team Param Gadget b ((N.cut S).sew G)
      ((N.cut S).sewTables G (N.cutTables S tags) inner) where
  site w := .inl (words.site w)
  selected := (N.cut S).sewTables G (N.cutTables S words.selected) (fun _ _ _ _ => false)
  located v z x w hbit := by
    rcases v with old | new
    · exact congrArg Sum.inl (words.located old _ _ w hbit)
    · contradiction
  exact v z x := by
    rcases v with old | new
    · exact words.exact old _ _
    · change (counters (inner new _ _)).1 = ∑ w, slotPower w false
      simp only [slotPower_false, Finset.sum_const_zero]
      exact hzero new _ _

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalInitialSiteWords.lean
section

/-! # Reading a single fine unary site as a one-bit power word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerSites

open Crossing
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {tags : N.Tables (Entry Param Gadget)}
    (sites : PowerSites Team Param Gadget b N tags)

/-- Before any boxes are merged, each named site selects only its unique
occurrence, exactly when its fine parameter tally is nonzero. -/
noncomputable def toWords : PowerWords Team Param Gadget b N tags where
  site := sites.site
  selected v z x w := decide (sites.site w = v ∧ (counters (tags v z x)).1 ≠ 0)
  located v z x w h := (of_decide_eq_true h).1
  exact v z x := by
    by_cases hz : (counters (tags v z x)).1 = 0
    · simp [hz]
    obtain ⟨w,rfl⟩ : v ∈ Set.range sites.site :=
      by_contra fun hv => hz (sites.other v hv z x)
    have hw := (sites.named w z x).resolve_left hz
    conv_lhs => rw [hw]
    symm
    calc
      _ = slotPower w (decide (sites.site w = sites.site w ∧ (counters (tags (sites.site w) z x)).1 ≠ 0)) := by
        apply Finset.sum_eq_single w
        · intro u _ hu
          have hne : sites.site u ≠ sites.site w := sites.site.injective.ne hu
          simp [hne]
        · simp
      _ = Finsupp.single w.2.1 (2 ^ w.2.2.val) := by simp [hz, slotPower]

end Diagonal.CellEntries.PowerSites

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPowerTransport.lean
section

/-! # Transporting the original unary sites through public rewiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} {tags : N.Tables (Entry Param Gadget)}

/-- Boolean factors carry no powers of the parse parameters. -/
theorem guard_noPower (ok : Prop) [Decidable ok] :
    (counters (if ok then (1 : Entry Param Gadget) else 0)).1 = 0 := by
  split <;> rfl

/-- An entire packed product of scalar gadget entries has zero parameter tally. -/
theorem scalar_product_noPower {I : Type*} [Fintype I] (position : I → Gadget) :
    (counters (∏ i, gadget (Param := Param) (position i))).1 = 0 := by
  rw [counters_prod (fun i => gadget (Param := Param) (position i)) (fun _ => WithZero.coe_ne_zero)]
  simp [gadget]

/-- All three kinds of local box in a profile preserve the zero parameter
tally. The center and terminals check the shared selector, while the bank
accumulates gadget counts over the selected copies. -/
theorem profile_noPower {E : Type*} [Field E] (e : PaidIdentity E D m)
    (pos : e.Entry → Gadget) (j : ℕ) (h : Fin e.count → ℕ) (first : Fin D × Bool)
    (v : (e.profile j h).Site) (a x) :
    (counters (profileTags (Param := Param) e pos j h first v a x)).1 = 0 := by
  rcases v with ⟨⟩ | u | ⟨k,w⟩
  · exact guard_noPower _
  · exact guard_noPower _
  · exact scalar_product_noPower (I := Fin (h k)) _

namespace PowerSites

variable (sites : PowerSites Team Param Gadget b N tags)

/-- Replacing a bundle of cables by an arbitrary network of scalar factors
preserves the injection of the original unary sites. The claim uses
independent incident inputs even for the two ends of a cut cable. -/
noncomputable def cutSew (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (inner : G.Tables (Entry Param Gadget))
    (hzero : ∀ v z x, (counters (inner v z x)).1 = 0) :
    PowerSites Team Param Gadget b ((N.cut S).sew G)
      ((N.cut S).sewTables G (N.cutTables S tags) inner) where
  site := sites.site.trans Function.Embedding.inl
  named w _ _ := sites.named w _ _
  other v hv z x := by
    rcases v with old | new
    · apply sites.other old _ _ _
      rintro ⟨w,rfl⟩
      exact hv ⟨w,rfl⟩
    · exact hzero new _ _

/-- Splitting a wire into its ordered bands changes only the lookup
of a local input word. The surviving unary vertices retain their names. -/
noncomputable def bands {J : Type} [Fintype J] (label : ∀ e, Fin (N.width e) → J) :
    PowerSites Team Param Gadget b (N.bands label) (N.bandTables label tags) where
  site := sites.site
  named w _ _ := sites.named w _ _
  other v hv _ _ := sites.other v hv _ _

/-- Adding intermediate sites on routed cables creates only equality guards. -/
noncomputable def subdivision (routes : Network.WireRoutes N) :
    PowerSites Team Param Gadget b (N.subdivide routes) (N.subdivideTables routes tags) where
  site := sites.site.trans Function.Embedding.inl
  named w _ _ := sites.named w _ _
  other v hv z x := by
    rcases v with old | new
    · apply sites.other old _ _ _
      rintro ⟨w,rfl⟩
      exact hv ⟨w,rfl⟩
    · exact guard_noPower _

end PowerSites

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalInitialGridWords.lean
section

/-! # Recovering the fine unary positions in a conditioned public box

The host cell map can identify any number of unary vertices. Each original
weight still reads its own fine incidence, conditional on the cell's private
assignment and on the acceptance of its local product.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerWords

open Crossing
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i)

/-- At the hosting cell read this occurrence at its original fine vertex.
At a different cell the same occurrence contributes zero. -/
noncomputable def hosted : (N.cellNetwork cell position).Tables (PowerSlot Team Param b → Bool) :=
  fun v a x w => if hw : cell (words.site w) = v then
    fineFactor cell words.selected v (hidden v) ⟨words.site w,hw⟩ a x w else false

omit [Fintype Cell] in
private theorem fine_false (v : Cell) (u : {i : N.Site // cell i = v}) (a x w)
    (hne : u.val ≠ words.site w) :
    fineFactor cell words.selected v (hidden v) u a x w = false := by
  cases hb : fineFactor cell words.selected v (hidden v) u a x w with
  | false => rfl
  | true => exact False.elim (hne (words.located u.val _ _ w hb).symm)

private theorem sum_hosted (v : Cell) (a x w) :
    (∑ u : {i : N.Site // cell i = v},
      slotPower w (fineFactor cell words.selected v (hidden v) u a x w)) =
    slotPower w (words.hosted cell position hidden v a x w) := by
  by_cases hw : cell (words.site w) = v
  · rw [hosted, dite_eq_left hw]
    apply Finset.sum_eq_single (⟨words.site w,hw⟩ : {i : N.Site // cell i = v})
    · intro u _ hne
      rw [words.fine_false cell hidden v u a x w (fun h => hne (Subtype.ext h)), slotPower_false]
    · simp
  · rw [hosted, dite_eq_right hw, slotPower_false]
    apply Finset.sum_eq_zero
    intro u _
    exact (congrArg (slotPower w) (words.fine_false cell hidden v u a x w
      (fun he => hw (he ▸ u.property)))).trans (slotPower_false _)

/-- Fixing one hidden assignment per cell yields a grouped power-word table.
The current public owner is the host cell of the original fine owner. -/
noncomputable def cellWords : PowerWords Team Param Gadget b
    (N.cellNetwork cell position) (conditionedCellTags cell position tags hidden) where
  site w := cell (words.site w)
  selected v a x w := if conditionedCellTags cell position tags hidden v a x ≠ 0 then
    words.hosted cell position hidden v a x w else false
  located v a x w h := by
    by_contra hn
    simp [hn, hosted] at h
  exact v a x := by
    by_cases hp : conditionedCellTags cell position tags hidden v a x ≠ 0
    · simp only [ite_eq_left hp]
      change (counters (∏ u : {i : N.Site // cell i = v}, fineFactor cell tags v (hidden v) u a x)).1 = _
      rw [counters_prod _ (fun u => Finset.prod_ne_zero_iff.mp hp u (Finset.mem_univ _)), counters_passed]
      have each (u : {i : N.Site // cell i = v}) :
          (counters (fineFactor cell tags v (hidden v) u a x)).1 =
            ∑ w, slotPower w (fineFactor cell words.selected v (hidden v) u a x w) :=
        words.exact u.val _ _
      simp_rw [each]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => words.sum_hosted cell position hidden v a x w
    · have hz := not_ne_iff.mp hp
      simp [hz, show counters (0 : Entry Param Gadget) = 0 from rfl]

section Uniform
variable {Q : Type} [Fintype Q] {origin finish : Q → N.Site} {S : ℕ}
    (packing : N.ChannelPacking origin finish S)

/-- Public channel addressing preserves every old owner. Failed padding resets
every selected occurrence at the affected box. -/
noncomputable def paddedWords : PowerWords Team Param Gadget b
    (N.uniformGrid origin finish S) (paddedFactor packing tags) where
  site := words.site
  selected v a x := if padOK packing v a x then unpackFactor packing words.selected v a x
    else fun _ => false
  located v a x w h := by
    by_cases hp : padOK packing v a x
    · rw [ite_eq_left hp] at h
      exact words.located v _ _ w h
    · simp [hp] at h
  exact v a x := by
    by_cases hp : padOK packing v a x
    · simp only [paddedFactor, ite_eq_left hp]
      exact words.exact v _ _
    · simp [paddedFactor, hp, show counters (0 : Entry Param Gadget) = 0 from rfl]

end Uniform

variable {Q : Type} [Fintype Q] {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- The public grid of conditioned private boxes carries every original
unary position, including coincident host cells and shared padded channels. -/
noncomputable def gridWords : PowerWords Team Param Gadget b
    ((N.cellNetwork cell position).uniformGrid src dst H)
    (conditionedGridTags cell position packing tags hidden) :=
  (words.cellWords cell position hidden).paddedWords packing

end Diagonal.CellEntries.PowerWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPowerCopies.lean
section

/-! # Power words in repeated bottom boxes and parallel child packs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing Shortening MvPolynomial
open scoped Classical BigOperators

variable {D b c : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]

/-- One slice of the incident words at a repeated public grid box. Hidden
private variables can differ among the copies, so each slice has its own table. -/
def gridSlice {N : Network D P bits} {V : Type*} (i : Fin c) (table : N.Tables V) :
    (N.repeatGrid c).Tables V :=
  fun v z x => table v (fun e => Profile.blocks (z e) i)
    (fun p => x ⟨(i,p.val),p.property⟩)

/-- A public bottom site multiplies all conditioned copy terms in one box. -/
noncomputable def repeatedTags {N : Network D P bits}
    (tags : Fin c → N.Tables (Entry Param Gadget)) : (N.repeatGrid c).Tables (Entry Param Gadget) :=
  fun v z x => ∏ i, gridSlice i (tags i) v z x

omit [Fintype Param] in
/-- The interpreted grouped box contracts exactly as the product of all the
conditioned copies on independent external words. -/
theorem value_repeatedTags {N : Network D P bits} {E : Type*} [CommSemiring E]
    (tags : Fin c → N.Tables (Entry Param Gadget)) (values : Gadget → E)
    (x : Ports (fun p : Fin c × P => bits p.2)) :
    (N.repeatGrid c).value (fun v z y => interpret values (repeatedTags tags v z y)) x =
      ∏ i, N.value (fun v z y => interpret values (tags i v z y)) (fun p => x (i,p)) := by
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (N.repeatWords c)
  intro a
  simp only [Network.read, repeatedTags, map_prod, gridSlice, Network.repeatWords]
  exact Finset.prod_comm

namespace PowerWords

/-- Keeping all copy numbers as part of the original batch labels makes
the single, repeated grid site account for each unary word precisely once. -/
noncomputable def repeated {N : Network D P bits}
    (tags : Fin c → N.Tables (Entry Param Gadget))
    (words : ∀ i, PowerWords Team Param Gadget b N (tags i)) :
    PowerWords (Fin c × Team) Param Gadget b (N.repeatGrid c) (repeatedTags tags) where
  site w := (words w.1.1).site (w.1.2, w.2)
  selected v z x w := if repeatedTags tags v z x = 0 then false else
    gridSlice w.1.1 (words w.1.1).selected v z x (w.1.2, w.2)
  located v z x w hb := by
    split at hb
    · contradiction
    · exact (words w.1.1).located v _ _ _ hb
  exact v z x := by
    by_cases hz : repeatedTags tags v z x = 0
    · simp only [hz, ite_true, slotPower_false, Finset.sum_const_zero]
      rfl
    · simp only [hz, ite_false]
      have allp := Finset.prod_ne_zero_iff.mp hz
      rw [repeatedTags, counters_prod (fun i => gridSlice i (tags i) v z x)
        (fun i => allp i (Finset.mem_univ i)), counters_passed]
      change (∑ i, (counters (tags i v _ _)).1) = _
      simp_rw [(words _).exact]
      simp only [PowerSlot, Fintype.sum_prod_type, gridSlice, slotPower]
      rfl

private theorem child_sum (i : I) (sel : PowerSlot Team Param b → Bool) :
    (∑ w, slotPower w (sel w)) =
      ∑ w : PowerSlot (I × Team) Param b, slotPower w
        (if w.1.1 = i then sel (w.1.2,w.2) else false) := by
  simp only [PowerSlot, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    rfl
  · intro j _ hji
    simp [hji]
  · simp

/-- Parallel packs use the pair of the child index and its batch as their
new batch label. All seed and initial sites retain their own local tables. -/
noncomputable def parallel {N : I → Network D P bits}
    (tags : ∀ i, (N i).Tables (Entry Param Gadget))
    (words : ∀ i, PowerWords Team Param Gadget b (N i) (tags i)) :
    PowerWords (I × Team) Param Gadget b (Network.parallel N) (Network.parallelTables N tags) where
  site w := ⟨w.1.1, (words w.1.1).site (w.1.2, w.2)⟩
  selected v z x w := if w.1.1 = v.1 then
    Network.parallelTables N (fun i => (words i).selected) v z x (w.1.2, w.2) else false
  located v z x w hb := by
    rcases v with ⟨i,v⟩
    rcases w with ⟨⟨j,t⟩,p,k⟩
    split at hb
    · rename_i hj
      change j = i at hj
      subst j
      exact congrArg (Sigma.mk i) ((words i).located v _ _ (t,p,k) hb)
    · contradiction
  exact v z x := by
    rcases v with ⟨i,v⟩
    change (counters (tags i v _ _)).1 = _
    refine ((words i).exact v _ _).trans ?_
    exact child_sum i (Network.parallelTables N (fun i => (words i).selected) ⟨i,v⟩ z x)

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBooleanPowerSites.lean
section

/-! # Tagged physical unary sites after Boolean input rewiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {X W Param Gadget : Type} {s b : ℕ} [Fintype X] [Fintype W] [Fintype Param]
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)

/-- Integral formal-polynomial entry of each selected binary exponent position. -/
noncomputable def powerWeight (j : Param × Fin b) (z : Bool) : MvPolynomial Param ℤ :=
  if z then MvPolynomial.X j.1 ^ (2^j.2.val) else 1

/-- Named unary factors read the supplying wire. All other physical entries are Boolean checks. -/
noncomputable def powerTags : (layout c weighted).network.Tables (Entry Param Gadget) :=
  fun v a x => if hj : ∃ j, weightSite c weighted j = v then
    let j := hj.choose
    unary j.1 j.2.val (a ⟨weightEdge c weighted j,Or.inr ((weightEdge_dst ..).trans hj.choose_spec)⟩ 0)
  else if (layout c weighted).tables (factor c powerWeight) v a x = 1 then 1 else 0

/-- The tagged entry of the indicated site reads exactly its original count bit. -/
theorem powerTags_at (j : Param × Fin b) (a x) :
    powerTags (Gadget := Gadget) c weighted (weightSite c weighted j) a x =
      unary j.1 j.2.val (a ⟨weightEdge c weighted j, Or.inr (weightEdge_dst ..)⟩ 0) := by
  have h : ∃ t, weightSite c weighted t = weightSite c weighted j := ⟨j,rfl⟩
  have he := (weightSite c weighted).injective h.choose_spec
  simp only [powerTags, dite_eq_left h, he]
  congr 1
  apply congrArg (fun e => a e 0)
  exact Subtype.ext (congrArg (weightEdge c weighted) he)

/-- All fine weight occurrences remain distinct after replacing the visible inputs
with public slots, private interior edges and Boolean constants. -/
noncomputable def powerSites : PowerSites Unit Param Gadget b (layout c weighted).network (powerTags c weighted) where
  site := { toFun := fun w => weightSite c weighted w.2
            inj' := fun _ _ h => Prod.ext (Subsingleton.elim ..) ((weightSite c weighted).injective h) }
  named := by
    rintro ⟨_,p,j⟩ a x
    change (counters (powerTags (Gadget := Gadget) c weighted (weightSite c weighted (p,j)) a x)).1 = 0 ∨
      (counters (powerTags (Gadget := Gadget) c weighted (weightSite c weighted (p,j)) a x)).1 =
        Finsupp.single p (2^j.val)
    rw [powerTags_at]
    cases a ⟨weightEdge c weighted (p,j),Or.inr (weightEdge_dst ..)⟩ 0
    · exact Or.inl rfl
    · exact Or.inr rfl
  other := by
    intro v hv a x
    have h : ¬ ∃ j, weightSite c weighted j = v := fun ⟨j,hj⟩ => hv ⟨((),j),hj⟩
    simp only [powerTags,dite_eq_right h]
    split <;> rfl

/-- The tagged table interpreted over any coefficient ring is exactly the
scalar extension of the corresponding Boolean verifier with integral weights. -/
theorem powerTags_interpret {E : Type*} [CommRing E] (values : Gadget → E) (v a x) :
    interpret values (powerTags c weighted v a x) =
      map (Int.castRingHom E) ((layout c weighted).tables (factor c powerWeight) v a x) := by
  by_cases h : ∃ j, weightSite c weighted j = v
  · obtain ⟨j,rfl⟩ := h
    rw [powerTags_at,interpret_unary,weight_table]
    cases a ⟨weightEdge c weighted j,Or.inr (weightEdge_dst ..)⟩ 0 <;> simp [powerWeight]
  · rcases other_tables_zero_one c weighted powerWeight v (fun j he => h ⟨j,he.symm⟩) a x with hv | hv <;>
      simp [powerTags,h,hv]

/-- Interpretation specializes the entire physical network, summing every private bit. -/
theorem powerTags_value {E : Type*} [CommRing E] (values : Gadget → E) (x : X → Bool) :
    (layout c weighted).network.value (fun v z y => interpret values (powerTags c weighted v z y)) (fun i _ => x i) =
      map (Int.castRingHom E) ((layout c weighted).network.value
        ((layout c weighted).tables (factor c powerWeight)) (fun i _ => x i)) := by
  simp_rw [powerTags_interpret]
  exact Crossing.Network.value_mapTables _ _ _ _

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFrameMixing.lean
section

/-!
# The analytic steps in finite frame mixing

In the Hecke correspondence of Lemma 5.2, the individual branch values depend
on a choice of representative. Only the sum and the sum of squares need to be
continuous on the quotient. The variance identity forces every branch of a
stationary harmonic function to have the same value. Cesàro averaging then
converges in the uniform norm by compactness and telescoping.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open Filter Finset MeasureTheory Set
open scoped Topology

/-- A stationary finite correspondence fixes a harmonic function on every branch.
The assumptions concern the two symmetric sums that descend to the quotient. -/
theorem branch_eq_of_stationary {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f : X → ℝ) (branch : X → I → ℝ) (hf : Continuous f)
    (hmean : ∀ x, ∑ i, branch x i = (Fintype.card I : ℝ) * f x)
    (hsecond : Continuous (fun x => ∑ i, (branch x i)^2))
    (hstationary : (∫ x, ∑ i, (branch x i)^2 ∂μ) =
      ∫ x, (Fintype.card I : ℝ) * (f x)^2 ∂μ) (x : X) (i : I) :
    branch x i = f x := by
  let gap (t : X) := (∑ j, (branch t j)^2) - (Fintype.card I : ℝ) * (f t)^2
  have hgap (t : X) : gap t = ∑ j, (branch t j - f t)^2 := by
    simp only [gap, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hmean]
    ring
  have hn : 0 ≤ gap := fun t => by rw [hgap]; positivity
  have hc : Continuous gap := hsecond.sub (continuous_const.mul (hf.pow 2))
  have hInt : ∫ t, gap t ∂μ = 0 := by
    rw [show gap = (fun t => (∑ j, (branch t j)^2) - (Fintype.card I : ℝ) * (f t)^2) from rfl,
      integral_sub, hstationary, sub_self]
    · exact hsecond.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul (hf.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hx : gap x = 0 := by
    by_contra hne
    exact (integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hn hne).ne'
      hInt
  have hi := single_le_sum (f := fun j => (branch x j - f x)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [← hgap, hx] at hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cesàro average of the first positive number of iterates, starting with the identity. -/
noncomputable def mean (P : E →L[ℝ] E) (f : E) (n : ℕ) : E :=
  ((n : ℝ) + 1)⁻¹ • ∑ j ∈ range (n + 1), P^[j] f

private theorem sum_displace (P : E →L[ℝ] E) (f : E) (n : ℕ) :
    P (∑ j ∈ range n, P^[j] f) - ∑ j ∈ range n, P^[j] f = P^[n] f - f := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, map_add, Function.iterate_succ_apply' P]
    rw [show P (∑ j ∈ range n, P^[j] f) = (P^[n] f - f) + ∑ j ∈ range n, P^[j] f from
      sub_eq_iff_eq_add.mp ih]
    abel

/-- Telescoping gives the difference of the last and first iterates divided by length. -/
theorem mean_displacement (P : E →L[ℝ] E) (f : E) (n : ℕ) :
    P (mean P f n) - mean P f n = ((n : ℝ) + 1)⁻¹ • (P^[n+1] f - f) := by
  rw [mean, map_smul, ← smul_sub, sum_displace]

private theorem iter_bound (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (n : ℕ) :
    ‖P^[n] f‖ ≤ ‖f‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hP _).trans ih

/-- A contraction has asymptotically fixed Cesàro averages. -/
theorem mean_asymptotically_fixed (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) :
    Tendsto (fun n => P (mean P f n) - mean P f n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (‖f‖ + ‖f‖))
    (fun _ => norm_nonneg _)
  · intro n
    rw [mean_displacement, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (iter_bound P hP f (n+1)) le_rfl)) (by positivity)
  · simpa [mul_comm] using ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop.const_mul (‖f‖ + ‖f‖)

/-- A continuous invariant statistic selects the limit of relatively compact
Cesàro averages. In the frame-space application the statistic is integration. -/
theorem mean_tendsto (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (A : E →L[ℝ] ℝ) (hA : ∀ x, A (P x) = A x) (f g : E)
    (hcompact : IsCompact (closure (range (mean P f))))
    (hfixed : ∀ x, P x = x → A x = A f → x = g) :
    Tendsto (mean P f) atTop (𝓝 g) := by
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_range_self n))
  intro x _ hx
  obtain ⟨s, hs, hlim⟩ := hx.tendsto_subseq
  apply hfixed
  · have lim := ((P.continuous.continuousAt.tendsto.comp hlim).sub hlim)
    have lim0 := (mean_asymptotically_fixed P hP f).comp hs.tendsto_atTop
    exact sub_eq_zero.mp (tendsto_nhds_unique lim lim0)
  · have hiter (j : ℕ) : A (P^[j] f) = A f := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', hA, ih]
    have hav (n : ℕ) : A (mean P f n) = A f := by
      simp [mean, map_smul, map_sum, hiter, smul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1≠0)]
    apply tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp hlim)
    simp [Function.comp_def, hav]

end CoverFrameMixing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFrameCompactness.lean
section

/-!
# Compactness of the averages on a homogeneous frame space

Small right translations move a continuous function little in the sup norm,
uniformly on a compact frame space. For a translation-equivariant contraction
the same bound holds for every Cesàro average. Open orbit maps then give
equicontinuity, so Arzelà–Ascoli supplies compactness in the sup norm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open BoundedContinuousFunction Filter Finset Set
open scoped Topology

private theorem norm_iter_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (j : ℕ) :
    ‖P^[j] f‖ ≤ ‖f‖ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact (hP _).trans ih

/-- Averages of iterates of a contraction preserve the sup-norm bound. -/
theorem norm_mean_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (n : ℕ) :
    ‖mean P f n‖ ≤ ‖f‖ := by
  rw [mean, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ j ∈ range (n+1), ‖f‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => norm_iter_le P hP f j))
    _ = _ := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1≠0)]

private theorem mean_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (f g : E) (n : ℕ) :
    mean P (f - g) n = mean P f n - mean P g n := by
  have h (i : ℕ) : P^[i] (f - g) = P^[i] f - P^[i] g := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply' P, ih, map_sub]
  simp only [mean, h, sum_sub_distrib, smul_sub]

variable {X G : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace G] [One G]

/-- Right translation of a bounded continuous function by a motion of the host. -/
noncomputable def translate (move : X → G → X) (hmove : Continuous (Function.uncurry move))
    (g : G) (f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  mkOfCompact ⟨fun x => f (move x g), f.continuous.comp (hmove.comp (continuous_id.prodMk
    continuous_const))⟩

omit [One G] in
private theorem mean_translate (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ))
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f))
    (g : G) (f : X →ᵇ ℝ) (n : ℕ) :
    mean P (translate move hm g f) n = translate move hm g (mean P f n) := by
  have h (j : ℕ) : P^[j] (translate move hm g f) = translate move hm g (P^[j] f) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply' P, ih, heq]
  ext x
  simp only [mean, h]
  simp [translate, BoundedContinuousFunction.sum_apply]

/-- Translation equivariance of the operator controls all translated Cesàro averages. -/
theorem averages_equicontinuous (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (h1 : ∀ x, move x 1 = x) (hop : ∀ x, IsOpenMap (move x))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (hP : ∀ f, ‖P f‖ ≤ ‖f‖)
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f)) (f : X →ᵇ ℝ) :
    Equicontinuous (fun (n : ℕ) (x : X) => mean P f n x) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let good : Set (X × G) := {p | dist (f p.1) (f (move p.1 p.2)) < ε}
  have ho : IsOpen good := isOpen_lt ((f.continuous.comp continuous_fst).dist
    (f.continuous.comp hm)) continuous_const
  obtain ⟨U, V, _, hv, hu, hone, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (1:G))) ho (by
      rintro ⟨x,g⟩ ⟨_, rfl : g = 1⟩; simpa [good, h1] using hε)
  have hs : move x '' V ∈ 𝓝 x := (hop x V hv).mem_nhds ⟨1, hone rfl, h1 _⟩
  filter_upwards [hs] with y hy
  obtain ⟨g, hg, rfl⟩ := hy
  intro n
  have hdist : dist f (translate move hm g f) < ε :=
    (BoundedContinuousFunction.dist_lt_iff_of_compact hε).mpr
      (fun z => huv (show (z, g) ∈ U ×ˢ V from ⟨hu (mem_univ z), hg⟩))
  calc
    dist (mean P f n x) (mean P f n (move x g))
      ≤ dist (mean P f n) (translate move hm g (mean P f n)) :=
        BoundedContinuousFunction.dist_coe_le_dist (f := mean P f n) (g := translate move hm g (mean P f n)) x
    _ = ‖mean P (f - translate move hm g f) n‖ := by
      rw [← mean_translate move hm P heq, dist_eq_norm, mean_sub]
    _ ≤ ‖f - translate move hm g f‖ := norm_mean_le P hP _ _
    _ < ε := by rwa [← dist_eq_norm]

/-- Relative compactness in the uniform norm of all the frame averages. -/
theorem averages_compact (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (h1 : ∀ x, move x 1 = x) (hop : ∀ x, IsOpenMap (move x))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (hP : ∀ f, ‖P f‖ ≤ ‖f‖)
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f)) (f : X →ᵇ ℝ) :
    IsCompact (closure (Set.range (mean P f))) := by
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-‖f‖) ‖f‖) isCompact_Icc
  · rintro _ x ⟨n, rfl⟩
    have h := (BoundedContinuousFunction.norm_coe_le_norm (mean P f n) x).trans
      (norm_mean_le P hP f n)
    exact abs_le.mp h
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(Metric.equicontinuousAt_iff_right.mp
      (averages_equicontinuous move hm h1 hop P hP heq f x)) ε hε] with y h
    rintro ⟨_,n,rfl⟩
    exact h n

end CoverFrameMixing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFrameOperator.lean
section

/-!
# The Hecke operator on bounded continuous functions

The frame space is the right coset quotient, with its quotient topology.
The Hecke branches give a positive linear contraction on this space
and commute with its right translations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Set Finset
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G)

private theorem coset_open : IsOpenMap (coset Γ) := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have heq : coset Γ ⁻¹' (coset Γ '' U) = ⋃ a : Γ, (fun g : G => (a:G) * g) '' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have ha := QuotientGroup.rightRel_apply.mp (Quotient.exact hxy)
      exact ⟨⟨x*y⁻¹, ha⟩, y, hy, by simp⟩
    · rintro ⟨a,y,hy,rfl⟩
      exact ⟨y,hy, Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simp))⟩
  change IsOpen (coset Γ ⁻¹' (coset Γ '' U))
  rw [heq]
  exact isOpen_iUnion fun a => isOpenMap_mul_left _ _ hU

/-- The quotient map to the right cosets is continuous, open and surjective. -/
theorem coset_openQuotient : IsOpenQuotientMap (coset Γ) :=
  IsOpenQuotientMap.of_isOpenMap_isQuotientMap (coset_open Γ) isQuotientMap_quotient_mk'

/-- Right translations vary continuously in both the frame and the translating group element. -/
theorem rightMul_continuous :
    Continuous (Function.uncurry (fun (x : Cosets Γ) (g : G) => rightMul Γ g x)) := by
  apply ((coset_openQuotient Γ).prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
  exact (coset_openQuotient Γ).continuous.comp continuous_mul

/-- Small right translations fill neighborhoods of each frame. -/
theorem rightMul_openOrbit (x : Cosets Γ) : IsOpenMap (fun g => rightMul Γ g x) := by
  obtain ⟨a,rfl⟩ := (coset_openQuotient Γ).surjective x
  exact (coset_open Γ).comp (isOpenMap_mul_left a)

variable [Fintype (Cosets (intersection Γ z))]

private theorem continuous_average (f : Cosets Γ →ᵇ ℝ) : Continuous (average Γ z f) := by
  apply (coset_openQuotient Γ).isQuotientMap.continuous_iff.mpr
  change Continuous (fun x : G => _ * ∑ i, f (branch Γ z x i))
  apply continuous_const.mul
  apply continuous_finsetSum
  rintro ⟨a⟩ _
  exact f.continuous.comp ((coset_openQuotient Γ).continuous.comp
    (continuous_const.mul continuous_id))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem card_pos : (0:ℝ) < Fintype.card (Cosets (intersection Γ z)) := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  exact_mod_cast Fintype.card_pos

omit [IsTopologicalGroup G] in
private theorem sum_estimate (f : Cosets Γ →ᵇ ℝ) (x : G) :
    ‖average Γ z f (coset Γ x)‖ ≤ ‖f‖ := by
  have h := card_pos Γ z
  rw [average_coset, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos h]
  calc
    _ ≤ _ * (∑ _i : Cosets (intersection Γ z), ‖f‖) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => f.norm_coe_le_norm _))
        (by positivity)
    _ = _ := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ h.ne']

/-- The finite Hecke average as a linear contraction on bounded continuous functions. -/
noncomputable def operator [CompactSpace (Cosets Γ)] :
    (Cosets Γ →ᵇ ℝ) →L[ℝ] (Cosets Γ →ᵇ ℝ) :=
  let L : (Cosets Γ →ᵇ ℝ) →ₗ[ℝ] (Cosets Γ →ᵇ ℝ) := {
    toFun := fun f => mkOfCompact ⟨average Γ z f, continuous_average Γ z f⟩
    map_add' := by
      intro f g
      ext ⟨x⟩
      change _ * (∑ i, (f + g) (branch Γ z x i)) = _ * (∑ i, f (branch Γ z x i)) +
        _ * (∑ i, g (branch Γ z x i))
      simp only [BoundedContinuousFunction.add_apply, sum_add_distrib, mul_add]
    map_smul' := by
      intro c f
      ext ⟨x⟩
      change _ * (∑ i, (c • f) (branch Γ z x i)) = c * (_ * ∑ i, f (branch Γ z x i))
      simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, ← mul_sum]
      ring }
  L.mkContinuous 1 (by
    intro f
    rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
    rintro ⟨x⟩
    exact sum_estimate Γ z f x)

/-- Evaluation on an actual frame. -/
theorem operator_apply [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) (x : Cosets Γ) :
    operator Γ z f x = average Γ z f x := rfl

/-- The sup norm contracts. -/
theorem operator_norm_le [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) :
    ‖operator Γ z f‖ ≤ ‖f‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
  rintro ⟨x⟩
  exact sum_estimate Γ z f x

/-- The branches commute with a common right translation of the frame. -/
theorem operator_translate [CompactSpace (Cosets Γ)] (g : G) (f : Cosets Γ →ᵇ ℝ) :
    operator Γ z (CoverFrameMixing.translate _ (rightMul_continuous Γ) g f) =
    CoverFrameMixing.translate _ (rightMul_continuous Γ) g (operator Γ z f) := by
  ext ⟨x⟩
  change _ * (∑ i, f (rightMul Γ g (branch Γ z x i))) = _ * (∑ i, f (branch Γ z (x*g) i))
  congr 1
  apply sum_congr rfl
  rintro ⟨a⟩ _
  change f (coset Γ (z*a*x*g)) = f (coset Γ (z*a*(x*g)))
  rw [mul_assoc]

/-- The Cesàro averages of the Hecke operator are relatively compact in the uniform norm. -/
theorem average_compact [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) :
    IsCompact (closure (Set.range (CoverFrameMixing.mean (operator Γ z) f))) := by
  apply CoverFrameMixing.averages_compact _ (rightMul_continuous Γ) _ (rightMul_openOrbit Γ)
    (operator Γ z) (operator_norm_le Γ z) (operator_translate Γ z)
  rintro ⟨x⟩
  change coset Γ (x*1) = coset Γ x
  rw [mul_one]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFrameQuotientTopology.lean
section

/-! # Topology and Borel structure of the quaternion frame quotient -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Hecke MeasureTheory TopologicalSpace

/-- The real frame group has the topology induced by its closed matrix embedding. -/
instance : LocallyCompactSpace SL := by
  let : LocallyCompactSpace Mat := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

/-- The real frame group is second countable. -/
instance : SecondCountableTopology SL := by
  let : SecondCountableTopology Mat := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

/-- The closed matrix embedding supplies a Polish topology. -/
instance : PolishSpace SL := by
  let : PolishSpace Mat := inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.polishSpace

/-- Frame events are measured in the Borel sigma-algebra. -/
noncomputable instance : MeasurableSpace SL := borel SL

instance : BorelSpace SL := ⟨rfl⟩

/-- Each congruence lattice is countable. -/
instance frameGroup_countable (l : ℕ) : Countable (frameGroup l) := by
  let : Countable Order := (QuaternionAlgebra.equivTuple 2 0 3).injective.countable
  let : Countable Orderˣ := Units.val_injective.countable
  apply Function.Surjective.countable (f := (gammaSL l).rangeRestrict)
  rintro ⟨a, u, rfl⟩
  exact ⟨u, rfl⟩

/-- The frame lattice has finite intersection with every compact subset of the frame group. -/
theorem finite_inter_compact (l : ℕ) {K : Set SL} (hK : IsCompact K) :
    ((frameGroup l : Set SL) ∩ K).Finite := by
  let F : Set Mat := Subtype.val '' K
  have hF : IsCompact F := hK.image SpecialLinearGroup.isClosedEmbedding_val.continuous
  apply (((split_preimage_compact_finite hF).image split).preimage Subtype.val_injective.injOn).subset
  rintro A ⟨⟨u,rfl⟩, hu⟩
  exact ⟨u.val.val, ⟨gammaSL l u, hu, rfl⟩, rfl⟩

/-- The represented level group is closed in the real frame group. -/
theorem frameGroup_closed (l : ℕ) : IsClosed (frameGroup l : Set SL) :=
  (CompactlyGeneratedSpace.isClosed_iff_of_t2 _).mpr fun _ hK => (finite_inter_compact l hK).isClosed

/-- Two frame cosets are separated because the difference map detects the closed subgroup. -/
instance frameQuotient_t2 (l : ℕ) : T2Space (Cosets (frameGroup l)) := by
  apply (t2Space_iff_of_isOpenQuotientMap (coset_openQuotient (frameGroup l))).mpr
  have he : {v : SL × SL | coset (frameGroup l) v.1 = coset (frameGroup l) v.2} =
      (fun v : SL × SL => v.2 * v.1⁻¹) ⁻¹' (frameGroup l : Set SL) := by
    ext v
    exact Quotient.eq.trans QuotientGroup.rightRel_apply
  rw [he]
  exact (frameGroup_closed l).preimage (continuous_snd.mul continuous_fst.inv)

/-- The orbit quotient is second countable, since the frame projection is open. -/
instance frameQuotient_secondCountable (l : ℕ) : SecondCountableTopology (Cosets (frameGroup l)) :=
  Topology.IsOpenQuotientMap.secondCountableTopology (coset_openQuotient (frameGroup l))

/-- The compact Hausdorff frame quotient is metrizable. -/
theorem frameQuotient_metrizable (l : ℕ) : MetrizableSpace (Cosets (frameGroup l)) := inferInstance

/-- The quotient measurable structure is exactly the Borel sigma-algebra. -/
theorem frameQuotient_borel (l : ℕ) : BorelSpace (Cosets (frameGroup l)) := inferInstance

end Cover.Frame

end BorderVNP
end Computability
end OAI

end
