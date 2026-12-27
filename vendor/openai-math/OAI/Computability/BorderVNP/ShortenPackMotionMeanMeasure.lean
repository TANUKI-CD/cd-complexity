-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CrossingCellBox
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords
import OAI.Computability.BorderVNP.PackedDeckEnergyRun
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology
import OAI.Computability.BorderVNP.PackedInitialLayout
import OAI.Computability.BorderVNP.PackedGridRepeat
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import Mathlib.MeasureTheory.Measure.Real

-- OAI/Computability/BorderVNP/ShortenCombiningStep.lean
section

/-!
# The exact combining operation and its length estimate

Starting with the union of the moved input packs, sort and split its charged
cables into pools, insert all physical histogram networks at once, and sum
over the public profile tuples. The resulting sewn networks satisfy the
first line of (6.3) when the finite motion estimates hold. All old distances
are measured in the quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool)

/-- The exact refinement into consecutive intervals, before inserting profiles. -/
noncomputable def pieces : Pack D P bits K :=
  ⟨layout p.layout bin perm m, p.layout.bandTables (label p.layout bin perm m) p.table⟩

/-- Public count tuple for the actual matched multiplicities. -/
abbrev Counts := ProfileCounts e (blocks p.layout bin perm m)

/-- Physical output of the combining step indexed by the profile tuple. -/
noncomputable def output (first : Fin D × Bool) (q : Counts e p bin perm) : Pack D P bits K :=
  seedOutput e (blocks p.layout bin perm m) (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) first q

/-- Subdivision and all profile insertions together preserve the full pack tensor. -/
theorem exact_sum (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ q : Counts e p bin perm, (output e p bin perm positive first q).tensor x := by
  refine (p.layout.value_bands (label p.layout bin perm m) p.table x).symm.trans ?_
  exact sum_seedOutputs e _ (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) first x

/-- Continue an adaptive profile transcript after the deterministic interval split. -/
noncomputable def history (first : Fin D × Bool) (next : ∀ q : Counts e p bin perm,
    History (output e p bin perm positive first q)) : History p :=
  History.refinePack (q := pieces (m := m) p bin perm)
    (fun x => (p.layout.value_bands (label p.layout bin perm m) p.table x).symm) <|
    .step (combineSeeds e _ (p := pieces (m := m) p bin perm) (partition p.layout bin perm m)
      (bundle p.layout bin perm m positive) first) (fun i => next ((Fintype.equivFin _).symm i))

variable (I : Type*) [Fintype I] (Q : Type*) [PseudoMetricSpace Q]

/-- Public placements of the moved inputs and of the canonical seed crossings.
Only the selected slots of a single seed have to be lifted together. -/
structure Placement where
  /-- Actual quotient sites of all input vertices. -/
  old : p.layout.Site → Q
  /-- A tangent chart for each matched crossing. -/
  chart : A → SeedChart I D
  /-- Projection of each lifted neighborhood back into the quotient host. -/
  project : A → HyperbolicHost I → Q
  /-- Endpoint lifts in this seed's neighborhood. -/
  lift : ∀ a, (layout p.layout bin perm m).CutPorts ((partition p.layout bin perm m).part a) →
    HyperbolicHost I
  /-- Projecting a cable never increases its length. -/
  nonexpanding : ∀ a u v, dist (project a u) (project a v) ≤ dist u v
  /-- Each local lift projects to its own old slot at its actual site. -/
  projects : ∀ a u, project a (lift a u) =
    oldEndpoint (layout p.layout bin perm m) ((partition p.layout bin perm m).part a) old u
  /-- Input bin addresses record the actual common segment length. -/
  bin_length : ∀ c a, bin c = some a → dist (old (p.layout.src c)) (old (p.layout.dst c)) = 2*(chart a).radius
  /-- Direction permutations do not change the length coordinate. -/
  invariant : ∀ i a, (chart (perm i a)).radius = (chart a).radius

variable {I Q}

/-- The quotient charged length of the combined pack before shortening. -/
noncomputable def Placement.input (g : Placement (m := m) p bin perm I Q) : ℝ :=
  chargedLength p.layout g.old (fun c => (bin c).isSome)

/-- The actual quotient charged length of the output associated with the specified counts. -/
noncomputable def Placement.result (g : Placement (m := m) p bin perm I Q) (q : Counts e p bin perm) : ℝ :=
  combinedQuotientLength e _ (pieces (m := m) p bin perm) (partition p.layout bin perm m)
    (bundle p.layout bin perm m positive) g.old (fun c => (bin c.1).isSome) g.project g.chart q

/-- Radius and endpoint tolerance in the common tangent charts. -/
def Placement.fits (g : Placement (m := m) p bin perm I Q) (h ν : ℝ) : Prop :=
  (∀ a, (g.chart a).radius ∈ Set.Icc (0 : ℝ) h) ∧
  ∀ a u, dist (g.lift a u) ((g.chart a).atTerminal ((bundle p.layout bin perm m positive a).terminal u)) ≤
    ν/4 * (g.chart a).radius

/-- Every actual output at a combining step obeys the first inequality of
(6.3). The matched-length saving, pool rounding, preservation of all tensors,
and quotient projection have all been accounted for on the concrete networks.
The two motion hypotheses are the mean coverage and the deviation in (6.2). -/
theorem normalized_length (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {T B : Type} [Fintype T] [Fintype B]
      (bin : p.layout.Edge → Option (T × B)) (perm : Fin D → Equiv.Perm (T × B))
      (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I Q),
      g.fits p bin perm positive h ν → ∀ copies : ℝ, 0 < copies →
      ∀ (mean : T × B → ℝ) (err : ℝ),
      (g.input p bin perm / copies) / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius) mean →
      Real.sqrt (Fintype.card T) *
        Real.sqrt (binEnergy (fun a => (count p.layout bin a : ℝ) / copies - mean a)) ≤ err →
      ∀ q : Counts e p bin perm, g.result e p bin perm positive q / copies ≤
        (1 - (ν/2)/2) * (g.input p bin perm / copies) +
        (ν/2) * ((D : ℝ) * ((2*h) * (Real.sqrt (Fintype.card B) * err))) +
        (ν/2) * ((∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) / copies) := by
  obtain ⟨ν,hν,h,hh,hsave⟩ := quotient_combining_saving (I := I) e
    (Nat.pos_of_ne_zero (NeZero.ne D)) hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro Q _ P bits p T B _ _ bin perm positive g fits copies hk mean err hmean hdev q
  let t := partition p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let l := fun a : T × B => 2*(g.chart a).radius
  have hl (a : T × B) : 0 ≤ l a ∧ l a ≤ 2*h :=
    ⟨mul_nonneg (by norm_num) (fits.1 a).1, mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)⟩
  have hinv (i : Fin D) (a) : l (perm i a) = l a := by dsimp [l]; rw [g.invariant i a]
  have charged (a) (c) (hc : c ∈ t.part a) : (bin c.1).isSome = true := by
    have he := bin_selected p.layout bin perm m (a := a) ⟨c,hc⟩
    rw [he]; rfl
  have lengths (a) (c : ↥(t.part a)) : dist (g.old (p.layout.src c.val.1)) (g.old (p.layout.dst c.val.1)) =
      2*(g.chart a).radius := (g.bin_length _ _ (bin_selected p.layout bin perm m c)).trans (hinv _ _)
  have raw := hsave (pieces (m := m) p bin perm) t _ b g.old (fun c => (bin c.1).isSome)
    g.project g.chart g.lift g.nonexpanding g.projects fits.1 charged lengths fits.2 q
  have hsel := (t.selectedLength_sum g.old).symm.trans
    (SeedIntervals.selectedLength_eq p.layout bin perm m g.old l g.bin_length hinv)
  have hraw : g.result e p bin perm positive q ≤ g.input p bin perm - (ν/2) *
      (∑ a, l a * pooledBits m (fun d => count p.layout bin (perm d a))) := by
    exact raw.trans_eq (congrArg₂ (fun x y : ℝ => x - (ν/2)*y)
      (p.layout.chargedLength_bands (label p.layout bin perm m) g.old (fun c => (bin c).isSome)) hsel)
  have hdiv := div_le_div_of_nonneg_right hraw hk.le
  rw [sub_div, mul_div_assoc] at hdiv
  simpa only [Fintype.card_fin] using normalized_length_saving perm l hl (by positivity) hinv
    (count p.layout bin) mean hk (show 0 ≤ ν/2 by positivity) hm hmean hdev hdiv

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStaticRows.lean
section

/-!
# Static row numbers for one sewn profile output

Reserve three rectangles over the old cable bands: source hooks, destination
hooks, and retained bands. The new seed cables have one fixed bank rectangle
per seed. These names and capacities are independent of the public histogram.
Unused candidate rows may be padded by the stable-name network presentation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

private def appendRows {X Y : Type} {n m : ℕ} (x : X ↪ Fin n) (y : Y ↪ Fin m) :
    X ⊕ Y ↪ Fin (n+m) := (x.sumMap y).trans finSumFinEquiv.toEmbedding

private def rectRows {X Y : Type} {n m : ℕ} (x : X ↪ Fin n) (y : Y ↪ Fin m) :
    X × Y ↪ Fin (n*m) := (x.prodMap y).trans finProdFinEquiv.toEmbedding

/-- Static band number: tail zero, then a residual and a matched prefix per axis. -/
def bandRow (D : ℕ) : Band D ↪ Fin (2*D+1) where
  toFun
    | none => ⟨0,by omega⟩
    | some (d,false) => ⟨2*d.val+1,by omega⟩
    | some (d,true) => ⟨2*d.val+2,by omega⟩
  inj' := by
    rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) h
    · rfl
    · cases c <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
    · cases b <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
    · cases b <;> cases c <;> have he := congrArg Fin.val h <;> dsimp at he
      all_goals first | omega | (congr 3; apply Fin.ext; omega)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed site template shared by all multiplicities and all histogram tuples. -/
abbrev TemplateSite := Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site

/-- Fixed cable template shared by all multiplicities and all histogram tuples. -/
abbrev TemplateEdge := (Fin D × Bool) ⊕ (Fin e.count × (Fin D × Bool)) ⊕ Σ a, (e.net a).Edge

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Site tags in a sewn output, independent of any chosen histogram. -/
abbrev SiteShape (A : Type) := p.layout.Site ⊕ Σ _ : A, TemplateSite e

/-- Cable tags in a sewn output, including both old cut slots and the retained old bands. -/
noncomputable abbrev EdgeShape :=
  let L := layout p.layout bin perm m
  let t := partition p.layout bin perm m
  L.CutPorts t.selected ⊕ {c : L.Edge // c ∉ t.selected} ⊕ Σ _ : A, TemplateEdge e

variable {nSites nEdges nSeeds : ℕ}

/-- Site-row capacity: one row per old site plus the fixed bank template for each seed. -/
abbrev siteCapacity (old seeds : ℕ) := old + seeds * Fintype.card (TemplateSite e)

/-- Cable-row capacity: three band rectangles plus a fixed cable template for each seed. -/
abbrev edgeCapacity (old seeds : ℕ) :=
  let r := old * (2*D+1)
  (r+r) + (r+seeds * Fintype.card (TemplateEdge e))

omit [NeZero D] in
/-- The rectangular cable capacity grows linearly with the numbers of old records and seeds. -/
theorem edgeCapacity_eq (old seeds : ℕ) : edgeCapacity e old seeds =
    3*(2*D+1)*old + Fintype.card (TemplateEdge e)*seeds := by unfold edgeCapacity; ring

/-- Injective static site-row names. Only the fixed paid-identity template is enumerated. -/
noncomputable def siteRows (old : p.layout.Site ↪ Fin nSites) (seed : A ↪ Fin nSeeds) :
    SiteShape e p A ↪ Fin (siteCapacity e nSites nSeeds) :=
  appendRows old ((Equiv.sigmaEquivProd A (TemplateSite e)).toEmbedding.trans
    (rectRows seed (Fintype.equivFin (TemplateSite e)).toEmbedding))

/-- Injective static cable-row names. Choosing new multiplicities never renumbers old or new records. -/
noncomputable def edgeRows (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    EdgeShape e p bin perm ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  let t := partition p.layout bin perm m
  let r := rectRows old (bandRow D)
  let selected := (Function.Embedding.subtype (fun c => c ∈ t.selected)).trans r
  let retained := (Function.Embedding.subtype (fun c => c ∉ t.selected)).trans r
  let bank := (Equiv.sigmaEquivProd A (TemplateEdge e)).toEmbedding.trans
    (rectRows seed (Fintype.equivFin (TemplateEdge e)).toEmbedding)
  appendRows (appendRows selected selected) (appendRows retained bank)

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Every actual output uses these same site and cable shapes. -/
theorem output_shape :
    (output e p bin perm positive first q).layout.Site = SiteShape e p A ∧
      (output e p bin perm positive first q).layout.Edge = EdgeShape e p bin perm := ⟨rfl,rfl⟩

/-- Static public edge rows supplied directly to the padded stable-name adapter. -/
noncomputable abbrev outputRows (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    (output e p bin perm positive first q).layout.Edge ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  edgeRows e p bin perm old seed

/-- The next allocator reads these exact row integers from the padded output presentation. -/
theorem next_cableName (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (c : EdgeShape e p bin perm) :
    let L := (output e p bin perm positive first q).layout
    let rows := outputRows e p bin perm positive first q old seed
    cableName (Packing.Names.layout L rows dummy) (Packing.Names.slot L rows c) =
      (edgeRows e p bin perm old seed c).val :=
  Packing.Names.cableName_slot _ _ _ _

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCanonicalPlacement.lean
section

/-!
# Slotwise canonical placement for a real combined pack

Oriented segment data record the two actual endpoints in the chart of their
midpoint tile. Sorted pooling can only select old segments whose direction
bin is the indicated signed permutation of the seed. The canonical
representative therefore gives the required terminal tolerance for every
slot, with each tile projecting its own local lift to the quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CanonicalPlacement

open Epoch Crossing SeedIntervals CombiningStep Set
open scoped Classical

variable {D : ℕ} {T S : Type} {window : Set (HyperbolicHost (Cube D))} {η : ℝ}

/-- A single oriented segment in the tile coordinates that are actually tested. -/
structure Segment (T S : Type) (window : Set (HyperbolicHost (Cube D))) where
  /-- Actual midpoint tile, after any post-translation. -/
  tile : T
  /-- Relative length/speed class of this segment. -/
  kind : S
  /-- The midpoint represented in the tie-resolved base tile. -/
  center : HyperbolicHost (Cube D)
  /-- Product unit tangent at the represented midpoint. -/
  direction : Direction D ℂ
  /-- The center lies in the compact window used to construct the relative bins. -/
  mem : center ∈ window
  /-- The oriented tangent has unit product norm. -/
  norm : ‖direction‖ = 1

variable (r : S → ℝ) (C : ∀ s, BinChart D window (r s) η)

/-- The product-tile address followed by the relative class and its bin. -/
abbrev Address (T : Type) := T × (Σ s, Fin (C s).bins)

/-- Determine the public bin of an oriented cable. -/
def address (y : Segment T S window) : Address r C T :=
  (y.tile,⟨y.kind,(C y.kind).code (y.center,y.direction)⟩)

/-- The direction permutations act solely on the relative bin. -/
def perm (j : Fin D) : Equiv.Perm (Address r C T) :=
  (Equiv.refl T).prodCongr (Equiv.sigmaCongrRight (fun s => (C s).perm j))

/-- Every seed in a tile uses the corresponding canonical representative. -/
noncomputable def chart (a : Address r C T) : SeedChart (Cube D) D :=
  (C a.2.1).seed a.2.2

/-- A classified segment in the appropriate signed bin can attach both of its terminals. -/
theorem hook_bound (a : Address r C T) (j : Fin D) (y : Segment T S window)
    (hy : address r C y = perm r C j a) (neg : Bool) :
    dist (endpoint y.center y.direction (r y.kind) neg) ((chart r C a).atTerminal (j,neg)) ≤
      η * (chart r C a).radius := by
  rcases a with ⟨t,s,b⟩
  rcases y with ⟨t',s',c,v,hc,hv⟩
  change ((t', ⟨s',(C s').code (c,v)⟩) : Address r C T) = (t,⟨s,(C s).perm j b⟩) at hy
  have hkind := congrArg (fun a : Address r C T => a.2.1) hy
  change s' = s at hkind
  subst s'
  have hcode := Sigma.mk.inj_iff.mp (congrArg Prod.snd hy)
  change dist (endpoint c v (r s) neg) ((C s).seed b |>.atTerminal (j,neg)) ≤ η * r s
  rw [BinChart.terminal_eq]
  exact (C s).close b j c hc v hv (eq_of_heq hcode.2) neg

variable {P : Type*} {bits : P → ℕ} {K Q : Type*} [PseudoMetricSpace Q] {m : ℕ} [NeZero D]
    (p : Pack D P bits K) (data : p.layout.Edge → Option (Segment T S window))

/-- Inactive cables have no bin and travel intact with their pack. -/
def bin (e : p.layout.Edge) : Option (Address r C T) := (data e).map (address r C)

private theorem selected_data {a : Address r C T}
    (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :
    ∃ y, data e.val.1 = some y ∧ address r C y = perm r C (direction e.val.2) a := by
  have h := bin_selected p.layout (bin r C p data) (perm r C) m e
  unfold bin at h
  cases he : data e.val.1 with
  | none => simp [he] at h
  | some y => exact ⟨y,rfl,Option.some.inj (by simpa only [he,Option.map_some] using h)⟩

variable [Fintype T] [Fintype S] (old : p.layout.Site → Q)
    (π : T → HyperbolicHost (Cube D) → Q) (nonexpanding : ∀ t u v, dist (π t u) (π t v) ≤ dist u v)

/-- A lifted description realizes both signed slots at their actual quotient sites. -/
structure Realizes : Prop where
  /-- The negative endpoint is the old source slot. -/
  src : ∀ c y, data c = some y → π y.tile (endpoint y.center y.direction (r y.kind) true) = old (p.layout.src c)
  /-- The positive endpoint is the old destination slot. -/
  dst : ∀ c y, data c = some y → π y.tile (endpoint y.center y.direction (r y.kind) false) = old (p.layout.dst c)
  /-- The short segment projects isometrically in its ball. -/
  length : ∀ c y, data c = some y → dist (old (p.layout.src c)) (old (p.layout.dst c)) = 2*r y.kind

variable (realized : Realizes r p data old π)

omit [Fintype T] [Fintype S] in
include nonexpanding realized in
/-- Build the physical placement and the fits certificate together, using
the real interval partition and both endpoint slots of each selected edge. -/
theorem exists_placement {h ν : ℝ} (hr : ∀ s, r s ∈ Icc (0:ℝ) h) (hη : η ≤ ν/4) :
    ∃ g : Placement (m := m) p (bin r C p data) (perm r C) (Cube D) Q,
      g.old = old ∧ g.chart = chart r C ∧ g.project = (fun a => π a.1) ∧
      g.fits p (bin r C p data) (perm r C) (fun _ => true) h ν := by
  let pick {a} (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :=
    (selected_data r C p data e).choose
  have spec {a} (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :
      data e.val.1 = some (pick e) ∧ address r C (pick e) = perm r C (direction e.val.2) a :=
    (selected_data r C p data e).choose_spec
  let lift (a : Address r C T) : (layout p.layout (bin r C p data) (perm r C) m).CutPorts
      ((partition p.layout (bin r C p data) (perm r C) m).part a) → HyperbolicHost (Cube D) :=
    Sum.elim (fun e => endpoint (pick e).center (pick e).direction (r (pick e).kind) true)
      (fun e => endpoint (pick e).center (pick e).direction (r (pick e).kind) false)
  refine ⟨{
    old := old
    chart := chart r C
    project := fun a => π a.1
    lift := lift
    nonexpanding := fun a => nonexpanding a.1
    projects := ?_
    bin_length := ?_
    invariant := ?_
  },rfl,rfl,rfl,?_⟩
  · intro a q
    cases q with
    | inl e =>
      have ht : (pick e).tile = a.1 := congrArg Prod.fst (spec e).2
      exact ht ▸ realized.src _ _ (spec e).1
    | inr e =>
      have ht : (pick e).tile = a.1 := congrArg Prod.fst (spec e).2
      exact ht ▸ realized.dst _ _ (spec e).1
  · intro e a hbin
    unfold bin at hbin
    cases he : data e with
    | none => simp [he] at hbin
    | some y =>
      have ha : address r C y = a := Option.some.inj (by simpa only [he,Option.map_some] using hbin)
      subst a
      exact realized.length _ _ he
  · intro j a; rfl
  · refine ⟨fun a => hr a.2.1,?_⟩
    intro a q
    cases q with
    | inl e =>
      exact (hook_bound r C a _ (pick e) (spec e).2 true).trans (mul_le_mul_of_nonneg_right hη (hr a.2.1).1)
    | inr e =>
      exact (hook_bound r C a _ (pick e) (spec e).2 false).trans (mul_le_mul_of_nonneg_right hη (hr a.2.1).1)

end Shortening.CanonicalPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSeedTags.lean
section

/-! # The parameter-ring identity and use-bit readback for simultaneous seed profiles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D m b : ℕ} {P : Type*} {bits : P → ℕ} {E Param Gadget Team : Type*}
    [Field E] {A : Type} [Fintype A]
variable (src : Pack D P bits (Entry Param Gadget)) (e : PaidIdentity E D m)
    (position : e.Entry → Gadget) (j : A → ℕ) (t : AddressPartition src.layout A)
    (bundle : ∀ a, Bundle src.layout (t.part a) (j a*m)) (first : Fin D × Bool)
    (q : ProfileCounts e j)

/-- Network of all selected profiles, attached to the cut in seed order. -/
noncomputable abbrev seedLayout :=
  t.parallel (fun a => (bundle a).expose (e.profile (j a) (q a).val))

/-- Each local bank reads and counts its concrete one-copy gadget positions. -/
noncomputable def seedInner :
    (seedLayout src e j t bundle q).Tables (Entry Param Gadget) :=
  t.parallelTables _ (fun a => (bundle a).exposeTables _
    (profileTags e position (j a) (q a).val first))

/-- Physical result of the simultaneous replacement, indexed directly by
the attained public histogram at each seed. -/
noncomputable def seedTags : Pack D P bits (Entry Param Gadget) :=
  let O := src.layout.cut t.selected
  let G := seedLayout src e j t bundle q
  ⟨O.sew G, O.sewTables G (src.layout.cutTables t.selected src.table)
    (seedInner src e position j t bundle first q)⟩

/-- A source's grouped unary labels survive every public histogram insertion. -/
noncomputable def seedWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (seedTags src e position j t bundle first q).layout
      (seedTags src e position j t bundle first q).table :=
  words.cutSew t.selected _ _ (fun ⟨a,v⟩ _ _ =>
    profile_noPower e position (j a) (q a).val first v _ _)

/-- For every choice of private fine variables, specialization of the true
field-valued seed identities gives an exact polynomial sum. In particular,
the weighted unary positions remain formal throughout the adaptive construction. -/
theorem sum_seedTags (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ q : ProfileCounts e j, (interpretPack values (seedTags src e position j t bundle first q)).tensor x := by
  let empty : Pack D P bits E := ⟨src.layout, fun _ _ _ => 0⟩
  let G := seedLayout src e j t bundle
  let scalar (h : ProfileCounts e j) : (G h).Tables E :=
    t.parallelTables _ (seedTables e j (p := empty) t bundle first h)
  let inner (h : ProfileCounts e j) : (G h).Tables (MvPolynomial Param E) :=
    fun v z y => C (scalar h v z y)
  have field (s : Ports (src.layout.cutWidths t.selected)) :
      src.layout.cutEquality t.selected s = ∑ h, (G h).value (scalar h) s :=
    sum_seedNetworks e j (p := empty) t bundle first s
  have joint (s : Ports (src.layout.cutWidths t.selected)) :
      src.layout.cutEquality (R := MvPolynomial Param E) t.selected s =
        ∑ h, (G h).value (inner h) s := by
    have eq := congrArg (C : E →+* MvPolynomial Param E) (field s)
    simpa only [Network.cutEquality, apply_ite C, map_one, map_zero, map_sum, map_prod,
      Network.value, Network.read, inner] using eq
  refine (src.layout.value_replace t.selected (interpretPack values src).table G inner joint x).trans ?_
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg (fun tab : ((src.layout.cut t.selected).sew (G h)).Tables (MvPolynomial Param E) =>
    ((src.layout.cut t.selected).sew (G h)).value tab x)
  funext v z y
  rcases v with old | ⟨a,w⟩
  · rfl
  · exact (interpret_profileTags e position values lookup (j a) (h a).val first w _ _).symm

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTaggedRound.lean
section

/-! # Actual public pool splitting and simultaneous profile insertion on tagged boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening SeedIntervals Packing MvPolynomial
open scoped BigOperators Classical

variable {D m b : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ}
    {Team Param Gadget E : Type*} [Field E]
variable (src : Pack D P bits (Entry Param Gadget))
    {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- The physical interval decomposition used by the seed pools. -/
noncomputable def roundPieces : Pack D P bits (Entry Param Gadget) :=
  ⟨src.layout.bands (label src.layout bin perm m),
    src.layout.bandTables (label src.layout bin perm m) src.table⟩

/-- Use-bit readback in the same sparse cable rows selected by the seed allocator. -/
noncomputable def roundPieceWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (roundPieces src bin perm m).layout
      (roundPieces src bin perm m).table where
  site := words.site
  selected := src.layout.bandTables (label src.layout bin perm m) words.selected
  located v _ _ w h := words.located v _ _ w h
  exact v _ _ := words.exact v _ _

variable {m} (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (positive : src.layout.Edge → Bool) (first : Fin D × Bool)

/-- The output network and its tagged factors for one attained public count tuple. -/
noncomputable def roundTags (q : ProfileCounts e (blocks src.layout bin perm m)) :
    Pack D P bits (Entry Param Gadget) :=
  seedTags (roundPieces src bin perm m) e position (blocks src.layout bin perm m)
    (partition src.layout bin perm m) (bundle src.layout bin perm m positive) first q

/-- The integer row names and intervals in the output agree with the actual
field-valued shortening step used by the geometric recursion. -/
theorem roundTags_layout (fieldTable : src.layout.Tables E)
    (q : ProfileCounts e (blocks src.layout bin perm m)) :
    (roundTags src bin perm e position positive first q).layout =
      (CombiningStep.output e ⟨src.layout,fieldTable⟩ bin perm positive first q).layout := rfl

/-- Every tagged input gives a genuine exact sum of the tagged outputs in
the parameter polynomial ring. The identity uses precisely the same choices
as the public geometry, which consults the row names and widths. -/
theorem roundTags_sum (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ q, (interpretPack values (roundTags src bin perm e position positive first q)).tensor x :=
  (src.layout.value_bands (label src.layout bin perm m) (interpretPack values src).table x).symm.trans
    (sum_seedTags (roundPieces src bin perm m) e position _ _ _ first values lookup x)

/-- Reading the original parameter bits from the current boxes remains
valid after this particular combining round, including cuts of old gadgets. -/
noncomputable def roundWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table)
    (q : ProfileCounts e (blocks src.layout bin perm m)) :
    PowerWords Team Param Gadget b (roundTags src bin perm e position positive first q).layout
      (roundTags src bin perm e position positive first q).table :=
  seedWords (roundPieces src bin perm m) e position _ _ _ first q (roundPieceWords src bin perm m words)

/-- Removing unused sparse row names preserves the local readback at the
original host sites and introduces no extra slot or scalar occurrence. -/
noncomputable def denseWords [Fintype Team] [Fintype Param]
    {M : ℕ} (rows : src.layout.Edge ↪ Fin M)
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (Names.denseLayout src.layout rows)
      (Names.tables src.layout (Names.denseRank src.layout rows).toEmbedding
        (fun i => src.layout.src ((Names.denseRank src.layout rows).symm i)) src.table) where
  site := words.site
  selected := Names.tables src.layout (Names.denseRank src.layout rows).toEmbedding
    (fun i => src.layout.src ((Names.denseRank src.layout rows).symm i)) words.selected
  located v _ _ w h := words.located v _ _ w h
  exact v _ _ := words.exact v _ _

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPaddedCapacity.lean
section

/-!
# Padded site and cable capacities over the full shortening history

The static old-edge rectangles reserve both hooks and a retained band, including
holes. Each combining round first places the complete arrays of all child packs
side by side and then reserves the actual bank templates. Congruence reduction
bounds the number of geometric seed tiles by the starting cover volume.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing
open scoped Classical

/-- Numbers of reserved site and cable identifiers in one stable pack. -/
structure Shape where
  /-- Number of reserved site records. -/
  sites : ℕ
  /-- Number of reserved cable records, including unused band names. -/
  edges : ℕ

/-- Global array length, counting a single query lane per available tile. -/
def Shape.volume (s : Shape) (tiles : ℕ) : ℕ := s.sites+s.edges+tiles+1

/-- Row-major disjoint union of complete child tables. -/
def Shape.parallel (s : Shape) (fan : ℕ) : Shape := ⟨fan*s.sites,fan*s.edges⟩

/-- An epoch's initial subdivision reserves up to `extra` interior sites per
old cable and up to `extra+1` resulting hop cables, including holes. -/
def Shape.subdivide (s : Shape) (extra : ℕ) : Shape :=
  ⟨s.sites+extra*s.edges,(extra+1)*s.edges⟩

/-- Actual capacity of one sparse successor serialization, including all
retained and cut band slots regardless of which histogram selects them. -/
noncomputable def Shape.sew {D m : ℕ} {K : Type*} [Field K] (s : Shape)
    (e : PaidIdentity K D m) (seeds : ℕ) : Shape :=
  ⟨StaticRows.siteCapacity e s.sites seeds,StaticRows.edgeCapacity e s.edges seeds⟩

/-- Congruence reduction gives enough distinct initial tiles for every
intermediate stage, uniformly in the varying cover level. -/
theorem tiles_mono (I : Type*) [Fintype I] {l z : ℕ} (h : l ≤ z) :
    Fintype.card (I → Deck l) ≤ Fintype.card (I → Deck z) :=
  Fintype.card_le_of_surjective (fun x i => deckReduction h (x i))
    (Function.Surjective.piMap fun _ : I => deckReduction_surjective h)

/-- Exact geometric seed arity, bounded using the common starting cover. -/
theorem seed_card_le (I B : Type*) [Fintype I] [Fintype B] {l z bins : ℕ}
    (h : l ≤ z) (hb : Fintype.card B ≤ bins) :
    Fintype.card ((I → Deck l) × B) ≤ Fintype.card (I → Deck z)*bins := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (tiles_mono I h) hb

/-- Subdivision and pack replication multiply the linear volume only by
their fixed arities. -/
theorem Shape.subdivide_volume (s : Shape) (extra V : ℕ) :
    (s.subdivide extra).volume V ≤ (2*extra+1)*s.volume V := by
  simp only [Shape.volume,Shape.subdivide]
  nlinarith

theorem Shape.parallel_volume (s : Shape) {fan : ℕ} (hf : 1 ≤ fan) (V : ℕ) :
    (s.parallel fan).volume V ≤ fan*s.volume V := by
  simp only [Shape.volume,Shape.parallel]
  nlinarith [Nat.mul_le_mul_right (V+1) hf]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed factor covering every rectangular old-band and seed allocation. -/
noncomputable def sewFactor (bins : ℕ) :=
  3*(2*D+1)+bins*(Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e))+1

theorem sewFactor_pos (bins : ℕ) : 1 ≤ sewFactor e bins := by unfold sewFactor; omega

/-- Concrete stable row capacity of a combine: K complete old arrays plus the
fixed cut and bank rectangles. Unused cable names are all charged in this bound. -/
theorem Shape.sew_volume (s : Shape) (bins V seeds : ℕ) (hs : seeds ≤ V*bins) :
    (s.sew e seeds).volume V ≤ sewFactor e bins*s.volume V := by
  let N := s.volume V
  let bank := Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e)
  let bands := 3*(2*D+1)
  have hsites : s.sites+V+1 ≤ N := by dsimp [N,Shape.volume]; omega
  have hedges : bands*s.edges ≤ bands*N := Nat.mul_le_mul_left _ (by dsimp [N,Shape.volume]; omega)
  have htiles : V ≤ N := by dsimp [N,Shape.volume]; omega
  have hb : seeds*bank ≤ bins*bank*N := (Nat.mul_le_mul_right _ hs).trans (by
    rw [show V*bins*bank = bins*bank*V by ring]
    exact Nat.mul_le_mul_left _ htiles)
  calc
    _ = s.sites+V+1 + bands*s.edges + seeds*bank := by
      simp only [Shape.volume,Shape.sew,StaticRows.edgeCapacity_eq,StaticRows.siteCapacity,bank,bands]; ring
    _ ≤ N + bands*N + bins*bank*N := Nat.add_le_add (Nat.add_le_add hsites hedges) hb
    _ = _ := by change _ = (bands+bins*bank+1)*N; ring

/-- State after `j` combining subrounds of one epoch. -/
noncomputable def combineRows (fan : ℕ) (seeds : ℕ → ℕ) (base : Shape) : ℕ → Shape
  | 0 => base
  | j+1 => ((combineRows fan seeds base j).parallel fan).sew e (seeds j)

/-- Capacity growth throughout the subrounds, even if every possible band
and bank is reserved at every stage. -/
theorem combineRows_le {fan : ℕ} (hf : 1 ≤ fan) (V bins : ℕ) (seeds : ℕ → ℕ)
    (hs : ∀ j, seeds j ≤ V*bins) (base : Shape) (j : ℕ) :
    (combineRows e fan seeds base j).volume V ≤ (sewFactor e bins*fan)^j * base.volume V := by
  induction j with
  | zero => simp [combineRows]
  | succ j ih =>
    calc
      _ ≤ sewFactor e bins*((combineRows e fan seeds base j).parallel fan).volume V :=
        Shape.sew_volume e _ _ _ _ (hs j)
      _ ≤ sewFactor e bins*(fan*((sewFactor e bins*fan)^j*base.volume V)) :=
        Nat.mul_le_mul_left _ ((Shape.parallel_volume _ hf _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; ring

/-- The static pack at each epoch boundary. Rounding changes physical sites
and charge flags, while the row and cable shapes are those of the sewn layout. -/
noncomputable def epochRows (fan rounds extra : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape) : ℕ → Shape
  | 0 => initial
  | t+1 => combineRows e fan (seeds t) ((epochRows fan rounds extra seeds initial t).subdivide extra) rounds

/-- Total fixed row multiplier in one epoch, including subdivision and all pack copies. -/
noncomputable def epochFactor (fan rounds extra bins : ℕ) :=
  (sewFactor e bins*fan)^rounds*(2*extra+1)

theorem epochFactor_pos {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ) :
    1 ≤ epochFactor e fan rounds extra bins := by
  exact Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (sewFactor_pos e bins) hf)) (by omega)

/-- Actual stable rectangle capacity at every epoch boundary. -/
theorem epochRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (t : ℕ) :
    (epochRows e fan rounds extra seeds initial t).volume V ≤
      (epochFactor e fan rounds extra bins)^t * initial.volume V := by
  induction t with
  | zero => simp [epochRows]
  | succ t ih =>
    let old := epochRows e fan rounds extra seeds initial t
    calc
      _ ≤ (sewFactor e bins*fan)^rounds * (old.subdivide extra).volume V :=
        combineRows_le e hf V bins (seeds t) (hs t) _ rounds
      _ ≤ (sewFactor e bins*fan)^rounds *
          ((2*extra+1)*((epochFactor e fan rounds extra bins)^t*initial.volume V)) :=
        Nat.mul_le_mul_left _ ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; unfold epochFactor; ring

/-- Raw histogram inputs include the K children of the currently processed
node. One remaining combining step already pays for this replication. Thus
there is a single geometric-growth power per epoch, including padded holes. -/
theorem joinedRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    (sub.parallel fan).volume V ≤ (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let C := sewFactor e bins*fan
  let G := epochFactor e fan rounds extra bins
  have hp : 1 ≤ C := Nat.mul_pos (sewFactor_pos e bins) hf
  have hfan : fan ≤ C := Nat.le_mul_of_pos_left fan (sewFactor_pos e bins)
  have pow : fan*C^j ≤ C^rounds := (Nat.mul_le_mul_right _ hfan).trans
    ((by rw [←pow_succ']; exact Nat.pow_le_pow_right hp hj : C*C^j ≤ C^rounds))
  have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
  have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
  calc
    _ ≤ fan*(C^j*((2*extra+1)*(G^t*initial.volume V))) :=
      (sub.parallel_volume hf _).trans (Nat.mul_le_mul_left _ (subcap.trans (Nat.mul_le_mul_left _
        ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap)))))
    _ = (fan*C^j)*((2*extra+1)*(G^t*initial.volume V)) := by ring
    _ ≤ C^rounds*((2*extra+1)*(G^t*initial.volume V)) := Nat.mul_le_mul_right _ pow
    _ = G^(t+1)*initial.volume V := by rw [pow_succ']; dsimp [G,epochFactor,C]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (epochFactor_pos e hf _ _ _) ht)

/-- Across the whole tree, the number of nodes at a level cancels the
fan-in powers already included in each node's rectangle. All levels thus
carry just one full leaf multiplicity, including every padded hole. -/
theorem tree_level_volume {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    fan^(rounds*T-(rounds*t+j+1))*(sub.parallel fan).volume V ≤
      (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let F := sewFactor e bins
  let P := 2*extra+1
  let G := epochFactor e fan rounds extra bins
  have hF : 1 ≤ F := sewFactor_pos e bins
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hdepth : rounds*t+j+1 ≤ rounds*T := by
    have hm := Nat.mul_le_mul_left rounds ht
    rw [Nat.mul_succ] at hm
    omega
  have hleaf : fan^(rounds*T-(rounds*t+j+1)) * fan^(rounds*t+j+1) = fan^(rounds*T) := by
    rw [←pow_add,Nat.sub_add_cancel hdepth]
  have each : (sub.parallel fan).volume V ≤
      fan^(rounds*t+j+1)*(F^(rounds*t+j)*P^(t+1))*initial.volume V := by
    have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
    have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
    apply (sub.parallel_volume hf _).trans
    apply (Nat.mul_le_mul_left fan (subcap.trans (Nat.mul_le_mul_left _
      ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap))))).trans_eq
    dsimp only [G,epochFactor,F,P]
    simp only [mul_pow,pow_add,pow_mul,pow_one]
    ring
  have Fbound := Nat.pow_le_pow_right hF (show rounds*t+j ≤ rounds*T by omega)
  have Pbound := Nat.pow_le_pow_right hP ht
  calc
    _ ≤ fan^(rounds*T-(rounds*t+j+1))*(fan^(rounds*t+j+1)*(F^(rounds*t+j)*P^(t+1))*initial.volume V) :=
      Nat.mul_le_mul_left _ each
    _ = fan^(rounds*T)*(F^(rounds*t+j)*P^(t+1))*initial.volume V := by
      rw [←hleaf]; ring
    _ ≤ fan^(rounds*T)*(F^(rounds*T)*P^T)*initial.volume V :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul Fbound Pbound))
    _ = _ := by dsimp [epochFactor,F,P]; simp only [mul_pow,pow_mul]; ring

/-- Summing over every epoch and combining subround charges at most
the number of levels times the single terminal tree capacity. -/
theorem tree_volume {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (T : ℕ) :
    (∑ tj : Fin T × Fin rounds,
      let old := epochRows e fan rounds extra seeds initial tj.1.val
      let sub := combineRows e fan (seeds tj.1.val) (old.subdivide extra) tj.2.val
      fan^(rounds*T-(rounds*tj.1.val+tj.2.val+1))*(sub.parallel fan).volume V) ≤
      T*rounds*((epochFactor e fan rounds extra bins)^T*initial.volume V) := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
    Finset.sum_le_sum (s := Finset.univ) fun (tj : Fin T × Fin rounds) _ =>
      tree_level_volume e hf rounds extra V bins seeds hs initial tj.1.isLt tj.2.isLt

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochSewnConcentration.lean
section

/-!
# Concentration of the actual sewn profile

After normalizing by the input multiplicity, the count of every output
tile satisfies the bounded-neighbor estimate with one fixed expansion
constant. Equation (6.2) then gives the concentration part of (6.3)
for the joint histogram's real physical pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Crossing Finset
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {T B : Type} [Fintype T] [Fintype B]

/-- The second estimate in (6.3) with the left-hand side computed from
the eligible physical edges of the concrete simultaneous profile replacement.
Eligibility can select precisely the positive-length charged segments whose
midpoint lies in the given output tile. -/
theorem sewnProfile_concentration (e : PaidIdentity K D m) (j : T × B → ℕ)
    {p : Pack D P bits K} (t : AddressPartition p.layout (T × B))
    (b : ∀ a, Bundle p.layout (t.part a) (j a*m)) (q : ProfileCounts e j)
    (active : p.layout.Edge → Prop) (addr : p.layout.Edge → T × B) (donor : Equiv.Perm (T × B))
    (near : T → Finset (T × B)) (post : T → (sewnProfile e j t b q).Edge → Prop)
    (hretain : ∀ o (x : {x : p.layout.Edge // x ∉ t.selected}), post o (.inr (.inl x)) →
      active x.val ∧ addr x.val ∈ near o)
    (hhook : ∀ o a k, post o (.inl (t.includePort a k)) → donor a ∈ near o)
    (hnew : ∀ o a x, post o (.inr (.inr ⟨a,x⟩)) → donor a ∈ near o)
    (hwidth : ∀ a, j a ≤ addressWidth p.layout.width active addr (donor a))
    (fanIn fanOut : ℕ) (hIn : ∀ o, (near o).card ≤ fanIn)
    (hOut : ∀ a, (univ.filter fun o => a ∈ near o).card ≤ fanOut)
    (g : T × B → ℝ) {k W err : ℝ} (hk : 0 < k)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) * Real.sqrt
      (binEnergy fun a => addressWidth p.layout.width active addr a / k - g a) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun o =>
      testedWidth (sewnProfile e j t b q).width (post o) / k)) ≤
      ((1 + profileWidthBound e : ℕ) : ℝ) * Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  let G : ℝ := (1 + profileWidthBound e : ℕ)
  let s (a : T × B) : ℝ := addressWidth p.layout.width active addr a / k
  let x (o : T) : ℝ := testedWidth (sewnProfile e j t b q).width (post o) / k
  have hG : 0 < G := by dsimp [G]; positivity
  have hx (o : T) : 0 ≤ x o / G := by dsimp [x]; positivity
  have hload (o : T) : x o / G ≤ ∑ a ∈ near o, s a := by
    have h := sewnProfile_width_le e j t b q active addr donor (near o) (post o)
      (hretain o) (hhook o) (hnew o) hwidth
    have hcast : (testedWidth (sewnProfile e j t b q).width (post o) : ℝ) ≤
        G * ∑ a ∈ near o, (addressWidth p.layout.width active addr a : ℝ) := by
      dsimp only [G]
      exact_mod_cast h
    rw [div_le_iff₀ hG]
    dsimp only [x,s]
    rw [← Finset.sum_div]
    calc
      _ ≤ (G * ∑ a ∈ near o, (addressWidth p.layout.width active addr a : ℝ)) / k :=
        div_le_div_of_nonneg_right hcast hk.le
      _ = _ := by ring
  have h := normalized_concentration near s g (fun o => x o / G) fanIn fanOut
    hx hload hIn hOut hmean hdev
  have henergy : binEnergy (fun o => x o / G) = binEnergy x / G^2 := by
    simp only [binEnergy, div_pow, Finset.sum_div]
  have hsqrt : Real.sqrt (binEnergy (fun o => x o / G)) = Real.sqrt (binEnergy x) / G := by
    rw [henergy,Real.sqrt_div (show 0 ≤ binEnergy x from sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hG.le]
  rw [hsqrt, ← mul_div_assoc, div_le_iff₀ hG] at h
  change Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy x) ≤ G * _ * _
  calc
    _ ≤ (Real.sqrt ((fanIn : ℝ) * fanOut) * (W+err)) * G := h
    _ = _ := by ring

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCombiningConcentration.lean
section

/-!
# Concentration of the sorted and sewn output

Interval subdivision preserves each bin's bit count. One chosen direction
at each seed supplies enough actual bits to pay for that seed's hooks and
new cables. The tile count below includes exactly the positive-length
charged edges in the specified midpoint tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- The widths of all active interval bands at a bin sum to its original population. -/
theorem bandAddressWidth (addr : p.layout.Edge → A)
    (haddr : ∀ c a, bin c = some a → addr c = a) (a : A) :
    addressWidth (layout p.layout bin perm m).width (fun c => (bin c.1).isSome = true)
      (fun c => addr c.1) a = count p.layout bin a := by
  unfold addressWidth testedWidth
  rw [count_eq_sum]
  refine (Fintype.sum_prod_type (fun c : p.layout.Edge × Band D =>
    @ite ℕ ((bin c.1).isSome = true ∧ addr c.1 = a) (Classical.propDecidable _)
      ((layout p.layout bin perm m).width c) 0)).trans ?_
  apply Finset.sum_congr rfl
  intro c _
  have he : ((bin c).isSome = true ∧ addr c = a) ↔ bin c = some a := by
    cases hb : bin c with
    | none => simp
    | some a' => simp [haddr c a' hb]
  by_cases hc : bin c = some a
  · simpa [hc, haddr c a hc] using p.layout.sum_bands_width (label p.layout bin perm m) c
  · simp [he, hc]

omit [Field K] [Fintype A] in
/-- The first direction supplies at least one input bit per block whenever
the one-copy width is positive. -/
theorem blocks_le_donor (hm : 0 < m) (a : A) :
    blocks p.layout bin perm m a ≤ count p.layout bin (perm 0 a) := by
  have h := take_le p.layout bin perm m (perm 0 a) 0
  simp only [take, Equiv.symm_apply_apply, common] at h
  exact (Nat.le_mul_of_pos_right _ hm).trans (h.trans (Nat.div_le_self ..))

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)

/-- The actual sewn layout independently of its local coefficient entries. -/
noncomputable abbrev physical (q : Counts e p bin perm) :=
  sewnProfile e (blocks p.layout bin perm m) (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q

/-- Quotient placement of retained old sites and inserted profile sites. -/
noncomputable def Placement.postSites (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) : (physical p bin perm e positive q).Site → Q :=
  let t := partition p.layout bin perm m
  let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
  Sum.elim g.old (t.parallelSites G (fun a v => g.project a ((g.chart a).atSite ((G a).position v))))

/-- Designated output cables, including the hooks and selectors. -/
noncomputable def postMask (q : Counts e p bin perm) : (physical p bin perm e positive q).Edge → Bool :=
  profileCharges (layout p.layout bin perm m) (partition p.layout bin perm m).selected _
    (fun c => (bin c.1).isSome)

/-- The cost used in the length estimate is on the same edges, with the same
quotient placements and charge mask used in the concentration estimate. -/
theorem result_eq_chargedLength (g : Placement (m := m) p bin perm I Q) (q : Counts e p bin perm) :
    g.result e p bin perm positive q = chargedLength (physical p bin perm e positive q)
      (g.postSites p bin perm e positive q) (postMask p bin perm e positive q) := rfl

/-- Only positive-length charged segments contribute to an output midpoint tile. -/
def Placement.inTile {T : Type*} (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) (tile : (physical p bin perm e positive q).Edge → T)
    (o : T) (c : (physical p bin perm e positive q).Edge) : Prop :=
  let N := physical p bin perm e positive q
  let place := g.postSites p bin perm e positive q
  postMask p bin perm e positive q c = true ∧
    place (N.src c) ≠ place (N.dst c) ∧ tile c = o

variable {T B : Type} [Fintype T] [Fintype B]

/-- The second line of (6.3) for the concrete sorted-interval output, using
the measured support of retained midpoints, hooks and new profile segments.
All population and donor-width estimates come from the actual pool allocation. -/
theorem normalized_concentration (p : Pack D P bits K) (bin : p.layout.Edge → Option (T × B))
    (perm : Fin D → Equiv.Perm (T × B)) (e : PaidIdentity K D m) (hm : 0 < m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) (tile : (physical p bin perm e positive q).Edge → T)
    (addr : p.layout.Edge → T × B) (haddr : ∀ c a, bin c = some a → addr c = a)
    (near : T → Finset (T × B))
    (hretain : ∀ o (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}),
      g.inTile p bin perm e positive q tile o (.inr (.inl c)) → addr c.val.1 ∈ near o)
    (hhook : ∀ o a k, g.inTile p bin perm e positive q tile o
      (.inl ((partition p.layout bin perm m).includePort a k)) → perm 0 a ∈ near o)
    (hnew : ∀ o a x, g.inTile p bin perm e positive q tile o (.inr (.inr ⟨a,x⟩)) → perm 0 a ∈ near o)
    (fanIn fanOut : ℕ) (hIn : ∀ o, (near o).card ≤ fanIn)
    (hOut : ∀ a, (Finset.univ.filter fun o => a ∈ near o).card ≤ fanOut)
    (mean : T × B → ℝ) {copies W err : ℝ} (hk : 0 < copies)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy mean) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) *
      Real.sqrt (binEnergy fun a => count p.layout bin a / copies - mean a) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun o =>
      testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o) / copies)) ≤
      ((1 + profileWidthBound e : ℕ) : ℝ) * Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  let n := layout p.layout bin perm m
  let active := fun c : n.Edge => (bin c.1).isSome = true
  let label := fun c : n.Edge => addr c.1
  have hcount (a) : addressWidth (pieces (m := m) p bin perm).layout.width active label a = count p.layout bin a :=
    bandAddressWidth (m := m) p bin perm addr haddr a
  apply sewnProfile_concentration e _ (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q active label
    (perm 0) near (g.inTile p bin perm e positive q tile)
    (fun o c hc => ⟨hc.1, hretain o c hc⟩) hhook hnew _ fanIn fanOut hIn hOut mean hk hmean
  · simpa only [hcount] using hdev
  · intro a; rw [hcount]; exact blocks_le_donor p bin perm hm a

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPackMotions.lean
section

/-!
# Choosing whole-pack motions from actual sorted bin populations

The chosen motion for a pack acts jointly on all of its cables. Tags of
different input packs remain independent until their disjoint union is
formed. Its integer bin population is exactly the sum of the individual
moved populations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)

/-- The bin of a cable in the moved disjoint union; its copy tag determines
which of the selected whole-pack motions acts on it. -/
def jointBin (ω : Fin copies → M) : (parallelPacks input).layout.Edge → Option A :=
  fun c => movedBin c.1 (ω c.1) c.2

omit [Fintype M] in
/-- Populations of the moved copies add exactly before matching. -/
theorem joint_count (ω : Fin copies → M) (a : A) :
    count (parallelPacks input).layout (jointBin input movedBin ω) a =
      ∑ i, count (input i).layout (movedBin i (ω i)) a := by
  simp only [count_eq_sum]
  exact Fintype.sum_sigma (fun z : Σ i, (input i).layout.Edge =>
    if movedBin z.1 (ω z.1) z.2 = some a then (input z.1).layout.width z.2 else 0)

/-- The bin mean in (6.2), as the average of the expected actual cable counts. -/
noncomputable def binMean (prob : Fin copies → M → ℝ) (a : A) : ℝ :=
  (∑ i, motionMean prob (fun l m b => (count (input l).layout (movedBin l m) b : ℝ)) i a) / copies

/-- Actual independent whole-pack motions can achieve (6.2) on the disjoint
union's sorted-bin populations. No independence within a pack is required. -/
theorem choose_motions [NeZero copies] [Fintype A] (prob : Fin copies → M → ℝ)
    (hpos : ∀ i m, 0 ≤ prob i m) (hprob : ∀ i, ∑ m, prob i m = 1)
    {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i m, tiles * binEnergy (fun a => (count (input i).layout (movedBin i m) a : ℝ)) ≤ radius^2) :
    ∃ ω : Fin copies → M, Real.sqrt tiles *
      Real.sqrt (binEnergy (fun a => count (parallelPacks input).layout (jointBin input movedBin ω) a / copies -
        binMean input movedBin prob a)) ≤ radius / Real.sqrt copies := by
  obtain ⟨ω,hω⟩ := exists_concentrated_motions prob hpos hprob
    (fun i m a => (count (input i).layout (movedBin i m) a : ℝ)) ht hr hbound
  refine ⟨ω, ?_⟩
  simp only [binMean, joint_count, Nat.cast_sum, Fintype.card_fin] at *
  exact hω

variable {Q : Type*} [PseudoMetricSpace Q]

omit [Fintype M] in
/-- Length in the moved disjoint union is the sum of the individual moved
charged lengths. -/
theorem joint_length (ω : Fin copies → M) (place : ∀ i, M → (input i).layout.Site → Q) :
    chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
      (fun c => (jointBin input movedBin ω c).isSome) =
      ∑ i, chargedLength (input i).layout (place i (ω i)) (fun c => (movedBin i (ω i) c).isSome) := by
  unfold chargedLength
  exact Fintype.sum_sigma (fun c : Σ i, (input i).layout.Edge =>
    if (movedBin c.1 (ω c.1) c.2).isSome then ((input c.1).layout.width c.2 : ℝ) *
      dist (place c.1 (ω c.1) ((input c.1).layout.src c.2)) (place c.1 (ω c.1) ((input c.1).layout.dst c.2))
    else 0)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPackMotionMean.lean
section

/-!
# The finite-motion law on the actual charged cables

The bin mean used to choose whole-pack motions equals the weighted sum of the
marginal laws of the original charged cables. Uncharged cables stay in the
network and contribute zero to all bin counts. A single motion acts on every
cable of a given pack; the identity uses linearity of the finite sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)
variable (prob : Fin copies → M → ℝ)

/-- Charged input cables, tagged by the pack which moves them together. -/
abbrev Active := Σ i : Fin copies, {e : (input i).layout.Edge // charged i e = true}

/-- An active cable's actual bit width divided by the number of packs. -/
noncomputable def normalizedWidth (w : Active input charged) : ℝ :=
  ((input w.1).layout.width w.2.val : ℝ) / copies

/-- Marginal probability of one actual moved cable arriving in an address. -/
noncomputable def finiteWireLaw (w : Active input charged) (a : A) : ℝ :=
  ∑ m, if movedBin w.1 m w.2.val = some a then prob w.1 m else 0

private theorem sum_active {E R : Type*} [Fintype E] [AddCommMonoid R] (tag : E → Bool) (f : E → R)
    (hf : ∀ e, tag e ≠ true → f e = 0) :
    (∑ e, f e) = ∑ e : {e : E // tag e = true}, f e.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => tag e = true) f]
  have h : (∑ e : {e : E // ¬ tag e = true}, f e.val) = 0 :=
    Finset.sum_eq_zero fun e _ => hf e.val e.property
  rw [h, add_zero]

private theorem wire_mean (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (i : Fin copies) (a : A) :
    motionMean prob (fun l m b => (count (input l).layout (movedBin l m) b : ℝ)) i a =
      ∑ e : {e : (input i).layout.Edge // charged i e = true},
        ((input i).layout.width e.val : ℝ) * finiteWireLaw input charged movedBin prob ⟨i,e⟩ a := by
  unfold motionMean
  simp only [count_eq_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  let f := fun e : (input i).layout.Edge => ∑ m, prob i m *
    (if movedBin i m e = some a then ((input i).layout.width e : ℝ) else 0)
  change ∑ e, f e = _
  rw [sum_active (charged i) f]
  · apply Finset.sum_congr rfl
    intro e _
    change (∑ m, prob i m * (if movedBin i m e.val = some a then _ else 0)) = _
    rw [finiteWireLaw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases he : movedBin i m e.val = some a <;> simp [he, mul_comm]
  · intro e h
    apply Finset.sum_eq_zero
    intro m _
    have hn : movedBin i m e ≠ some a := by
      intro hsome
      apply h
      rw [← hmask i m e, hsome]
      rfl
    simp [hn]

/-- The actual mean of moved sorted bin populations is the sum of the normalized single-wire laws. -/
theorem binMean_eq_binCounts (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e) :
    binMean input movedBin prob =
      binCounts (normalizedWidth input charged) (finiteWireLaw input charged movedBin prob) := by
  funext a
  rw [binMean, Finset.sum_div, binCounts, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [wire_mean input charged movedBin prob hmask, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  unfold normalizedWidth
  ring

/-- If a marginal probability is nonzero, at least one motion actually put that cable in the bin. -/
theorem finiteWireLaw_support (w : Active input charged) (a : A)
    (hw : finiteWireLaw input charged movedBin prob w a ≠ 0) :
    ∃ m, movedBin w.1 m w.2.val = some a := by
  by_contra! h
  apply hw
  simp [finiteWireLaw, h]

/-- The true marginal wire laws are probabilities when each active wire is assigned to a bin. -/
theorem finiteWireLaw_sum [Fintype A] (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hp : ∀ i, ∑ m, prob i m = 1) (w : Active input charged) :
    ∑ a, finiteWireLaw input charged movedBin prob w a = 1 := by
  unfold finiteWireLaw
  rw [Finset.sum_comm, ← hp w.1]
  apply Finset.sum_congr rfl
  intro m _
  have hm : (movedBin w.1 m w.2.val).isSome = true := (hmask _ _ _).trans w.2.property
  cases h : movedBin w.1 m w.2.val with
  | none => simp [h] at hm
  | some b => simp

variable {Q : Type*} [PseudoMetricSpace Q]
variable (place : ∀ i, M → (input i).layout.Site → Q)

omit [Fintype M] in
/-- Normalized charged length of the actual moved union is the sum over the original tagged
cables of their normalized widths times their motion-invariant lengths. -/
theorem normalized_joint_length (ω : Fin copies → M) (wireLength : Active input charged → ℝ)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w) :
    chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies =
      ∑ w : Active input charged, normalizedWidth input charged w * wireLength w := by
  rw [joint_length input movedBin, Finset.sum_div, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold chargedLength
  simp_rw [hmask]
  let f := fun e : (input i).layout.Edge => if charged i e then
    ((input i).layout.width e : ℝ) * dist (place i (ω i) ((input i).layout.src e))
      (place i (ω i) ((input i).layout.dst e)) else 0
  change (∑ e, f e) / copies = _
  rw [sum_active (charged i) f (fun e h => by simp [f,h]), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  simp only [f, e.property, ite_true]
  rw [hmove ⟨i,e⟩ (ω i)]
  unfold normalizedWidth
  ring

/-- The first half-mean inequality of (6.3) for the actual input union, proved from the finite
law's single-wire variation estimates and the ideal wire laws' symmetry and length support. -/
theorem half_binMean [NeZero D] [Fintype A] (ω : Fin copies → M) (perm : Fin D → Equiv.Perm A)
    (length : A → ℝ) (wireLength : Active input charged → ℝ) (ideal : Active input charged → A → ℝ)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w)
    (hwire : ∀ w, 0 ≤ wireLength w) (hbin : ∀ a, 0 ≤ length a)
    (hlen : ∀ j a, length (perm j a) = length a)
    (htag : ∀ (w : Active input charged) m a, movedBin w.1 m w.2.val = some a → length a = wireLength w)
    (hprob : ∀ w, ∑ a, ideal w a = 1)
    (hsupp : ∀ w a, ideal w a ≠ 0 → length a = wireLength w)
    (hinv : ∀ w j a, ideal w (perm j a) = ideal w a)
    (hclose : ∀ w, ∑ a, |finiteWireLaw input charged movedBin prob w a - ideal w a| ≤ 1 / (2 * D)) :
    (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies) / 2 ≤
      matchedLength perm length (binMean input movedBin prob) := by
  rw [normalized_joint_length input charged movedBin place ω wireLength hmask hmove,
    binMean_eq_binCounts input charged movedBin prob hmask]
  apply half_mean_length_of_wire_mixing perm (normalizedWidth input charged) wireLength length
    (finiteWireLaw input charged movedBin prob) ideal (fun w => by unfold normalizedWidth; positivity)
    hwire hbin hlen hprob _ hsupp hinv
  · simpa only [Fintype.card_fin] using hclose
  · intro w a h
    obtain ⟨m,hm⟩ := finiteWireLaw_support input charged movedBin prob w a h
    exact htag w m a hm

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPackMotionMeanMeasure.lean
section

/-!
# Deck-uniform ideal bin probabilities in the moved pack

The ideal single-wire law samples a configuration from its continuous
position/direction law and a destination tile uniformly. Its normalization
uses the measurable partition into the actual relative configuration bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch Packing MeasureTheory Set
open scoped BigOperators Classical

variable {X : Type*} {B T : Type} [MeasurableSpace X] [Fintype B] [Fintype T]

/-- Ideal probability of a destination tile and a relative bin under the continuous
configuration measure and the independent uniform final deck translation. -/
noncomputable def tileBinLaw (μ : Measure X) (code : X → B) (a : T × B) : ℝ :=
  μ.real (code ⁻¹' {a.2}) / Fintype.card T

/-- All actual relative bins and tiles account for one unit of ideal mass. -/
theorem tileBinLaw_sum [Nonempty T] (μ : Measure X) [IsProbabilityMeasure μ]
    (code : X → B) (hm : ∀ b, MeasurableSet (code ⁻¹' {b})) :
    ∑ a : T × B, tileBinLaw μ code a = 1 := by
  rw [Fintype.sum_prod_type]
  have h : (∑ b, μ.real (code ⁻¹' {b})) = 1 := by
    simpa using (sum_measureReal_preimage_singleton (μ := μ) Finset.univ (f := code) (fun b _ => hm b))
  simp only [tileBinLaw, ← Finset.sum_div, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [Fintype B] in
/-- A nonzero ideal bin mass has a configuration carrying that address. -/
theorem tileBinLaw_support (μ : Measure X) (code : X → B) (a : T × B) :
    tileBinLaw μ code a ≠ 0 → ∃ x, code x = a.2 := by
  intro h
  by_contra! he
  have hem : code ⁻¹' {a.2} = ∅ := by ext x; simp [he x]
  simp [tileBinLaw,hem] at h

variable {D copies : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} {M : Type} [Fintype M]
variable (input : Fin copies → Pack D P bits K)
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option (T × B))
variable (prob : Fin copies → M → ℝ)
variable {Q : Type*} [PseudoMetricSpace Q] (place : ∀ i, M → (input i).layout.Site → Q)

/-- Applying continuous configuration-bin estimates and uniform deck translation to the actual
pack counts proves the required half-length bound. The length labels and signed-permutation
invariance concern the individual geometric bins, before aggregation into any pack mean. -/
theorem half_binMean_of_measure [Nonempty T] (ω : Fin copies → M) (perm : Fin D → Equiv.Perm (T × B))
    (length : T × B → ℝ) (wireLength : Active input charged → ℝ)
    (μ : Active input charged → Measure X) [∀ w, IsProbabilityMeasure (μ w)]
    (code : Active input charged → X → B)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w)
    (hbin : ∀ a, 0 ≤ length a) (hlen : ∀ j a, length (perm j a) = length a)
    (htag : ∀ (w : Active input charged) m a, movedBin w.1 m w.2.val = some a → length a = wireLength w)
    (hm : ∀ w b, MeasurableSet ((code w) ⁻¹' {b}))
    (hgeom : ∀ w t x, length (t, code w x) = wireLength w)
    (hinv : ∀ w j a, μ w ((code w) ⁻¹' {(perm j a).2}) = μ w ((code w) ⁻¹' {a.2}))
    (hclose : ∀ w, ∑ a, |finiteWireLaw input charged movedBin prob w a - tileBinLaw (μ w) (code w) a|
      ≤ 1 / (2 * D)) :
    (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies) / 2 ≤
      matchedLength perm length (binMean input movedBin prob) := by
  apply half_binMean input charged movedBin prob place ω perm length wireLength
    (fun w => tileBinLaw (μ w) (code w)) hmask hmove _ hbin hlen htag _ _ _ hclose
  · intro w
    rw [← hmove w (ω w.1)]
    exact dist_nonneg
  · intro w
    exact tileBinLaw_sum (μ w) (code w) (hm w)
  · intro w a h
    obtain ⟨x,hx⟩ := tileBinLaw_support (μ w) (code w) a h
    rw [← hgeom w a.1 x, hx]
  · intro w j a
    exact congrArg (fun mass => ENNReal.toReal mass / Fintype.card T) (hinv w j a)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end
