-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.ShortenPublicEndpoint
import OAI.Computability.BorderVNP.PackedSubdivisionGateRows
import OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.PackedFieldBoundSites
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
import OAI.Computability.BorderVNP.PackedBottomScalarWiring
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.PackedFrozenOldPorts
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.PackedSelectedRecordRanges
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.ShortenPublicEndpointDense
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity

-- OAI/Computability/BorderVNP/PackedInheritedHookQuery.lean
section

/-! # Batch lookup of matched block counts at immutable hook destinations

Every hook candidate uses its dynamic successor destination pointer. The
table keys are the stable seed-terminal site rows, and every lookup reads
the one multiplicity word of its owning seed. One sort/scan serves all rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- One possible terminal hook per old cable, direction, and source/destination end. -/
abbrev Row (old D : ℕ) := Fin old × Fin D × Bool

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- The actual reserved successor edge row at the selected end of a matched band. -/
def candidate (r : Row old D) : Fin (edgeCapacity e old n) :=
  bandCandidate e n (if r.2.2 then 0 else 1) r.1 (some (r.2.1,true))

/-- Public destination-site key of an inserted terminal. -/
noncomputable def terminalIndex : S × (Fin D × Bool) ↪ Fin (2^d) where
  toFun t := F.sites (siteSlot e sites (seed t.1) (.inr (.inl t.2)))
  inj' := by
    rintro ⟨a,u⟩ ⟨b,v⟩ eqn
    have h := F.sites.injective eqn
    have h' := finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h))
    exact Prod.ext (seed.injective (congrArg Prod.fst h'))
      (Sum.inl.inj (Sum.inr.inj ((Fintype.equivFin (TemplateSite e)).injective (congrArg Prod.snd h'))))

private abbrev Input := σ ⊕ (S × Option (Fin e.count) × Fin w)

private def table (t : S × (Fin D × Bool)) (j : Fin w) : Expr (Input (σ := σ) (S := S) e (w := w)) :=
  .input (.inr (t.1,none,j))

private def query (r : Row old D) (j : Fin d) : Expr (Input (σ := σ) (S := S) e (w := w)) :=
  .input (.inl (F.ptr (.inl (.inr (candidate e (n := n) r))) j))

/-- A single fixed weighted lookup network serves the entire array of hook candidates. -/
noncomputable def matched : Frame σ (Row old D × Fin w) :=
  (PackedLookup.lookup (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
    (terminalIndex e seed F) (table (σ := σ) (S := S) e) (query (S := S) e F)).subst counts.withInput

/-- The lookup cost is quasilinear in terminal/candidate count and polynomial in word lengths. -/
theorem matched_size :
    (matched e seed F counts).size ≤ counts.size + PackedDeckScore.queryCost
      (PackedDeckScore.batchBits (S × (Fin D × Bool)) (Row old D)) d w := by
  rw [matched,Frame.subst_size,Frame.withInput_size]
  apply Nat.add_le_add_left
  simpa only [PackedLookup.lookup,PackedDeckScore.queryCost,PackedDeckScore.batchBits,Nat.mul_one] using
    PackedHistogram.queries_size (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
      (fun t => PackedHistogram.fixed ((terminalIndex e seed F) t)) (table (σ := σ) (S := S) e)
      (query (S := S) e F) 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

/-- Bitwise lookup at any legal stable terminal pointer. -/
theorem matched_value (x : σ → Bool) (r : Row old D) (t : S × (Fin D × Bool))
    (h : value (x ∘ F.ptr (.inl (.inr (candidate e (n := n) r)))) = (terminalIndex e seed F t).val) :
    value (fun j => (matched e seed F counts).eval x (r,j)) =
      value (fun j => counts.eval x (t.1,none,j)) := by
  let y := counts.withInput.eval x
  have hx : wordValue y (query (S := S) e F r) = (terminalIndex e seed F t).val := by
    simpa [wordValue,query,StatementCircuit.Expr.eval,y,Function.comp_def] using h
  have hv := PackedLookup.lookup_value (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
    (terminalIndex e seed F) (table (σ := σ) (S := S) e) (query (S := S) e F) y r t hx
  simpa [matched,wordValue,y,table,StatementCircuit.Expr.eval,Function.comp_def] using hv

variable [NeZero D] {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G e p bin perm positive first q).Site → Fin C) (aux : (G e p bin perm positive first q).Site → ℕ)

omit [Fintype P] in
/-- The public candidate read by this circuit is the exact sewn hook row, even on an empty band. -/
theorem candidate_hook (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool) :
    candidate e (n := n) (oldEdge z.val,i,src) =
      outputRows e p bin perm positive first q oldEdge seed (seedHook e p bin perm a i z src) := by
  let c := (prefixEdge p.layout bin perm m a i z).val
  let u := (partition p.layout bin perm m).includeEdge a c
  have hc := hook_candidate e p bin perm oldEdge seed u
  cases src
  · exact hc.2.symm
  · exact hc.1.symm

omit [Fintype P] in
/-- True terminal and matched count read from the actual physical hook's destination pointer. -/
theorem matched_hook {x : σ → Bool} (rep : Represents (G e p bin perm positive first q) cell aux
    (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed) portID F x)
    (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool) :
    let t := (i,if src then positive z.val else !(positive z.val))
    let r : Row old D := (oldEdge z.val,i,src)
    value (x ∘ F.ptr (.inl (.inr (candidate e (n := n) r)))) = (terminalIndex e seed F (a,t)).val ∧
      value (fun j => (matched e seed F counts).eval x (r,j)) =
        value (fun j => counts.eval x (a,none,j)) := by
  intro t r
  have hh := (hook_fields e p bin perm positive first q (fun _ => 0) a i z src).2.1
  have h := rep.dst (seedHook e p bin perm a i z src)
  rw [hh,← candidate_hook e seed p bin perm positive first q oldEdge] at h
  refine ⟨h,matched_value e seed F counts x r (a,t) h⟩

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenRowCapacity.lean
section

/-! # Physical row counts of the immutable public tape

The retained endpoint fragments, terminal hooks, paid birth tables and
subdivision records have fixed finite schemas. Even on inactive slots their
combined row and scalar arities are linear in the actual sewn rectangle.
The one-copy private descriptor is stored through its fixed reference fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening Shortening.StaticRows Shortening.PublicCapacity Crossing BankJoint
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The two sparse geometry dimensions whose occupied/empty bands both persist. -/
def physicalRows (s : Shape) := s.sites+s.edges

/-- The old site and cable rectangles survive every physical replacement. -/
theorem retained_le_sewn (s : Shape) (seeds : ℕ) : physicalRows s ≤ physicalRows (s.sew e seeds) := by
  change s.sites+s.edges ≤ siteCapacity e s.sites seeds+edgeCapacity e s.edges seeds
  rw [edgeCapacity_eq]
  unfold siteCapacity
  have cap : s.edges ≤ 3*(2*D+1)*s.edges := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- Physical site/cable rows never disappear at the initial geodesic subdivision. -/
theorem retained_le_subdivided (s : Shape) (extra : ℕ) : physicalRows s ≤ physicalRows (s.subdivide extra) := by
  simp only [physicalRows,Shape.subdivide]
  nlinarith

/-- The parallel presentation has exactly one complete physical rectangle per child. -/
theorem parallel_physicalRows (s : Shape) (k : ℕ) : physicalRows (s.parallel k) = k*physicalRows s := by
  simp [physicalRows,Shape.parallel,Nat.mul_add]

/-- Actual fixed main birth rows at one seed, including paid sites and terminals. -/
noncomputable def mainRows (first : Fin D × Bool) :=
  ∑ v : TemplateSite e, (rows e first v).length

/-- Exact number of frozen paid/main rows in a whole geometric seed directory. -/
theorem main_card (first : Fin D × Bool) (A : Type*) [Fintype A] :
    Fintype.card (Birth.Row e first A) = Fintype.card A*mainRows e first := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mainRows,Nat.cast_id]

/-- The complete fresh combining record rectangle attached at this node. -/
noncomputable abbrev RoundRows (first : Fin D × Bool) (A : Type*) (old np : ℕ) :=
  Layer.Row old D np ⊕ (Birth.Row e first A ⊕ InheritedHook.Row old D)

/-- The actual payload pin rectangle, with immutable bit widths at the producing node. -/
noncomputable abbrev RoundData (first : Fin D × Bool) (A : Type*) (old np w : ℕ) :=
  (Layer.Row old D np × Fin 9 × Fin w) ⊕ ((A × Output e first × Fin w) ⊕ (InheritedHook.Row old D × Fin 9 × Fin w))

/-- Fixed multiplier for the physical row and scalar counts of a combining node. -/
noncomputable def roundSlots (first : Fin D × Bool) := 9*(6*D+3)+mainRows e first+Fintype.card (Output e first)+1

private theorem stage_capacity (old : Shape) (seeds : ℕ) :
    old.sites ≤ physicalRows (old.sew e seeds) ∧ old.edges ≤ physicalRows (old.sew e seeds) ∧
      seeds ≤ physicalRows (old.sew e seeds) := by
  have retains := retained_le_sewn e old seeds
  have templates : 1 ≤ Fintype.card (TemplateSite e) := Fintype.card_pos
  have bound := Nat.le_mul_of_pos_right seeds templates
  change _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds ∧
    _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds ∧
    _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds
  change old.sites+old.edges ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds at retains
  unfold siteCapacity at *
  omega

/-- Bound both reserved row slots and payload-bit pins for the actual retained
commands, main template packets and hook commands on this physical step. -/
theorem round_cards (first : Fin D × Bool) (old : Shape) (np w seeds : ℕ) (A : Type*) [Fintype A]
    (ports : np ≤ old.sites) (arity : Fintype.card A = seeds) :
    Fintype.card (RoundRows e first A old.edges np) ≤ roundSlots e first*physicalRows (old.sew e seeds) ∧
    Fintype.card (RoundData e first A old.edges np w) ≤ roundSlots e first*physicalRows (old.sew e seeds)*w := by
  let R := physicalRows (old.sew e seeds)
  obtain ⟨site,edge,seed⟩ := stage_capacity e old seeds
  have ports' : np ≤ R := ports.trans site
  have inherit : Fintype.card (Layer.Row old.edges D np) ≤ (4*D+3)*R := by
    simp only [Layer.Row,Shortening.SeedIntervals.Band,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_option,Fintype.card_bool]
    nlinarith only [ports',Nat.mul_le_mul_right (D*2+1) edge]
  have hook : Fintype.card (InheritedHook.Row old.edges D) ≤ 2*D*R := by
    simp only [InheritedHook.Row,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    nlinarith only [Nat.mul_le_mul_right D edge]
  have main := Nat.mul_le_mul_right (mainRows e first) seed
  have data := Nat.mul_le_mul_right (Fintype.card (Output e first)) seed
  change seeds * mainRows e first ≤ R * mainRows e first at main
  change seeds * Fintype.card (Output e first) ≤ R * Fintype.card (Output e first) at data
  constructor
  · simp only [Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at inherit hook
    simp only [RoundRows,main_card,arity,Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    unfold roundSlots
    change _ ≤ _*R
    nlinarith only [inherit,hook,main]
  · simp only [RoundData,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,arity]
    have count : Fintype.card (Layer.Row old.edges D np)*9 + seeds*Fintype.card (Output e first) +
        Fintype.card (InheritedHook.Row old.edges D)*9 ≤ roundSlots e first*R := by
      unfold roundSlots
      nlinarith only [inherit,hook,data]
    apply (le_of_eq (by simp only [Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]; ring) : _ ≤ (Fintype.card (Layer.Row old.edges D np)*9 + seeds*Fintype.card (Output e first) +
      Fintype.card (InheritedHook.Row old.edges D)*9)*w).trans (Nat.mul_le_mul_right _ count)

/-- Number of endpoint, port and relay rows inserted by the actual subdivision. -/
theorem subdivision_card (s : Shape) (np extra : ℕ) (ports : np ≤ s.sites) :
    Fintype.card (Subdivision.Gates.Row s.edges np extra) ≤ 2*physicalRows (s.subdivide extra) := by
  simp only [Subdivision.Gates.Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,physicalRows,Shape.subdivide]
  nlinarith only [ports]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenHistoryCapacity.lean
section

/-! # Capacity of all earlier frozen blocks in the same physical tree

An inner node retains one tape from each child and appends the three actual
fresh block rectangles. The enclosing epoch adds the subdivision rectangle
before these combining steps. The bound charges inactive rows as well. Since
the old site and cable rectangles survive each step, the cumulative number of
slots costs at most a factor linear in the number of preceding stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Diagonal
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : PackedHistoryCircuit.Normalized.SiteSchedule e)

/-- The actual outer rectangle of the published site and cable state. -/
private noncomputable abbrev boundary (start t : ℕ) := epochRows e S.fanIn S.rounds (interiors S) (seedCount S start)
  (bottom (D := D) start) t

/-- The row-major port arity inside an epoch. The repeated original bundle has one grouped port per tile. -/
noncomputable def portSlots (start t j : ℕ) :=
  S.fanIn^j*((S.fanIn^S.rounds)^t*CoverScale.sites (Cube D) start)

/-- Cardinality of the actual nested port type on those grouped original ports. -/
theorem portSlots_card (start t j : ℕ) :
    Fintype.card (Port S.fanIn (Port (S.fanIn^S.rounds) (Fin (CoverScale.sites (Cube D) start)) t) j) = portSlots S start t j := by
  rw [Fintype.card_congr (portEquiv S.fanIn _ j),Fintype.card_prod,Fintype.card_fin,
    Fintype.card_congr (portEquiv (S.fanIn^S.rounds) _ t),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rfl

omit [NeZero D] in
private theorem combine_sites {fan extra : ℕ} (seeds : ℕ → ℕ) (s : Shape) (j : ℕ) :
    fan^j*s.sites ≤ (combineRows e fan seeds (s.subdivide extra) j).sites := by
  induction j with
  | zero => simp [combineRows,Shape.subdivide]
  | succ j ih =>
    change fan^(j+1)*s.sites ≤ fan*(combineRows e fan seeds (s.subdivide extra) j).sites+_
    rw [pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left fan ih).trans (Nat.le_add_right _ _)

/-- Distinct grouped ports fit the true old site rectangle, also at its outer boundary. -/
theorem ports_fit (start : ℕ) :
    (∀ t, (S.fanIn^S.rounds)^t*CoverScale.sites (Cube D) start ≤ (boundary S start t).sites) ∧
    ∀ t j, portSlots S start t j ≤ (before S start t j).sites := by
  have outer (t : ℕ) : (S.fanIn^S.rounds)^t*CoverScale.sites (Cube D) start ≤ (boundary S start t).sites := by
    induction t with
    | zero => simp [boundary,epochRows,bottom,gridShape]
    | succ t ih =>
      rw [pow_succ',Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ ih).trans (combine_sites (e := e) _ _ S.rounds)
  exact ⟨outer,fun t j => (Nat.mul_le_mul_left _ (outer t)).trans (combine_sites (e := e) _ _ j)⟩

/-- Literal integer cardinality recurrence of a parallel tape followed by a fresh block. -/
def combineSlots (fan : ℕ) (fresh : ℕ → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | j+1 => fan*combineSlots fan fresh base j+fresh j

/-- Literal cardinality recurrence of subdivision followed by the complete inner path. -/
def epochSlots (fan rounds : ℕ) (sub : ℕ → ℕ) (fresh : ℕ → ℕ → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | t+1 => combineSlots fan (fresh t) (epochSlots fan rounds sub fresh base t+sub t) rounds

/-- The actual size of a parallel immutable tape appended to another fixed block,
for both its owner rows and its separately forwarded payload. -/
theorem append_card (fan : ℕ) (Old Fresh : Type*) [Fintype Old] [Fintype Fresh] :
    Fintype.card ((Fin fan × Old) ⊕ Fresh) = fan*Fintype.card Old+Fintype.card Fresh := by simp

private theorem combined_le {start t : ℕ} (initial C A : ℕ) (fresh : ℕ → ℕ)
    (hi : initial ≤ A*physicalRows (before S start t 0))
    (hf : ∀ j, fresh j ≤ C*physicalRows (before S start t (j+1))) (j : ℕ) :
    combineSlots S.fanIn fresh initial j ≤ (A+j*C)*physicalRows (before S start t j) := by
  induction j with
  | zero => simpa [combineSlots] using hi
  | succ j ih =>
    have step : S.fanIn*physicalRows (before S start t j) ≤ physicalRows (before S start t (j+1)) := by
      rw [before_next,←parallel_physicalRows]
      exact retained_le_sewn e _ _
    change S.fanIn*combineSlots S.fanIn fresh initial j+fresh j ≤ _
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ ih) (hf j)).trans
    calc
      _ = (A+j*C)*(S.fanIn*physicalRows (before S start t j))+C*physicalRows (before S start t (j+1)) := by ring
      _ ≤ (A+j*C)*physicalRows (before S start t (j+1))+C*physicalRows (before S start t (j+1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ step) _
      _ = _ := by ring

/-- Both real frozen row slots and their immutable public scalar pins obey this
recurrence. Its bound holds at every child rectangle before carrying the old
tape, and on the terminal state after the last epoch. -/
theorem historySlots_le (start base C : ℕ) (sub : ℕ → ℕ) (fresh : ℕ → ℕ → ℕ)
    (hb : base ≤ C*physicalRows (boundary S start 0))
    (hsub : ∀ t, sub t ≤ C*physicalRows (before S start t 0))
    (hf : ∀ t j, fresh t j ≤ C*physicalRows (before S start t (j+1))) :
    let old := epochSlots S.fanIn S.rounds sub fresh base
    (∀ t, old t ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (boundary S start t)) ∧
    ∀ t j, combineSlots S.fanIn (fresh t) (old t+sub t) j ≤
      ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
  intro old
  have one (t : ℕ) (bound : old t ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (boundary S start t)) (j : ℕ) :
      combineSlots S.fanIn (fresh t) (old t+sub t) j ≤ ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
    have startSize : physicalRows (boundary S start t) ≤ physicalRows (before S start t 0) :=
      retained_le_subdivided _ _
    have initial : old t+sub t ≤ ((t*(S.rounds+1)+2)*C)*physicalRows (before S start t 0) := by
      calc
        _ ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (before S start t 0)+C*physicalRows (before S start t 0) :=
          Nat.add_le_add (bound.trans (Nat.mul_le_mul_left _ startSize)) (hsub t)
        _ = _ := by ring
    exact (combined_le S (old t+sub t) C _ (fresh t) initial (hf t) j).trans_eq (by ring)
  have all (t : ℕ) : old t ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (boundary S start t) := by
    induction t with
    | zero => simpa only [old,epochSlots,Nat.zero_mul,Nat.zero_add,Nat.one_mul] using hb
    | succ t ih =>
      exact (one t ih S.rounds).trans_eq (by change _ = _*physicalRows (before S start t S.rounds); ring)
  exact ⟨all,fun t => one t (all t)⟩

/-- Stage data are the fixed retained, seed and hook rows on the full parallel old rectangle. -/
theorem actual_roundSlots (start t j w : ℕ) (A : Type*) [Fintype A] (arity : Fintype.card A = seedCount S start t j) :
    let old := (before S start t j).parallel S.fanIn
    let np := portSlots S start t (j+1)
    let next := physicalRows (before S start t (j+1))
    Fintype.card (RoundRows e (0,false) A old.edges np) ≤ roundSlots e (0,false)*next ∧
      Fintype.card (RoundData e (0,false) A old.edges np w) ≤ roundSlots e (0,false)*next*w := by
  intro old np next
  have room : np ≤ old.sites := by
    change S.fanIn^(j+1)*_ ≤ S.fanIn*_
    rw [pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t j)
  exact round_cards e (0,false) old np w _ A room arity

/-- Static endpoint/port/relay rows of the physical subdivision on the original grouped ports. -/
theorem actual_subdivisionSlots (start t : ℕ) :
    let s := boundary S start t
    Fintype.card (Subdivision.Gates.Row s.edges (portSlots S start t 0) (interiors S)) ≤
      2*physicalRows (before S start t 0) := by
  intro s
  exact subdivision_card s _ _ (by simpa only [portSlots,pow_zero,one_mul] using (ports_fit S start).1 t)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenPrepHeader.lean
section

/-! # Reindexing the native outer port header to the selected epoch's input rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening.Adaptive Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {start : ℕ} (t : ℕ)

/-- Reindex a static port table along equality of its actual capacities. -/
def castHeader {n n' : ℕ} (h : n=n') (p : WorkWords.Ports n) : WorkWords.Ports n' :=
  ⟨p.host ∘ Fin.cast h.symm,p.width ∘ Fin.cast h.symm⟩

/-- Reindexing preserves every named attachment and every public width. -/
theorem castHeader_reads {n n' d v : ℕ} {A : Type} {a : A → ℕ} (N : Network d A a)
    (site : N.Site ↪ Fin v) (port : A ↪ Fin n) (h : n=n') (p : WorkWords.Ports n)
    (read : p.Reads N site port) : (castHeader h p).Reads N site (port.trans (finCongr h).toEmbedding) := by
  subst n'; exact read

/-- The named replay's port count agrees with the full port rectangle at the epoch's input. -/
theorem input_port_count :
    portCapacity S (CoverScale.sites (Cube D) start) t = portSlots S start t 0 :=
  path_count S t 0

/-- The machine's actual recursively flattened header presented on the fixed tape's index type. -/
noncomputable def prepHeader (p : WorkWords.Ports (CoverScale.sites (Cube D) start)) : WorkWords.Ports (portSlots S start t 0) :=
  castHeader (input_port_count (S := S) (start := start) t) (p.outer S start t)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGroupedPortFrame.lean
section

/-! # The literal bit frame of the grouped exterior-port header

The two static words of each argument slot share the same two Boolean
constant gates. The wire count depends on the number of grouped tile
arguments, even when a group holds many private block copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule PackedHistoryCircuit.Normalized.EnrichedOuter
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {np w D : ℕ} {σ : Type*} [Fintype σ] (p : Ports np)

/-- Two fixed public word columns, selected from the common pair of constants. -/
noncomputable def Ports.frame (p : Ports np) (w : ℕ) (σ : Type*) [Fintype σ] :
    Frame σ (Fin np × Bool × Fin w) :=
  (constants σ).select fun z => constPins w (if z.2.1 then p.width z.1 else p.host z.1) z.2.2

/-- The whole rectangular port header shares two Boolean gates. -/
theorem Ports.frame_size : (p.frame w σ).size ≤ 2 := by
  rw [Ports.frame,Frame.select_size]
  exact constants_size σ

/-- Every fitted literal word evaluates to its designated natural number. -/
theorem Ports.frame_word (x : σ → Bool) (i : Fin np) (size : Bool)
    (fits : (if size then p.width i else p.host i) < 2^w) :
    value (fun j => (p.frame w σ).eval x (i,size,j)) = (if size then p.width i else p.host i) := by
  simp only [Ports.frame,Frame.select_eval]
  exact constPins_value x w _ fits

variable {P : Type} {bits : P → ℕ} (N : Network D P bits) {V : ℕ}
    (sites : N.Site ↪ Fin V) (id : P ↪ Fin np) (reads : p.Reads N sites id)
    (vf : V ≤ 2^w) (wf : ∀ i, p.width i < 2^w) (x : σ → Bool)

include reads vf wf in
/-- The executable bit frame represents the true occupied physical rows and
zero width at each unused argument slot. -/
theorem Ports.frame_reads :
    (∀ a, value (fun j => (p.frame w σ).eval x (id a,false,j)) = (sites (N.attach a)).val) ∧
    (∀ a, value (fun j => (p.frame w σ).eval x (id a,true,j)) = bits a) ∧
    ∀ i ∉ Set.range id, value (fun j => (p.frame w σ).eval x (i,true,j)) = 0 := by
  refine ⟨fun a => ?_,fun a => (p.frame_word x (id a) true (wf _)).trans (reads.size a),
    fun i hi => (p.frame_word x i true (wf i)).trans (reads.hole i hi)⟩
  have fit : p.host (id a) < 2^w := (reads.attach a) ▸ (sites (N.attach a)).isLt.trans_le vf
  exact (p.frame_word x (id a) false fit).trans (reads.attach a)

/-- Tile-indexed exterior bank of the physical grouped grid. -/
def grouped (tiles extent : ℕ) : Ports tiles := ⟨Fin.val,fun _ => extent⟩

/-- Every base row is occupied by its own tile argument. -/
theorem grouped_widths (tiles extent : ℕ) (fit : extent < 2^w) :
    (PortTable.mk tiles (Function.Embedding.refl _) (grouped tiles extent)).Widths (fun _ => extent) w :=
  ⟨fun _ => rfl,fun i hi => (hi ⟨i,rfl⟩).elim,fun _ => fit⟩

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : PackedHistoryCircuit.Normalized.SiteSchedule e)
    {n r d copies T headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
local notation "axes" => Fintype.card (Cube D)
local notation "tileN" => GridHosts.tileCount axes d
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "word" => 60*TeamScales.logWidth r n

include plan in
/-- The accepted seed plan pays the actual grouped argument width. -/
theorem seed_widths :
    (PortTable.mk tileN (Function.Embedding.refl _) (grouped tileN extent)).Widths (fun _ => extent) word :=
  grouped_widths tileN extent ((Nat.mul_le_mul_left copies (DeckGrid.seed_capacity_le n r axes d).1).trans_lt plan.small)

/-- Every wire in the two-word frame is indexed by a grouped port slot and
one word bit. At every intermediate stage these slots fit its site rectangle. -/
theorem grouped_frame_card (t j : ℕ) :
    let rows := Parallel.nestedCapacity S.fanIn (portCapacity S (GridHosts.tileCount axes d) t) j
    Fintype.card (Fin rows × Bool × Fin w) = 2*rows*w ∧ rows ≤ (before S (d+1) t j).sites := by
  intro rows
  constructor
  · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; ac_rfl
  · have size : GridHosts.tileCount axes d = CoverScale.sites (Cube D) (d+1) := by
      simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
    rw [show rows = S.fanIn^j*((fan S)^t*GridHosts.tileCount axes d) from path_count S t j,size]
    exact (FrozenTape.ports_fit S (d+1)).2 t j

/-- The published selector ranges bound the site pointer at every attained
intermediate stage, including the last dense save. -/
theorem path_sites_fit {r n start t : ℕ} {den cut : Fin S.rounds → ℕ}
    (ranges : ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i))
    (j : ℕ) (hj : j ≤ S.rounds) : (before S start t j).sites ≤ 2^(60*TeamScales.logWidth r n) := by
  by_cases hi : j < S.rounds
  · exact (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans ((ranges ⟨j,hi⟩).words.2.2.2.1)
  · obtain rfl : j = S.rounds := by omega
    exact (boundary_fits (S := S) ranges).2

open TeamContraction EnrichedOuter.Boundary

variable {R time pins link inner : ℕ} {Edge : Type} (G : Wiring R r time pins link inner n Edge)


/-- The real physical seed uses its own tile ordinal for every grouped
attachment, for every installed private table and initializer assignment. -/
theorem seed_header_reads
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : (DeckGrid.seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool) :
    let a := seedState S G d order position copies table words
    (grouped tileN extent).Reads a.pack.layout a.rows.site (Function.Embedding.refl _) := by
  intro a
  exact ⟨fun z => ((seedState_rows S G d order position copies table words).1 z).symm,
    fun _ => rfl,fun i hi => (hi ⟨i,rfl⟩).elim⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativePort.lean
section

/-! # Physical numbering of the true grouped seed ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch TeamContraction Packing Shortening Shortening.PublicCapacity
open Diagonal Diagonal.ExternalSew TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ}

/-- The original finite array has one grouped port per tile of the selected cover. -/
theorem seedPortCount (d : ℕ) : GridHosts.tileCount (Fintype.card (Cube D)) d = CoverScale.sites (Cube D) (d+1) := by
  simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The initial cable directory and its logarithmic words fit at the actual
selected cover, uniformly in the number of teams. -/
theorem eventually_native_bottom_range {a x : ℕ} (scales : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let L := logWidth r n
      1≤L ∧ (boundaryShape S start 0).edges ≤ 2^(60*L) := by
  filter_upwards [eventually_boundaries S scales,eventually_ge_atTop 1] with n rows hn
  intro r hr start L
  have log : 1≤L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have pow : 2*n*r ≤ 2^L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have fit : r*n ≤ 2^(60*L) := (show r*n ≤ 2*n*r by nlinarith).trans
    (pow.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨log,(show (boundaryShape S start 0).edges ≤ (boundaryShape S start 0).volume (CoverScale.sites (Cube D) start)
    by dsimp only [Shape.volume]; omega).trans (((rows r hr).1 0 (Nat.zero_le _)).trans fit)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkBottom.lean
section

/-! # Private work of the true repeated original boxes

The fixed fine/report padding is present only at live original rows. The
remaining work is exactly the physical incoming width of the repeated cable
and exterior rectangles. Computing this width by the virtual scan also
covers empty and zero-copy sites without inspecting any opaque box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing BottomRepeat BottomReports InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C d k w : ℕ} {A : Type} [Fintype A] {bits : A → ℕ} (N : Network D A bits)

/-- Grouping all copies scales the true incoming area by their multiplicity. -/
theorem incoming_wide (copies : ℕ) (v : N.Site) : incoming (wide N copies) v = copies*incoming N v := by
  rw [incoming_eq_widths,incoming_eq_widths,Nat.mul_add]
  unfold incidentWidth portWidth
  rw [Finset.mul_sum,Finset.mul_sum]

variable {σ : Type*} [Fintype σ] (occupied : Fin s → Bool)

/-- Length-only padding on the fixed original site rectangle. The same two
literal wires supply every bit of all rows. -/
noncomputable def bottomPad (w amount : ℕ) : Frame σ (Fin s × Fin w) :=
  (constants σ).select fun z => constPins w (if occupied z.1 then amount else 0) z.2

theorem bottomPad_size (amount : ℕ) : (bottomPad (σ := σ) occupied w amount).size ≤ 2 := by
  simpa only [bottomPad,Frame.select_size] using constants_size σ

variable (F : Fields s m n C d k w σ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : A ↪ Fin n)
variable (copies capFine capReport : ℕ)
local notation3 "G₀" => wide N copies
local notation3 "prefix" => copies*(capFine+capReport)
local notation3 "stride" v => bottomStride (capFine+incoming N v) capReport

/-- The computed original work table agrees with the repeated program for
every opaque factor list, using the true grouped endpoint pins. -/
theorem bottom_covers (x : σ → Bool)
    (rep : Views.EndpointData (wide N copies) F site edge port x)
    (mask : ∀ i, occupied i = true ↔ i ∈ Set.range site)
    (boxes : N.Site → List CellSparse.Factor)
    (room : ∀ v, copies * bottomStride (capFine+incoming N v) capReport < 2^w) :
    let f := (exists_extent F (bottomPad occupied w (copies*(capFine+capReport)))).choose
    Covers site (fun v => (bornWith N edge port v copies capFine (stride v) (boxes v)).work) f x := by
  intro f
  let pad := bottomPad (σ := σ) occupied w prefix
  let temp (v : N.Site) : Site := ⟨prefix,incoming G₀ v,[],[]⟩
  have total (v : N.Site) : (temp v).size = copies * stride v := by
    simp only [temp,Site.size,incoming_wide,bottomStride]
    ring
  have hpad : Covers site (fun v => (temp v).work) pad x := by
    constructor
    · intro v
      have hv := (mask (site v)).mpr ⟨v,rfl⟩
      have fit : prefix < 2^w := (Nat.le_add_right prefix (incoming G₀ v)).trans_lt ((total v).trans_lt (room v))
      simpa only [pad,bottomPad,Frame.select_eval,hv,ite_true,temp,Function.comp_def] using
        constPins_value x w prefix fit
    · intro i hi
      have hn : occupied i = false := Bool.eq_false_iff.mpr (fun h => hi ((mask i).mp h))
      simpa only [pad,bottomPad,Frame.select_eval,hn,Bool.false_eq_true,ite_false,Function.comp_def] using
        constPins_value x w 0 (Nat.two_pow_pos w)
  have h := extent_covers G₀ F site edge port pad rep temp (fun _ => rfl) hpad
    (fun v => (total v).trans_lt (room v)) f ((exists_extent F pad).choose_spec.2 x)
  constructor
  · intro v; exact (h.live v).trans (total v)
  · exact h.hole

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryOuterPrivateSites.lean
section

/-! # Retained private work on every attained enriched outer history

A full epoch starts from the actual child edge directories, installs its
routed subdivisions, executes the chosen normalized histogram, and flattens
its returned ports. The outer recursion follows the machine's own branch
indices and provides the private site tapes on exactly its terminal state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Present the same stored site programs using another enumeration of the same finite ports. -/
noncomputable def changePrivateInstance {D : ℕ} {Q : Type} {widths : Q → ℕ} (N : Network D Q widths)
    {fin fin' : Fintype Q} (old : @Site.Programs D Q fin widths N) : @Site.Programs D Q fin' widths N :=
  fun v => (old v).castWidth (incoming_instances N v)

/-- Transport the entire program family along the stored equality of its layout. -/
def samePrivatePrograms {N M : Network D P bits} (h : N = M) (old : Site.Programs N) : Site.Programs M :=
  h ▸ old

/-- The private birth at the stored original host is unchanged by this layout equality. -/
theorem samePrivatePrograms_birth {N M : Network D P bits} (h : N = M) (old : Site.Programs N) (v : N.Site) :
    (samePrivatePrograms h old ((Retains.ofEq h).site v)).birth = (old v).birth := by
  subst M
  rfl

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- Real initial subdivision of one child, including the true old/new cable and port rows. -/
noncomputable def installedPrivatePrograms (i : Fin (fan S)) : Site.Programs (E.view 0 ((E.run c).flat i)).pack.layout := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  exact samePrivatePrograms saved (Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior))

/-- The subdivision of the actual child still exposes the same original birth at its retained endpoint. -/
theorem installedPrivatePrograms_birth (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (E.installedPrivatePrograms rows c old i
      ((enrichedInstalledHosts (E.run c).flat (E.run c).initialSites (E.run c).originalPack i).site v)).birth =
      (old i v).birth := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let atOld := (Retains.ofEq orig).site v
  let installed := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)
  exact (samePrivatePrograms_birth saved installed (.inl atOld)).trans
    ((Subdivision.subdivide_birth a.pack.layout (a.routes.routes S.radius) atOld raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)).trans
      (samePrivatePrograms_birth orig (old i) v))

/-- Executable private banks at the actual saved outer state produced by this histogram. -/
noncomputable def privatePrograms (number : e.Entry → ℕ) (q : E.F.Hist (E.run c).flat) :
    Site.Programs ((E.term c q).val.pack.layout) :=
  changePrivateInstance _ (E.F.flatPrivatePrograms E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q)

/-- The child bank's birth is preserved at its actual final host after this entire epoch. -/
theorem privatePrograms_birth (number : e.Entry → ℕ) (q : E.F.Hist (E.run c).flat)
    (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (E.privatePrograms rows c old number q ((enrichedEpochHosts (E.run c) E.saveNames q).site ⟨i,v⟩)).birth =
      (old i v).birth :=
  (E.F.flatPrivatePrograms_birth E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old)
    q i _).trans (E.installedPrivatePrograms_birth rows c old i v)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

/-- The complete physical program family emitted by one active outer step. -/
noncomputable def stepPrivatePrograms {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) :
    ∀ q : (M.epoch n c).Index, Site.Programs ((M.epoch n c).term q).val.pack.layout := by
  unfold Machine.epoch
  rw [dite_eq_left hn]
  exact (M n hn).privatePrograms (rows n hn) c old number

/-- Every original child birth is retained on the host traced by this true outer step. -/
theorem stepPrivatePrograms_birth {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (q : (M.epoch n c).Index)
    (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (M.stepPrivatePrograms rows number hn c old q ((enrichedStepHosts M hn c q).site ⟨i,v⟩)).birth =
      (old i v).birth := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z = y) (f : family y) (g : hosts y)
      (h : ∀ j : y.Index, (f j ((g j).site ⟨i,v⟩)).birth = (old i v).birth) :
      ∀ j : z.Index, ((Eq.mpr (congrArg family he) f) j (((Eq.mpr (congrArg hosts he) g) j).site ⟨i,v⟩)).birth =
        (old i v).birth := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    (fun j => (M n hn).privatePrograms_birth (rows n hn) c old number j i v) q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Full recursive private bank of the actual attained outer history. -/
noncomputable def historyPrivatePrograms :
    (n : ℕ) → n ≤ T → (q : (packHistory bottom M.epoch n).Index) →
    Site.Programs ((packHistory bottom M.epoch n).term q).val.pack.layout
  | 0, _, _ => base
  | n+1, hn, q =>
    M.stepPrivatePrograms rows number (Nat.lt_of_succ_le hn)
      (fun j => (packHistory bottom M.epoch n).term (q.1 j))
      (fun j => historyPrivatePrograms n (Nat.le_of_succ_le hn) (q.1 j)) q.2

/-- At the actual host of every nested original site the complete outer history
preserves the intrinsic birth program of that site's original bottom copy. -/
theorem historyPrivatePrograms_birth (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index)
    (v : (parallelLeaves (fun _ : Unit => bottom.val.pack) n (leavesEquiv (fan S) Unit n fun _ => ())).layout.Site) :
    (M.historyPrivatePrograms rows number bottom base n hn q ((enrichedNestedHosts M bottom n hn q).site v)).birth =
      (base (originalNames (fun _ : Unit => bottom.val.pack) n (fun _ => ()) v).2).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    let atChild := (enrichedNestedHosts M bottom n hl.le (q.1 v.1)).site v.2
    exact (M.stepPrivatePrograms_birth rows number hl c old q.2 v.1 atChild).trans (ih hl.le (q.1 v.1) v.2)

variable (q : (packHistory bottom M.epoch T).Index)

/-- Executable site programs of the genuine flattened terminal network of the chosen outer history. -/
noncomputable def terminalPrivatePrograms :
    Site.Programs (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout := fun v =>
  (M.historyPrivatePrograms rows number bottom base T le_rfl q v).castWidth
    ((incoming_instances _ _).trans (Flat.incoming_eq T ((packHistory bottom M.epoch T).term q).val.pack v).symm)

/-- The retained bank at the row-major original leaf address has exactly its original
birth tape and observation fiber, through every intervening subdivision and histogram. -/
theorem terminalPrivatePrograms_birth (i : Fin ((fan S)^T)) (v : bottom.val.pack.layout.Site) :
    (M.terminalPrivatePrograms rows number bottom base q ((enrichedOuterHosts M bottom q).site ⟨i,v⟩)).birth =
      (base v).birth := by
  let orig := originalNames (k := fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
  let u := orig.symm ⟨i,v⟩
  have hb := M.historyPrivatePrograms_birth rows number bottom base T le_rfl q u
  exact hb.trans (congrArg (fun x : (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout.Site =>
    (base x.2).birth) (orig.apply_symm_apply ⟨i,v⟩))

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkCompilationReturn.lean
section

/-! # Returning the private program widths of the actual compiled site epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "rootPins" => WithWidths (stagePins S.rounds) (V S.rounds) w

/-- The actual geometric post-frame with the two root width columns retained. -/
noncomputable def widthPost : Frame ((Fin (fan S) × child) ⊕ rootPins)
    (WithWidths (outer (t+1)) (shape (t+1)).sites w) := returnFrame A.post (congrArg Shape.sites endShape)

theorem widthPost_size : A.widthPost.size = A.post.size := returnFrame_size ..

/-- Geometric outputs of the width-augmented post-frame are the original assigned outputs. -/
theorem widthPost_geo (x : Fin (fan S) × child → Bool) (y : rootPins → Bool) (j : outer (t+1)) :
    A.widthPost.eval (Sum.elim x y) (.inl j) = A.post.eval (Sum.elim (fun a => x (a.1,.inl a.2)) (y ∘ Sum.inl)) j :=
  returnFrame_geom ..

variable (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (number : e.Entry → ℕ) (q : A.epoch.F.Hist (A.epoch.run c).flat)

/-- The precise last-stage programs before relabelling the ports and returning the site routes. -/
noncomputable def rootPrivate :=
  let F := A.epoch.F
  let flat := (A.epoch.run c).flat
  let nested := nestedPrivatePrograms (fun z => (A.epoch.view 0 z).pack) S.rounds flat
    (A.epoch.installedPrivatePrograms rows c old)
  F.replayPrivatePrograms A.epoch.saveNames rows number S.rounds le_rfl (leavesEquiv S.fanIn _ S.rounds flat) nested q

/-- Relabelling the external ports and changing the finite port enumeration preserve the
whole executable program at every physical site of this same histogram. -/
theorem widthPost_program (v : (A.epoch.term c q).val.pack.layout.Site) :
    (A.epoch.privatePrograms rows c old number q v).program = (A.rootPrivate rows c old number q v).program := rfl

/-- On the complete augmented root assignment, each occupied output word reads the work
or extent of the actual flattened program. Every vacant row retains its zero word. -/
theorem widthPost_covers (x : Fin (fan S) × child → Bool) (y : rootPins → Bool) (b : Bool)
    (read : WorkWords.Covers (((A.returned c).run.root q).val.names.sites)
      (fun v => let program := (A.rootPrivate rows c old number q v).program
                if b then program.size else program.work) (assignedColumn b) y) :
    WorkWords.Covers (A.epoch.term c q).val.rows.site
      (fun v => let program := (A.epoch.privatePrograms rows c old number q v).program
                if b then program.size else program.work) (assignedColumn b)
      (A.widthPost.eval (Sum.elim x y)) := by
  let p := flattenPack S.rounds (A.epoch.F.terminal (A.epoch.run c).flat q).pack
  let dir := ((A.returned c).run.root q).val.names
  let nativeRows : Rows ⟨V S.rounds,E S.rounds⟩ p.layout := (Terminal.boundaryRows dir).flatten
  let amount (v : p.layout.Site) := if b then (A.rootPrivate rows c old number q v).program.size
    else (A.rootPrivate rows c old number q v).program.work
  have h := returnFrame_covers (p := p) A.post x y endShape nativeRows amount b read
  change WorkWords.Covers ((A.returned c).rows q).site amount (assignedColumn b) (A.widthPost.eval (Sum.elim x y))
  rw [(A.returned c).rows_eq q]
  exact h

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkWrapped.lean
section

/-! # Width readback on the wrapped physical epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}

/-- The assigned physical boundary pins, including the two per-site widths. -/
noncomputable abbrev OuterWidthPins (S : SiteSchedule e) (start : ℕ) (shape : ℕ → Shape) (w t : ℕ) :=
  WithWidths (Pins S start shape w t) (shape t).sites w

/-- The assigned physical pins of one source stage, including the two per-site widths. -/
noncomputable abbrev InnerWidthPins (S : SiteSchedule e) (start t : ℕ) (V E : ℕ → ℕ) (w j : ℕ) :=
  WithWidths (S.source.StatePins S.last (S.high (offset S start t)) V E w j) (V j) w

local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "next" => WithWidths (outer (t+1)) (Shape.sites (shape (t+1))) w
local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "stages" => (fun j => WithWidths (stagePins j) (V j) w)
local notation "counts" => Count S start t (fun _ => w)
local notation "admitted" => Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget)

/-- Full geometric words, live work and extent, and zeros in all vacant width slots of the
actual physical boundary state. -/
structure WidthReads (a : State S start P bits shape outer t) (programs : Site.Programs a.pack.layout)
    (z : child → Bool) : Prop where
  geometry : z ∘ Sum.inl = a.words
  covers : ∀ b, WorkWords.Covers a.rows.site
    (fun v => if b then (programs v).program.size else (programs v).program.work) (assignedColumn b) z

namespace Compilation

variable (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (preFrame : Frame (Fin (fan S) × OuterWidthPins S start shape w t) (Fin (fan S) × InnerWidthPins S start t V E w 0))
    (step : Steps S.fanIn S.rounds (InnerWidthPins S start t V E w) (Count S start t (fun _ => w)))

/-- One augmented physical step, wrapping its actual width subdivision, shared inner nodes,
and geometric return with the two retained root width columns. -/
noncomputable def widthStep : Frame ((Fin (fan S) × child) ⊕ Slot S.fanIn counts S.rounds) (Result next) :=
  wrappedEpoch (W := stages) (G := counts) preFrame step A.widthPost

/-- Exactly the subdivision gates, the inner history gates, and the original terminal placement. -/
theorem widthStep_size : (A.widthStep preFrame step).size = preFrame.size + (flatEpoch step).size + A.post.size :=
  (wrappedEpoch_size preFrame step A.widthPost).trans (congrArg (_+·) A.widthPost_size)

variable (rows : A.epoch.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t) (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (q : A.epoch.F.Hist (A.epoch.run c).flat) (x : Fin (fan S) × OuterWidthPins S start shape w t → Bool)

/-- The augmented root assignment reached by the real histogram in this wrapped step. -/
noncomputable def widthRoot : stages S.rounds → Bool := fun j => (flatEpoch (k := S.fanIn) (b := S.rounds) (W := stages) (G := counts) step).eval (Sum.elim (preFrame.eval x)
    ((A.epoch.run c).word A.epoch.room q)) (.inl j)

/-- The last inner traversal has read the whole assigned root and its true replayed programs. -/
structure RootWidthReads (y : stages S.rounds → Bool) : Prop where
  geometry : y ∘ Sum.inl = ((A.returned c).run.root q).val.words
  covers : ∀ b, WorkWords.Covers (((A.returned c).run.root q).val.names.sites)
    (fun v => let p := (A.rootPrivate rows c old number q v).program
              if b then p.size else p.work) (assignedColumn b) y

/-- The wrapped circuit on the canonical count words returns the complete boundary assignment
and both width columns on this actual physical successor. -/
theorem widthStep_read (childRead : ∀ i, WidthReads (c i).val (old i) (fun j => x (i,j)))
    (rootRead : A.RootWidthReads rows number c old q (A.widthRoot preFrame step c q x)) :
    WidthReads (A.epoch.term c q).val (A.epoch.privatePrograms rows c old number q)
      (fun j => (A.widthStep preFrame step).eval (Sum.elim x ((A.epoch.run c).word A.epoch.room q)) (.inl j)) := by
  let y := A.widthRoot preFrame step c q x
  rw [widthStep,wrappedEpoch_state]
  constructor
  · funext j
    have oldWords : (fun a : Fin (fan S) × outer t => x (a.1,.inl a.2)) = childWords c :=
      funext fun a => congrFun (childRead a.1).geometry a.2
    change A.widthPost.eval (Sum.elim x y) (.inl j) = A.post.eval
      (Sum.elim (childWords c) ((A.returned c).run.root q).val.words) j
    rw [A.widthPost_geo,oldWords,rootRead.geometry]
  · exact fun b => A.widthPost_covers rows c old number q x y b (rootRead.covers b)

end Compilation
end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkPrepTransport.lean
section

/-! # Reading installed subdivision work at the compiled epoch's named leaves -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Packing.Inherited.WorkWords Shortening.PublicCapacity
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem subdivision_at_names {D d j V E np w : ℕ} {P K : Type} {σ : Type*} [Field K] [Fintype σ]
    {bits : P → ℕ} (fin outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (hl : j = d)
    (hp : init.pack = p) (hr : HEq init.routes r) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    (dir : Directory z V E) (hv : V = (s.subdivide ⌈L/δ⌉₊).sites) (he : E = (s.subdivide ⌈L/δ⌉₊).edges)
    (hd : HEq dir (RouteRows.initialDirectory p r row dummy hδ))
    (old : @Site.Programs D P fin bits p.layout) (port : P ↪ Fin np)
    (prev : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (hprev : Covers row.site (fun v => (old v).program.size) prev x) :
    let orig := congrArg Pack.layout hp.symm
    let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
    let raw := RowTrace.sameRows orig row
    let new := raw.siteRoutes init.routes δ
    let prior := @samePrivatePrograms D P fin bits _ _ orig old
    let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
      (init.routes.routes δ) raw.edge new.edge port (changePrivateInstance _ prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
    Covers dir.sites (fun v => (actual v).program.work)
      ((subdivision ⌈L/δ⌉₊ prev).select (fun a : Fin V × Fin w => (Fin.cast hv a.1,a.2))) x := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p; subst V; subst E
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  obtain rfl := eq_of_heq hd
  have h := @subdivision_covers σ _ s w D np P outFin bits p.layout (r.routes δ) row ⌈L/δ⌉₊ (Rows.route_interior_le r δ)
    port (changePrivateInstance p.layout old) prev x hprev
  constructor
  · intro v
    simp only [Frame.select_eval,Fin.cast_refl,id_eq]
    exact h.live v
  · intro a ha
    simpa only [Frame.select_eval,Fin.cast_refl,id_eq] using h.hole a ha

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

/-- The subdividing work frame sends the prior extent to its actual retained site and zero to
every inserted relay or vacant row in the named leaf consumed by the first histogram. -/
theorem installedWork_covers (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (i : Fin (fan S))
    (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites)
    {σ : Type*} [Fintype σ] (prev : Frame σ (Fin (shape t).sites × Fin w)) (x : σ → Bool)
    (hprev : Covers (c i).val.rows.site (fun v => (old i v).program.size) prev x) :
    Covers (((A.epoch.run c).flat i).val.names.sites)
      (fun v => (A.epoch.installedPrivatePrograms rows c old i v).program.work)
      ((subdivision ⌈S.budget/S.radius⌉₊ prev).select fun a : Fin (V 0) × Fin w => (Fin.cast hv a.1,a.2)) x := by
  let run := (A.returned c).run
  let dir := (run.flat i).val.names
  let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows
    (c i).val.dummy S.radius_pos
  have names : HEq dir raw := by
    dsimp only [dir,run]
    rw [(A.returned c).leaves]
    exact (A.input c).names i
  exact subdivision_at_names (portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) (run.flat i).val.placed
    (run.initialSites i) (c i).val.pack (routes deep ht c i) (S.start_level (offset S start t))
    (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy dir hv
    (A.input c).edgeWidth names (old i) (rows.ports 0) prev x hprev

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPublicSubdivisionEpoch.lean
section

/-! # Public record cap at the actual inputs of an enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision PhysicalEpochs Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem subdivision_within {D d a m n np : ℕ} {P I K : Type} [fin : Fintype P] (outFin : Fintype P) [Fintype I] [Field K]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {leaf : PlacedPack D P bits K I d} (s : InitialSites leaf L hδ)
    {input : Pack D P bits K} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : @Site.Programs D P fin bits input.layout) (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)
    (ex : Bool) (B : ℕ) (hc : @SiteCap D K P I fin _ bits a L input route (@publicProgramData D P fin bits _ old) ex B) :
    let prior := @samePrivatePrograms D P fin bits _ _ (congrArg Pack.layout hp.symm) old
    let next := @subdividePrivatePrograms D m n np P outFin bits s.pack.layout (s.routes.routes δ) oldID newID portID
      (changePrivateInstance s.pack.layout (fin := fin) (fin' := outFin) prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ (congrArg (fun q => q.pack.layout) s.realizes.symm) next
    @RecordsWithin D d P I outFin _ bits K leaf (@publicProgramData D P outFin bits _ actual) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*B) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  rcases s with ⟨input,r,rfl⟩
  let init : InitialSites (r.initialPlacedPack hδ) L hδ := ⟨input,r,rfl⟩
  have pos := hc 1
  have shift : 1+(B-1) = B := by omega
  have bound := init.installedBankPrograms_within oldID newID portID old (publicProgramData old)
    (fun _ => le_rfl) ex (fun _ _ => le_rfl) (B-1) (fun t => Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hc t))
  rw [shift,←Nat.mul_assoc] at bound
  exact bound

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1400000 in
/-- Record cap in either mode of the native subdivision on this child, using its own physical cable
numbering, its routed insertion sites, and the saved layout of the epoch's actual leaf. -/
theorem installedPrivatePrograms_bank_within (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (publicProgramData (old i)) ex B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (publicProgramData (E.installedPrivatePrograms rows c old i)) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) := by
  let run := E.run c
  let s := run.initialSites i
  let raw := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  let new := raw.siteRoutes s.routes S.radius
  have hd := (S.start_level (offset S start t)).trans (levels S deep ht).2.2
  have hr := (run.originalRoutes i).trans (reindexRoutes_heq (levels S deep ht).2.2.symm (c i).val.route)
  exact subdivision_within (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) s (c i).val.route hd (run.originalPack i) hr (old i)
    raw.edge new.edge (rows.ports 0) ex B (cap i)

/-- Public tile cap of the native subdivision on this child, using its own physical cable
numbering, its routed insertion sites, and the saved layout of the epoch's actual leaf. -/
theorem installedPrivatePrograms_public_within (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (publicProgramData (old i)) false B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (publicProgramData (E.installedPrivatePrograms rows c old i)) false
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) :=
  E.installedPrivatePrograms_bank_within rows c old false B cap i

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryBirthCases.lean
section

/-! # The original or fixed-template source of every private birth box

Every saved output host is either a retained input host or was created by a
real subdivision or paid sewing step. A fresh relay, origin or terminal has
no factor box. A fresh paid host has precisely the singleton one-copy factor
of its designated site in the fixed paid identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

variable {D m : ℕ} {K : Type} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- The complete list of boxes permitted at a newly born host of a physical step. -/
def FreshBoxes (s : Site) : Prop :=
  s.boxes = [] ∨ ∃ a : Fin e.count, ∃ v : (e.net a).Site, s.boxes = [[PaidBox.tableFactor e number a v]]

/-- The intrinsic program at a new host reads only its own finite bank.
Its factor list records whether the host contributes a paid table. -/
def FreshBirth (s : Site) : Prop := s.Local ∧ FreshBoxes e number s

variable {k d d' : ℕ} [NeZero D] {P I B : Type} [Fintype P] [Fintype I] [Fintype B]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seed : ((I → Deck (d'+1)) × B) → ℕ)

namespace Stage

/-- Classify every output site of one selected normalized crossing, before the second
cable sort. The returned old host is the real child at the indicated parallel address. -/
theorem privateBirthCases (v : (s.result e q).pack.layout.Site) :
    (∃ u, (normalizedStage e s q).site u = v) ∨
      FreshBirth e number (s.privatePrograms e q old siteID edgeID portID seed number v).birth := by
  rcases v with u | ⟨b,(_ | _ | ⟨a,v⟩)⟩
  · exact .inl ⟨u,rfl⟩
  · exact .inr ⟨InheritedProfile.origin_local e s.input s.label s.perm s.orient (0,false) q b siteID edgeID portID,.inl rfl⟩
  · exact .inr ⟨InheritedProfile.terminal_local e s.input s.label s.perm s.orient (0,false) q b siteID edgeID portID seed _,.inl rfl⟩
  · exact .inr ⟨PaidSite.physical_local e s.input s.label s.perm s.orient (0,false) q b a v edgeID portID number,
      .inr ⟨a,v,rfl⟩⟩

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- The second dense cable save transports the same classification to the state's
actual stable host. Its fresh boxes are still those of the selected public step. -/
theorem savePrivateBirthCases (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (v : (view (i.val+1) (F.advance i c q)).pack.layout.Site) :
    (∃ u, (F.siteStorage store i c q).site ((normalizedStage e (F.stage i c) q).site u) = v) ∨
      FreshBirth e number (F.savePrivatePrograms store rows number i c q old v).birth := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
  obtain ⟨w,rfl⟩ := (F.siteStorage store i c q).site.surjective v
  rcases st.privateBirthCases e number q old _ _ _ _ w with ⟨u,he⟩ | h
  · exact .inl ⟨u,congrArg (F.siteStorage store i c q).site he⟩
  · exact .inr ((congrArg (FreshBirth e number)
      (carryPrivatePrograms_birth _ _ _ _ next w)).mpr h)

/-- Every actual normalized histogram site outside its retained original-host map
has an empty or fixed paid box table. -/
theorem replayPrivateBirthCases (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (q : (F.system.histories n hn a).Index) (v : (view n (RowTrace.state F.system n hn a q)).pack.layout.Site) :
    (∃ u, (normalizedAncestry F (F.siteStorage store) n hn a q).site u = v) ∨
      FreshBirth e number (F.replayPrivatePrograms store rows number n hn a initial q v).birth := by
  induction n with
  | zero => exact .inl ⟨v,rfl⟩
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let src (j : Fin k) (w : (children j).Site) := (initial ⟨j,w⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j w))
    let old := fun j : Fin k => F.replayPrivatePrograms store rows number n hl.le (a j) (src j) (q.1 j)
    rcases F.savePrivateBirthCases store rows number i c q.2 old v with ⟨⟨j,w⟩,rfl⟩ | h
    · rcases ih hl.le (a j) (src j) (q.1 j) w with ⟨u,rfl⟩ | h
      · exact .inl ⟨⟨j,u⟩,rfl⟩
      · exact .inr ((congrArg (FreshBirth e number) (F.savePrivatePrograms_birth store rows number i c q.2 old ⟨j,w⟩)).mpr h)
    · exact .inr h

/-- For a whole inner epoch with row-major flat original leaf addresses. -/
theorem flatPrivateBirthCases (flat : Fin (k^rounds) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)
    (v : (flattenPack rounds (F.terminal flat q).pack).layout.Site) :
    (∃ u, (normalizedHosts F (namesStorage F store) flat q).site u = v) ∨
      FreshBirth e number (F.flatPrivatePrograms store rows number flat initial q v).birth := by
  let leaf := fun z => (view 0 z).pack
  let src := nestedPrivatePrograms leaf rounds flat initial
  rcases F.replayPrivateBirthCases store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q v with ⟨u,rfl⟩ | h
  · refine .inl ⟨originalNames leaf rounds flat u,?_⟩
    exact congrArg (normalizedAncestry F (F.siteStorage store) rounds le_rfl (leavesEquiv k _ rounds flat) q).site
      ((originalNames leaf rounds flat).symm_apply_apply u)
  · exact .inr h

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkOuter.lean
section

/-! # Physical readback along the complete selected outer history

Each local guess is the canonical inner histogram word of the actual epoch.
The outer circuit applies its step to the previously evaluated child banks.
Its terminal private programs are the recursively installed programs on this
very pack-history term, with all subdivisions and dense saves included.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PublicCapacity
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
variable {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
variable {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
variable {deep : S.floor+1+S.drop*T ≤ start} (M : Machine.{0,u} deep good V w)

variable (bottom : Admissible good 0)

variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] (steps : Steps (fan S) T Z (Guess S start w))
variable (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
variable (read : ∀ n (a : Admissible good n), Site.Programs a.val.pack.layout → (Z n → Bool) → Prop)

/-- On the canonical history bits, the actual compiled outer tree satisfies
the same readback property of the real private programs proved by its
subdivision, inner tree and terminal placement at each active epoch. -/
theorem private_pack_output {σ : Type} [Fintype σ] (f : Frame σ (Z 0)) (x : σ → Bool)
    (base : Site.Programs bottom.val.pack.layout) (leaf : read 0 bottom base (f.eval x))
    (next : ∀ (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
      (old : ∀ i, Site.Programs (c i).val.pack.layout) (y : Fin (fan S) → Z n → Bool),
      (∀ i, read n (c i) (old i) (y i)) → ∀ q : (M.epoch n c).Index,
      read (n+1) ((M.epoch n c).term q) (M.stepPrivatePrograms rows number hn c old q)
        (fun z => (steps n hn).eval (Sum.elim (fun j => y j.1 j.2) (M.epochBits hn c q)) (.inl z)))
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    read n ((packHistory bottom M.epoch n).term q) (M.historyPrivatePrograms rows number bottom base n hn q)
      (output steps n hn (repeatLeaf (fan S) f n) x (M.packBits bottom n hn q)) := by
  induction n with
  | zero =>
    have hz := output_zero steps f x (M.packBits bottom 0 hn q)
    exact hz.symm ▸ leaf
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let old (i : Fin (fan S)) := M.historyPrivatePrograms rows number bottom base n h.le (q.1 i)
    let y (i : Fin (fan S)) := output steps n h.le (repeatLeaf (fan S) f n) x (M.packBits bottom n h.le (q.1 i))
    have localRead (i : Fin (fan S)) : read n (c i) (old i) (y i) := ih h.le (q.1 i)
    have he : output steps (n+1) hn (repeatLeaf (fan S) f (n+1)) x (M.packBits bottom (n+1) hn q) =
        fun z => (steps n h).eval (Sum.elim (fun j => y j.1 j.2) (M.epochBits h c q.2)) (.inl z) :=
      funext (output_succ steps n hn (repeatLeaf (fan S) f (n+1)) x (M.packBits bottom (n+1) hn q))
    rw [he]
    exact next n h c old y localRead q.2

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end
