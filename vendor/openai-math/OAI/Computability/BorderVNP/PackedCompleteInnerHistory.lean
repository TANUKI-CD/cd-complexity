-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedSewnTileImage
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
import OAI.Computability.BorderVNP.PackedBottomScalarWiring
import OAI.Computability.BorderVNP.FiniteCellEvaluation
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.PackedGridPadding
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank
import OAI.Computability.BorderVNP.CellSparseExteriorUnique
import OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.PackedCompleteStageCharges
import OAI.Computability.BorderVNP.PackedRetainedFields

-- OAI/Computability/BorderVNP/PackedFrozenVirtualMeasured.lean
section

/-! # Population and address bounds from the actual measured normalized stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Epoch Epoch.Round
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
private abbrev Seed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed I Bin d' ↪ Fin (2^bbits)) (seed : Seed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed I Bin d'))
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed I Bin d' × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 "G₀" => (s.result e q).pack.layout

/-- The measured geometry discharges even the bound on empty clipped bands'
original bin ordinals. The neighborhood multiplier is fixed before the input
stage or histogram, and the stage may use a larger shared word budget. -/
theorem frozenMeasuredSourceData (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (old : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (ends : Views.EndpointData G₀ F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    {factor T M B : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ B)
    (room : HookTape.sourceRoom e (0,false) M B < 2^w) :
    HookTape.SourceData pop code s.perm e seed.toEmbedding (Views.literalFields F literal) counts occupied
      (raw child) s.slot s.bin s.positive (0,false) q oldSite portID sID (fun _ => 0) x
      (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) M B := by
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  have birth := s.birthTileCap_of_children e q data cert hT childCap
  have pool := (measured_population_cap (I := I) (B := Bin) e radius).choose_spec hk child s measure q _ _ _ birth
  refine HookTape.virtualSourceData pop code s.perm e seed.toEmbedding F literal counts occupied
    (raw child) s.slot s.bin s.positive (0,false) q oldSite portID
    (fun v => productAddress d' ((s.result e q).site v)) x lit _ _ M B old.population old.widths ?_
    ends enabled hist ?_ room
  · intro a
    exact (CutCircuit.dense_count (raw child).layout s.slot s.bin a).symm.le.trans ((pool a).trans binsFit)
  · intro t
    exact (Nat.le_add_left _ 1).trans ((cap t).trans recordsFit)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomBoxValue.lean
section

/-! # Summing the checked private guesses of a repeated original box

A private scalar factor reads a sign and an optional gadget position. The other
private rows and public incidence ties enforce the physical work layout. Once
these wiring checks pass, the free guesses are exactly the original fine wire
choices, independently in each copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- The scalar attached to a single successful observation of the sparse evaluator. -/
def fieldEntry {K : Type*} [Field K] (values : ℕ → K) (obs : Bool × Option ℕ) : K :=
  (if obs.1 then -1 else 1) * obs.2.elim 1 values

/-- Multiplication of the individual signed entries implements the evaluator's
joint parity and product of selected scalars, including zero-valued scalars. -/
theorem fieldWeight_eq_prod {K : Type*} [Field K] (values : ℕ → K) (obs : List (Bool × Option ℕ)) :
    fieldWeight values obs = (obs.map (fieldEntry values)).prod := by
  induction obs with
  | nil => simp [fieldWeight]
  | cons o os ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    have shift (b : Bool) : (os.map Prod.fst).foldl Bool.xor b =
        (b ^^ (os.map Prod.fst).foldl Bool.xor false) := by
      simpa only [Bool.xor_false] using
        (List.foldl_assoc (op := Bool.xor) (l := os.map Prod.fst) (a₁ := b) (a₂ := false))
    rcases o with ⟨b,g⟩
    cases b <;> cases g <;>
      cases h : (os.map Prod.fst).foldl Bool.xor false <;>
      simp [fieldWeight,fieldEntry,shift true,h]

end Packing.Inherited

namespace Packing.BottomRepeat

open Crossing CellSparse Inherited BottomReports
open scoped Classical

variable {R : Type*} [CommSemiring R]

private theorem mapM_product {α β : Type*} (xs : List α) (read : α → Option β) (entry : β → R) :
    (xs.mapM read).elim 0 (fun os => (os.map entry).prod) =
      (xs.map (fun x => (read x).elim 0 entry)).prod := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    cases ha : read a <;> cases ht : as.mapM read <;>
      simp [List.mapM_cons,ha,ht,Option.pure_def]

/-- The product of the privately interpreted scalar factors for a single copy.
An absent row contributes zero. -/
def boxProduct (entry : (Bool × Option ℕ) → R) (fs : List Factor)
    (bank : ℕ → Bool) (stride c : ℕ) : R :=
  (fs.map (fun f => (f.observe bank (c*stride) c).elim 0 entry)).prod

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- At any physical bank satisfying the public ties, the scalar read of the
actual private program is the product of the copy-local factor products. -/
theorem bornWith_product (copies capFine stride : ℕ) (box : List Factor)
    (bank : ℕ → Bool) (entry : (Bool × Option ℕ) → R)
    (ht : ∀ r ∈ ties N edges ports v copies capFine stride, r.Valid [box] bank) :
    ((bornWith N edges ports v copies capFine stride box).observe bank).elim 0
      (fun os => (os.map entry).prod) = ∏ c : Fin copies, boxProduct entry box bank stride c.val := by
  rw [Site.observe,ite_eq_left ((bornWith_rows_valid N edges ports v copies capFine stride box bank).mpr ht),
    Directory.observations,mapM_product,bornWith_occurrences]
  rw [List.map_flatMap,List.flatMap_def,List.prod_flatten]
  simp only [List.map_map,Function.comp_def]
  rw [Fin.prod_univ_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [boxProduct]

/-- Physical lane checks in all copies for a fixed choice of supplied inputs
and externally prescribed uses. -/
def WorkChecks (s : Slab) (copies : ℕ)
    (u : Fin copies → Fin s.supplied → Bool) (x : Fin copies → Fin s.incoming → Bool)
    (use : Fin copies → Fin s.used → Bool) (work : Fin (copies*s.stride) → Bool) : Prop :=
  ∀ c : Fin copies, s.Checks (fun j => if h : j < s.stride then work (finProdFinEquiv (c,⟨j,h⟩)) else false)
    (u c) (x c) (use c)

/-- The native bottom-site value reindexed by the original independent fine-wire
guesses. Public padding and the copy-local work checks come from the physical
wiring predicate. A wiring failure contributes zero even when all scalar factors
would otherwise have valid rows. -/
theorem bornWith_value_reindex (copies : ℕ) (s : Slab) (fs wiring : List Factor)
    (input : Fin (incoming (wide N copies) v) → Bool)
    (u : Fin copies → Fin s.supplied → Bool) (x : Fin copies → Fin s.incoming → Bool)
    (use : Fin copies → Fin s.used → Bool) (pad : Prop)
    (entry : (Bool × Option ℕ) → R)
    (neutral : ∀ f ∈ wiring, ∀ bank off copy o, f.observe bank off copy = some o → entry o = 1)
    (checked : ∀ work : Fin (copies*s.stride) → Bool,
      ((∀ r ∈ ties N edges ports v copies s.capFine s.stride,
        r.Valid [fs ++ wiring] (bits work input)) ∧ ∀ c : Fin copies, ∀ f ∈ wiring,
        (f.observe (bits work input) (c.val*s.stride) c.val).isSome = true) ↔
      WorkChecks s copies u x use work ∧ pad) :
    (bornWith N edges ports v copies s.capFine s.stride (fs ++ wiring)).value
      (fun os => (os.map entry).prod) input =
      if pad then ∑ g : Fin copies → Fin s.guessed → Bool,
        ∏ c : Fin copies, boxProduct entry fs
          (bits ((s.checkedGuessEquiv copies u x use g).val) input) s.stride c.val else 0 := by
  let site := bornWith N edges ports v copies s.capFine s.stride (fs ++ wiring)
  let P := WorkChecks s copies u x use
  let term := fun work : Fin (copies*s.stride) → Bool =>
    ∏ c : Fin copies, boxProduct entry fs (bits work input) s.stride c.val
  have point (work : Fin (copies*s.stride) → Bool) :
      (site.observe (bits work input)).elim 0 (fun os => (os.map entry).prod) =
      if P work ∧ pad then term work else 0 := by
    by_cases h : P work ∧ pad
    · obtain ⟨ht,hw⟩ := (checked work).mpr h
      rw [ite_eq_left h,bornWith_product N edges ports v copies s.capFine s.stride (fs ++ wiring)
        (bits work input) entry ht]
      apply Finset.prod_congr rfl
      intro c _
      simp only [boxProduct,List.map_append,List.prod_append]
      suffices h₁ : (wiring.map (fun f => (f.observe (bits work input) (c.val*s.stride) c.val).elim 0 entry)).prod = 1 by
        rw [h₁,mul_one]
      apply List.prod_eq_one
      intro y hy
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
      cases ho : f.observe (bits work input) (c.val*s.stride) c.val with
      | none => have bad := hw c f hf; simp [ho] at bad
      | some o => exact neutral f hf _ _ _ o ho
    · rw [ite_eq_right h]
      cases ho : site.observe (bits work input) with
      | none => rfl
      | some os =>
        have accepted : (site.observe (bits work input)).isSome = true := by rw [ho]; rfl
        have ha := (bornWith_accepts N edges ports v copies s.capFine s.stride
          (fs ++ wiring) (bits work input)).mp accepted
        exact (h ((checked work).mp ⟨ha.1,fun c f hf => ha.2 c.val c.isLt f (List.mem_append_right fs hf)⟩)).elim
  change (∑ work : Fin (copies*s.stride) → Bool,
    (site.observe (bits work input)).elim 0 (fun os => (os.map entry).prod)) = _
  simp_rw [point]
  by_cases hp : pad
  · simp only [hp,and_true,ite_true]
    rw [← Finset.sum_filter,Finset.sum_subtype (p := P) _ (fun _ => by simp) term]
    exact ((s.checkedGuessEquiv copies u x use).sum_comp (fun w => term w.val)).symm
  · simp [hp]

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

/-- Every successful private fine tie, fine padding check or physical grid padding
check returns the positive sign and no gadget position. -/
theorem wiring_neutral (capFine : ℕ) (f : Factor)
    (hf : f ∈ wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine)
    (bank : ℕ → Bool) (off copy : ℕ) (o : Bool × Option ℕ) (ho : f.observe bank off copy = some o) :
    o = (false,none) := by
  simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at hf
  rcases hf with ((⟨k,rfl⟩ | ⟨k,_,rfl⟩) | ⟨k,_,rfl⟩)
  · rw [compareUse_observe] at ho
    split at ho <;> simp_all
  all_goals
    rw [GridPadding.observe_zero] at ho
    split at ho <;> simp_all

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedMergeField.lean
section

/-! # Signed observation products of merged physical directories

The scalar of a guarded one-copy factor is zero when its table read rejects.
Multiplication of these scalars in record order handles both unsuccessful
private reads and successful selections of a zero field entry. The combined
directory checks one public count for each actual field position. Its signed
weight times the executed power scanner is the product of the site scalars
exactly on the matching counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.MergeField

open CellSparse
open OAI.Computability.BorderVNP.Packing.BottomRepeat (mapM_product)
open scoped Classical

variable {K : Type*} [Field K] (values : ℕ → K)

/-- The field value of all successful private reads after the local record checks. -/
noncomputable def guarded (D : Directory) (bank : ℕ → Bool) : K :=
  if ∀ r ∈ D.records, r.Valid D.boxes bank then (D.observations bank).elim 0 (fieldWeight values) else 0

private theorem observations_eq (D : Directory) (bank : ℕ → Bool) :
    (D.observations bank).elim 0 (fieldWeight values) =
      (D.occurrences.map (fun o => (o.factor.observe bank o.offset o.copy).elim 0 (fieldEntry values))).prod := by
  have h := mapM_product D.occurrences (fun o => o.factor.observe bank o.offset o.copy) (fieldEntry values)
  exact (congrArg ((D.observations bank).elim 0) (funext (fieldWeight_eq_prod values))).trans h

private theorem guarded_product {A : Type*} (sites : List A) (ok : A → Prop) [DecidablePred ok] (f : A → K) :
    (if ∀ i ∈ sites, ok i then (sites.map f).prod else 0) =
    (sites.map (fun i => if ok i then f i else 0)).prod := by
  induction sites with
  | nil => simp
  | cons i sites ih =>
    by_cases hi : ok i
    · simp only [List.forall_mem_cons,hi,true_and,List.map_cons,List.prod_cons,ite_true,←ih]
      split <;> simp
    · simp [hi]

/-- Physical concatenation multiplies all local values in the actual stable order,
including rejection and zero-weight choices. Every local row sees the common box table. -/
theorem guarded_merge {A : Type*} (sites : List A) (boxes : A → List (List Factor))
    (rows : A → List Record) (reports : List (List ℕ)) (bank : ℕ → Bool) :
    guarded values (Directory.mergeSites sites boxes rows reports) bank =
    (sites.map (fun i => guarded values ⟨sites.flatMap boxes,rows i,[]⟩ bank)).prod := by
  let merged := sites.flatMap boxes
  let localDir := fun i => (⟨merged,rows i,[]⟩ : Directory)
  let ok := fun i => ∀ r ∈ rows i, r.Valid merged bank
  let f := fun i => ((localDir i).observations bank).elim 0 (fieldWeight values)
  have valid : (∀ r ∈ (Directory.mergeSites sites boxes rows reports).records,
      r.Valid (Directory.mergeSites sites boxes rows reports).boxes bank) ↔ ∀ i ∈ sites, ok i := by
    simp only [Directory.mergeSites,List.forall_mem_flatMap,ok,merged]
  have product : ((Directory.mergeSites sites boxes rows reports).observations bank).elim 0 (fieldWeight values) =
      (sites.map f).prod := by
    rw [observations_eq values,Directory.mergeSites_occurrences]
    let score := fun o : Occurrence => (o.factor.observe bank o.offset o.copy).elim 0 (fieldEntry values)
    have split (is : List A) :
        ((is.flatMap (fun i => (localDir i).occurrences)).map score).prod = (is.map f).prod := by
      induction is with
      | nil => rfl
      | cons i is ih =>
        simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons,ih]
        exact congrArg (· * _) (observations_eq values (localDir i) bank).symm
    exact split sites
  unfold guarded
  rw [if_congr valid product rfl]
  let _ : DecidablePred ok := fun i => List.decidableBAll (Record.Valid merged bank) (rows i)
  exact guarded_product sites ok f

/-- Report words match the actual aggregate read. A rejected table read needs no report choice. -/
def Matches (D : Directory) (bank : ℕ → Bool) : Prop :=
  ∀ obs, D.observations bank = some obs → countsValid bank D.reportedCounts obs

variable [Fintype K]

/-- Actual checker output times the finite-field power scanner on the reported bit lists. -/
noncomputable def checked (D : Directory) (bank : ℕ → Bool) (v : Fin D.reportedCounts.length → K) : K :=
  let counts := fun i : Fin D.reportedCounts.length => D.reportedCounts[i].map bank
  (D.weight bank : K) * FieldStack.productPaths (FieldPowers.program v) FieldPowers.factor (fun _ => 1)
    (1+∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- The exact count gate between the executed scanner and the unrestricted signed factor product. -/
theorem checked_eq (D : Directory) (bank : ℕ → Bool) (v : Fin D.reportedCounts.length → K) :
    checked D bank v = if Matches D bank then guarded (FieldPowers.entry v) D bank else 0 := by
  unfold checked
  rw [FieldPowers.cell_weight]
  unfold Matches guarded
  cases he : D.observations bank with
  | none => simp
  | some obs =>
    by_cases hg : ∀ r ∈ D.records, r.Valid D.boxes bank
    · by_cases hc : countsValid bank D.reportedCounts obs
      · simp [hc,fieldWeight]
      · simp [hc]
    · simp [hg]

/-- The common counts filter a product of individual site field factors. -/
theorem checked_merge {A : Type*} (sites : List A) (boxes : A → List (List Factor))
    (rows : A → List Record) (reports : List (List ℕ)) (bank : ℕ → Bool) (v : Fin reports.length → K) :
    let D := Directory.mergeSites sites boxes rows reports
    checked D bank v = if Matches D bank then
      (sites.map (fun i => guarded (FieldPowers.entry v) ⟨sites.flatMap boxes,rows i,[]⟩ bank)).prod else 0 := by
  dsimp only
  exact (checked_eq (Directory.mergeSites sites boxes rows reports) bank v).trans
    (if_congr Iff.rfl (guarded_merge (FieldPowers.entry v) sites boxes rows reports bank) rfl)

end Packing.Inherited.MergeField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedMergeRows.lean
section

/-! # Merged site rows on the actual value stack with report operands

The cell's report words may follow the full guessed and supplied bank. All
staged incidence ties stay inside the preceding physical region. The site's
guarded observations read only its finite slab. Consequently appending these
operand bits preserves every local contribution before the count scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site)

private abbrev sizes := fun u => (state u).size
private noncomputable abbrev off (v : {v : N.Site // cell v = c}) := siteBase N cell c siteID (sizes N state) v
private noncomputable abbrev capacity := externalBase N cell c (sizes N state) + suppliedSize N cell c

/-- A live site's contribution to the final merged row list. -/
noncomputable def siteRows (base : N.Site → ℕ) (v : {v : N.Site // cell v = c}) : List Record :=
  (state v.val).placedRows (off N cell c siteID state v) (base v.val) ++ ties N cell c siteID edgeID portID state v

private theorem off_fits (v : {v : N.Site // cell v = c}) :
    off N cell c siteID state v+(state v.val).size ≤ capacity N cell c state :=
  (siteBase_fits N cell c siteID (sizes N state) v).trans (Nat.le_add_right _ _)

private theorem source_fits (v : {v : N.Site // cell v = c}) (r : Row N v.val) :
    physicalStart N cell c edgeID portID state v r + width N v.val r ≤ capacity N cell c state := by
  rcases r with e|p
  · change wireBase N cell c edgeID portID (sizes N state) v e + N.width e.val ≤ _
    unfold wireBase
    split
    · exact (CellSlabs.end_le_capacity _ _ _).trans
        ((Nat.le_add_right (guessedSize N cell c) (siteSize N cell c (sizes N state))).trans (Nat.le_add_right _ _))
    · rw [Nat.add_assoc]
      exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _
  · change portBase N cell c edgeID portID (sizes N state) v p + bits p.val ≤ _
    rw [portBase,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

private theorem local_fits (v : N.Site) (r : Row N v) :
    localStart N edgeID portID v r + width N v r ≤ incoming N v := by
  rcases r with e|p
  · exact wireEnd_le N edgeID portID v e
  · exact portEnd_le N edgeID portID v p

variable (hs : ∀ v, (state v).incoming = incoming N v)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (sizes N state)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private noncomputable abbrev region := bank N cell c (sizes N state) g a x

private theorem read_prefix (tail : List Bool) (j : ℕ) (hj : j < capacity N cell c state) :
    lookup (region N cell c state g a x ++ tail) j = lookup (region N cell c state g a x) j := by
  have h : j < (region N cell c state g a x).length := by
    simpa only [region,bank,List.length_append,List.length_ofFn,capacity,externalBase,Nat.add_assoc] using hj
  simp only [lookup,List.head?_drop,List.getElem?_append_left h]

include hs in
private theorem tie_read (v : {v : N.Site // cell v = c}) (r : Row N v.val) (boxes : List (List Factor)) (tail : List Bool) :
    (tie N cell c siteID edgeID portID state v r).Valid boxes (lookup (region N cell c state g a x ++ tail)) ↔
    (tie N cell c siteID edgeID portID state v r).Valid boxes (lookup (region N cell c state g a x)) := by
  change (∀ i < 1, ∀ j < _, _ = _) ↔ (∀ i < 1, ∀ j < _, _ = _)
  apply forall_congr'; intro i
  apply imp_congr_right; intro _
  apply forall_congr'; intro j
  apply imp_congr_right; intro hj
  have endS := off_fits N cell c siteID state v
  have hsize := hs v.val
  have endI := local_fits N edgeID portID v.val r
  have endP := source_fits N cell c edgeID portID state v r
  change off N cell c siteID state v+((state v.val).work+(state v.val).incoming) ≤ _ at endS
  have h₁ : off N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r+j <
      capacity N cell c state := by omega
  have h₂ : physicalStart N cell c edgeID portID state v r+j < capacity N cell c state := by omega
  simp only [Port.atBit,Nat.mul_zero,Nat.add_zero,Nat.mul_one,
    read_prefix N cell c state g a x tail _ h₁,read_prefix N cell c state g a x tail _ h₂]

private theorem rows_observations (merged : List (List Factor)) (base : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) (bankBits : ℕ → Bool) :
    (⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ : Directory).observations bankBits =
    ((state v.val).placedDirectory merged (off N cell c siteID state v) (base v.val)).observations bankBits := by
  unfold Directory.observations
  congr 1
  have none (xs : List (Row N v.val)) : xs.flatMap (fun _ => ([] : List Occurrence)) = [] := by
    induction xs <;> simp_all
  simp only [Directory.occurrences,siteRows,List.flatMap_append,ties,List.flatMap_map,tie,none,List.append_nil,Site.placedDirectory]

variable {K : Type*} [Field K] (values : ℕ → K) (merged : List (List Factor)) (base : N.Site → ℕ)
    (loc : ∀ v, (state v).Local) (fit : ∀ v r, r ∈ (state v).rows → r.BoxRefFits (state v).boxes.length)
    (span : ∀ v : {v : N.Site // cell v = c}, base v.val + (state v.val).boxes.length ≤ merged.length)
    (get : ∀ v : {v : N.Site // cell v = c}, ∀ j < (state v.val).boxes.length,
      merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (fixed : ∀ v : {v : N.Site // cell v = c}, ∀ o ∈ (state v.val).directory.occurrences,
      o.factor.shift (off N cell c siteID state v) = o.factor)

include hs loc fit span get fixed in
/-- The local row list of a merged cell on its stack with arbitrary trailing reports
evaluates to the same signed site contribution as the true physical bank. -/
theorem guarded_siteRows (v : {v : N.Site // cell v = c}) (tail : List Bool) :
    MergeField.guarded values ⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩
        (lookup (region N cell c state g a x ++ tail)) =
    siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight values) merged base g x v a := by
  let s := state v.val
  let off := off N cell c siteID state v
  let pre := region N cell c state g a x
  let after := lookup (pre++tail)
  let before := lookup pre
  let bindings := ties N cell c siteID edgeID portID state v
  have ht : (∀ r ∈ bindings, r.Valid merged after) ↔ ∀ r ∈ bindings, r.Valid merged before := by
    simp only [bindings,ties,List.forall_mem_map]
    apply forall_congr'; intro r
    exact imp_congr_right fun _ => tie_read N cell c siteID edgeID portID state hs g a x v r merged tail
  have ho : s.placedObserve merged off (base v.val) after = s.placedObserve merged off (base v.val) before := by
    rw [s.placed_observe merged off (base v.val) (fit _) (span v) (get v) (fixed v) after,
        s.placed_observe merged off (base v.val) (fit _) (span v) (get v) (fixed v) before]
    apply loc v.val
    intro j hj
    exact read_prefix N cell c state g a x tail _ ((Nat.add_lt_add_left hj off).trans_le (off_fits N cell c siteID state v))
  have hrows : (∀ r ∈ siteRows N cell c siteID edgeID portID state base v, r.Valid merged after) ↔
      (∀ r ∈ s.placedRows off (base v.val), r.Valid merged after) ∧ ∀ r ∈ bindings, r.Valid merged after :=
    List.forall_mem_append
  unfold MergeField.guarded
  rw [rows_observations N cell c siteID edgeID portID state merged base v after]
  by_cases hb : ∀ r ∈ bindings, r.Valid merged before
  · have hb' := ht.mpr hb
    have he : (∀ r ∈ siteRows N cell c siteID edgeID portID state base v, r.Valid merged after) ↔
        ∀ r ∈ s.placedRows off (base v.val), r.Valid merged after := hrows.trans (and_iff_left hb')
    unfold siteFactor
    rw [ite_eq_left hb,←ho]
    unfold Site.placedObserve
    dsimp only [Site.placedDirectory]
    by_cases hr : ∀ r ∈ s.placedRows off (base v.val), r.Valid merged after
    · rw [ite_eq_left (he.mpr hr),ite_eq_left hr]
    · rw [ite_eq_right (mt he.mp hr),ite_eq_right hr]; rfl
  · have hn := mt ht.mp hb
    unfold siteFactor
    rw [ite_eq_right hb,ite_eq_right (fun h => hn (hrows.mp h).2)]

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedMergedPacket.lean
section

/-! # Field read of the fully merged site packet at its actual physical assignment

Sites are sorted by sparse public site ID. Their one-copy lists are concatenated
in that order; each site's first box is exactly the length of the preceding
lists. The packet contains the physical records and compressed incidence ties.
A finite-field power scan against its genuine reported bits therefore reads the
product of the true local field factors for this assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site)

private abbrev Owned := {v : N.Site // cell v = c}

/-- Owned fine sites in ascending sparse row-ID order. -/
noncomputable def orderedSites : List (Owned N cell c) :=
  let id : Owned N cell c ↪ Fin ns := (Function.Embedding.subtype _).trans siteID
  let _ := LinearOrder.lift' id id.injective
  Finset.univ.sort

private theorem allSites (v : Owned N cell c) : v ∈ orderedSites N cell c siteID := by
  simp [orderedSites]

/-- The box table actually stored for this cell. -/
noncomputable def cellBoxes := (orderedSites N cell c siteID).flatMap (fun u => (state u.val).boxes)

/-- First box ordinal of a fine site in the merged cell. -/
noncomputable def boxBase (v : N.Site) : ℕ :=
  let sites := orderedSites N cell c siteID
  if h : cell v = c then ((sites.take (sites.idxOf ⟨v,h⟩)).flatMap (fun u => (state u.val).boxes)).length else 0

private theorem boxes_split (v : Owned N cell c) :
    ∃ pre post : List (List Factor), pre.length = boxBase N cell c siteID state v.val ∧
      cellBoxes N cell c siteID state = pre ++ (state v.val).boxes ++ post := by
  let vs := orderedSites N cell c siteID
  let j := vs.idxOf v
  have hj : j < vs.length := List.idxOf_lt_length_iff.mpr (allSites N cell c siteID v)
  let fs := fun u : Owned N cell c => (state u.val).boxes
  refine ⟨(vs.take j).flatMap fs,(vs.drop (j+1)).flatMap fs,?_,?_⟩
  · rw [boxBase,dite_eq_left v.property]
  · have eq := List.take_append_drop j vs
    rw [List.drop_eq_getElem_cons hj,show vs[j] = v from List.getElem_idxOf hj] at eq
    change vs.flatMap fs = (vs.take j).flatMap fs ++ fs v ++ (vs.drop (j+1)).flatMap fs
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using (congrArg (List.flatMap fs) eq.symm)

/-- Every locally stored box ordinal lies inside the physical cell table. -/
theorem boxBase_fits (v : Owned N cell c) :
    boxBase N cell c siteID state v.val + (state v.val).boxes.length ≤ (cellBoxes N cell c siteID state).length := by
  obtain ⟨pre,post,h,eq⟩ := boxes_split N cell c siteID state v
  rw [←h,eq,List.length_append,List.length_append]
  omega

/-- Reading an actual rebased ordinal retrieves its original private table bytes. -/
theorem boxBase_read (v : Owned N cell c) (j : ℕ) (hj : j < (state v.val).boxes.length) :
    (cellBoxes N cell c siteID state).getD (boxBase N cell c siteID state v.val+j) [] = (state v.val).boxes.getD j [] := by
  obtain ⟨pre,post,h,eq⟩ := boxes_split N cell c siteID state v
  rw [←h,eq,List.append_assoc,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hj]

variable [Fintype P]

/-- The concrete per-cell directory containing all live site rows, one-copy boxes and report addresses. -/
noncomputable def packet (reports : List (List ℕ)) : Directory :=
  Directory.mergeSites (orderedSites N cell c siteID) (fun v => (state v.val).boxes)
    (siteRows N cell c siteID edgeID portID state (boxBase N cell c siteID state)) reports

variable (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
    (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)
    {K : Type*} [Field K] [Fintype K]
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private noncomputable abbrev full (tail : List Bool) := lookup (bank N cell c (fun v => (state v).size) g a x ++ tail)

include hs loc schema relative in
/-- The emitted packet, with arbitrary trailing report operands, reads the true product
of physical site contributions exactly when the aggregate count bits match. -/
theorem checked_packet (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool) :
    let D := packet N cell c siteID edgeID portID state reports
    let b := full N cell c state g a x tail
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : Owned N cell c, siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight (FieldPowers.entry values))
        (cellBoxes N cell c siteID state) (boxBase N cell c siteID state) g x v a else 0 := by
  dsimp only
  let sites := orderedSites N cell c siteID
  let base := boxBase N cell c siteID state
  let merged := cellBoxes N cell c siteID state
  let val := FieldPowers.entry values
  let fac := fun v : Owned N cell c => siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight val) merged base g x v a
  have eq := MergeField.checked_merge sites (fun v => (state v.val).boxes)
    (siteRows N cell c siteID edgeID portID state base) reports (full N cell c state g a x tail) values
  refine eq.trans (if_congr Iff.rfl ?_ rfl)
  have parts : (sites.map (fun v => MergeField.guarded val
        ⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ (full N cell c state g a x tail))).prod =
      (sites.map fac).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro v _
    exact guarded_siteRows N cell c siteID edgeID portID state hs g a x val merged base loc
      (fun u r hr => (schema u r hr).1) (boxBase_fits N cell c siteID state) (boxBase_read N cell c siteID state)
      (fun u => (relative u.val).reachable _) v tail
  refine parts.trans ?_
  have nodup : sites.Nodup := by apply Finset.sort_nodup
  have whole : sites.toFinset = Finset.univ := by apply Finset.sort_toFinset
  exact (List.prod_toFinset fac nodup).symm.trans (congrArg (Finset.prod · fac) whole)

include hs loc schema relative in
/-- At the uniquely installed physical staging tape, the actual packet reads all earlier
private choices, preserving each rejection, sign and paid-entry value in the merged product. -/
theorem checked_install (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool)
    (work : Work N cell c state) :
    let D := packet N cell c siteID edgeID portID state reports
    let a := install N cell c siteID edgeID portID state hs g x work
    let b := full N cell c state g a x tail
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : Owned N cell c, ((state v.val).observe (Inherited.bits (work v)
        (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)))).elim 0 (fieldWeight (FieldPowers.entry values))
      else 0 := by
  dsimp only
  let a := install N cell c siteID edgeID portID state hs g x work
  let val := FieldPowers.entry values
  refine (checked_packet N cell c siteID edgeID portID state hs loc schema relative g a x reports values tail).trans
    (if_congr Iff.rfl (Finset.prod_congr rfl (fun v _ => ?_)) rfl)
  exact siteFactor_install N cell c siteID edgeID portID state hs g x (fun _ => fieldWeight val)
    (cellBoxes N cell c siteID state) (boxBase N cell c siteID state) loc (fun u r hr => (schema u r hr).1)
    (boxBase_fits N cell c siteID state) (boxBase_read N cell c siteID state)
    (fun u => (relative u.val).reachable _) work v

include hs loc schema relative in
/-- Every full slab tape outside the unique installed image contributes zero, for
arbitrary declared count words and even when its private factor reads succeed. -/
theorem checked_uninstalled (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool)
    (bad : install N cell c siteID edgeID portID state hs g x (extract N cell c siteID state a) ≠ a) :
    MergeField.checked (packet N cell c siteID edgeID portID state reports) (full N cell c state g a x tail) values = 0 := by
  have missing := mt (install_iff N cell c siteID edgeID portID state hs g x (cellBoxes N cell c siteID state) a).mp bad
  obtain ⟨v,hv⟩ := not_forall.mp missing
  rw [checked_packet N cell c siteID edgeID portID state hs loc schema relative g a x reports values tail]
  split
  · apply Finset.prod_eq_zero (Finset.mem_univ v)
    unfold siteFactor
    rw [ite_eq_right hv]
  · rfl

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomScalarValue.lean
section

/-! # Scalar contraction at a padded grouped bottom site

The two private padding ranges and the public incidence ties give a unique
extension of each tuple of fine wire guesses when the exterior grid padding
passes. The original scalar tables then read precisely their physical
fine-wire lanes in each copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical
open private bits_left bits_right from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slab₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v

/-- Read one copy's true incidence vector from the cable-major repeated public input. -/
noncomputable def scalarSlice (copies : ℕ) (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (i : Fin copies) (j : Fin (incoming G v)) : Bool :=
  input (sourceOrder (BottomRepeat.wide G copies) channelID groupID v
    (BottomRepeat.repeatInput G v copies i ((sourceOrder G channelID groupID v).symm j)))

local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- Pull back the true grouped input to the compact fine supplied lanes. -/
noncomputable def scalarFine (copies : ℕ) (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (i : Fin copies) (j : Fin (suppliedSize N cell v)) : Bool := slice₀ copies input i (fineIndex j)

local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- The unique physical work prefix for a tuple of independent original fine-wire guesses. -/
noncomputable def scalarWork (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (g : Fin copies → Fin (guessedSize N cell v) → Bool) :
    Fin (copies*(slab₀ capFine fit).stride) → Bool :=
  ((slab₀ capFine fit).checkedGuessEquiv copies (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0) g).val

local notation "work₀" => scalarWork N cell position pack width owner lane aligned edgeID portID channelID groupID v

private theorem pair_value {a b : ℕ} (i : Fin a) (j : Fin b) :
    (finProdFinEquiv (i,j)).val = i.val*b+j.val := by change j.val+b*i.val = _; ac_rfl

private theorem work_bit {a b d : ℕ} (work : Fin (a*b) → Bool) (input : Fin d → Bool) (i : Fin a) (k : Fin b) :
    bits work input (i.val*b+k.val) = work (finProdFinEquiv (i,k)) := by
  rw [← pair_value i k]
  exact bits_left work input _

private theorem checked_lane (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool)
    (x : Fin b → Fin s.incoming → Bool) (use : Fin b → Fin s.used → Bool)
    (g : Fin b → Fin s.guessed → Bool) (i : Fin b) (k : Fin s.stride) :
    ((s.checkedGuessEquiv b u x use g).val) (finProdFinEquiv (i,k)) =
      s.complete (g i) (u i) (x i) (use i) k := by
  change s.complete _ _ _ _ _ = _
  simp only [Equiv.symm_apply_apply]

/-- The actual physical fine-wire read on the canonical extended work bank equals
the one-copy fine assignment used by the source site's own local factors. -/
theorem scalarWork_fine (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (g : Fin copies → Fin (guessedSize N cell v) → Bool) (i : Fin copies)
    (k : Fin (GridBoxes.stride N cell v)) :
    bits (work₀ copies capFine fit input g) input (i.val*(slab₀ capFine fit).stride+k.val) =
      copyBits N cell v (g i) (fine₀ copies input i) k := by
  let s := slab₀ capFine fit
  have hfit : GridBoxes.stride N cell v ≤ s.stride := by
    change _ ≤ (capFine+incoming G v)+0
    omega
  let j : Fin s.stride := ⟨k.val,k.isLt.trans_le hfit⟩
  rw [work_bit (work₀ copies capFine fit input g) input i j]
  refine (checked_lane s copies (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0) g i j).trans ?_
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective k
  rcases z with a | b
  · simp only [copyBits,Equiv.symm_apply_apply,Sum.elim_inl]
    change (s.complete _ _ _ _ ⟨a.val,_⟩) = _
    have ha : a.val < s.guessed := a.isLt
    simp only [Slab.complete,dite_eq_left ha]
    rfl
  · simp only [copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    change s.complete _ _ _ _ ⟨s.guessed+b.val,_⟩ = _
    have hb : b.val < s.supplied := b.isLt
    simp only [Slab.complete,Nat.not_lt.mpr (Nat.le_add_right s.guessed b.val),dite_false,
      dite_eq_left (Nat.add_lt_add_left hb s.guessed),Nat.add_sub_cancel_left]
    rfl

/-- The physical scalar site, with one immutable fine table list and the real
fine ties, zeroes and public cable padding, computes the product over copies
summed over independent original wire guesses. -/
theorem scalarBox_value {R : Type*} [CommSemiring R] (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (fs : List Factor) (entry : (Bool × Option ℕ) → R) (neutral : entry (false,none) = 1)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) :
    let s := slab₀ capFine fit
    (BottomRepeat.bornWith G channelID groupID v copies capFine s.stride (fs ++ W capFine)).value
      (fun os => (os.map entry).prod) input =
      if ∀ i, publicPad N cell position pack width owner channelID groupID v (slice₀ copies input i) then
        ∑ g : Fin copies → Fin (guessedSize N cell v) → Bool,
        ∏ c : Fin copies, BottomRepeat.boxProduct entry fs (bits (work₀ copies capFine fit input g) input) s.stride c.val
      else 0 := by
  intro s
  refine (BottomRepeat.bornWith_value_reindex G channelID groupID v copies s fs (W capFine) input
    (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0)
    (∀ i, publicPad N cell position pack width owner channelID groupID v (slice₀ copies input i))
    entry ?_ ?_).trans ?_
  · intro f hf bank off copy o ho
    rw [wiring_neutral N cell position pack width owner lane aligned edgeID portID channelID groupID v
      capFine f hf bank off copy o ho,neutral]
  · intro work
    have h := nonreport_wiring_iff N cell position pack width owner lane aligned edgeID portID channelID groupID v
      copies capFine fit (bits work input) [fs ++ W capFine]
    have hs : copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
        copies s.stride (bits work input) = slice₀ copies input := by
      funext i k
      apply bits_right
    dsimp only at h
    rw [hs] at h
    apply h.trans
    apply and_congr_left
    intro _
    apply forall_congr'
    intro c
    let read₁ := fun j => bits work input (c.val*s.stride+j)
    let read₂ := fun j => if hk : j < s.stride then work (finProdFinEquiv (c,⟨j,hk⟩)) else false
    refine (s.checks_iff read₁ (fine₀ copies input c) (slice₀ copies input c) Fin.elim0).trans
      (Iff.trans ?_ (s.checks_iff read₂ (fine₀ copies input c) (slice₀ copies input c) Fin.elim0).symm)
    have he : (fun k : Fin s.stride => bits work input (c.val*s.stride+k.val)) =
        fun k => if hk : k.val < s.stride then work (finProdFinEquiv (c,⟨k.val,hk⟩)) else false := by
      funext k
      simp only [k.isLt,dite_true,Fin.eta]
      exact work_bit work input c k
    exact Iff.of_eq (congrArg (s.Lanes (fine₀ copies input c) (slice₀ copies input c) Fin.elim0) he)
  · split_ifs <;> rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomDynamicGuess.lean
section

/-! # Reindexing original boxes whose report bits depend on their fine wires

A report in an unlinked original site is forced by its selected fine bit.
Thus the complete work-bank bijection must allow the vector of prescribed
report bits to depend on the tuple of free fine guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Inherited BottomRepeat
open scoped Classical
open private bits_left from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
open OAI.Computability.BorderVNP.Packing.BottomGridBank (work_bit)

/-- Extract all independent fine guesses from their actual copies of a flat work bank. -/
def Slab.decodeWork (s : Slab) (b : ℕ) (work : Fin (b*s.stride) → Bool) (i : Fin b) : Fin s.guessed → Bool :=
  s.extractGuess (fun j => work (finProdFinEquiv (i,j)))

variable (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool) (x : Fin b → Fin s.incoming → Bool)
variable (uses : (Fin b → Fin s.guessed → Bool) → Fin b → Fin s.used → Bool)

/-- The physical checks with each report taken from the tuple of original wire
guesses decoded at the front of the corresponding private work slabs. -/
def Slab.DynamicChecks (work : Fin (b*s.stride) → Bool) : Prop :=
  WorkChecks s b u x (uses (s.decodeWork b work)) work

/-- Reading the guessed prefixes of a canonical completion recovers exactly its
original fine choices regardless of the prescribed reports. -/
theorem Slab.decode_checked (r : Fin b → Fin s.used → Bool) (g : Fin b → Fin s.guessed → Bool) :
    s.decodeWork b ((s.checkedGuessEquiv b u x r g).val) = g :=
  (s.checkedGuessEquiv b u x r).symm_apply_apply g

/-- Original fine choices biject with the physical work assignments satisfying
all the dependent copy reports, even when some selected bits are false. -/
noncomputable def Slab.dynamicGuessEquiv :
    (Fin b → Fin s.guessed → Bool) ≃ {work : Fin (b*s.stride) → Bool // s.DynamicChecks b u x uses work} where
  toFun g := ⟨(s.checkedGuessEquiv b u x (uses g) g).val,by
    rw [Slab.DynamicChecks,s.decode_checked]
    exact (s.checkedGuessEquiv b u x (uses g) g).property⟩
  invFun w := s.decodeWork b w.val
  left_inv g := s.decode_checked b u x (uses g) g
  right_inv w := by
    apply Subtype.ext
    let r := uses (s.decodeWork b w.val)
    let w' : {work // WorkChecks s b u x r work} := ⟨w.val,w.property⟩
    have eq := congrArg (fun w : {work // WorkChecks s b u x r work} => w.val)
      ((s.checkedGuessEquiv b u x r).apply_symm_apply w')
    exact eq

/-- On the exact fine-wire prefix, the private bank reads its decoded guess or
the corresponding supplied value. This needs only the supplied-lane part of
the copy checks and holds before determining any report bit. -/
theorem Slab.readFine {d : ℕ} (work : Fin (b*s.stride) → Bool) (input : Fin d → Bool) (i : Fin b)
    (supplied : Fin s.supplied → Bool)
    (hs : ∀ j : Fin s.supplied, bits work input (i.val*s.stride+(s.guessed+j.val)) = supplied j)
    (k : Fin (s.guessed+s.supplied)) :
    bits work input (i.val*s.stride+k.val) =
      (finSumFinEquiv.symm k).elim (s.decodeWork b work i) supplied := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective k
  rcases z with a | j
  · simp only [finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,finSumFinEquiv_apply_left,Fin.val_castAdd]
    have hk : a.val < s.stride := by
      have hf := s.fineFits
      have ha := a.isLt
      change a.val < s.capFine+s.incoming+s.capReport
      omega
    exact work_bit work input i ⟨a.val,hk⟩
  · simp only [finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,finSumFinEquiv_apply_right,Fin.val_natAdd]
    exact hs j

/-- The bounded work-bank criteria in the bijection coincide with the original
natural addresses of the private interpreter. -/
theorem Slab.workChecks_bits {d : ℕ} (work : Fin (b*s.stride) → Bool) (input : Fin d → Bool)
    (r : Fin b → Fin s.used → Bool) :
    WorkChecks s b u x r work ↔
      ∀ i : Fin b, s.Checks (fun j => bits work input (i.val*s.stride+j)) (u i) (x i) (r i) := by
  apply forall_congr'
  intro i
  rw [s.checks_iff,s.checks_iff]
  have he : (fun k : Fin s.stride => bits work input (i.val*s.stride+k.val)) =
      fun k : Fin s.stride => if hk : k.val < s.stride then work (finProdFinEquiv (i,⟨k.val,hk⟩)) else false := by
    funext k
    simp only [k.isLt,dite_true,Fin.eta]
    exact work_bit work input i k
  rw [he]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteBottomGridFactors.lean
section

/-! # Finite scalar table positions on the concrete fine grid slab

Each retained fine site stores the genuine finite field row IDs and the
physical within-cell guessed or supplied lane of every input bit. Zero is
a valid scalar entry, and a zero-input site still stores its one table row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellSparse CellAddresses GridBoxes Inherited
open scoped BigOperators Classical

variable {D m n s : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ}
  (N : Network D P bits) (cell : N.Site → C) (v : C)
  (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  {F : Type*} [Field F] [Fintype F]

/-- Actual field scalar at an allocated finite table ID. -/
noncomputable def scalarValue (F : Type*) [Field F] [Fintype F] : ℕ → F :=
  FieldPowers.entry (Fintype.equivFin F).symm

/-- Encoding and reading a finite field element also recovers the value zero. -/
theorem scalarValue_code (a : F) : scalarValue F (Fintype.equivFin F a).val = a := by
  simp [scalarValue,FieldPowers.entry]

/-- Physical fine lanes in the exact order used by the little-endian row directory. -/
noncomputable def scalarAddresses (z : {i : N.Site // cell i = v}) : List ℕ :=
  List.ofFn fun i : Fin (Fintype.card (FieldDirectory.Lane N z.val)) =>
    (lane N cell v edgeID portID z ((Fintype.equivFin _).symm i)).val

/-- One immutable gadget factor for a fine site, storing the true field row IDs. -/
noncomputable def scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v}) : Factor :=
  .gadget (scalarAddresses N cell v edgeID portID z) (FieldDirectory.rowIds N T z.val)

/-- The single-copy directory lists every retained fine site in physical site-name order. -/
noncomputable def scalarFactors (T : N.Tables F) : List Factor :=
  (siteList N cell v siteID).map (scalarFactor N cell v edgeID portID T)

omit [Field F] in
/-- Reading a sparse site selects exactly the row indexed by its current fine
lanes, at the supplied absolute offset and copy number. -/
theorem observe_scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v})
    (bank : ℕ → Bool) (off copy : ℕ) :
    (scalarFactor N cell v edgeID portID T z).observe bank off copy =
      some (false,some (Fintype.equivFin F (CellBox.localRow N T z.val
        (fun l => bank (off+(lane N cell v edgeID portID z l).val)))).val) := by
  let wires := (scalarAddresses N cell v edgeID portID z).map (off+·)
  let j := word bank wires
  have len : wires.length = Fintype.card (FieldDirectory.Lane N z.val) := by
    simp [wires,scalarAddresses]
  have hj : j < 2^Fintype.card (FieldDirectory.Lane N z.val) := len ▸ word_bound bank wires
  have digit (l : FieldDirectory.Lane N z.val) :
      j.testBit (Fintype.equivFin (FieldDirectory.Lane N z.val) l).val =
        bank (off+(lane N cell v edgeID portID z l).val) := by
    have h := word_digit bank wires (Fintype.equivFin (FieldDirectory.Lane N z.val) l).val
      (len.symm ▸ (Fintype.equivFin _ l).isLt)
    simpa [wires,scalarAddresses,j] using h
  unfold scalarFactor Factor.observe
  change (FieldDirectory.rowIds N T z.val)[j]?.map _ = _
  rw [List.getElem?_eq_getElem (by simpa [FieldDirectory.rowIds] using hj)]
  simp only [FieldDirectory.rowIds,List.getElem_ofFn,Option.map_some,FieldDirectory.row,
    CellBox.localRow,digit]

omit [Field F] in
/-- The complete immutable scalar portion can never reject due to a missing field entry. -/
theorem scalarFactors_present (T : N.Tables F) (bank : ℕ → Bool) (off copy : ℕ) :
    ∀ f ∈ scalarFactors N cell v siteID edgeID portID T, (f.observe bank off copy).isSome = true := by
  intro f hf
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hf
  simp [observe_scalarFactor]

/-- Reading the encoded scalar at a copy's real bank position gives its original
table value on the concatenated fine guessed and supplied bits. -/
theorem read_scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v}) (bank : ℕ → Bool) (off copy : ℕ)
    (g : Fin (guessedSize N cell v) → Bool) (x : Fin (suppliedSize N cell v) → Bool)
    (h : ∀ i : Fin (stride N cell v), bank (off+i.val) = copyBits N cell v g x i)
    (values : ℕ → F) (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    ((scalarFactor N cell v edgeID portID T z).observe bank off copy).elim 0
      (fieldEntry values) =
      T z.val (fun e k => (wire N cell v edgeID portID z e k).elim g x)
        (fun p k => x (port N cell v edgeID portID z p k)) := by
  rw [observe_scalarFactor]
  simp only [fieldEntry, Bool.false_eq_true, ite_false, Option.elim_some, one_mul, lookup, CellBox.localRow]
  congr 1 <;> funext e k <;> rw [h] <;>
    simp only [GridBoxes.lane,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]

omit [Fintype P] in
private theorem siteList_prod {Y : Type*} [CommMonoid Y] (f : {i : N.Site // cell i = v} → Y) :
    ((siteList N cell v siteID).map f).prod = ∏ i, f i := by
  let order := (Function.Embedding.subtype (fun i => cell i = v)).trans siteID
  let := LinearOrder.lift' order order.injective
  let e := (Fintype.orderIsoFinOfCardEq {i : N.Site // cell i = v} rfl).toEquiv
  change ((List.ofFn e).map f).prod = _
  rw [List.map_ofFn,List.prod_ofFn]
  exact e.prod_comp f

/-- Every fine site is visited once in the ordinary field product of an immutable copy. -/
theorem scalarFactors_product (T : N.Tables F) (bank : ℕ → Bool) (off copy : ℕ)
    (g : Fin (guessedSize N cell v) → Bool) (x : Fin (suppliedSize N cell v) → Bool)
    (h : ∀ i : Fin (stride N cell v), bank (off+i.val) = copyBits N cell v g x i)
    (values : ℕ → F) (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    ((scalarFactors N cell v siteID edgeID portID T).map (fun f =>
      (f.observe bank off copy).elim 0 (fieldEntry values))).prod =
      CellAddresses.factor N cell v edgeID portID T g x := by
  rw [scalarFactors,List.map_map,siteList_prod]
  exact Finset.prod_congr rfl fun z _ => read_scalarFactor N cell v edgeID portID T z bank off copy g x h values lookup

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteBottomGridModel.lean
section

/-! # Concrete finite-field bottom cells model the grouped physical grid

The initial immutable scalar directory represents the contraction of the
actual fine tables, including every original hidden wire and every field
element. Copies use independent hidden wire choices. Channel padding and
the selected external group lanes are taken from the public wide network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped BigOperators Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "grid" => Network.uniformGrid (Network.cellNetwork N cell position) src dst H
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v
local notation "slab₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fs" => scalarFactors N cell v siteID edgeID portID
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- The actual immutable bottom site with one scalar gadget factor per fine
site, followed by its fine ties and both physical padding checks. -/
noncomputable def finiteBorn (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    Site :=
  BottomRepeat.bornWith G channelID groupID v copies capFine (slab₀ capFine fit).stride (fs T ++ W capFine)

local notation "birth" => finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v

omit [Fintype P] in
private theorem slice_words (copies : ℕ) (z : Incident (BottomRepeat.wide G copies) v → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) v, Fin (copies*width p.val) → Bool) (i : Fin copies) :
    slice₀ copies (inputWords (BottomRepeat.wide G copies) channelID groupID v z x) i =
      inputWords G channelID groupID v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k))) := by
  funext k
  obtain ⟨u,rfl⟩ := (sourceOrder G channelID groupID v).surjective k
  rcases u with ⟨e,k⟩ | ⟨p,k⟩ <;>
    simp only [scalarSlice,Equiv.symm_apply_apply,BottomRepeat.repeatInput,inputWords_wire,inputWords_port]

/-- The true repeated packed grid table, with the copies sharing each
physical incidence word and the original fine bits occupying their named group slots. -/
noncomputable abbrev repeatedTable (T : N.Tables F) (copies : ℕ) : (BottomRepeat.wide G copies).Tables F :=
  ((grid).repeatGrid copies).externalTables _ (Network.repeatLane width lane copies) owner
    (fun p => aligned p.2) ((grid).repeatTables copies (pack.tables (N.cellTables cell position T)))

local notation "table₀" => repeatedTable N cell position pack width owner lane aligned

/-- A field dictionary can contain other gadget values as long as its
allocated fine scalar codes denote the original elements. -/
theorem finiteBorn_models_of_dictionary (T : N.Tables F) (copies capFine : ℕ)
    (fit : GridBoxes.stride N cell v ≤ capFine) (values : ℕ → F)
    (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    (birth T copies capFine fit).Models (BottomRepeat.wide G copies) channelID groupID v rfl
      (fieldWeight values) (table₀ T copies) := by
  intro z x
  let input := inputWords (BottomRepeat.wide G copies) channelID groupID v z x
  let t (i : Fin copies) := (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T))
    v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k)))
  let s := slab₀ capFine fit
  let u := fine₀ copies input
  let b (g : Fin copies → Fin (guessedSize N cell v) → Bool) := bits
    (scalarWork N cell position pack width owner lane aligned edgeID portID channelID groupID v copies capFine fit input g) input
  have hw : fieldWeight values = fun os => (os.map (fieldEntry values)).prod := funext (fieldWeight_eq_prod values)
  have hs := scalarBox_value N cell position pack width owner lane aligned edgeID portID channelID groupID v
    copies capFine fit (fs T) (fieldEntry values) (by simp [fieldEntry]) input
  have factor_eq (g : Fin copies → Fin (guessedSize N cell v) → Bool) (i : Fin copies) :
      BottomRepeat.boxProduct (fieldEntry values) (fs T) (b g) s.stride i.val =
        factor N cell v edgeID portID T (g i) (u i) :=
    scalarFactors_product N cell v siteID edgeID portID T (b g) (i.val*s.stride) i.val (g i) (u i)
      (scalarWork_fine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies capFine fit input g i)
      values lookup
  have hc (i : Fin copies) : (if pad (slice₀ copies input i) then
      ∑ g, factor N cell v edgeID portID T g (u i) else 0) = t i := by
    change (if pad (slice₀ copies input i) then ∑ g, factor N cell v edgeID portID T g
      (fun k => slice₀ copies input i (fineIndex k)) else 0) = t i
    simp only [input,slice_words,t]
    exact oneCopy_entry N cell position pack width owner lane aligned edgeID portID channelID groupID v T _ _
  change (birth T copies capFine fit).value (fieldWeight values) input = _
  rw [hw]
  refine hs.trans (Eq.trans ?_ (repeated_entry N cell position pack width owner lane aligned v copies T z x))
  change (if ∀ i, pad (slice₀ copies input i) then
    ∑ g, ∏ c : Fin copies, BottomRepeat.boxProduct (fieldEntry values) (fs T) (b g) s.stride c.val else 0) = ∏ i, t i
  simp only [factor_eq]
  by_cases hp : ∀ i, pad (slice₀ copies input i)
  · rw [ite_eq_left hp,← Fintype.prod_sum (fun (i : Fin copies) g => factor N cell v edgeID portID T g (u i))]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (hp i)).symm.trans (hc i)
  · rw [ite_eq_right hp]
    obtain ⟨i,hi⟩ := not_forall.mp hp
    exact (Finset.prod_eq_zero (Finset.mem_univ i) ((hc i).symm.trans (ite_eq_right hi))).symm

/-- Every concrete finite-field bottom site realizes its actual grid table
under the canonical finite scalar dictionary. -/
theorem finiteBorn_models (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    (birth T copies capFine fit).Models (BottomRepeat.wide G copies) channelID groupID v rfl
      (fieldWeight (scalarValue F)) (table₀ T copies) :=
  finiteBorn_models_of_dictionary N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
    v T copies capFine fit (scalarValue F) scalarValue_code

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteBottomGridLocality.lean
section

/-! # Physical locality and size of the original finite-field boxes

Each fine site is stored once in its immutable box. Its relative lanes fit
the allocated fine slab, its rows lie in the finite scalar alphabet, and its
copied observations depend only on its own site's bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped BigOperators Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner

omit [Fintype C] [Field F] in
/-- Every retained fine site contributes exactly one stored scalar factor,
independently of the number of copies in the public bundle. -/
theorem scalarFactors_length (T : N.Tables F) :
    (scalarFactors N cell v siteID edgeID portID T).length = Fintype.card {z : N.Site // cell z = v} := by
  simp [scalarFactors]

omit [Fintype C] [Field F] in
/-- A fine site of degree at most three stores at most three physical lane
addresses and eight genuine scalar codes, each inside the field alphabet. -/
theorem scalarFactor_size (T : N.Tables F) (z : {i : N.Site // cell i = v})
    (h : Fintype.card (FieldDirectory.Lane N z.val) ≤ 3) :
    (scalarAddresses N cell v edgeID portID z).length ≤ 3 ∧
      (FieldDirectory.rowIds N T z.val).length ≤ 8 ∧
      ∀ j ∈ FieldDirectory.rowIds N T z.val, j < Fintype.card F := by
  refine ⟨by simpa [scalarAddresses] using h,(FieldDirectory.literal_size N T z.val h).2,?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj
  exact (Fintype.equivFin F (FieldDirectory.row N T z.val k.val)).isLt

omit [Fintype C] [Field F] in
/-- Each scalar gadget reads only an allocated lane of its own fine site. -/
theorem scalarFactors_within (T : N.Tables F) (stride : ℕ) (h : GridBoxes.stride N cell v ≤ stride) :
    ∀ f ∈ scalarFactors N cell v siteID edgeID portID T, BottomRepeat.FactorWithin stride f := by
  intro f hf
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hf
  intro k hk
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
  exact (GridBoxes.lane N cell v edgeID portID z ((Fintype.equivFin _).symm i)).isLt.trans_le h

omit [Field F] in
/-- The initial concrete finite-field site is local for every copy count and
every fine capacity fitting the original hidden and supplied wires. -/
theorem finiteBorn_local (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    (finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      T copies capFine fit).Local := by
  apply BottomRepeat.bornWith_local
  · exact le_rfl
  · rw [List.forall_mem_append]
    exact ⟨scalarFactors_within N cell siteID edgeID portID v T _ (fit.trans (Nat.le_add_right _ _)),
      wiring_within N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine fit⟩

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteBottomPaidDictionary.lean
section

/-! # One field dictionary for original and paid factors in a physical history

Fine rows and paid factors use their true field-element codes. Equal
scalars share one tally position. The one dictionary used by the finite
field processor realizes the initial programs and all later paid births.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing Shortening Inherited BottomGridBank
open scoped Classical

variable (F : Type*) [Field F] [Fintype F] {E : Type*}

/-- The real finite tally slot for a paid identity entry. Equal field values
use the same position throughout the history. -/
noncomputable def scalarPaidCode (paid : E → F) (t : E) : ℕ := (Fintype.equivFin F (paid t)).val

/-- The finite scanner's dictionary returns the true paid value. -/
theorem scalarPaidCode_value (paid : E → F) (t : E) : scalarValue F (scalarPaidCode F paid t) = paid t :=
  scalarValue_code (paid t)

omit [Field F] in
/-- Every paid table row lies inside the actual field processor's report vector. -/
theorem scalarPaidCode_lt (paid : E → F) (t : E) : scalarPaidCode F paid t < Fintype.card F :=
  (Fintype.equivFin F (paid t)).isLt

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa)
variable (T : N.Tables F) (copies capFine : ℕ) (fit : ∀ v, GridBoxes.stride N cell v ≤ capFine)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "birth" => finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID

/-- The genuine bottom pack at the input of a normalized history. -/
noncomputable abbrev bottomPack : Pack D A (fun a => copies*width a) F :=
  ⟨BottomRepeat.wide G copies,repeatedTable N cell position pack width owner lane aligned T copies⟩

/-- The private lineages begin at the actual sparse field directories and
carry their concrete incidence sizes. -/
noncomputable def bottomPrograms : Site.Programs (BottomRepeat.wide G copies) :=
  fun v => Site.Lineage.start (birth v T copies capFine (fit v)) rfl

/-- Every bottom lineage satisfies the joint field invariant used by the
stage installation theorem, with all original and paid codes realized. -/
theorem bottomPrograms_models :
    Site.Programs.FieldModels (bottomPack F N cell position pack width owner lane aligned T copies)
      channelID groupID (bottomPrograms F N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID T copies capFine fit) (scalarValue F) := fun v =>
  ⟨finiteBorn_local N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v T copies capFine (fit v),
    finiteBorn_models N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v T copies capFine (fit v)⟩

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCompleteInnerHistory.lean
section

/-! # All crossing cables in a named program's attained physical histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Adaptive
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ}

namespace SourcePath

variable [Fintype P] {p : SourcePath b e h H ν} {last high : ℕ}
    {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type*}
    {keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes)

local notation "A" => NamedState.Admissible (p.NamedGood last high V E w cap keep)

/-- On every selected inner histogram, the original site's complete charge mask survives
the prescribed per-child motions, interval replacement, and all dense directory saves. -/
theorem NamedRun.terminal_coversCrossings (flat : Fin (k^b) → A 0)
    (base : ∀ i, (flat i).val.placed.CoversCrossings) (q : r.program.Hist flat) :
    (r.program.terminal flat q).CoversCrossings := by
  let F := r.program
  let ok := fun z : A 0 => z.val.placed.CoversCrossings
  have cover (j : ℕ) (z : (F.system.layer j).Name) (hz : F.system.fromInputs ok j z) :
      ((F.system.layer j).state z).val.placed.CoversCrossings := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      let i : Fin b := ⟨j,z.2.1.down⟩
      let c := fun a => (F.system.layer j).state (z.1 a)
      change (F.advance i c z.2.2).val.placed.CoversCrossings
      rw [r.stored i c z.2.2]
      exact ((p.pattern i).receiptAt_coversCrossings (r.installed i c).receipt
        (fun a => ih (z.1 a) (hz a)) z.2.2).dense _
  exact cover b _ (F.system.fromInputs_histories ok b le_rfl _ (allLeaves_of_flat ok b flat base) q)

end SourcePath

namespace SiteSchedule

variable [Fintype P] {S : SiteSchedule e} {d : ℕ} {A : ℕ → Type*} {view : S.GeometricView d P bits A}
    {F : S.EnrichedProgram d view} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : EnrichedExecution F input route)

/-- On a complete physical terminal, the public rounding mask is exactly the test
that its endpoints land in different cells after the selected motion. -/
theorem EnrichedExecution.active_iff_crossing (q : F.Hist run.flat)
    (complete : (F.terminal run.flat q).CoversCrossings) (c : (F.terminal run.flat q).pack.layout.Edge) :
    let p := F.terminal run.flat q
    let s := (run.output.out q).routes
    s.active c ↔ reduceMove (d+1) (s.origin (p.pack.layout.src c)) ≠
      reduceMove (d+1) (s.origin (p.pack.layout.dst c)) := by
  let p := F.terminal run.flat q
  dsimp only
  rw [run.output.charges q c,run.output.origins,run.output.origins]
  refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
  have hs : p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) := by
    intro h
    exact hc (congrArg (fun x => productAddress (d+1)
      (productMotion (d+2) (Equiv.refl _) (fun i => S.clears (run.selected q i))
        (levelCast (S.finish_level d) x))) h)
  exact (p.active_iff c).mpr ⟨complete c hs,hs⟩

end SiteSchedule
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end
