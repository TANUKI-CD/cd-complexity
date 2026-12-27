-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.PackedFrozenOldPorts
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.ShortenPublicEndpointDense
import OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary

-- OAI/Computability/BorderVNP/PackedBankPublicReplay.lean
section

/-! # Public word bounds on the original normalized private programs

The public count at a site includes its record fields, guards and one name per
opaque box. Its private tables may be arbitrarily larger. The true program
and the numerical bank records follow the same histogram and the same two
cable orderings. The public record cap bounds the words printed in each tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening CellSparse
open scoped Classical

/-- Exact public count and expanded work of a family of physical site programs. -/
abbrev Site.Programs.bankFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) : Epoch.Round.RecordData N := Subdivision.publicProgramData pr

/-- In descriptor mode only the public prior of each site enters the box charge. -/
theorem publicRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (hold : ∀ v, (pr v).program.publicNodes ≤ data.prior v)
    (test : N.Site → Prop) :
    localRecords N false pr.bankFields.prior pr.bankFields.payload test ≤ localRecords N false data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : test v
  · simp only [hv,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,Site.Programs.bankFields,
      Subdivision.publicProgramData]
    exact Nat.add_le_add_right (hold v) 1
  · simp [hv]

/-- All public row words in a tested region fit the same descriptor-mode local record count.
The payload function can be arbitrary in this mode. -/
theorem publicWords_le_localRecords {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (programs : N.Site → Site) (prior payload : N.Site → ℕ) (hold : ∀ v, (programs v).publicNodes ≤ prior v)
    (test : N.Site → Prop) :
    testedWidth (fun v => (Packet.fieldList Packet.record (programs v).rows).length) test ≤
      localRecords N false prior payload test := by
  have box : testedWidth (fun v => (Packet.fieldList Packet.record (programs v).rows).length) test ≤
      testedWidth (fun v => boxCost false (prior v) (payload v)) test := by
    unfold testedWidth
    apply Finset.sum_le_sum
    intro v _
    by_cases h : test v
    · simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false]
      exact ((programs v).packetRows_le_publicNodes.trans (hold v)).trans (Nat.le_add_right ..)
    · simp [h]
  unfold localRecords
  omega

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round CellSparse
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

namespace Stage

/-- Every selected private program's public fields fit its own computed prior allowance. -/
theorem privatePrograms_public_le (hold : ∀ j v, (old j v).program.publicNodes ≤ (data j).prior v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.publicNodes ≤ (s.bankRecordData e q data).prior v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_public_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (data u.1).prior u.2) (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm)
    (fun u => hold u.1 u.2) (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts
      oldID (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h

/-- Expanded work and visits fit the separate payload allowance. No private factor
body is added to the public allowance in this estimate. -/
theorem privatePrograms_expanded_le (hold : ∀ j v, (old j v).program.expandedLoad ≤ (data j).payload v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.expandedLoad ≤ (s.bankRecordData e q data).payload v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (previous u).staticNodes) (fun u => (data u.1).payload u.2)
    (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm) (fun u => ⟨le_rfl,hold u.1 u.2⟩)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts oldID
      (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h.2

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [Field K] [NeZero D] in
set_option maxHeartbeats 1800000 in
private theorem nested_bankRelation (R : Site → ℕ → ℕ → Prop) (n : ℕ) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, R (pr i v).program ((data i).prior v) ((data i).payload v)) :
    ∀ v, let fields := parallelLeafData view n flat data
         let programs := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
         R (programs v).program (fields.prior v) (fields.payload v) := by
  induction n with
  | zero =>
    intro v fields programs
    exact base 0 v
  | succ n ih =>
    rintro ⟨j,v⟩
    exact ih (fun x => flat (copyIndex k n (j,x))) (fun x => data (copyIndex k n (j,x)))
      (fun x => pr (copyIndex k n (j,x))) (fun x => base _) v

/-- Actual retained and freshly installed public words are dominated pointwise by the
public-only prior field on the original selected normalized histogram. -/
theorem replayPrivatePrograms_public_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.publicNodes ≤ (data i).prior v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.publicNodes ≤ fields.prior v := by
  let R := fun (_ : ℕ) (s : Site) (p _ : ℕ) => s.publicNodes ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_public_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

/-- The separate expanded field bounds the very same selected private programs. -/
theorem replayPrivatePrograms_expanded_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.expandedLoad ≤ (data i).payload v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.expandedLoad ≤ fields.payload v := by
  let R := fun (_ : ℕ) (s : Site) (_ p : ℕ) => s.expandedLoad ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_expanded_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

/-- The full routed descriptor cap on the flattened true site programs, including their
published guards and cable-end records, is suitable as the input to the next epoch. -/
theorem flatPrivatePrograms_publicRecords {dst : ℕ} {L W X : ℝ} {H : ℕ} (C : Fin rounds → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (T : ℕ) (hT : 0 < T)
    (flat : Fin (k^rounds) → A 0) (data : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.publicNodes ≤ (data i).prior v)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (data i) false T) (q : F.Hist flat)
    (out : SiteOutput (F.terminal flat q) dst L W X H) (tile) :
    let N := (flattenPack rounds (F.terminal flat q).pack).layout
    let current := F.flatPrivatePrograms store rows number flat pr q
    1+localRecords N false current.bankFields.prior current.bankFields.payload
      (fun v => reduceMove dst (out.routes.flatten.origin v) = tile) ≤ (1+H)*(1+∑ i, loadMultiplier e*C i*k)^rounds*T := by
  let current := F.flatPrivatePrograms store rows number flat pr q
  let p := F.terminal flat q
  let N := (flattenPack rounds p.pack).layout
  let fields := F.replayBankRecords store rounds le_rfl flat data q
  let test (v : N.Site) := reduceMove dst (out.routes.flatten.origin v) = tile
  have fit : ∀ v, (current v).program.publicNodes ≤ fields.prior v :=
    F.replayPrivatePrograms_public_le store rows number rounds le_rfl flat data pr base q
  let flatFields : RecordData N := ⟨fields.prior,fields.payload⟩
  have pub := publicRecords_le N current flatFields fit test
  have history := F.replayBankRecords_bound store C cert false T hT rounds le_rfl flat data old q
  have rounded := flat_output_record_bound p out fields false (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hT) history tile
  exact (Nat.add_le_add_left pub 1).trans (rounded.trans_eq (by ring))

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankProgramCapacity.lean
section

/-! # Descriptor and expanded capacity of the same genuine site program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Public words and separately charged expanded work fit the corresponding record fields
on every tested region, in either mode. -/
theorem bankRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (ex : Bool)
    (hold : ∀ v, (pr v).program.publicNodes ≤ data.prior v ∧ (pr v).program.expandedLoad ≤ data.payload v)
    (test : N.Site → Prop) :
    localRecords N ex pr.bankFields.prior pr.bankFields.payload test ≤ localRecords N ex data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · have hv := hold v
    cases ex <;> simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,
      Site.Programs.bankFields,Subdivision.publicProgramData] <;> omega
  · simp [h]

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- The same flattened private program satisfies the descriptor and expanded budgets
on its genuine final route, from its public fields and its separate expanded load. -/
theorem flatPrivatePrograms_bankRecords {dst : ℕ} {L W X : ℝ} {H : ℕ} (C : Fin rounds → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (flat : Fin (k^rounds) → A 0) (data : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.publicNodes ≤ (data i).prior v ∧ (pr i v).program.expandedLoad ≤ (data i).payload v)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (data i) ex T) (q : F.Hist flat)
    (out : SiteOutput (F.terminal flat q) dst L W X H) (tile) :
    let N := (flattenPack rounds (F.terminal flat q).pack).layout
    let current := F.flatPrivatePrograms store rows number flat pr q
    1+localRecords N ex current.bankFields.prior current.bankFields.payload
      (fun v => reduceMove dst (out.routes.flatten.origin v) = tile) ≤ (1+H)*(1+∑ i, loadMultiplier e*C i*k)^rounds*T := by
  let current := F.flatPrivatePrograms store rows number flat pr q
  let p := F.terminal flat q
  let N := (flattenPack rounds p.pack).layout
  let fields := F.replayBankRecords store rounds le_rfl flat data q
  let test (v : N.Site) := reduceMove dst (out.routes.flatten.origin v) = tile
  have fit : ∀ v, (current v).program.publicNodes ≤ fields.prior v :=
    F.replayPrivatePrograms_public_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).1) q
  have expanded : ∀ v, (current v).program.expandedLoad ≤ fields.payload v :=
    F.replayPrivatePrograms_expanded_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).2) q
  let flatFields : RecordData N := ⟨fields.prior,fields.payload⟩
  have pub := bankRecords_le N current flatFields ex (fun v => ⟨fit v,expanded v⟩) test
  have history := F.replayBankRecords_bound store C cert ex T hT rounds le_rfl flat data old q
  have rounded := flat_output_record_bound p out fields ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hT) history tile
  exact (Nat.add_le_add_left pub 1).trans (rounded.trans_eq (by ring))


end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkPublicCap.lean
section

/-! # Word room from the public descriptors and separately charged private work -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round Cover CellAddresses
open private localRecords_mono from OAI.Computability.BorderVNP.ShortenEpochSampleMean
open scoped Classical

variable {D : ℕ} {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {K : Type*} {lev : ℕ}
variable (p : PlacedPack D P bits K I lev) (program : Site.Programs p.pack.layout)

/-- The programmed site's numeric extent is bounded using only its public
descriptor prior, its separately charged expanded work, and the physical
incident words. The opaque body syntax is not used in this estimate. -/
theorem size_lt_of_bankWithin {B w : ℕ} (cap : RecordsWithin p program.bankFields true B)
    (word : 2*B < 2^w) (v : p.pack.layout.Site) : (program v).program.size < 2^w := by
  let data := program.bankFields
  let one := localRecords p.pack.layout true data.prior data.payload (fun u => u=v)
  have hw : (program v).program.work ≤ one := by
    apply (Nat.le_add_right _ _ : (program v).program.work ≤ (program v).program.expandedLoad).trans
    change data.payload v ≤ one
    simp [one,localRecords,testedWidth,boxCost,recordCost]
    omega
  have hi : (program v).program.incoming ≤ one := (program v).size.le.trans
    (wireCapacity_le p.pack.layout id v data.prior data.payload)
  have hb : one ≤ B := (localRecords_mono p.pack.layout true data.prior data.payload
    (fun u hu => congrArg (fun z => productAddress lev (p.site z)) (show u=v from hu))).trans
    ((Nat.le_add_left _ 1).trans (cap _))
  exact (Nat.add_le_add (hw.trans hb) (hi.trans hb)).trans_lt ((two_mul B).symm.trans_lt word)

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Shortening Packing Packing.Inherited InheritedBank
open scoped Classical

variable {D m k d lev : ℕ} [NeZero D] {K P I Bin : Type} [Field K] [Fintype P] [Fintype I] [Fintype Bin]
variable {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin lev child)
variable (e : PaidIdentity K D m) (q : s.Index e) (old : ∀ i, Site.Programs (child i).pack.layout)
variable {V E np : ℕ} (site : (s.result e q).pack.layout.Site ↪ Fin V) (edge : (s.result e q).pack.layout.Edge ↪ Fin E)
variable (port : Fin k × P ↪ Fin np) (seeds : ((I → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
variable (data : ∀ i, RecordData (child i).pack.layout)

/-- The true installed lineage at the selected output obeys its bank field
budget in both modes, before the destination's dense cable reindexing. -/
theorem privatePrograms_bankWithin {C T : ℕ} (cert : s.RecordFactor e C) (ex : Bool) (hT : 0<T)
    (cap : ∀ i, RecordsWithin (child i) (data i) ex T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v) :
    RecordsWithin (s.result e q) (s.privatePrograms e q old site edge port seeds position).bankFields ex
      (loadMultiplier e*C*k*T) := by
  intro t
  have bounded := s.bankRecordData_within e q data cert ex T hT cap t
  have small := bankRecords_le (s.result e q).pack.layout (s.privatePrograms e q old site edge port seeds position)
    (s.bankRecordData e q data) ex (fun v =>
      ⟨s.privatePrograms_public_le e q old data site edge port seeds position (fun i u => (charge i u).1) v,
       s.privatePrograms_expanded_le e q old data site edge port seeds position (fun i u => (charge i u).2) v⟩)
    (fun v => productAddress lev ((s.result e q).site v) = t)
  exact (Nat.add_le_add_left small 1).trans bounded

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankWeightedHistory.lean
section

/-! # Transporting a site's storage cost through an enriched outer history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Epoch.Round

/-- The chosen storage cost and the separate expanded work at each physical site. -/
def Site.Programs.weightedFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) (weight : Site → ℕ) : RecordData N :=
  ⟨fun v => weight (pr v).program,fun v => (pr v).program.expandedLoad⟩

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2300000
set_option maxRecDepth 3000

universe u

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : SiteSchedule e} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (weight : Site → ℕ) (F : ℕ) (ex : Bool)

local notation3 "Fields" => fun {Q : Type} [Fintype Q] {bw : Q → ℕ} {N : Network D Q bw} (pr : Site.Programs N) =>
  pr.weightedFields weight

/-- A capacity certificate on the exact installed program of one outer epoch. -/
abbrev StepCapacity : Prop := ∀ n hn (c : Fin (fan S) → Admissible good n) (old : ∀ j, Site.Programs (c j).val.pack.layout) B,
  (∀ j, SiteCap (c j).val.route (Fields (old j)) ex B) → ∀ q,
  SiteCap ((M n hn).term c q).val.route (Fields ((M n hn).privatePrograms (rows n hn) c old number q)) ex (F*B)

private theorem step_capacity (cert : M.StepCapacity rows number weight F ex) {n : ℕ} (hn : n<T)
    (c : Fin (fan S) → Admissible good n) (old : ∀ j, Site.Programs (c j).val.pack.layout) (B : ℕ)
    (hchild : ∀ j, SiteCap (c j).val.route (Fields (old j)) ex B) (q : (M.epoch n c).Index) :
    SiteCap ((M.epoch n c).term q).val.route (Fields (M.stepPrivatePrograms rows number hn c old q)) ex (F*B) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z = y) (f : family y)
      (h : ∀ j : y.Index, SiteCap (y.term j).val.route (Fields (f j)) ex (F*B)) :
      ∀ j : z.Index, SiteCap (z.term j).val.route (Fields ((Eq.mpr (congrArg family he) f) j)) ex (F*B) := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number) (cert n hn c old B hchild) q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- The routed tile cap follows the same outer histogram ordinals as the actual
site programs, with one factor per completed epoch. -/
theorem historyPrivatePrograms_weightedCap (cert : M.StepCapacity rows number weight F ex) (B : ℕ)
    (hbase : SiteCap bottom.val.route (Fields base) ex B) (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index) :
    SiteCap ((packHistory bottom M.epoch n).term q).val.route
      (Fields (M.historyPrivatePrograms rows number bottom base n hn q)) ex (F^n*B) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact hbase
  | succ n ih =>
    let child := fun j => (packHistory bottom M.epoch n).term (q.1 j)
    let pr := fun j => M.historyPrivatePrograms rows number bottom base n (Nat.le_of_succ_le hn) (q.1 j)
    rw [pow_succ',Nat.mul_assoc]
    exact M.step_capacity rows number weight F ex cert (Nat.lt_of_succ_le hn) child pr (F^n*B)
      (fun j => ih (Nat.le_of_succ_le hn) (q.1 j)) q.2

/-- Flattening the terminal ports preserves the storage cost on the exact returned site programs. -/
theorem terminalPrivatePrograms_weightedCap (cert : M.StepCapacity rows number weight F ex) (B : ℕ)
    (hbase : SiteCap bottom.val.route (Fields base) ex B) (q : (packHistory bottom M.epoch T).Index) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let pr := M.terminalPrivatePrograms rows number bottom base q
    SiteCap state.route.flatten (Fields pr) ex (F^T*B) := by
  intro state pr tile
  let fields := Fields (M.historyPrivatePrograms rows number bottom base T le_rfl q)
  have flat := SiteRoutes.flatten_records (k := fan S) (b := T) state.pack ex fields.prior fields.payload
    (fun v => reduceMove (depth S start T) (state.route.origin v) = tile)
  exact (congrArg (1+·) flat).le.trans (M.historyPrivatePrograms_weightedCap rows number weight F ex bottom base cert B hbase T le_rfl q tile)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInnerPublicCaps.lean
section

/-! # Actual private programs and both tile budgets at each selected inner stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 1500000

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Both numerical caps hold for the actual stored programs at each inner depth
and on the original selected summand. -/
theorem replayPrivatePrograms_bankWithin (C : Fin b → ℕ) (cert : ∀ i c, (F.stage i c).RecordFactor e (C i))
    (ex : Bool) (T : ℕ) (hT : 0<T) (n : ℕ) (hn : n≤b) (flat : Fin (k^n) → A 0)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (pr i).bankFields ex T) (q : F.FlatHist n hn flat) :
    let nested := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) nested q
    RecordsWithin (F.flatPack n hn flat q) current.bankFields ex ((1+∑ i, loadMultiplier e*C i*k)^n*T) := by
  intro nested current tile
  let data := fun i => (pr i).bankFields
  let saved := F.flatPack n hn flat q
  let fields := F.replayBankRecords store n hn flat data q
  have pub := F.replayPrivatePrograms_public_le store rows number n hn flat data pr (fun _ _ => le_rfl) q
  have pay := F.replayPrivatePrograms_expanded_le store rows number n hn flat data pr (fun _ _ => le_rfl) q
  have loaded := bankRecords_le saved.pack.layout current fields ex (fun v => ⟨pub v,pay v⟩)
    (fun v => Epoch.productTileName (depth n) (saved.site v) = tile)
  exact (Nat.add_le_add_left loaded 1).trans (F.replayBankRecords_bound store C cert ex T hT n hn flat data old q tile)

end PackedHistoryCircuit.Normalized.Program

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
  InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000

universe u

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : SiteSchedule e} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ i, Fintype (V i)] {w : ℕ → ℕ} (E : Epoch.{u} deep ht good V w)
    (rows : E.F.SiteRows) (number : e.Entry → ℕ) (c : Fin (fan S) → Admissible good t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- Actual private banks on an inner subhistory whose leaf occurrences are the
given original subdivided inputs of the outer epoch. -/
noncomputable def partialPrivatePrograms (n : ℕ) (hn : n≤S.rounds) (pick : Fin (S.fanIn^n) → Fin (fan S))
    (q : E.F.FlatHist n hn ((E.run c).flat ∘ pick)) :
    Site.Programs (E.F.flatPack n hn ((E.run c).flat ∘ pick) q).pack.layout :=
  let flat := (E.run c).flat ∘ pick
  let leaf := fun i => E.installedPrivatePrograms rows c old (pick i)
  let nested := nestedPrivatePrograms (fun x => (E.view 0 x).pack) n flat leaf
  E.F.replayPrivatePrograms E.saveNames rows number n hn (leavesEquiv S.fanIn _ n flat) nested q

/-- The attained intermediate programs fit the original child tile cap, times
the actual initial subdivision and one fixed bank factor per selected inner stage. -/
theorem partialPrivatePrograms_bankWithin (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (old i).bankFields ex B)
    (n : ℕ) (hn : n≤S.rounds) (pick : Fin (S.fanIn^n) → Fin (fan S)) (q : E.F.FlatHist n hn ((E.run c).flat ∘ pick)) :
    RecordsWithin (E.F.flatPack n hn ((E.run c).flat ∘ pick) q) (E.partialPrivatePrograms rows number c old n hn pick q).bankFields ex
      ((1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n*
        (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B)) := by
  have fanPos : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0<1) _).trans_le (cap ⟨0,fanPos⟩ 1)
  exact E.F.replayPrivatePrograms_bankWithin E.saveNames rows number (fun i => (S.source.pattern i).record) E.records
    ex _ (by positivity) n hn ((E.run c).flat ∘ pick) (fun i => E.installedPrivatePrograms rows c old (pick i))
    (fun i => E.installedPrivatePrograms_bank_within rows c old ex B cap (pick i)) q

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPublicHistory.lean
section

/-! # Public descriptor capacity through the actual enriched outer history

The genuine subdivided site programs pay for their newly installed ties and
relay rows. The normalized replay then follows the machine's original branch
ordinals, its chosen cable sorts, and its final routing. Only public fields,
guards, and references enter the resulting routed descriptor cap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
open private cap_reindex from OAI.Computability.BorderVNP.CellPrivateProcedure
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- The actual enriched terminal programs are bounded from their original child programs
in descriptor mode, including subdivision, both cable orders, and the final route. -/
theorem privatePrograms_bankCap (ex : Bool) (B : ℕ) (hchild : ∀ j, SiteCap (c j).val.route (old j).bankFields ex B)
    (q : E.F.Hist (E.run c).flat) :
    SiteCap (E.term c q).val.route (E.privatePrograms rows c old number q).bankFields ex (S.publicProgramFactor*B) := by
  let run := E.run c
  let leaf := E.installedPrivatePrograms rows c old
  let data := fun i => (leaf i).bankFields
  let init := 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B
  have hfan : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0 < 1) _).trans_le (hchild ⟨0,hfan⟩ 1)
  have start := E.installedPrivatePrograms_bank_within rows c old ex B hchild
  have raw := E.F.flatPrivatePrograms_bankRecords E.saveNames rows number (fun i => (S.source.pattern i).record)
    E.records ex init (by dsimp [init]; positivity) run.flat data leaf (fun _ _ => ⟨le_rfl,le_rfl⟩) start q (run.output.out q)
  let pr := E.privatePrograms rows c old number q
  let fields : RecordData (E.term c q).val.pack.layout := pr.bankFields
  let tested (f : Fintype (Port (fan S) P (t+1))) := @SiteCap D K _ _ f _ _ _ _ (E.term c q).val.pack
    (E.term c q).val.route fields ex (S.publicProgramFactor*B)
  apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := fan S) (b := t+1))
    (instFintypeProd (Fin (fan S)) (Port (fan S) P t)))).mpr
  apply (cap_reindex (run.output.out q).routes.flatten (levels S deep ht).2.1 _ ex _).mpr
  intro tile
  exact (raw tile).trans_eq (by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; dsimp only [init]; ring)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

private theorem stepCapacity (ex : Bool) : M.StepCapacity rows number Site.publicNodes S.publicProgramFactor ex :=
  fun n hn c old B cap => (M n hn).privatePrograms_bankCap (rows n hn) number c old ex B cap

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Both the descriptor and expanded modes have a fixed per-epoch multiplier
on the attained program, starting from its actual bottom public fields and work. -/
theorem historyPrivatePrograms_bankCap (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields ex B)
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    SiteCap ((packHistory bottom M.epoch n).term q).val.route
      (M.historyPrivatePrograms rows number bottom base n hn q).bankFields ex (S.publicProgramFactor^n*B) :=
  M.historyPrivatePrograms_weightedCap rows number Site.publicNodes S.publicProgramFactor ex bottom base
    (M.stepCapacity rows number ex) B hbase n hn q

/-- Descriptor-mode cap on each actual selected outer program. Its prior counts the
public row words, guard words, and references printed by that program. -/
theorem historyPrivatePrograms_publicCap (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields false B)
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    SiteCap ((packHistory bottom M.epoch n).term q).val.route
      (M.historyPrivatePrograms rows number bottom base n hn q).bankFields false (S.publicProgramFactor^n*B) :=
  M.historyPrivatePrograms_bankCap rows number bottom base false B hbase n hn q

/-- Sum of the genuinely printed public row words in an actual routed tile of the
terminal history, with the same original profile ordinal and bottom public budget. -/
theorem historyPrivatePrograms_publicWords (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields false B)
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) (tile) :
    let state := ((packHistory bottom M.epoch n).term q).val
    let pr := M.historyPrivatePrograms rows number bottom base n hn q
    1+testedWidth (fun v => (CellSparse.Packet.fieldList CellSparse.Packet.record (pr v).program.rows).length)
      (fun v => reduceMove (depth S start n) (state.route.origin v) = tile) ≤ S.publicProgramFactor^n*B := by
  intro state pr
  have fields := publicWords_le_localRecords state.pack.layout (fun v => (pr v).program) pr.bankFields.prior
    pr.bankFields.payload (fun _ => le_rfl) (fun v => reduceMove (depth S start n) (state.route.origin v) = tile)
  exact (Nat.add_le_add_left fields 1).trans (M.historyPrivatePrograms_publicCap rows number bottom base B hbase n hn q tile)

/-- Both budgets survive the genuine final flattening from nested copy ports to
their row-major flat numbers, for the returned physical programs. -/
theorem terminalPrivatePrograms_bankCap (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields ex B)
    (q : (packHistory bottom M.epoch T).Index) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let pr := M.terminalPrivatePrograms rows number bottom base q
    SiteCap state.route.flatten pr.bankFields ex (S.publicProgramFactor^T*B) :=
  M.terminalPrivatePrograms_weightedCap rows number Site.publicNodes S.publicProgramFactor ex bottom base
    (M.stepCapacity rows number ex) B hbase q

/-- The final cell's exact public directory load is bounded for any injective
integer numbering of the actual rounded host tiles, including vacant cells. -/
theorem terminalPrivatePrograms_publicLoad (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields false B)
    (q : (packHistory bottom M.epoch T).Index) (code : (Cube D → Deck (depth S start T+1)) ↪ ℕ) (c : ℕ) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let N := (flattenPack T state.pack).layout
    let pr := M.terminalPrivatePrograms rows number bottom base q
    let tile := fun v => reduceMove (depth S start T) (state.route.origin v)
    1+FinalCell.publicLoad N (fun v => code (tile v)) (fun v => (pr v).program) c ≤ S.publicProgramFactor^T*B := by
  intro state N pr tile
  have bound := M.terminalPrivatePrograms_bankCap rows number bottom base false B hbase q
  by_cases h : ∃ t, code t = c
  · obtain ⟨t,rfl⟩ := h
    simp only [FinalCell.publicLoad,Function.Embedding.apply_eq_iff_eq]
    have zeroPayload : localRecords N false (fun v => (pr v).program.publicNodes) (fun _ => 0) (fun v => tile v = t) =
        localRecords N false pr.bankFields.prior pr.bankFields.payload (fun v => tile v = t) := rfl
    rw [zeroPayload]
    exact bound t
  · have empty (v : N.Site) : code (tile v) ≠ c := fun eq => h ⟨_,eq⟩
    have hz : FinalCell.publicLoad N (fun v => code (tile v)) (fun v => (pr v).program) c = 0 := by
      simp [FinalCell.publicLoad,localRecords,testedWidth,empty]
    rw [hz,Nat.add_zero]
    exact (Nat.le_add_right 1 _).trans (bound 1)

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankOuterInnerCaps.lean
section

/-! # A single tile budget for all attained inner nodes of the outer history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

namespace EnrichedOuter.Machine

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)
    (t : ℕ) (ht : t<T) (ord : Fin (fan S) → (packHistory bottom M.epoch t).Index)

local notation3 "children" => fun j => (packHistory bottom M.epoch t).term (ord j)
local notation3 "old" => fun j => M.historyPrivatePrograms rows number bottom base t ht.le (ord j)

/-- The complete outer horizon bounds every genuine stored node on any of its
intermediate histograms, including the original subdivisions at inner depth zero. -/
theorem partialPrivatePrograms_bankWithin_outer (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields ex B)
    (n : ℕ) (hn : n≤S.rounds) (pick : Fin (S.fanIn^n) → Fin (fan S))
    (q : (M t ht).F.FlatHist n hn (((M t ht).run children).flat ∘ pick)) :
    let E := M t ht
    let pr := E.partialPrivatePrograms (rows t ht) number children old n hn pick q
    RecordsWithin (E.F.flatPack n hn ((E.run children).flat ∘ pick) q) pr.bankFields ex (S.publicProgramFactor^T*B) := by
  intro E pr tile
  let childB := S.publicProgramFactor^t*B
  have caps (i : Fin (fan S)) : SiteCap (children i).val.route (old i).bankFields ex childB :=
    M.historyPrivatePrograms_bankCap rows number bottom base ex B hbase t ht.le (ord i)
  have actual := E.partialPrivatePrograms_bankWithin (rows t ht) number children old ex childB caps n hn pick q tile
  have pos : 0 < S.publicProgramFactor := by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; positivity
  apply (actual.trans (S.partialProgramFactor_le n hn childB)).trans
  change S.publicProgramFactor*(S.publicProgramFactor^t*B) ≤ S.publicProgramFactor^T*B
  rw [←Nat.mul_assoc,←pow_succ']
  exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right pos (Nat.succ_le_of_lt ht))

end EnrichedOuter.Machine
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankFullProgramFields.lean
section

/-! # Full stored program size on the original normalized history

The full prior charges each one-copy table and its resolved sweeps. Its tile
budget starts from the stored bottom programs and is independent of the smaller
budget for public row words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Full stored one-copy program and the separately charged expanded work at
each physical site. -/
def Site.Programs.fullFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) : Epoch.Round.RecordData N :=
  ⟨fun v => (pr v).program.staticNodes,fun v => (pr v).program.expandedLoad⟩

/-- Stored one-copy table and separately charged expanded work fit the corresponding record fields
on every tested region, in either mode. -/
theorem fullRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (ex : Bool)
    (hold : ∀ v, (pr v).program.staticNodes ≤ data.prior v ∧ (pr v).program.expandedLoad ≤ data.payload v)
    (test : N.Site → Prop) :
    localRecords N ex pr.fullFields.prior pr.fullFields.payload test ≤ localRecords N ex data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · have hv := hold v
    cases ex <;> simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,
      Site.Programs.fullFields] <;> omega
  · simp [h]

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

/-- All stored factor rows, emitted guard records and one-copy sweep entries of
an attained stage fit its full prior. -/
theorem privatePrograms_static_le (hold : ∀ j v, (old j v).program.staticNodes ≤ (data j).prior v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.staticNodes ≤ (s.bankRecordData e q data).prior v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (data u.1).prior u.2) (fun u => (previous u).expandedLoad)
    (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm) (fun u => ⟨hold u.1 u.2,le_rfl⟩)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts oldID
      (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h.1

end PackedHistoryCircuit.Normalized.Stage

namespace PackedHistoryCircuit.Normalized.Program



open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Full stored programs at retained and fresh sites are dominated pointwise by the
full one-copy prior on the original selected normalized histogram. -/
theorem replayPrivatePrograms_static_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.staticNodes ≤ (data i).prior v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.staticNodes ≤ fields.prior v := by
  let R := fun (_ : ℕ) (s : Site) (p _ : ℕ) => s.staticNodes ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_static_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

/-- The same flattened private program satisfies the descriptor and expanded budgets
on its genuine final route, from its full stored program and its separate expanded load. -/
theorem flatPrivatePrograms_fullRecords {dst : ℕ} {L W X : ℝ} {H : ℕ} (C : Fin rounds → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (flat : Fin (k^rounds) → A 0) (data : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.staticNodes ≤ (data i).prior v ∧ (pr i v).program.expandedLoad ≤ (data i).payload v)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (data i) ex T) (q : F.Hist flat)
    (out : SiteOutput (F.terminal flat q) dst L W X H) (tile) :
    let N := (flattenPack rounds (F.terminal flat q).pack).layout
    let current := F.flatPrivatePrograms store rows number flat pr q
    1+localRecords N ex current.fullFields.prior current.fullFields.payload
      (fun v => reduceMove dst (out.routes.flatten.origin v) = tile) ≤ (1+H)*(1+∑ i, loadMultiplier e*C i*k)^rounds*T := by
  let current := F.flatPrivatePrograms store rows number flat pr q
  let p := F.terminal flat q
  let N := (flattenPack rounds p.pack).layout
  let fields := F.replayBankRecords store rounds le_rfl flat data q
  let test (v : N.Site) := reduceMove dst (out.routes.flatten.origin v) = tile
  have fit : ∀ v, (current v).program.staticNodes ≤ fields.prior v :=
    F.replayPrivatePrograms_static_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).1) q
  have expanded : ∀ v, (current v).program.expandedLoad ≤ fields.payload v :=
    F.replayPrivatePrograms_expanded_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).2) q
  let flatFields : RecordData N := ⟨fields.prior,fields.payload⟩
  have pub := fullRecords_le N current flatFields ex (fun v => ⟨fit v,expanded v⟩) test
  have history := F.replayBankRecords_bound store C cert ex T hT rounds le_rfl flat data old q
  have rounded := flat_output_record_bound p out fields ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hT) history tile
  exact (Nat.add_le_add_left pub 1).trans (rounded.trans_eq (by ring))


end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkCellRoom.lean
section

/-! # Merged physical address room from the expanded public-program budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round CellAddresses
open scoped Classical

variable {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (programs : Site.Programs N) (cell : N.Site → C) (c : C)

/-- The complete cell address range is bounded by the actual public descriptors and
private expanded work at that cell, including every canonical and staged wire. -/
theorem merged_program_capacity :
    guessedSize N cell c + siteSize N cell c (fun v => (programs v).program.size) + suppliedSize N cell c ≤
      3*localRecords N true programs.bankFields.prior programs.bankFields.payload (fun v => cell v=c) := by
  apply stagedCapacity_le N cell c _ _ _ 2
  intro v
  let data := programs.bankFields
  let one := localRecords N true data.prior data.payload (fun u => u=v)
  have hw : (programs v).program.work ≤ one := by
    apply (Nat.le_add_right _ _ : (programs v).program.work ≤ (programs v).program.expandedLoad).trans
    change data.payload v ≤ one
    simp [one,localRecords,testedWidth,boxCost,recordCost]
    omega
  have hi : (programs v).program.incoming ≤ one := (programs v).size.le.trans
    (wireCapacity_le N id v data.prior data.payload)
  exact (Nat.add_le_add hw hi).trans_eq (two_mul _).symm

/-- Word-fit corollary for the address frame on the selected final cell. -/
theorem merged_program_room {bound w : ℕ}
    (cap : localRecords N true programs.bankFields.prior programs.bankFields.payload (fun v => cell v=c) ≤ bound)
    (fit : 3*bound < 2^w) :
    guessedSize N cell c + siteSize N cell c (fun v => (programs v).program.size) + suppliedSize N cell c < 2^w :=
  (merged_program_capacity N programs cell c).trans_lt ((Nat.mul_le_mul_left 3 cap).trans_lt fit)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkSewnCapacity.lean
section

/-! # Address cost when final sewing carries the whole preceding extent -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening InheritedBank CellAddresses Finset
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (prior payload amount : N.Site → ℕ)

/-- Sum a site's private charge over an arbitrary region using the exact singleton
decomposition of the physical records. -/
theorem region_amount_le (each : ∀ v, amount v ≤ localRecords N true prior payload (fun u => u=v))
    (test : N.Site → Prop) : testedWidth amount test ≤ localRecords N true prior payload test := by
  let sites := univ.filter test
  have eq : (fun v : N.Site => id v ∈ sites) = test := by
    funext v; apply propext; simp [sites]
  have raw := localRecords_near N true prior payload id sites
  rw [eq] at raw
  simp only [id_eq] at raw
  rw [raw,testedWidth,← sum_filter]
  exact sum_le_sum fun v _ => each v

variable (programs : Site.Programs N)

/-- The complete previous site extents at a cell fit its expanded budget. The private
payload and incident bits are disjoint charges in each singleton count. -/
theorem program_sizes_le (test : N.Site → Prop) :
    testedWidth (fun v => (programs v).program.size) test ≤
      localRecords N true programs.bankFields.prior programs.bankFields.payload test := by
  apply region_amount_le N _ _ _ _ test
  intro v
  have h := payload_incoming_le N programs.bankFields.prior programs.bankFields.payload v (fun u => u=v) rfl
  exact (Nat.add_le_add (Nat.le_add_right _ _) (programs v).size.le).trans h

variable {C : Type} (cell : N.Site → C) (c : C)

/-- The previous extent is staged before the newly sewn incidence area. Canonical
cables and external ports consume at most a second copy of the new region's wire budget. -/
theorem staged_sewn_le (old : N.Site → ℕ) :
    guessedSize N cell c + siteSize N cell c (fun v => old v+incoming N v) + suppliedSize N cell c ≤
      testedWidth old (fun v => cell v=c) + 2*localRecords N true prior payload (fun v => cell v=c) := by
  let test := fun v => cell v=c
  have h := region_amount_le N prior payload (incoming N) (fun v => wireCapacity_le N id v prior payload) test
  have canon := wireCapacity_le N cell c prior payload
  have add : siteSize N cell c (fun v => old v+incoming N v) =
      testedWidth old test + testedWidth (incoming N) test := by
    rw [siteSize_eq]
    unfold testedWidth
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases eq : cell v=c <;> simp [test,eq]
  rw [add]
  change guessedSize N cell c + (testedWidth old test + testedWidth (incoming N) test) + suppliedSize N cell c ≤
    testedWidth old test + 2*localRecords N true prior payload test
  change guessedSize N cell c + suppliedSize N cell c ≤ localRecords N true prior payload test at canon
  omega

/-- A live site's staging extent is contained in its owning cell's complete allocation. -/
theorem size_le_owner (amount : N.Site → ℕ) (v : N.Site) :
    amount v ≤ guessedSize N cell (cell v)+siteSize N cell (cell v) amount+suppliedSize N cell (cell v) := by
  have h : amount v ≤ siteSize N cell (cell v) amount :=
    Finset.single_le_sum (f := fun z : {u : N.Site // cell u = cell v} => amount z.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨v,rfl⟩)
  omega

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankFullSubdivisionEpoch.lean
section

/-! # Stored one-copy program charge of the actual epoch subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision PhysicalEpochs Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem full_subdivision_within {D d a m n np : ℕ} {P I K : Type} [fin : Fintype P] (outFin : Fintype P) [Fintype I] [Field K]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {leaf : PlacedPack D P bits K I d} (s : InitialSites leaf L hδ)
    {input : Pack D P bits K} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : @Site.Programs D P fin bits input.layout) (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)
    (ex : Bool) (B : ℕ) (hc : @SiteCap D K P I fin _ bits a L input route (@Site.Programs.fullFields D P fin bits _ old) ex B) :
    let prior := @samePrivatePrograms D P fin bits _ _ (congrArg Pack.layout hp.symm) old
    let next := @subdividePrivatePrograms D m n np P outFin bits s.pack.layout (s.routes.routes δ) oldID newID portID
      (changePrivateInstance s.pack.layout (fin := fin) (fin' := outFin) prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ (congrArg (fun q => q.pack.layout) s.realizes.symm) next
    @RecordsWithin D d P I outFin _ bits K leaf (@Site.Programs.fullFields D P outFin bits _ actual) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*B) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  rcases s with ⟨input,r,rfl⟩
  have pos := hc 1
  have shift : 1+(B-1) = B := by omega
  intro prior next actual tile
  let data := Site.Programs.fullFields old
  have geom := (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex (B-1)
    (fun t => Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hc t)) tile
  have load := privatePrograms_load_le input.layout (r.routes δ) oldID newID portID old data.prior data.payload
    (fun _ => ⟨le_rfl,le_rfl⟩) ex (fun v => productAddress d (r.physical δ v) = tile)
  rw [shift] at geom
  have scale (k : ℕ) : 1040+1040*k = 1040*(1+k) := by omega
  exact (Nat.add_le_add (by decide : 1 ≤ 1040) load).trans
    ((scale _).le.trans ((Nat.mul_le_mul_left 1040 geom).trans_eq (Nat.mul_assoc ..).symm))

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1400000 in
/-- Each tile of the installed subdivision satisfies the full one-copy and expanded bank
cap, measured on this child's actual integral routes and native saved leaf. -/
theorem installedPrivatePrograms_full_within (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (old i).fullFields ex B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (E.installedPrivatePrograms rows c old i).fullFields ex
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) := by
  let run := E.run c
  let s := run.initialSites i
  let raw := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  let new := raw.siteRoutes s.routes S.radius
  have hd := (S.start_level (offset S start t)).trans (levels S deep ht).2.2
  have hr := (run.originalRoutes i).trans (reindexRoutes_heq (levels S deep ht).2.2.symm (c i).val.route)
  exact full_subdivision_within (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) s (c i).val.route hd (run.originalPack i) hr (old i)
    raw.edge new.edge (rows.ports 0) ex B (cap i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankFullHistory.lean
section

/-! # The full stored compiler load on actual enriched terminal sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Packing
open scoped Classical

private theorem tested_le {A : Type*} [Fintype A] {f g : A → ℕ} (h : ∀ v, f v ≤ g v) (test : A → Prop) :
    testedWidth f test ≤ testedWidth g test := by
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : test v
  · simpa only [hv,ite_true] using h v
  · simp [hv]

/-- The expanded local compiler load bounds either mode on the identical stored fields. -/
theorem localRecords_le_true {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (ex : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords N ex prior payload test ≤ localRecords N true prior payload test := by
  have c (n : ℕ) : recordCost ex n ≤ recordCost true n := by cases ex <;> simp [recordCost]
  unfold localRecords
  apply Nat.add_le_add _ (tested_le (fun v => c (bits v)) _)
  apply Nat.add_le_add _ (tested_le (fun v => c (N.width v)) _)
  exact Nat.add_le_add (tested_le (fun v => Nat.add_le_add_left (c (payload v)) (prior v)) _)
    (tested_le (fun v => c (N.width v)) _)

end Shortening

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
open private cap_reindex from OAI.Computability.BorderVNP.CellPrivateProcedure
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- The genuine terminal programs charge every one-copy factor table and resolved sweep
to the larger bottom budget, through subdivision, both cable sorts and the final route. -/
theorem privatePrograms_fullCap (ex : Bool) (B : ℕ) (hchild : ∀ j, SiteCap (c j).val.route (old j).fullFields ex B)
    (q : E.F.Hist (E.run c).flat) :
    SiteCap (E.term c q).val.route (E.privatePrograms rows c old number q).fullFields ex (S.publicProgramFactor*B) := by
  let run := E.run c
  let leaf := E.installedPrivatePrograms rows c old
  let data := fun i => (leaf i).fullFields
  let init := 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B
  have hfan : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0 < 1) _).trans_le (hchild ⟨0,hfan⟩ 1)
  have start := E.installedPrivatePrograms_full_within rows c old ex B hchild
  have raw := E.F.flatPrivatePrograms_fullRecords E.saveNames rows number (fun i => (S.source.pattern i).record)
    E.records ex init (by dsimp [init]; positivity) run.flat data leaf (fun _ _ => ⟨le_rfl,le_rfl⟩) start q (run.output.out q)
  let pr := E.privatePrograms rows c old number q
  let fields : RecordData (E.term c q).val.pack.layout := pr.fullFields
  let tested (f : Fintype (Port (fan S) P (t+1))) := @SiteCap D K _ _ f _ _ _ _ (E.term c q).val.pack
    (E.term c q).val.route fields ex (S.publicProgramFactor*B)
  apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := fan S) (b := t+1))
    (instFintypeProd (Fin (fan S)) (Port (fan S) P t)))).mpr
  apply (cap_reindex (run.output.out q).routes.flatten (levels S deep ht).2.1 _ ex _).mpr
  intro tile
  exact (raw tile).trans_eq (by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; dsimp only [init]; ring)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

private theorem stepCap (ex : Bool) : M.StepCapacity rows number Site.staticNodes S.publicProgramFactor ex :=
  fun n hn c old B cap => (M n hn).privatePrograms_fullCap (rows n hn) number c old ex B cap

/-- Each attained history fits the full stored bottom budget with the fixed complete
epoch multiplier, including every retained one-copy factor table. -/
theorem historyPrivatePrograms_fullCap (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.fullFields ex B)
    (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index) :
    SiteCap ((packHistory bottom M.epoch n).term q).val.route
      (M.historyPrivatePrograms rows number bottom base n hn q).fullFields ex (S.publicProgramFactor^n*B) :=
  M.historyPrivatePrograms_weightedCap rows number Site.staticNodes S.publicProgramFactor ex bottom base
    (M.stepCap rows number ex) B hbase n hn q

/-- Full stored and expanded data remain on the same physical site after flattening. -/
theorem terminalPrivatePrograms_fullCap (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.fullFields ex B)
    (q : (packHistory bottom M.epoch T).Index) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let pr := M.terminalPrivatePrograms rows number bottom base q
    SiteCap state.route.flatten pr.fullFields ex (S.publicProgramFactor^T*B) :=
  M.terminalPrivatePrograms_weightedCap rows number Site.staticNodes S.publicProgramFactor ex bottom base
    (M.stepCap rows number ex) B hbase q

/-- The actual static and expanded compiler loads at any final coded tile, including
vacant tiles. The single starting budget is for the complete expanded bottom data. -/
theorem terminalPrivatePrograms_fullLoad (B : ℕ) (hbase : SiteCap bottom.val.route base.fullFields true B)
    (q : (packHistory bottom M.epoch T).Index) (code : (Cube D → Deck (depth S start T+1)) ↪ ℕ) (c : ℕ) (ex : Bool) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let N := (flattenPack T state.pack).layout
    let pr := M.terminalPrivatePrograms rows number bottom base q
    let tile := fun v => reduceMove (depth S start T) (state.route.origin v)
    1+localRecords N ex (fun v => (pr v).program.staticNodes) (fun v => (pr v).program.expandedLoad)
      (fun v => code (tile v) = c) ≤ S.publicProgramFactor^T*B := by
  intro state N pr tile
  have bound := M.terminalPrivatePrograms_fullCap rows number bottom base true B hbase q
  have hx := localRecords_le_true N ex pr.fullFields.prior pr.fullFields.payload (fun v => code (tile v) = c)
  apply (Nat.add_le_add_left hx 1).trans
  by_cases h : ∃ t, code t = c
  · obtain ⟨t,rfl⟩ := h
    simp only [Function.Embedding.apply_eq_iff_eq]
    exact bound t
  · have empty (v : N.Site) : code (tile v) ≠ c := fun eq => h ⟨_,eq⟩
    simp only [localRecords,testedWidth,empty,ite_false,Finset.sum_const_zero,Nat.add_zero]
    exact (Nat.le_add_right 1 _).trans (bound 1)

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkInstalled.lean
section

/-! # Exact width outputs for the installed lineage and its physical record budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork
open private cuts from OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {D m k V E n np w d lev : ℕ} [NeZero D] {K Bin P B σ : Type} [Field K] [Fintype Bin] [Fintype P]
variable [Fintype σ] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (old : ∀ i, Site.Programs (child i).pack.layout) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (port : Fin k × P ↪ Fin np) (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
variable (src : NodeFields (A := ((Cube D → Deck (lev+1)) × Bin)) (k := k) (V := V) (E := E)
  (n := n) (np := np) (w := w) e B σ)
local notation3 "next" => s.privatePrograms e q old pdir.sites pdir.cables port binName position
local notation3 "saved" => ((s.result e q).dense pdir.cables).pack.layout
local notation3 "layers" => cuts e s q pdir.cables port binName
local notation3 "tape" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position
  pdir.sites pdir.cables port (fun z => (old z.1 z.2).program) layers

/-- The selected node computes both actual fields of the canonical
privatePrograms lineage in stable cut order. Word room follows from
the checked physical stage's resource factor and the incoming child
record caps. -/
theorem node_installed (room : ∀ a, s.matched a < 2^w) (x : σ → Bool)
    (site : pdir.sites = siteRows e s.input (parallelName names) seed)
    (childOK : ∀ i, Covers (names i) (fun v => (old i v).program.size)
      (Frame.initial fun z => src.child (i,z)) x)
    (hist : x ∘ src.guess = NamedReceipt.word s room q)
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy (x ∘ src.saved))
    (attach : ∀ p, src.host (port p) = (pdir.dense.sites ((saved).attach p)).val)
    (width : ∀ p, src.width (port p) = bits p.2) (fits : ∀ i, src.width i < 2^w)
    (holes : ∀ i ∉ Set.range port, src.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    Covers pdir.dense.sites (fun v => (next v).program.work) (column (node e seed src) false) x ∧
      Covers pdir.dense.sites (fun v => (next v).program.size) (column (node e seed src) true) x := by
  have same (v) : (next v).program = tape v := by rcases v with v | z <;> rfl
  have bound := s.privatePrograms_bankWithin e q old pdir.sites pdir.cables port binName position data cert true hT cap charge
  have hfit (v) : (tape v).size < 2^w := by
    rw [← same v]
    exact size_lt_of_bankWithin (s.result e q) next bound word v
  simpa only [same] using node_covers e s names q pdir seed src port position binName
    (fun i v => (old i v).program) layers room x site childOK hist ready attach width fits holes hfit

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkTransport.lean
section

/-! # Transporting the computed widths with a densely saved named state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Cover PackedHistoryCircuit.Normalized VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {V w : ℕ} {σ : Type*} [Fintype σ] {N : Type*}

/-- A second circuit reads the same named word when each corresponding bit
agrees on the actual assignment. Both live and unused row facts transfer. -/
theorem Covers.of_bits {τ : Type*} [Fintype τ] {name : N ↪ Fin V} {width : N → ℕ}
    {f : Frame σ (Fin V × Fin w)} {g : Frame τ (Fin V × Fin w)} {x : σ → Bool} {y : τ → Bool}
    (hf : Covers name width f x) (hg : ∀ i j, g.eval y (i,j) = f.eval x (i,j)) : Covers name width g y := by
  constructor
  · intro v; simpa only [hg] using hf.live v
  · intro i hi; simpa only [hg] using hf.hole i hi

/-- Equality of numerical widths survives a change of names between equal
site capacities. The returned field uses the actual integer row. -/
theorem Covers.resize {U : ℕ} (eq : U=V) (id : N ↪ Fin U) {amt : N → ℕ}
    {f : Frame σ (Fin V × Fin w)} {x : σ → Bool} (hf : Covers (id.trans (finCongr eq).toEmbedding) amt f x) :
    Covers id amt (f.select fun z => (Fin.cast eq z.1,z.2)) x := by
  subst V
  exact hf.of_bits (fun _ _ => by simp only [Frame.select_eval,Fin.cast_refl,id_eq])

variable {D lev E : ℕ} {K P : Type} {bits : P → ℕ} {p saved : PlacedPack D P bits K (Cube D) lev}
variable {fin fin' : Fintype P} (dir : Directory p V E) (names : Directory saved V E)
variable (eq : saved = p.dense dir.cables) (named : HEq names dir.dense)
variable (installed : @Site.Programs D P fin bits p.pack.layout) (f : Frame σ (Fin V × Fin w)) (x : σ → Bool)

include named in
/-- Keep the complete numerical width word, including zero holes, while
transporting the installed program through the actual second dense save. -/
theorem Covers.stored (measure : Site → ℕ)
    (h : Covers dir.sites (fun v => measure (installed v).program) f x) :
    Covers names.sites (fun v => measure ((carryPrivatePrograms p saved dir.cables eq (fin' := fin') installed v).program))
      f x := by
  subst saved
  cases eq_of_heq named
  exact h

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkJointImage.lean
section

/-! # Genuine lineage readback on the assembled geometry and width kernel -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork
open private shape from OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {D m k V E n np w d lev : ℕ} [NeZero D] {K Bin P B Old : Type} [Field K] [Fintype Bin] [Fintype P]
variable [Fintype B] [Fintype Old] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (old : ∀ i, Site.Programs (child i).pack.layout) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
local notation3 "Seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n) (p : Ports np) (port : P ↪ Fin np)
variable (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
local notation3 "sites" => siteCapacity e (k*V) n
local notation3 "nextPorts" => p.parallel k V
local notation3 "portRows" => Parallel.portRows k port
local notation3 "next" => s.privatePrograms e q old pdir.sites pdir.cables portRows binName position
local notation3 "saved" => ((s.result e q).dense pdir.cables).pack.layout
variable (siteFit : siteCapacity e (k*V) n ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (((Cube D → Deck (lev+1)) × Bin) × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))
variable (y : Fin k → WithWidths Old V w → Bool) (room : ∀ t, s.matched t < 2^w)
local notation3 (prettyPrint := false) "guess" => NamedReceipt.word s room q
local notation3 (prettyPrint := false) "x" => Sum.elim (fun z : Fin k × WithWidths Old V w => y z.1 z.2) guess
local notation3 (prettyPrint := false) "prior" => Sum.elim (fun z : Fin k × Old => y z.1 (.inl z.2)) guess
local notation3 (prettyPrint := false) "f" => jointNode (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (nextPorts).host (nextPorts).width siteFit geom

include geom in
/-- Both true program fields appear at their actual saved site, and the
geometry is exactly the preceding physical pass. Static external pointer
provenance is propagated from the child rectangles. -/
theorem joint_image (site : pdir.sites = siteRows e s.input (parallelName names) seed)
    (input : ∀ i, Covers (names i) (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy
      (fun z : Inputs B sites E w w => geom.eval prior (.inl (.inr (.inr z)))))
    (ports : ∀ i, p.Reads (child i).pack.layout (names i) port)
    (width : ∀ i, p.width i < 2^w) (holes : ∀ i ∉ Set.range port, p.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    ((fun z : SavedPins B sites E w => (f).eval x (.inl (.inl z))) = fun z => geom.eval prior (.inl z : SavedPins B sites E w ⊕ Unit)) ∧
      ∀ b, Covers pdir.dense.sites (fun v => if b then (next v).program.size else (next v).program.work)
        (assignedColumn b) ((f).eval x ∘ Sum.inl) := by
  let src := jointFields (k := k) (V := V) (w := w) (Old := Old) (A := Seeds) (B := B) (E := E) e (nextPorts).host (nextPorts).width siteFit
  let full : WidthInput Old Seeds k V e.count w ⊕ (SavedPins B sites E w ⊕ Unit) → Bool := Sum.elim x ((shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom).eval x)
  have hg : (shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom).eval x = geom.eval prior := by
    funext z
    simp only [shape,Frame.subst_eval]
    congr 1
    funext t
    rcases t with t | t <;> simp only [Frame.initial_eval,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,id_eq]
  have selected (i j) : full (src.child (i,j)) = y i (.inr (j.1,true,j.2)) := rfl
  have oldRead (i) : Covers (names i) (fun v => (old i v).program.size)
      (Frame.initial fun z => src.child (i,z)) full :=
    (input i).of_bits (fun _ _ => by simp only [Frame.initial_eval,assignedColumn,selected])
  have ep : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy (full ∘ src.saved) := by
    have eq : full ∘ src.saved = fun z => geom.eval prior (.inl (.inr (.inr z))) := by
      funext z
      exact congrFun hg (.inl (.inr (.inr z)))
    rwa [eq]
  have hp := Ports.sewn e s q names seed pdir p port site ports holes
  have hz := node_installed e s q old names pdir seed portRows binName position src room full site oldRead rfl ep
    hp.attach hp.size (fun i => width (finProdFinEquiv.symm i).2) hp.hole data hT cert cap charge word
  constructor
  · funext z
    have h := Retained.joint_geometry (Frame.initial id) (shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom) (node e seed src) x z
    have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
    rw [hx,hg] at h
    exact h
  · intro b
    have he (i j) : (assignedColumn b).eval ((f).eval x ∘ Sum.inl) (i,j) =
        (column (node e seed src) b).eval full (i,j) := by
      simp only [assignedColumn,Frame.initial_eval,Function.comp_apply,column,Frame.select_eval]
      exact jointNode_words (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (nextPorts).host (nextPorts).width siteFit geom x i b j
    cases b
    · exact hz.1.of_bits (he · ·)
    · exact hz.2.of_bits (he · ·)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end
