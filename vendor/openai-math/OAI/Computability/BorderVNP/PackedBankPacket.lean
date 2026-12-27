-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CellGeneratorDepth
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.PackedCutCircuit
import OAI.Computability.BorderVNP.ParseBatchStretchScale
import OAI.Computability.BorderVNP.ParseBooleanPhysical
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import OAI.Computability.BorderVNP.FinitePrewireOuter
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.PackedBankProfiles

-- OAI/Computability/BorderVNP/PackedGridDirectory.lean
section

/-! # One private box directory for all copies at an initial grid cell

The directory orders its fine sites by their original names. It stores each site's local
factor once and uses one public repeat record for the bottom bundle. Actual `Packet.factor`
and `Packet.fieldList` word lengths bound its private description.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)
variable {m n s : ℕ} (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Ascending fine site names among the sites retained in this cell. -/
noncomputable def siteList : List {v : N.Site // cell v = c} := by
  let order := (Function.Embedding.subtype (fun v => cell v = c)).trans siteID
  letI := LinearOrder.lift' order order.injective
  exact List.ofFn ((Fintype.orderIsoFinOfCardEq _ rfl).toEquiv)

omit [Fintype P] in
@[simp] theorem siteList_length :
    (siteList N cell c siteID).length = Fintype.card {v : N.Site // cell v = c} := List.length_ofFn

omit [Fintype P] in
@[simp] theorem mem_siteList (v : {v : N.Site // cell v = c}) :
    v ∈ siteList N cell c siteID := by
  unfold siteList
  rw [List.mem_ofFn]
  exact Equiv.surjective _ v

variable (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)

/-- Each local factor occurs exactly once in the stored one-copy description. -/
noncomputable def factors : List Factor :=
  (siteList N cell c siteID).map (fun v => ruleFactor N cell c edgeID portID v (Fintype.equivFin _) (rules v))

/-- The private one-copy box is repeated by one public record at the actual per-copy
assignment stride. A unary factor can refer to copy-indexed report bits outside the box. -/
noncomputable def directory (copies : ℕ) : Directory where
  boxes := [factors N cell c siteID edgeID portID rules]
  records := [.box 0 0 copies (stride N cell c)]
  reportedCounts := []

/-- Reading the public repeat record visits each stored factor at its own copy offset. -/
theorem directory_occurrences (copies : ℕ) :
    (directory N cell c siteID edgeID portID rules copies).occurrences =
      (List.range copies).flatMap (fun i => (siteList N cell c siteID).map fun v =>
        (⟨ruleFactor N cell c edgeID portID v (Fintype.equivFin _) (rules v),
          i*stride N cell c,i⟩ : Occurrence)) := by
  simp [Directory.occurrences,directory,factors,List.map_map,Function.comp_def]

private theorem mapM_present {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x with
    | none => simp [List.mapM_cons,h,Option.pure_def]
    | some y =>
      cases hr : xs.mapM f with
      | none => simp_all [List.mapM_cons,Option.pure_def]
      | some ys => simp_all [List.mapM_cons,Option.pure_def]

/-- A cell's complete private pass condition checks every fine Boolean factor and
reported unary use in every actual copy of the physical bundle. -/
theorem directory_accepts (copies : ℕ) (bank : ℕ → Bool) :
    ((directory N cell c siteID edgeID portID rules copies).observations bank).isSome = true ↔
      ∀ i < copies, ∀ v : {v : N.Site // cell v = c},
        accepts N cell c edgeID portID v bank (i*stride N cell c) i (rules v) = true := by
  rw [Directory.observations,mapM_present,directory_occurrences]
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,forall_exists_index,and_imp]
  constructor
  · intro hh i hi v
    have hp := hh _ i hi v (mem_siteList N cell c siteID v) rfl
    rw [observe_rule] at hp
    simpa using hp
  · rintro h _ i hi v _ rfl
    rw [observe_rule]
    simp [h i hi v]

/-- The entire private one-copy payload takes at most one length word plus fourteen
words per fine site. It is stored once at any positive or zero repeat count. -/
theorem box_words_le (degree : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3) :
    (Packet.fieldList Packet.factor (factors N cell c siteID edgeID portID rules)).length ≤
      1 + 14*Fintype.card {v : N.Site // cell v = c} := by
  unfold Packet.fieldList factors
  rw [List.length_cons,List.length_flatMap,List.map_map]
  have hh := List.sum_le_sum (l := siteList N cell c siteID) (g := Function.const _ 14)
    (fun v _ => factor_words_le N cell c edgeID portID v (Fintype.equivFin _) (degree v) (rules v))
  simp only [List.map_const,List.sum_replicate,siteList_length,nsmul_eq_mul] at hh
  rw [Nat.add_comm 1, Nat.mul_comm 14]
  apply Nat.succ_le_succ
  convert! hh using 1

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridInitialFactors.lean
section

/-! # Boolean and unary rows of the initial polynomial batch

Only the designated unary vertices compare a selected wire to an externally reported
use. At all other sites the one-copy truth table is the actual Boolean constraint of
the query verifier. The factor's response is checked against the manuscript's tagged
leaf at that same site and assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical

/-- Acceptance of an initial factor on named lanes and reported unary bits. -/
def Rule.passes {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} {v : N.Site} :
    Rule N v → (CellBox.Lane N v → Bool) → (Port → Bool) → Bool
  | .truth f, read, _ => f read
  | .unary l port, read, use => read l == use port

/-- The private box checker evaluates the rule on exactly the lane and report addresses
appearing in its public repeat record. -/
theorem accepts_passes {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (bank : ℕ → Bool) (off copy : ℕ) (r : Rule N v.val) :
    accepts N cell c edgeID portID v bank off copy r =
      r.passes (fun l => bank (off+(lane N cell c edgeID portID v l).val))
        (fun p => bank (p.atBit copy 0)) := by cases r <;> rfl

/-- The signed coefficient calculation will tally true reports by their parameter and
power-bit index. Initial Boolean leaves are evaluated directly. -/
def leafPass {A : Type*} (report : A → ℕ → Port) (use : Port → Bool) : Leaf A Empty → Bool
  | .check ok => ok
  | .power p i yes => yes == use (report p i)
  | .scalar g => g.elim

open VPVNP VPVNP.VerifierNetwork ParseBatch ParseBatchTrees ParseBatchVerifier
variable {m g n r : ℕ} (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit)
variable (report : GrammarLabel (Fin m × Bool) (Fin g) n → ℕ → Port)

/-- The sparse descriptor for an actual original batch site. Both the unary location
and its selected input lane use the verifier network's specified embeddings. -/
noncomputable def queryRule (v : (queryLayout d trees).Site) : Rule (queryLayout d trees).network v :=
  if hw : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge (verifier d trees) weightedPin j
    let hd := (BooleanLayout.weightEdge_dst (verifier d trees) weightedPin j).trans hw.choose_spec
    .unary (.inl ⟨⟨edge, Or.inr hd⟩,0⟩) (report j.1 j.2.val)
  else
    .truth (fun read => (CellBox.localRow (queryLayout d trees).network
      (initialLeaf (Gadget := Empty) d trees) v read).accepted)

/-- The actual private factor succeeds exactly on passing Boolean rows and correctly
reported selected unary uses, at their original parameter and count-bit indices. -/
theorem queryRule_passes (v : (queryLayout d trees).Site)
    (read : CellBox.Lane (queryLayout d trees).network v → Bool) (use : Port → Bool) :
    (queryRule d trees report v).passes read use =
      leafPass report use (CellBox.localRow (queryLayout d trees).network
        (initialLeaf (Gadget := Empty) d trees) v read) := by
  by_cases h : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v
  · simp only [queryRule,h,dite_true,Rule.passes,CellBox.localRow,initialLeaf,leafPass]
  · simp only [queryRule,h,dite_false,Rule.passes,CellBox.localRow,initialLeaf,leafPass,Leaf.accepted]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridRoutedFactors.lean
section

/-! # Reading the original private rows after equality subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)

/-- At an original site, find the incident endpoint hop of each original lane. A
loop reads its source hop, as in the physical subdivision table. -/
noncomputable def endpointLane (v : N.Site) :
    CellBox.Lane N v → CellBox.Lane (N.subdivide routes) (.inl v)
  | .inl ⟨e,k⟩ =>
    if h : N.src e.val = v then .inl ⟨⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩,k⟩
    else .inl ⟨⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩,k⟩
  | .inr ⟨p,k⟩ => .inr ⟨⟨p.val, congrArg Sum.inl p.property⟩,k⟩

/-- The unchanged original descriptor follows its endpoint hops. At an inserted site
a truth table compares the two adjacent hop words bit for bit. -/
noncomputable def routedRule (original : ∀ v, Rule N v) :
    ∀ v, Rule (N.subdivide routes) v
  | .inl v =>
    match original v with
    | .truth f => .truth (fun b => f (b ∘ endpointLane N routes v))
    | .unary l report => .unary (endpointLane N routes v l) report
  | .inr j => .truth (fun b => decide (∀ k : Fin (N.width j.1),
      b (.inl ⟨⟨⟨j.1,j.2.castSucc⟩,Or.inr (by simp [Network.subdivide])⟩,k⟩) =
        b (.inl ⟨⟨⟨j.1,j.2.succ⟩,Or.inl (by simp [Network.subdivide])⟩,k⟩)))

variable {R : Type*} [Zero R] [One R]

/-- Turn the private rule's physical Boolean response into a guard over any zero-one
coefficient type. Reports are supplied once from the exterior use-bit directory. -/
noncomputable def guardedTable (original : ∀ v, Rule N v) (use : Port → Bool) : N.Tables R :=
  fun v a x => if (original v).passes (fun
    | .inl ⟨e,i⟩ => a e i
    | .inr ⟨p,i⟩ => x p i) use then 1 else 0

/-- The actual table computed by the routed one-copy descriptors agrees at every
local entry with the paper's equality subdivision of the original guarded rows. -/
theorem guarded_routed (original : ∀ v, Rule N v) (use : Port → Bool) :
    guardedTable (R := R) (N.subdivide routes) (routedRule N routes original) use =
      N.subdivideTables routes (guardedTable N original use) := by
  funext v a x
  cases v with
  | inl v =>
    cases hr : original v with
    | truth f =>
      simp only [guardedTable,routedRule,hr,Rule.passes,Network.subdivideTables,Function.comp_def]
      apply congrArg (fun b => if f b then (1:R) else 0)
      funext l
      rcases l with ⟨e,i⟩ | ⟨p,i⟩
      · by_cases h : N.src e.val = v <;> simp [endpointLane,h]
      · rfl
    | unary l report =>
      simp only [guardedTable,routedRule,hr,Rule.passes,Network.subdivideTables]
      apply congrArg (fun b => if b == use report then (1:R) else 0)
      rcases l with ⟨e,i⟩ | ⟨p,i⟩
      · by_cases h : N.src e.val = v <;> simp [endpointLane,h]
      · rfl
  | inr j =>
    simp only [guardedTable,routedRule,Rule.passes,Network.subdivideTables,decide_eq_true_eq]
    split <;> rename_i he
    · exact (ite_eq_left (funext he)).symm
    · exact (ite_eq_right (fun h => he (congrFun h))).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridLanes.lean
section

/-! # Trivalence and the size of the physical fine tables after routing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))

private theorem degree_eq (v : N.Site) : N.bitDegree v =
    (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card +
      (univ.filter fun p => N.attach p = v).card := by
  unfold bitDegree
  simp only [card_eq_sum_ones,sum_filter]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  conv_lhs => arg 2; rw [Fintype.sum_prod_type_right,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [Nat.add_comm (∑ a : P, _) _, Nat.add_comm (∑ e : N.Edge, _) (∑ e : N.Edge, _)]
  congr 1

private theorem local_records_one (v : N.Site) :
    localRecords N false (fun _ => 0) (fun _ => 0) (· = v) = 1+N.bitDegree v := by
  rw [degree_eq]
  simp only [localRecords,testedWidth,boxCost,recordCost, Bool.false_eq_true, ite_false,
    Nat.add_zero,Nat.zero_add,card_eq_sum_ones,sum_filter]
  simp only [sum_ite_eq',mem_univ,ite_true]
  omega

/-- A loop has two port incidences and only one shared tensor argument. Thus the number
of one-bit input lanes of a table is at most the incidence degree used by Lemma 2.3. -/
theorem lane_count_le (unit : ∀ e, N.width e = 1) (v : N.Site) :
    Fintype.card (CellBox.Lane N v) ≤ N.bitDegree v := by
  rw [degree_eq]
  simp only [CellBox.Lane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,unit,
    sum_const,card_univ,nsmul_eq_mul,Nat.mul_one,Fintype.card_subtype]
  apply Nat.add_le_add_right
  simp only [card_eq_sum_ones,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases hs : N.src e = v <;> by_cases hd : N.dst e = v <;> simp [hs,hd]

/-- Every physical cable of a routed trivalent batch is still a bit cable, and every
equality box has two port incidences. The incidence count of an old site is preserved. -/
theorem trivalent_subdivide (tri : N.Trivalent) (routes : N.WireRoutes) :
    (N.subdivide routes).Trivalent := by
  refine ⟨fun e => tri.1 e.1, fun v => ?_⟩
  have hr := BorderVNP.Cover.subdivision_records_eq N routes false (fun _ => 0)
    (fun _ => 0) (· = v)
  have hs := (N.subdivide routes).local_records_one v
  have hz : (Sum.elim (fun _ : N.Site => 0) (fun _ : (e : N.Edge) × Fin (routes.interior e) => 0)) =
      (fun _ => (0:ℕ)) := by funext i; cases i <;> rfl
  rw [hz] at hr
  replace hr := hs.symm.trans hr
  cases v with
  | inl a =>
    have he : (fun i : N.Site => (Sum.inl i : (N.subdivide routes).Site) = .inl a) = (· = a) := by
      funext i; simp
    erw [he,local_records_one] at hr
    simp only [reduceCtorEq,ite_false,sum_const_zero,Nat.add_zero] at hr
    have hd := tri.2 a
    omega
  | inr p =>
    have hs : localRecords N false (fun _ => 0) (fun _ => 0)
        (fun i => (Sum.inl i : (N.subdivide routes).Site) = .inr p) = 0 := by
      simp [localRecords,testedWidth]
    erw [hs,Nat.zero_add] at hr
    have hh : (∑ q : (e : N.Edge) × Fin (routes.interior e), if
        (Sum.inr q : (N.subdivide routes).Site) = .inr p then 1+2*recordCost false (N.width q.1) else 0) = 3 := by
      simp [recordCost]
    let cost (q : (e : N.Edge) × Fin (routes.interior e)) := if
        (Sum.inr q : (N.subdivide routes).Site) = .inr p then 1+2*recordCost false (N.width q.1) else 0
    have htot := (Fintype.sum_sigma cost).symm.trans hh
    have h3 : 1 + (N.subdivide routes).bitDegree (.inr p) = 3 := by
      apply hr.trans
      apply Eq.trans _ htot
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro j _
      dsimp only [cost]
      split <;> split <;> simp_all [recordCost]
      exact ‹¬_› rfl
    omega

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridVerifierFactors.lean
section

/-! # Initial sparse factors for prewired Boolean verifiers

The verifier already has its interior variables on the hidden side of its input type.
The private descriptor treats its ordinary sites as Boolean tables and checks the use
reported at each designated power site against the bit on its physical incidence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse BorderVNP.ParseBatch VPVNP.BooleanTranscript
open scoped Classical

variable {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
variable {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W)
variable (weight : J → Bool → R) (report : J → Port)

/-- The descriptor classifies a site of any prewired weighted Boolean verifier. -/
noncomputable def verifierRule (v : (BooleanLayout.layout c weighted).Site) :
    Rule (BooleanLayout.layout c weighted).network v :=
  if hw : ∃ j, BooleanLayout.weightSite c weighted j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge c weighted j
    .unary (.inl ⟨⟨edge,Or.inr ((BooleanLayout.weightEdge_dst c weighted j).trans hw.choose_spec)⟩,0⟩)
      (report j)
  else
    .truth (fun read => decide (CellBox.localRow (BooleanLayout.layout c weighted).network
      ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight)) v read = 1))

/-- On a true power site the descriptor compares the submitted use for that very index
with the distinguished physical wire. Every declared power source has its own site. -/
theorem verifierRule_at_weight (j : J) (read) (use : Port → Bool) :
    (verifierRule c weighted weight report (BooleanLayout.weightSite c weighted j)).passes read use =
      (read (.inl ⟨⟨BooleanLayout.weightEdge c weighted j,Or.inr (BooleanLayout.weightEdge_dst ..)⟩,0⟩) ==
        use (report j)) := by
  have hw : ∃ i, BooleanLayout.weightSite c weighted i = BooleanLayout.weightSite c weighted j := ⟨j,rfl⟩
  have he : hw.choose = j := (BooleanLayout.weightSite c weighted).injective hw.choose_spec
  simp only [verifierRule,hw,dite_true,Rule.passes,he]

/-- With correctly supplied uses, successful ordinary factors contribute one, and
the recorded bit of a weight site contributes exactly its specified field or polynomial
entry. Rejected ordinary rows have value zero. -/
theorem verifierRule_value (v : (BooleanLayout.layout c weighted).Site)
    (read : CellBox.Lane (BooleanLayout.layout c weighted).network v → Bool) (use : Port → Bool)
    (correct : ∀ (j : J) (hv : BooleanLayout.weightSite c weighted j = v),
      read (.inl ⟨⟨BooleanLayout.weightEdge c weighted j,Or.inr ((BooleanLayout.weightEdge_dst ..).trans hv)⟩,0⟩) =
        use (report j)) :
    (if (verifierRule c weighted weight report v).passes read use then
      if hw : ∃ j, BooleanLayout.weightSite c weighted j = v then weight hw.choose (use (report hw.choose))
      else 1 else 0) = CellBox.localRow (BooleanLayout.layout c weighted).network
        ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight)) v read := by
  by_cases hw : ∃ j, BooleanLayout.weightSite c weighted j = v
  · obtain ⟨j,rfl⟩ := hw
    let h : ∃ i, BooleanLayout.weightSite c weighted i = BooleanLayout.weightSite c weighted j := ⟨j,rfl⟩
    have he : h.choose = j := (BooleanLayout.weightSite c weighted).injective h.choose_spec
    rw [verifierRule_at_weight,dite_eq_left h,he]
    simp [CellBox.localRow,BooleanLayout.weight_table,correct j rfl]
  · have h := BooleanLayout.other_tables_zero_one c weighted weight v
      (fun j h => hw ⟨j,h.symm⟩) (fun e i => read (.inl ⟨e,i⟩)) (fun p i => read (.inr ⟨p,i⟩))
    rcases h with h | h <;> simp [verifierRule,hw,Rule.passes,CellBox.localRow,h]
    exact Eq.symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomReports.lean
section

/-! # Staging the use reports of weighted unary sources

An original cell stores its factors once for a whole bottom bundle. Weighted
sources get consecutive private lanes at the end of each copy. A two-input
truth table compares each such lane to the selected wire. A compact list of
strided equalities connects precisely these lanes to the externally guessed
use bits in source-major, copy-minor order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- Number of entries with a weighted unary source. -/
def count : List Factor → ℕ
  | [] => 0
  | .unary _ _ :: fs => count fs + 1
  | _ :: fs => count fs

/-- The private equality table checking a selected wire against its staged use. -/
def compareUse (wire staged : ℕ) : Factor := .truth [wire, staged] [true,false,false,true]

/-- The little-endian two-wire row passes exactly when the two bits agree. -/
theorem compareUse_observe (wire staged off copy : ℕ) (bank : ℕ → Bool) :
    (compareUse wire staged).observe bank off copy =
      if bank (off+wire) = bank (off+staged) then some (false,none) else none := by
  cases hw : bank (off+wire) <;> cases hs : bank (off+staged) <;>
    simp [compareUse,Factor.observe,word,hw,hs]

/-- Stored factors with all weighted checks made relative to the current box copy. -/
def stage : ℕ → List Factor → List Factor
  | _, [] => []
  | next, .unary wire _ :: fs => compareUse wire next :: stage (next+1) fs
  | next, f :: fs => f :: stage next fs

/-- The sparse sidecar records the source label and its relative staging address.
The label is the original unary tag and is never used as a bank address here. -/
def sidecar : ℕ → List Factor → List (Port × ℕ)
  | _, [] => []
  | next, .unary _ tag :: fs => (tag,next) :: sidecar (next+1) fs
  | next, _ :: fs => sidecar next fs

/-- The bottom metadata has the same number of factors after staging. -/
@[simp] theorem stage_length (next : ℕ) (fs : List Factor) :
    (stage next fs).length = fs.length := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [stage,ih]

/-- Only the designated weighted entries appear on the sidecar. -/
@[simp] theorem sidecar_length (next : ℕ) (fs : List Factor) :
    (sidecar next fs).length = count fs := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,count,ih]

/-- The staged relative lanes occupy exactly one consecutive prefix of the padding. -/
theorem sidecar_ranks (next : ℕ) (fs : List Factor) :
    (sidecar next fs).map Prod.snd = List.range' next (count fs) := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,count,ih,List.range'_succ]

/-- The physical stride includes the reserved report region in every copy. -/
def bottomStride (originalStride publicCap : ℕ) := originalStride + publicCap

/-- Relative staged bit of the original box, translated to this cell's local bank. -/
def stagedPort (base stride rel : ℕ) : Port := ⟨base+rel,stride,1⟩

/-- Consecutive compact report bits for the copies of one listed original source. -/
def usePort (cursor : ℕ) : Port := ⟨cursor,1,1⟩

/-- Bind one actual sparse equality record per listed position; advance by copies. -/
def links (base stride copies : ℕ) : ℕ → List (Port × ℕ) → List Record
  | _, [] => []
  | cursor, (_,rel) :: ps =>
      .equal copies 1 (stagedPort base stride rel) (usePort cursor) ::
        links base stride copies (cursor+copies) ps

/-- Pin the entire unused suffix to zero, including in cells with no sources. -/
def padding (base originalStride publicCap copies used : ℕ) : Record :=
  .zero copies (publicCap-used)
    (stagedPort base (bottomStride originalStride publicCap) (originalStride+used))

/-- Binding and zero records for one bottom bundle. -/
def reportRows (base originalStride publicCap copies cursor : ℕ) (fs : List Factor) : List Record :=
  links base (bottomStride originalStride publicCap) copies cursor (sidecar originalStride fs) ++
    [padding base originalStride publicCap copies (count fs)]

/-- Reading a compact use port advances one bit per copy. -/
@[simp] theorem usePort_atBit (cursor copy : ℕ) : (usePort cursor).atBit copy 0 = cursor+copy := by
  simp [usePort,Port.atBit]

/-- The staged port reads the relative lane in the physical copy of its box. -/
@[simp] theorem stagedPort_atBit (base stride rel copy lane : ℕ) :
    (stagedPort base stride rel).atBit copy lane = base+copy*stride+rel+lane := by
  simp [stagedPort,Port.atBit,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- The original private factors with use guesses supplied in compact rank order. -/
def compactReads (bank : ℕ → Bool) (offset copy copies : ℕ) :
    ℕ → List Factor → List (Option (Bool × Option ℕ))
  | _, [] => []
  | cursor, .unary wire _ :: fs =>
      (if bank (offset+wire) = bank (cursor+copy) then some (false,none) else none) ::
        compactReads bank offset copy copies (cursor+copies) fs
  | cursor, f :: fs => f.observe bank offset copy :: compactReads bank offset copy copies cursor fs

/-- After the actual compact equality rows pass, every staged private read is the
original read with the guessed use bit of precisely that source and copy. -/
theorem stage_observe (bank : ℕ → Bool) (boxes : List (List Factor)) (base stride copies copy : ℕ)
    (hi : copy < copies) (next cursor : ℕ) (fs : List Factor)
    (h : ∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) :
    (stage next fs).map (fun f => f.observe bank (base+copy*stride) copy) =
      compactReads bank (base+copy*stride) copy copies cursor fs := by
  induction fs generalizing next cursor with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp [stage,compactReads,ih next cursor (by simpa [sidecar] using h)]
    | unary wire tag =>
      simp only [sidecar,links,List.mem_cons,forall_eq_or_imp] at h
      have hb := h.1 copy hi 0 (by decide)
      simp only [stagedPort_atBit,usePort_atBit,Nat.add_zero] at hb
      simp [stage,compactReads,compareUse_observe,hb,ih _ _ h.2]

/-- Zero padding and equality links force the assignment of every added bit. -/
def stageValue (use : ℕ → ℕ → Bool) (used copy rank : ℕ) : Bool :=
  if rank < used then use rank copy else false

private theorem links_valid (bank : ℕ → Bool) (boxes : List (List Factor)) (base stride copies : ℕ)
    (next cursor : ℕ) (fs : List Factor) :
    (∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) ↔
      ∀ t < count fs, ∀ i < copies, bank (base+i*stride+next+t) = bank (cursor+t*copies+i) := by
  induction fs generalizing next cursor with
  | nil => simp [sidecar,links,count]
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simpa only [sidecar,count] using ih next cursor
    | unary wire tag =>
      simp only [sidecar,links,List.mem_cons,forall_eq_or_imp,count]
      rw [ih]
      simp only [Record.Valid,equalValid]
      constructor
      · rintro ⟨hhead,htail⟩ t ht i hi
        cases t with
        | zero => simpa using hhead i hi 0 (by decide)
        | succ t =>
          have hh := htail t (by omega) i hi
          simpa only [Nat.succ_mul,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
      · intro h
        constructor
        · intro i hi k hk
          have : k = 0 := by omega
          subst k
          simpa using h 0 (by omega) i hi
        · intro t ht i hi
          simpa only [Nat.succ_mul,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
            using h (t+1) (by omega) i hi

/-- All the staged lanes of every copy have their unique required values exactly
when the emitted sparse records pass, for arbitrary surrounding bank data. -/
theorem reportRows_valid (bank : ℕ → Bool) (boxes : List (List Factor)) (base orig cap copies cursor : ℕ)
    (fs : List Factor) (hcap : count fs ≤ cap) :
    (∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes bank) ↔
      ∀ i < copies, ∀ t < cap, bank (base+i*bottomStride orig cap+orig+t) =
        stageValue (fun u j => bank (cursor+u*copies+j)) (count fs) i t := by
  have splitRows : (∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes bank) ↔
      (∀ r ∈ links base (bottomStride orig cap) copies cursor (sidecar orig fs), r.Valid boxes bank) ∧
      (padding base orig cap copies (count fs)).Valid boxes bank := by
    constructor
    · intro h
      exact ⟨fun r hr => h r (List.mem_append_left _ hr), h _ (List.mem_append_right _ (by simp))⟩
    · intro h r hr
      rcases List.mem_append.mp hr with hl | hr
      · exact h.1 r hl
      · simpa only [List.mem_singleton.mp hr] using h.2
  rw [splitRows,links_valid]
  simp only [padding,Record.Valid,zeroValid,stagedPort_atBit]
  constructor
  · rintro ⟨hused,hzero⟩ i hi t ht
    by_cases h : t < count fs
    · simpa [stageValue,h] using hused t h i hi
    · have hz := hzero i hi (t-count fs) (by omega)
      rw [stageValue,ite_eq_right h]
      convert hz using 2
      omega
  · intro h
    constructor
    · intro t ht i hi
      simpa [stageValue,ht] using h i hi t (lt_of_lt_of_le ht hcap)
    · intro i hi k hk
      have hn : ¬ count fs+k < count fs := by omega
      simpa [stageValue,hn,Nat.add_assoc] using h i hi (count fs+k) (by omega)

/-- Given the compact use bits, the private padding has exactly one possible
extension; false reports and all unused lanes are included in this statement. -/
theorem unique_staged (copies cap used : ℕ) (use : ℕ → ℕ → Bool) :
    ∃! b : Fin copies → Fin cap → Bool,
      (∀ i (t : Fin cap), t.val < used → b i t = use t.val i.val) ∧
      (∀ i (t : Fin cap), used ≤ t.val → b i t = false) := by
  refine ⟨fun i t => stageValue use used i t, ⟨?_,?_⟩,?_⟩
  · intro i t ht
    simp [stageValue,ht]
  · intro i t ht
    simp [stageValue,Nat.not_lt.mpr ht]
  · intro b h
    funext i t
    by_cases ht : t.val < used
    · simpa [stageValue,ht] using h.1 i t ht
    · simpa [stageValue,ht] using h.2 i t (Nat.le_of_not_lt ht)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridReportedUse.lean
section

/-! # Matching the reported use bit to the verifier's actual power word

At its original site, the selected use is read from the designated physical edge.
The equation holds for an unused exponent position as well as a selected one.
This is the value compared by the one-copy sparse unary descriptor, independently
of the number of other powers later hosted in the same public cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse ParseBatch Diagonal.CellEntries VPVNP.BooleanTranscript
open scoped Classical
variable {X W Param Gadget : Type} [Fintype X] [Fintype W] [Fintype Param]
    {s b : ℕ} (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)

/-- The original PowerWords selected bit equals the weight site's actual incident bit
for either value, including zero. -/
theorem power_selected_eq (j : Param × Fin b) (a x) :
    ((BooleanLayout.powerSites (Gadget := Gadget) c weighted).toWords.selected
      (BooleanLayout.weightSite c weighted j) a x ((),j)) =
      a ⟨BooleanLayout.weightEdge c weighted j, Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 := by
  have owner : (BooleanLayout.powerSites (Gadget := Gadget) c weighted).site ((),j) =
      BooleanLayout.weightSite c weighted j := rfl
  simp only [PowerSites.toWords,owner,true_and,BooleanLayout.powerTags_at]
  cases hx : a ⟨BooleanLayout.weightEdge c weighted j, Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 with
  | false =>
    have hc : counters (1 : Entry Param Gadget) = (0,0) := rfl
    simp [unary,hc]
  | true =>
    have h : Finsupp.single j.1 (2^j.2.val : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr (Nat.two_pow_pos _).ne'
    simp [unary,h]

/-- A successful one-copy sparse unary guard identifies the reported physical bit with
the actual named use recovered from the tagged source network. -/
theorem reported_selected (report : Param × Fin b → Port) (j : Param × Fin b) (a x) (use : Port → Bool)
    (passing : (verifierRule c weighted BooleanLayout.powerWeight report
      (BooleanLayout.weightSite c weighted j)).passes
        (fun | .inl ⟨e,i⟩ => a e i | .inr ⟨p,i⟩ => x p i) use = true) :
    use (report j) = (BooleanLayout.powerSites (Gadget := Gadget) c weighted).toWords.selected
      (BooleanLayout.weightSite c weighted j) a x ((),j) := by
  rw [power_selected_eq]
  rw [verifierRule_at_weight] at passing
  exact (eq_of_beq passing).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FinitePrewireGeometry.lean
section

/-! # Sewing two trivalent one-bit networks at their matching ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (O : Network D (Y ⊕ X) (fun _ => 1)) (N : Network D X (fun _ => 1))

/-- The free and the glued terminals are both single-bit ports. -/
private abbrev joinBits : Y ⊕ X → ℕ := Sum.elim (fun _ => 1) (fun _ => 1)

/-- Identical sites, edges, widths and attachments, with the port family
expressed in the two cases consumed by the sewing constructor. -/
abbrev splitOuter : Network D (Y ⊕ X) (joinBits (X := X) (Y := Y)) where
  Site := O.Site
  Edge := O.Edge
  finiteSite := O.finiteSite
  finiteEdge := O.finiteEdge
  src := O.src
  dst := O.dst
  width := O.width
  attach := O.attach
  position := O.position
  in_ball := O.in_ball

omit [Fintype X] [Fintype Y] in
private theorem joinWidth (p : Y ⊕ X) : joinBits p = 1 := by cases p <;> rfl

/-- The outer factors consume the same bit at each public and joining terminal. -/
def splitTables {A : Type*} (table : O.Tables A) : (splitOuter O).Tables A :=
  fun v a y => table v a (fun p i => y p (i.cast (joinWidth p.val).symm))

/-- The network on the remaining free field slots. Each joining cable
replaces one port on either side. -/
abbrev sewn := (splitOuter O).sew N

/-- The actual local factor attached to each old site after sewing. -/
def sewnTables {A : Type*} (ot : O.Tables A) (nt : N.Tables A) : (sewn O N).Tables A :=
  (splitOuter O).sewTables N (splitTables O ot) nt

omit [Fintype Y] in
/-- Matching old and new ports gives the exact pointwise tensor contraction
over one shared choice of each join bit. -/
theorem value_sewn {A : Type*} [CommSemiring A] (ot : O.Tables A) (nt : N.Tables A)
    (y : Y → Bool) :
    (sewn O N).value (sewnTables O N ot nt) (fun p _ => y p) =
    ∑ x : X → Bool, O.value ot (fun p _ => p.elim y x) * N.value nt (fun p _ => x p) := by
  rw [sewnTables, Network.value_sew]
  let eqv : Ports (fun _ : X => 1) ≃ (X → Bool) :=
    Equiv.piCongrRight fun _ => Equiv.funUnique (Fin 1) Bool
  apply Finset.sum_equiv eqv (fun _ => by simp)
  intro z _
  have hz (i : X) (j : Fin 1) : z i j = eqv z i := congrArg (z i) (Subsingleton.elim _ _)
  apply congrArg₂ (· * ·)
  · unfold Network.value
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro a _
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro v _
    apply congrArg (ot v (fun e => a e.val))
    funext p j
    rcases p with ⟨q | i,hp⟩
    · rfl
    · exact hz i _
  · apply congrArg (N.value nt)
    funext i j
    exact hz i j

open OAI.Computability.BorderVNP.Crossing.Network (degree_eq)

omit [Fintype Y] in
private theorem sewn_edges_sum (f : (sewn O N).Edge → ℕ) :
    (∑ e, f e) = (∑ i : X, f (.inl i)) + (∑ o : O.Edge, f (.inr (.inl o))) +
      (∑ n : N.Edge, f (.inr (.inr n))) := by
  rw [Nat.add_assoc]
  exact (Fintype.sum_sum_type f).trans (congrArg _ (Fintype.sum_sum_type (fun e => f (.inr e))))

private theorem sewn_degree (v : (sewn O N).Site) :
    (sewn O N).bitDegree v = v.elim O.bitDegree N.bitDegree := by
  rcases v with o | n
  · change (sewn O N).bitDegree (.inl o) = O.bitDegree o
    rw [degree_eq (sewn O N) (.inl o), degree_eq O o]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [sewn_edges_sum O N, sewn_edges_sum O N]
    dsimp only [sewn, Network.sew, splitOuter]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr_ne_inl, ite_false, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
    omega
  · change (sewn O N).bitDegree (.inr n) = N.bitDegree n
    rw [degree_eq (sewn O N) (.inr n), degree_eq N n]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [sewn_edges_sum O N, sewn_edges_sum O N]
    dsimp only [sewn, Network.sew, splitOuter]
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, Sum.inl_ne_inr,
      ite_false, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
    omega

/-- Trivalence is preserved at every site, including sites with several joining ports. -/
theorem trivalent_sewn (ho : O.Trivalent) (hn : N.Trivalent) : (sewn O N).Trivalent := by
  refine ⟨?_,?_⟩
  · rintro (i | e | e)
    · rfl
    · exact ho.1 e
    · exact hn.1 e
  · intro v
    rw [sewn_degree]
    cases v with
    | inl o => exact ho.2 o
    | inr n => exact hn.2 n

omit [Fintype Y] in
/-- Joining preserves distinct free input leaves when the outer leaves are distinct. -/
theorem sewn_attach_injective (h : Function.Injective O.attach) : Function.Injective (sewn O N).attach :=
  fun _ _ he => Sum.inl.inj (h (Sum.inl.inj he))

/-- Each join becomes one cable and the two consumed ports disappear from the count. -/
theorem sewn_volume : (sewn O N).bitVolume + Fintype.card X = O.bitVolume + N.bitVolume := by
  change Fintype.card (O.Site ⊕ N.Site) + Fintype.card (X ⊕ O.Edge ⊕ N.Edge) +
    Fintype.card Y + Fintype.card X = (Fintype.card O.Site + Fintype.card O.Edge +
    Fintype.card (Y ⊕ X)) + (Fintype.card N.Site + Fintype.card N.Edge + Fintype.card X)
  simp only [Fintype.card_sum]
  omega

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomReportWindows.lean
section

/-! # Relocating the two address windows of a supplemental report record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- The source work and the use suffix can move by independent offsets. A
physical supplemental row still makes exactly the same comparison as the
birth site's private view, including each bit of the unused zero suffix. -/
theorem reportRows_rebase_iff (birth physical : ℕ → Bool) (boxes : List (List Factor))
    (base orig cap copies cursor realCursor : ℕ) (fs : List Factor) (fit : count fs ≤ cap)
    (workAt : ∀ (i : Fin copies) (k : Fin (bottomStride orig cap)),
      physical (base+i.val*bottomStride orig cap+k.val) = birth (i.val*bottomStride orig cap+k.val))
    (use : ∀ (i : Fin copies) (k : Fin (count fs)),
      birth (cursor+k.val*copies+i.val) = physical (realCursor+k.val*copies+i.val)) :
    (∀ r ∈ reportRows 0 orig cap copies cursor fs, r.Valid boxes birth) ↔
      ∀ r ∈ reportRows base orig cap copies realCursor fs, r.Valid boxes physical := by
  rw [reportRows_valid _ _ _ _ _ _ _ _ fit, reportRows_valid _ _ _ _ _ _ _ _ fit]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have src := workAt ⟨i,hi⟩ ⟨orig+k,Nat.add_lt_add_left hk orig⟩
  simp only [Nat.zero_add,Nat.add_assoc] at src ⊢
  rw [src]
  by_cases live : k < count fs
  · have read := use ⟨i,hi⟩ ⟨k,live⟩
    simpa only [stageValue,live,ite_true,Nat.add_assoc] using
      (Iff.of_eq (congrArg (birth (i*bottomStride orig cap+(orig+k)) = ·) read))
  · simp [stageValue,live]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FinitePrewireNetwork.lean
section

/-! # Prewiring the terminals of any trivalent finite-field input network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing ParseBatch
open scoped BigOperators Classical

variable {D : ℕ} {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    (f : X → (Y ⊕ I) ⊕ Bool) (B : Network D X (fun _ => 1))

/-- The freely visible Y bits are leaves. All original X terminals have become
internal join cables, with I variables summed by the bounded-degree fanout component. -/
noncomputable abbrev wired := sewn ((outer f).network.inDimension D) B

/-- Install the equality/clamp tests along with the *given* tensor tables of B. -/
noncomputable def wiredTables {A : Type*} [CommSemiring A] (table : B.Tables A) : (wired f B).Tables A :=
  sewnTables ((outer f).network.inDimension D) B ((outer f).tables (test f)) table

/-- Even if many old terminals share one private variable, this contraction
sums that variable once and pins every literal zero before routing. -/
theorem wired_value {A : Type*} [CommSemiring A] (table : B.Tables A) (y : Y → Bool) :
    (wired f B).value (wiredTables f B table) (fun p _ => y p) =
    ∑ h : I → Bool, B.value table (fun x _ => Prewire.readInput f y h x) := by
  refine (value_sewn ((outer f).network.inDimension D) B ((outer f).tables (test f)) table y).trans ?_
  have hv (x : X → Bool) :
      ((outer f).network.inDimension D).value ((outer f).tables (test (A := A) f))
        (fun p _ => p.elim y x) = ∑ h : I → Bool, if x = Prewire.readInput f y h then 1 else 0 :=
    outer_value f y x
  simp_rw [hv,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro h _
  simp [ite_mul]

/-- No local table of the proposed network increases in degree when its ports
become join edges. Several ports may originally be attached at the same site. -/
theorem wired_trivalent (hb : B.Trivalent) : (wired f B).Trivalent :=
  trivalent_sewn _ B (outer_trivalent f) hb

/-- The retained public field bits have distinct physical input leaves. -/
theorem wired_attach_injective : Function.Injective (wired f B).attach :=
  sewn_attach_injective _ B (outer f).distinct_input_leaves

/-- The full prewiring costs at most fifteen sites, edges and terminals per
old visible input bit, in addition to the proposed network's original volume. -/
theorem wired_volume (h : Fintype.card Y + Fintype.card I ≤ Fintype.card X) :
    (wired f B).bitVolume ≤ B.bitVolume + 15*Fintype.card X := by
  have hv := sewn_volume ((outer f).network.inDimension D) B
  have ho : ((outer f).network.inDimension D).bitVolume ≤ 15*Fintype.card X := outer_volume f h
  change (sewn ((outer f).network.inDimension D) B).bitVolume ≤ _
  omega

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchWiredWitness.lean
section

/-! # Named fine verifier and routes of the actual interior-wired bottom grid

The fixed tree checker, rewired gate table, sparse unary positions and ordered
Cayley paths are retained in the witness. The private assignment type and
the table read at a grid box are computed directly from these objects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier ParseBatchTrees Prewire VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open scoped BigOperators Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner n Edge) (d : Fin n)

/-- The exposed Boolean circuit with the team's actual interior references installed. -/
noncomputable abbrev wiredCircuit (trees : Frame (BatchPins n g n r d) Unit) :=
  Prewire.circuit (projection (Function.uncurry (source G))) (verifier d trees)

/-- The same named parse-count wires inside the new joint private input domain. -/
noncomputable abbrev wiredWeight (j : WeightSites n g r d) : Edge ⊕ (RawPin n g r d ⊕ AuxPin n g r d) :=
  .inr (weightedPin j)

/-- The concrete bounded-degree Boolean equality-fanout layout that is routed. -/
noncomputable abbrev wiredLayout (trees : Frame (BatchPins n g n r d) Unit) :=
  BooleanLayout.layout (wiredCircuit G d trees) (wiredWeight (Edge := Edge) d)

/-- Fine input network in the dimension of the selected deck embedding. -/
noncomputable abbrev wiredFine (D : ℕ) (trees : Frame (BatchPins n g n r d) Unit) :=
  (wiredLayout G d trees).network.inDimension D

omit [Fintype Edge] in
private theorem slotFit : r*publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

variable (D q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))

/-- The explicitly prescribed cell of a fine site under the full processor-word block stride. -/
noncomputable abbrev finePlace (trees : Frame (BatchPins n g n r d) Unit) :=
  (wiredFine G d D trees).slotPlace finProdFinEquiv (wiredLayout G d trees).distinct_input_leaves order (r*n) (slotFit G)

/-- The certified routes, with their public width and deck diameter. -/
def WiredRoutes (trees : Frame (BatchPins n g n r d) Unit) : Type :=
  Routed (wiredFine G d D trees) (finePlace G d D q depth order trees)
    (step q (depth+2)) (inverse_letter q (depth+2))
    (endpointBudget (r*n) (batchVolume n r) (Fintype.card (Fin q → Deck (depth+2)))) (q*(1+3*depth^3))

/-- Exact pre-placement query identity for the named tree verifier. -/
def RawQueries (state : Fin g) (trees : Frame (BatchPins n g n r d) Unit) : Prop :=
  ∀ x : Fin r → Fin n → Bool, (queryLayout d trees).network.value
    ((queryLayout d trees).tables (BooleanLayout.factor (verifier d trees) unaryWeight)) (fun ij _ => x ij.1 ij.2) =
    ∏ j, labelQuery d state (x j)

/-- Proof witness retaining the actual tree circuit and routes before any
private literal bits are installed. The original checker serves all raw query words. -/
def WiredWitness (state : Fin g) : Type :=
  {p : (trees : Frame (BatchPins n g n r d) Unit) × WiredRoutes G d D q depth order trees //
    RawQueries d state p.1 ∧ (wiredFine G d D p.1).bitVolume ≤ batchVolume n r}

namespace WiredWitness

variable {G d D q depth order} {state : Fin g} (W : WiredWitness G d D q depth order state)

/-- The shared, unmodified tree verifier stored in the witness. -/
def trees : Frame (BatchPins n g n r d) Unit := W.val.1

/-- Its ordered Cayley paths and congestion certificate. -/
def route : WiredRoutes G d D q depth order W.trees := W.val.2

/-- Its raw integral table identity on every input. -/
theorem computes : RawQueries d state W.trees := W.property.1

/-- The volume of its actual internally wired graph. -/
theorem volume : (wiredFine G d D W.trees).bitVolume ≤ batchVolume n r := W.property.2

end WiredWitness

open OAI.Computability.BorderVNP.Crossing.Network (degree_eq)

private theorem trivalent_degree {P : Type} [Fintype P] {D : ℕ} (N : Network D P (fun _ => 1)) (tri : N.Trivalent)
    (v : N.Site) : (Finset.univ.filter fun e => N.src e = v).card + (Finset.univ.filter fun e => N.dst e = v).card ≤ 3 := by
  apply le_trans _ (tri.2 v)
  rw [degree_eq N v]
  exact Nat.le_add_right _ _

/-- The prewired mathematical template admits the concrete fine checker and
ordered routes with the full literal slot capacity and the certified volume. -/
theorem exists_wiredWitness (state : Fin g) (s : ℕ) (hn : n = d.val+1) (hg : g ≤ 2*n+s+1)
    (hr : (n+s+2)^24 ≤ r) (hedge : Fintype.card Edge ≤ r*inner) :
    Nonempty (WiredWitness G d D q depth order state) := by
  obtain ⟨trees,compute,size,_⟩ := batched_queries d state hn hg hr
  let M := wiredFine G d D trees
  have hvol : M.bitVolume ≤ batchVolume n r :=
    (rewire_volume (Function.uncurry (source G)) (verifier d trees) (weightedPin (d := d))
      (card_public_private_le G hedge)).trans size
  have hs : Fintype.card M.Site ≤ batchVolume n r :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hvol)
  have ht : M.Trivalent := BooleanLayout.trivalent (wiredCircuit G d trees) (wiredWeight (Edge := Edge) d)
  obtain ⟨rt⟩ := routed_public_slots (step q (depth+2)) finProdFinEquiv order M
    (wiredLayout G d trees).distinct_input_leaves (r*n) (slotFit G) (inverse_letter q (depth+2))
    hs (trivalent_degree M ht) (short_words q depth)
  exact ⟨⟨⟨trees,rt⟩,compute,hvol⟩⟩

namespace WiredWitness

variable {G d D q depth order} {state : Fin g} (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- The hidden fine bits of this witness, one bundle of private routed wires per cell. -/
abbrev Hidden := PrivateAssignments position W.route

/-- The canonical private unary entries of the named fine verifier. -/
noncomputable abbrev fineTags :
    (wiredFine G d D W.trees).Tables (Diagonal.CellEntries.Entry (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget) :=
  BooleanLayout.powerTags (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)

/-- The distinct fine weight vertices, with their true incoming occurrence wire. -/
noncomputable def finePowerSites : PowerSites Unit _ Gadget (Nat.clog 2 (r*(2*d.val+1)+1))
    (wiredFine G d D W.trees) W.fineTags :=
  let p := BooleanLayout.powerSites (Gadget := Gadget) (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)
  ⟨p.site,p.named,p.other⟩

/-- The actual public grid of the fixed private route. -/
noncomputable abbrev seedGrid :=
  (wiredFine G d D W.trees).cayleyGrid (finePlace G d D q depth order W.trees) position (step q (depth+2))
    (cableWidth (Fin q → Deck (depth+2)) (endpointBudget (r*n) (batchVolume n r) (Fintype.card (Fin q → Deck (depth+2))))
      (q*(1+3*depth^3)))

/-- Its layout equals the public field and cable directory on the fixed full slot stride. -/
theorem seedGrid_eq : W.seedGrid position = wiredGrid G q depth order position :=
  grid_eq_public_slots position (step q (depth+2)) finProdFinEquiv order (wiredFine G d D W.trees)
    (wiredLayout G d W.trees).distinct_input_leaves (r*n) (slotFit G) _ _

/-- At fixed hidden bits, the cell reads precisely the subdivided, conditioned
fine tags on its actual padded crossing channels. -/
noncomputable abbrev seedTags (z : W.Hidden position) :
    (W.seedGrid position).Tables (Diagonal.CellEntries.Entry (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget) :=
  privateGridTags position W.route (fun _ => le_rfl) W.fineTags z

/-- One named exponent occurrence at its actual host cell, read from that cell's
private wires or crossing slices as prescribed by the specific route. -/
noncomputable abbrev seedWords (z : W.Hidden position) :
    PowerWords Unit _ Gadget (Nat.clog 2 (r*(2*d.val+1)+1)) (W.seedGrid position) (W.seedTags position z) :=
  privateGridWords position W.route (fun _ => le_rfl) W.finePowerSites z

/-- Concrete public cell name of the fine unary vertex. Different unary
positions can be stored in the same cell. -/
theorem seedWords_site (z : W.Hidden position)
    (w : Unit × WeightSites n g r d) :
    (W.seedWords (Gadget := Gadget) position z).site w =
      finePlace G d D q depth order W.trees (BooleanLayout.weightSite
        (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) w.2) := rfl

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchWiredWitnessValue.lean
section

/-! # Contractions of the actual routed witness before the literal installation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {D q depth R r t pins link inner n g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {E : Type*} [CommRing E] (values : Gadget → E)

/-- Sum the actual privately conditioned routed terms, in the public graph of
this specific named witness. Only the team's physical interior variables are
summed in the resulting query polynomial. -/
theorem seed_value (y : (Fin r × Fin (publicWidth G)) → Bool) :
    (∑ z : W.Hidden position, (W.seedGrid position).value
      (fun v a x => interpret values (W.seedTags position z v a x)) (fun p _ => y p)) =
    MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
      ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) y int (j,l))) := by
  have hv := sum_privateGrid_value (tags := W.fineTags) position W.route
    (fun _ => le_rfl) values (fun p _ => y p)
  refine (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans (hv.trans ?_)
  refine (BooleanLayout.powerTags_value (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) values y).trans ?_
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  let f := Function.uncurry (source G)
  refine (rewire_value f (verifier d W.trees) weightedPin BooleanLayout.powerWeight y).trans ?_
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro h _
  exact W.computes (fun j l => readInput f y h (j,l))

/-- The exact named witness, after plugging in the real per-team fields. -/
theorem seed_value_actual (team : Fin (R+1)) (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :
    (∑ z : W.Hidden position, (W.seedGrid position).value
      (fun v a x => interpret values (W.seedTags position z v a x)) (fun p _ => publicBits G team pin ext p)) =
    MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool, ∏ j, labelQuery d state (G.word pin ext int team j)) :=
  (W.seed_value position values _).trans (congrArg (MvPolynomial.map (Int.castRingHom E))
    (wired_queries_actual G d state team pin ext))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchWiredWitnessTape.lean
section

/-! # A named routed witness chosen before the private tape literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {D q depth R r pins link k a regs w e width : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+
      Wires.innerWidth r regs w e width ≤ k+1)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))

/-- The shared zero-literal layout on the actual tape sorter and register-frame wires. -/
abbrev tapeTemplate (pins : ℕ) :=
  tapeWiring p (fun _ _ (_ : Fin a) => false)
    (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width)) pins link (k+1) fit

/-- The real degree-component table and its designated root slot on the
fixed zero-tail tape wiring. A witness can be selected before any literal installation. -/
theorem exists_tapeWitness (s : ℕ) (hr : ((k+1)+s+2)^24 ≤ r) :
    Nonempty (WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s)) := by
  have hr₀ : 0 < r := (Nat.pow_pos (by omega : 0 < (k+1)+s+2)).trans_le hr
  exact exists_wiredWitness _ _ _ _ _ _ _ s rfl (by simp [Nat.mul_comm]) hr
    (tape_edges_le r regs w e width hr₀)

namespace WiredWitness

variable {s : ℕ} {order}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- After the private literal tail is installed, the *original named* zero-template
witness has the desired physical team contraction. Its site names, private routes,
hidden assignments and tagged local table functions are retained. -/
theorem tape_seed_value {Gadget : Type} {E : Type*} [CommRing E] (values : Gadget → E)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (team : Fin (R+1))
    (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :
    let G := tapeWiring p free (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width)) pins link (k+1) fit
    (∑ z : W.Hidden position, (W.seedGrid position).value
      (fun v b x => interpret values (W.seedTags position z v b x)) (fun j _ => publicBits G team pin ext j)) =
    MvPolynomial.map (Int.castRingHom E) (∑ int : Wires.Edge r regs w e width → Bool,
      ∏ j, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (G.word pin ext int team j)) := by
  intro G
  refine (W.seed_value position values (publicBits G team pin ext)).trans ?_
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  refine (wired_queries_actual G (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) team pin ext).trans ?_
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPacket.lean
section

/-! # Public word programs for sparse record packets

The static shape includes the tags, list lengths, and fixed port strides.
Variable fields are binary word expressions. Compiling the shape produces
the actual flat word sequence read by the packet parser.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word CellSparse ParseBatchSort VPVNP.VerifierNetwork

/-- Three computed operands of a sparse port. -/
structure PortCode (I : Type*) where
  /-- First bit of the port in the cell-local bank. -/
  base : WidthExpr I
  /-- Increment between the starts of consecutive copies. -/
  copyStride : WidthExpr I
  /-- Increment between adjacent lanes of a copy. -/
  laneStride : WidthExpr I

/-- The packet's two scalar operands and two ports of a compact feeder route. -/
structure RouteCode (I : Type*) where
  /-- Histogram letter served by this route. -/
  term : WidthExpr I
  /-- Number of one-copy lanes on this feeder. -/
  lanes : WidthExpr I
  /-- Port of the gathered exterior bundle. -/
  original : PortCode I
  /-- Port indexed by occurrence in the chosen subsequence. -/
  compact : PortCode I

/-- The four sparse record shapes with public arithmetic operands. -/
inductive RecordCode (I : Type*) where
  | zero (copies width : WidthExpr I) (p : PortCode I)
  | equal (copies width : WidthExpr I) (src dst : PortCode I)
  | box (id base copies stride : WidthExpr I)
  | profile (copies : WidthExpr I) (selector : PortCode I) (width : WidthExpr I)
      (hist : List (WidthExpr I)) (routes : List (RouteCode I))

variable {I : Type*} (x : I → ℕ)

/-- Read three computed words as a port in the owning cell's bank. -/
def PortCode.read (p : PortCode I) : Port := ⟨p.base.eval x,p.copyStride.eval x,p.laneStride.eval x⟩

/-- Read the compact routing rule assembled from its public words. -/
def RouteCode.read (r : RouteCode I) : Route :=
  ⟨r.term.eval x,r.lanes.eval x,r.original.read x,r.compact.read x⟩

/-- Actual record produced by a static row shape at these operand values. -/
def RecordCode.read : RecordCode I → Record
  | .zero n w p => .zero (n.eval x) (w.eval x) (p.read x)
  | .equal n w s t => .equal (n.eval x) (w.eval x) (s.read x) (t.read x)
  | .box i b n d => .box (i.eval x) (b.eval x) (n.eval x) (d.eval x)
  | .profile n s w h rs => .profile (n.eval x) (s.read x) (w.eval x) (h.map (WidthExpr.eval x)) (rs.map (RouteCode.read x))

private def portWords (p : PortCode I) := [p.base,p.copyStride,p.laneStride]

private def routeWords (r : RouteCode I) := [r.term,r.lanes] ++ portWords r.original ++ portWords r.compact

/-- The exact tagged wire representation before evaluation of the public operands. -/
def RecordCode.words : RecordCode I → List (WidthExpr I)
  | .zero n w p => [.const 0,n,w] ++ portWords p
  | .equal n w s t => [.const 1,n,w] ++ portWords s ++ portWords t
  | .box i b n d => [.const 2,i,b,n,d]
  | .profile n s w h rs =>
      [.const 3,n] ++ portWords s ++ [w] ++ (.const h.length :: h) ++
        (.const rs.length :: rs.flatMap routeWords)

private theorem routeWords_eval (r : RouteCode I) :
    (routeWords r).map (WidthExpr.eval x) = Packet.route (r.read x) := rfl

/-- The arithmetic word list serializes exactly one real typed packet record. -/
theorem RecordCode.words_eval (r : RecordCode I) :
    r.words.map (WidthExpr.eval x) = Packet.record (r.read x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [words,read,Packet.record,Packet.vector,Packet.fieldList,List.map_append,
      List.map_cons,List.map_nil,WidthExpr.eval,List.length_map,List.map_flatMap,List.flatMap_map]
    congr 2

/-- The static, flattened expressions for a length-prefixed record list. -/
def tape (rows : List (RecordCode I)) : List (WidthExpr I) :=
  .const rows.length :: rows.flatMap RecordCode.words

/-- Executing the flat tape gives the exact record-count word and payload of the typed packet. -/
theorem tape_eval (rows : List (RecordCode I)) :
    (tape rows).map (WidthExpr.eval x) = Packet.fieldList Packet.record (rows.map (RecordCode.read x)) := by
  simp only [tape,Packet.fieldList,List.map_cons,List.length_map,List.map_flatMap,List.flatMap_map,
    WidthExpr.eval]
  congr 1
  apply List.flatMap_congr
  intro r _
  exact r.words_eval x

variable [Fintype I]

/-- A gate list emits every word of every typed site packet. The input frame,
which can compute addresses shared by many records, is charged only once. -/
theorem exists_tapeFrame {S σ : Type*} [Fintype S] [Fintype σ] (rows : S → List (RecordCode I)) (w : ℕ)
    (source : Frame σ (S × I × Fin w)) :
    let O := Σ s : S, Fin (tape (rows s)).length
    ∃ f : Frame σ (O × Fin w),
      f.size ≤ source.size + 1 + (∑ z : O, (tape (rows z.1))[z.2].nodes) * (100*(w+1)^2) ∧
      ∀ x (z : O),
        let fields := fun i => value (fun j => source.eval x (z.1,i,j))
        (tape (rows z.1))[z.2].Fits w fields →
        value (fun j => f.eval x (z,j)) = (Packet.fieldList Packet.record
          ((rows z.1).map (RecordCode.read fields)))[z.2.val]?.getD 0 := by
  classical
  intro O
  let leaf (z : O) := ((tape (rows z.1))[z.2].frame w).subst
    (Frame.initial (fun i : I × Fin w => (z.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : O × Fin w) : Σ _ : O, Fin w := ⟨i.1,i.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (z : O) : (leaf z).size ≤ (tape (rows z.1))[z.2].nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (tape (rows z.1))[z.2].frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    rw [← Finset.sum_mul] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x z fields hfit
    let input := fun p : I × Fin w => source.eval x (z.1,p)
    have hv : (fun j => ((joint.select pins).subst source).eval x (z,j)) =
        ((tape (rows z.1))[z.2].frame w).eval input := by
      funext j
      simp [pins,he,leaf,input]
      congr 1
      funext k
      simp
    rw [hv,(tape (rows z.1))[z.2].frame_value w input hfit, ← tape_eval fields (rows z.1)]
    simp [fields,input]

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end
