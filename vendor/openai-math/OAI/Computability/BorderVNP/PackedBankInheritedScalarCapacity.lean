-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.ShortenPublicParallelNames
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.BranchChart
import OAI.Computability.BorderVNP.ShortenPublicEndpointDense
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.ShortenEpochSampleMean

-- OAI/Computability/BorderVNP/PackedInheritedParallelOrder.lean
section

/-! # Site-local incidence order in a parallel pack

A copy receives one rectangular block of public cable rows and one block of
external port rows. Its site's internal cables, source ends, destination ends
and exterior ports retain their individual order within each of the four
blocks. Thus the original compressed input addresses can be reused.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Parallel

open Crossing Shortening PublicParallel CellAddresses
open private endRow from OAI.Computability.BorderVNP.DiagonalPostInputMap
open scoped Classical

variable {copies D M np : ℕ} {P : Type} {bits : P → ℕ} (N : Fin copies → Network D P bits)
    (rows : ∀ i, (N i).Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (N i).Site)

/-- Row-major public port slots in a disjoint union, in child then port order. -/
def portRows (copies : ℕ) (p : P ↪ Fin np) : Fin copies × P ↪ Fin (copies*np) :=
  ((Function.Embedding.refl (Fin copies)).prodMap p).trans finProdFinEquiv.toEmbedding

private abbrev union := Network.parallel N

private noncomputable def fiber {I : Type} {X : I → Type*} (i : I)
    (localPred : X i → Prop) (globalPred : (Σ j,X j) → Prop)
    (iff' : ∀ x, localPred x ↔ globalPred ⟨i,x⟩)
    (tag : ∀ z, globalPred z → z.1 = i) :
    {x // localPred x} ≃ {z // globalPred z} :=
  Equiv.ofBijective (fun x => ⟨⟨i,x.val⟩,(iff' x.val).1 x.property⟩) ⟨by
    intro x y eq
    exact Subtype.ext (Sigma.mk.inj_iff.mp (congrArg Subtype.val eq) |>.2 |> eq_of_heq), by
    rintro ⟨⟨j,x⟩,hx⟩
    obtain rfl := tag ⟨j,x⟩ hx
    exact ⟨⟨x,(iff' x).2 hx⟩,rfl⟩⟩

/-- Each incident cable at the global copy-site is a cable of that copy. -/
noncomputable def incident : Incident (N i) v ≃ Incident (union N) ⟨i,v⟩ :=
  fiber (X := fun j => (N j).Edge) i (fun e => (N i).src e = v ∨ (N i).dst e = v)
    (fun z => (union N).src z = ⟨i,v⟩ ∨ (union N).dst z = ⟨i,v⟩)
    (fun e => by simp only [union,Network.parallel,Sigma.mk.inj_iff,heq_eq_eq,true_and])
    (fun _ h => h.elim (congrArg Sigma.fst) (congrArg Sigma.fst))

private noncomputable def loops : (N i).InsideEdge id v ≃ (union N).InsideEdge id ⟨i,v⟩ :=
  fiber (X := fun j => (N j).Edge) i (fun e => (N i).src e = v ∧ (N i).dst e = v)
    (fun z => (union N).src z = ⟨i,v⟩ ∧ (union N).dst z = ⟨i,v⟩)
    (fun e => by simp only [union,Network.parallel,Sigma.mk.inj_iff,heq_eq_eq,true_and])
    (fun _ h => congrArg Sigma.fst h.1)

private def boundaryIncident {Q : Type} {widths : Q → ℕ} (L : Network D Q widths) (u : L.Site) :
    Boundary L id u ≃ {z : Incident L u // L.src z.val ≠ L.dst z.val} where
  toFun e := ⟨⟨e.val.val,e.property⟩,e.val.property⟩
  invFun z := ⟨⟨z.val.val,z.property⟩,z.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def boundary : Boundary (N i) id v ≃ Boundary (union N) id ⟨i,v⟩ :=
  (boundaryIncident (N i) v).trans (((incident N i v).subtypeEquiv (fun z => by
    change ((N i).src z.val ≠ (N i).dst z.val) ↔ (Sigma.mk i ((N i).src z.val) : Σ j,(N j).Site) ≠ ⟨i,(N i).dst z.val⟩
    exact ⟨fun h he => h (eq_of_heq (Sigma.mk.inj_iff.mp he).2), fun h he => h (congrArg (Sigma.mk i) he)⟩)).trans (boundaryIncident (union N) ⟨i,v⟩).symm)

/-- Every global exterior port at the copy-site is one of its original exterior ports. -/
noncomputable def attached : Attached (N i) v ≃ Attached (union N) ⟨i,v⟩ :=
  Equiv.ofBijective (fun u => ⟨(i,u.val),congrArg (Sigma.mk i) u.property⟩) ⟨by
    intro x y h
    exact Subtype.ext (congrArg Prod.snd (congrArg Subtype.val h)), by
    rintro ⟨⟨j,p⟩,hp⟩
    obtain rfl : j=i := congrArg Sigma.fst hp
    exact ⟨⟨p,by simpa [union,Network.parallel] using hp⟩,rfl⟩⟩

private noncomputable def supplied : Supplied (N i) id v ≃ Supplied (union N) id ⟨i,v⟩ :=
  Equiv.sumCongr (boundary N i v) (attached N i v)

private theorem supplyWidth (u : Supplied (N i) id v) :
    suppliedWidth (union N) id ⟨i,v⟩ (supplied N i v u) = suppliedWidth (N i) id v u := by cases u <;> rfl

private theorem guessed : guessedSize (union N) id ⟨i,v⟩ = guessedSize (N i) id v := by
  unfold guessedSize
  rw [← (loops N i v).sum_comp]
  rfl

variable [Fintype P]

/-- Parallel composition retains the child's full virtual-site bit capacity. -/
theorem incoming_eq : incoming (Network.parallel N) ⟨i,v⟩ = incoming (N i) v := by
  unfold incoming
  rw [guessed N i v]
  congr 1
  unfold suppliedSize
  rw [← (supplied N i v).sum_comp]
  exact Finset.sum_congr rfl (fun z _ => supplyWidth N i v z)

private theorem flat_lt {m : ℕ} (a b : Fin m) : flat i a < flat i b ↔ a < b := by
  simp only [Fin.lt_def,flat_val,Nat.add_lt_add_iff_right]

private theorem sum_lt {a b c d : ℕ} (f : Fin a → Fin c) (g : Fin b → Fin d)
    (hf : ∀ x y, f x < f y ↔ x < y) (hg : ∀ x y, g x < g y ↔ x < y)
    (x y : Fin a ⊕ Fin b) :
    finSumFinEquiv (Sum.map f g x) < finSumFinEquiv (Sum.map f g y) ↔ finSumFinEquiv x < finSumFinEquiv y := by
  rcases x with x|x <;> rcases y with y|y
  · exact hf x y
  · change (f x).val < c+(g y).val ↔ x.val < a+y.val
    exact iff_of_true ((f x).isLt.trans_le (Nat.le_add_right _ _)) (x.isLt.trans_le (Nat.le_add_right _ _))
  · change c+(g x).val < (f y).val ↔ a+x.val < y.val
    exact iff_of_false (not_lt_of_ge ((f y).isLt.le.trans (Nat.le_add_right _ _))) (not_lt_of_ge (y.isLt.le.trans (Nat.le_add_right _ _)))
  · change c+(g x).val < c+(g y).val ↔ a+x.val < a+y.val
    rw [Nat.add_lt_add_iff_left,Nat.add_lt_add_iff_left]
    exact hg x y

private def endpointLift (i : Fin copies) : Fin (M+M) → Fin (copies*M+copies*M) :=
  fun r => finSumFinEquiv (Sum.map (flat i) (flat i) (finSumFinEquiv.symm r))

private theorem endpoint_lt (x y : Fin (M+M)) :
    endpointLift i x < endpointLift i y ↔ x < y := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective y
  simp only [endpointLift,Equiv.symm_apply_apply]
  exact sum_lt _ _ (flat_lt i) (flat_lt i) x y

private noncomputable def key {Q : Type} {widths : Q → ℕ} (L : Network D Q widths)
    (c : L.Site) (edge : L.Edge ↪ Fin M) (port : Q ↪ Fin np) : Supplied L id c → Fin (M+M) ⊕ Fin np :=
  Sum.elim (fun e => .inl (finSumFinEquiv (endRow L id c edge e))) (fun p => .inr (port p.val))

omit [Fintype P] in
private theorem key_eq (u : Supplied (N i) id v) :
    key (union N) ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v u) =
      Sum.map (endpointLift i) (flat i) (key (N i) v (rows i) portID u) := by
  rcases u with e|p
  · have hrow : endRow (union N) id ⟨i,v⟩ (parallelName rows) (boundary N i v e) =
        Sum.map (flat i) (flat i) (endRow (N i) id v (rows i) e) := by
      by_cases hs : (N i).src e.val.val = v
      · have hg : (union N).src (boundary N i v e).val.val = ⟨i,v⟩ := congrArg (Sigma.mk i) hs
        change (if (union N).src (boundary N i v e).val.val = ⟨i,v⟩ then Sum.inl _ else Sum.inr _) =
          Sum.map _ _ (if (N i).src e.val.val = v then Sum.inl _ else Sum.inr _)
        rw [ite_eq_left hg,ite_eq_left hs]
        rfl
      · have hg : (union N).src (boundary N i v e).val.val ≠ ⟨i,v⟩ :=
          fun h => hs (Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq)
        simp only [endRow,Function.Embedding.coeFn_mk,id_eq,hg,hs,ite_false,Sum.map_inr]
        rfl
    change Sum.inl (finSumFinEquiv (endRow _ _ _ _ _)) = Sum.inl (endpointLift i (finSumFinEquiv _))
    rw [hrow]
    simp only [endpointLift,Equiv.symm_apply_apply]
  · rfl

omit [Fintype P] in
private theorem supply_lt (x y : Supplied (N i) id v) :
    suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v x) <
      suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v y) ↔
    suppliedRow (N i) id v (rows i) portID x < suppliedRow (N i) id v (rows i) portID y := by
  have keyVal {Q : Type} {widths : Q → ℕ} {M' n' : ℕ} (L : Network D Q widths) (c : L.Site)
      (r : L.Edge ↪ Fin M') (p : Q ↪ Fin n') (z : Supplied L id c) :
      suppliedRow L id c r p z = (finSumFinEquiv (key L c r p z)).val := by cases z <;> rfl
  let l := key (N i) v (rows i) portID
  have hg (t : Supplied (N i) id v) :
      suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v t) =
      (finSumFinEquiv (Sum.map (endpointLift i) (flat i) (l t))).val :=
    (keyVal (union N) _ _ _ (supplied N i v t)).trans (congrArg (fun r => (finSumFinEquiv r).val) (key_eq N rows portID i v t))
  exact Iff.trans (Iff.of_eq (congrArg₂ (fun a b : ℕ => a < b) (hg x) (hg y))) ((sum_lt _ _ (endpoint_lt i) (flat_lt i) (l x) (l y)).trans
    (Iff.of_eq (congrArg₂ (fun a b : ℕ => a < b) (keyVal (N i) v (rows i) portID x).symm (keyVal (N i) v (rows i) portID y).symm)))

private theorem start_eq {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (a : A ↪ ℕ) (b : B ↪ ℕ)
    (wa : A → ℕ) (wb : B → ℕ) (lt : ∀ x y, b (e x) < b (e y) ↔ a x < a y)
    (width : ∀ x, wb (e x) = wa x) (x : A) :
    CellSlabs.start b wb (e x) = CellSlabs.start a wa x := by
  unfold CellSlabs.start
  rw [←e.sum_comp]
  exact Finset.sum_congr rfl (fun y _ => by simp only [lt,width])

private theorem supply_start (u : Supplied (N i) id v) :
    CellSlabs.start (suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID))
      (suppliedWidth (union N) id ⟨i,v⟩) (supplied N i v u) =
    CellSlabs.start (suppliedRow (N i) id v (rows i) portID) (suppliedWidth (N i) id v) u :=
  start_eq (supplied N i v) _ _ _ _ (supply_lt N rows portID i v) (supplyWidth N i v) u

omit [Fintype P] in
private theorem ext_base :
    externalBase (union N) id ⟨i,v⟩ (fun _ => 0) = externalBase (N i) id v (fun _ => 0) := by
  simp only [externalBase,siteSize,Finset.sum_const_zero,Nat.add_zero,guessed N i v]

/-- The full local address of a shared loop or supplied endpoint in the parallel pack. -/
theorem wireStart_eq (z : Incident (N i) v) :
    wireStart (Network.parallel N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (incident N i v z) =
    wireStart (N i) (rows i) portID v z := by
  unfold wireStart wireBase
  by_cases h : (N i).src z.val = (N i).dst z.val
  · have h' : id ((union N).src (incident N i v z).val) = id ((union N).dst (incident N i v z).val) :=
      congrArg (Sigma.mk i) h
    rw [dite_eq_left h',dite_eq_left (show id ((N i).src z.val) = id ((N i).dst z.val) from h)]
    have both : (N i).src z.val = v ∧ (N i).dst z.val = v := by rcases z.property with hv|hv <;> simp_all
    exact start_eq (loops N i v) _ _ _ _ (fun x y => flat_lt i (rows i x.val) (rows i y.val))
      (fun _ => rfl) ⟨z.val,both⟩
  · have h' : id ((union N).src (incident N i v z).val) ≠ id ((union N).dst (incident N i v z).val) :=
      fun eqn => h (Sigma.mk.inj_iff.mp eqn |>.2 |> eq_of_heq)
    rw [dite_eq_right h',dite_eq_right (show id ((N i).src z.val) ≠ id ((N i).dst z.val) from h),ext_base N i v]
    exact congrArg (_ + ·) (supply_start N rows portID i v (.inl ⟨⟨z.val,h⟩,z.property⟩))

/-- The full local address of a supplied argument port in the parallel pack. -/
theorem portStart_eq (u : Attached (N i) v) :
    portStart (Network.parallel N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (attached N i v u) =
    portStart (N i) (rows i) portID v u := by
  unfold portStart portBase
  rw [ext_base N i v]
  exact congrArg (_ + ·) (supply_start N rows portID i v (.inr u))

end Packing.Inherited.Parallel

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInheritedDenseCharges.lean
section

/-! # Cumulative bank charges on the stable public cable order

The normalized stage sorts the disjoint input cables before allocating bands.
Its record test is the sum of the constituent tests, and each input site retains
its own child's incident widths. The chosen histogram pays for the cumulative
bank fields and the actual installed programs with the dense geometric factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Inherited
open scoped Classical

variable {D E : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (slot : N.Edge ↪ Fin E) (v : N.Site)

/-- Stable compaction preserves the sum of the distinct incident cable widths at a site. -/
theorem dense_incidentWidth : incidentWidth (Names.denseLayout N slot) v = incidentWidth N v :=
  (Fintype.sum_equiv (denseIncident N slot v) _ _ fun c => (dense_width N slot c.val).symm).symm

/-- External port widths and their attachment sites survive stable compaction. -/
theorem dense_portWidth [Fintype P] : portWidth (Names.denseLayout N slot) v = portWidth N v := rfl

end Packing.InheritedBank

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Packing Packing.Inherited Packing.InheritedBank Shortening
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (j : Fin k) (v : (child j).pack.layout.Site)

omit [Field K] in
/-- The sorted input site's incident cables have exactly the widths of its child's cables. -/
theorem input_incidentWidth : incidentWidth s.input.layout ⟨j,v⟩ = incidentWidth (child j).pack.layout v := by
  refine (dense_incidentWidth (raw child).layout s.slot ⟨j,v⟩).trans ?_
  exact (Fintype.sum_equiv (Inherited.Parallel.incident (fun i => (child i).pack.layout) j v) _ _ fun _ => rfl).symm

variable [Fintype P]

omit [Field K] in
/-- The sorted input site's external ports belong to its child with all original widths. -/
theorem input_portWidth : portWidth s.input.layout ⟨j,v⟩ = portWidth (child j).pack.layout v := by
  refine (dense_portWidth (raw child).layout s.slot ⟨j,v⟩).trans ?_
  exact (Fintype.sum_equiv (Inherited.Parallel.attached (fun i => (child i).pack.layout) j v) _ _ fun _ => rfl).symm

omit [Field K] in
/-- A stored child's program has the same incoming capacity on the normalized input. -/
theorem input_incoming : incoming s.input.layout ⟨j,v⟩ = incoming (child j).pack.layout v :=
  (dense_incoming (raw child).layout s.slot ⟨j,v⟩).trans
    (Inherited.Parallel.incoming_eq (fun i => (child i).pack.layout) j v)

variable (data : ∀ i, RecordData (child i).pack.layout)

omit [Field K] in
/-- Any tested region on the normalized input has exactly the sum of the constituent child loads. -/
theorem input_localRecords (ex : Bool) (test : s.input.layout.Site → Prop) :
    localRecords s.input.layout ex (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) test =
      ∑ i, localRecords (child i).pack.layout ex (data i).prior (data i).payload (fun v => test ⟨i,v⟩) :=
  (Names.localRecords_denseLayout (raw child).layout s.slot ex _ _ test).trans
    (parallel_localRecords (fun i => (child i).pack) ex (fun i => (data i).prior) (fun i => (data i).payload)
      (fun i v => test ⟨i,v⟩))

omit [Field K] in
/-- The largest constituent load bounds the complete input test with the actual fan-in. -/
theorem input_localRecords_le_max (ex : Bool) (test : s.input.layout.Site → Prop) :
    localRecords s.input.layout ex (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) test ≤
      k * Finset.univ.sup (fun i => localRecords (child i).pack.layout ex (data i).prior (data i).payload
        (fun v => test ⟨i,v⟩)) := by
  rw [s.input_localRecords data ex test]
  let count := fun i => localRecords (child i).pack.layout ex (data i).prior (data i).payload (fun v => test ⟨i,v⟩)
  exact (Finset.sum_le_sum (fun i _ => Finset.le_sup (s := Finset.univ) (f := count) (Finset.mem_univ i))).trans_eq
    (by simp [count])

variable (e : PaidIdentity K D m) (q : s.Index e)

/-- The cumulative site fields on the actual stable-order output of this selected histogram. -/
noncomputable def bankRecordData (data : ∀ i, RecordData (child i).pack.layout) : RecordData (s.result e q).pack.layout :=
  ⟨nextPrior e s.input s.label s.perm s.orient (0,false) q (fun v => (data v.1).prior v.2),
   nextPayload e s.input s.label s.perm s.orient (0,false) q (fun v => (data v.1).payload v.2)⟩

private theorem within_of_result_load (result : RecordData (s.result e q).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (old : ∀ i, RecordsWithin (child i) (data i) ex T)
    (load : ∀ t, localRecords (s.result e q).pack.layout ex result.prior result.payload
      (fun v => productTileName d' ((s.result e q).site v) = t) ≤
      loadMultiplier e * s.resultLocalRecords e q ex (fun i => (data i).prior) (fun i => (data i).payload) t) :
    RecordsWithin (s.result e q) result ex (loadMultiplier e*C*k*T) := by
  let prior := fun i => (data i).prior
  let payload := fun i => (data i).payload
  have cap := cert q ex prior payload (T-1) (fun i t => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact old i t)
  rw [show 1+(T-1) = T by omega] at cap
  have unit : 1 ≤ loadMultiplier e := by unfold loadMultiplier; omega
  intro t
  calc
    _ ≤ loadMultiplier e + loadMultiplier e * s.resultLocalRecords e q ex prior payload t := Nat.add_le_add unit (load t)
    _ = loadMultiplier e * (1+s.resultLocalRecords e q ex prior payload t) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ loadMultiplier e * (C*k*T) := Nat.mul_le_mul_left _ (cap t)
    _ = _ := by simp only [Nat.mul_assoc]

/-- The prepared dense geometric certificate bounds every tile of the cumulative result. -/
theorem bankRecordData_within (data : ∀ i, RecordData (child i).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T) (old : ∀ i, RecordsWithin (child i) (data i) ex T) :
    RecordsWithin (s.result e q) (s.bankRecordData e q data) ex (loadMultiplier e*C*k*T) := by
  apply within_of_result_load s data e q _ cert ex T hT old
  intro t
  exact output_load_le e s.input s.label s.perm s.orient (0,false) q ex
    (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) _

variable {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : Fin k × P ↪ Fin np)
    (binName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)
    (programs : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)

/-- The concrete programs installed in public cut order fit the geometric step's per-tile
cap when their child programs fit their own incoming sizes and resource fields. -/
theorem roundSites_within {C : ℕ} (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (old : ∀ i, RecordsWithin (child i) (data i) ex T)
    (incomingChild : ∀ i v, (programs i v).incoming = incoming (child i).pack.layout v)
    (fields : ∀ i v, (programs i v).staticNodes ≤ (data i).prior v ∧ (programs i v).expandedLoad ≤ (data i).payload v)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e s.input s.label s.perm binName s.orient (0,false) q v
      (CutCircuit.denseRows (raw child).layout s.slot) edgeID portID)) :
    let installed := roundSites e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID portID
      (fun v => programs v.1 v.2) cuts
    RecordsWithin (s.result e q) ⟨fun v => (installed v).staticNodes,fun v => (installed v).expandedLoad⟩ ex
      (loadMultiplier e*C*k*T) := by
  intro installed
  apply within_of_result_load s data e q _ cert ex T hT old
  intro t
  exact roundSites_load_le e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID portID
    (fun v => programs v.1 v.2) cuts ex (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2)
    (fun v => (incomingChild v.1 v.2).trans (s.input_incoming v.1 v.2).symm) (fun v => fields v.1 v.2)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q binName edgeID portID cuts _ sorted) _

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInheritedDenseReplay.lean
section

/-! # Cumulative bank records on normalized physical histories

Each saved histogram carries the bank fields from its selected dense sewing step.
The destination cable ordering preserves their tile counts. Replaying the child
ordinals of a flat history thus gives bounds for the public and expanded records
on its actual stored pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive InheritedBank Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- Store the selected histogram's cumulative bank fields under its second dense row ordering. -/
noncomputable def saveBankData (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout) :
    RecordData (view (i.val+1) (F.advance i c q)).pack.layout :=
  let sewn := (F.stage i c).bankRecordData e q data
  transferData (S.stored i c q).symm ⟨sewn.prior, sewn.payload⟩

set_option maxHeartbeats 2000000 in
/-- The destination cable ordering preserves the cumulative bound on every tile. -/
theorem savedBankData_within (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout) (ex : Bool) {T C : ℕ}
    (hT : 0 < T) (cert : (F.stage i c).RecordFactor e C)
    (old : ∀ j, RecordsWithin (view i.val (c j)) (data j) ex T) :
    RecordsWithin (view (i.val+1) (F.advance i c q)) (F.saveBankData S i c q data) ex (loadMultiplier e*C*k*T) := by
  let result := (F.stage i c).result e q
  let sewn := (F.stage i c).bankRecordData e q data
  have cap := (F.stage i c).bankRecordData_within e q data cert ex T hT old
  let tested (f : Fintype (Fin k × Port k P i.val)) :=
    @RecordsWithin D _ _ _ f _ _ _ result sewn ex (loadMultiplier e*C*k*T)
  have raw := (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := k) (b := i.val+1))
    (instFintypeProd (Fin k) (Port k P i.val)))).mpr cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  have sorted := @Names.localRecords_denseLayout D (S.capacity i c q) (Port k P (i.val+1)) (width bits k (i.val+1))
    result.pack.layout (S.number i c q) portFintype ex sewn.prior sewn.payload
    (fun v => productAddress (depth (i.val+1)) (result.site v) = t)
  exact (congrArg (1+·) sorted).le.trans (raw t)

set_option maxHeartbeats 2000000 in
/-- Follow the original child ordinals, sew their bank fields, and save at the selected destination rows. -/
noncomputable def replayBankRecords (S : F.SaveNames) :
    ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
      (_fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat),
      RecordData (F.flatPack n hn flat q).pack.layout
  | 0, _, _, fields, _ => fields 0
  | n+1, hn, flat, fields, q => by
    let i : Fin b := ⟨n, by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let data (j : Fin k) := replayBankRecords S n (by omega) (sub j)
      (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    exact F.saveBankData S i c q.2 data

set_option maxHeartbeats 2000000 in
/-- Per-tile cap for the cumulative bank fields of every attained dense histogram. -/
theorem replayBankRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (fields i) ex T) (q : F.FlatHist n hn flat) :
    RecordsWithin (F.flatPack n hn flat q) (F.replayBankRecords S n hn flat fields q) ex
      ((1+∑ i, loadMultiplier e*C i*k)^n*T) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, replayBankRecords]
    exact old 0
  | succ n ih =>
    let i : Fin b := ⟨n, by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let data (j : Fin k) := F.replayBankRecords S n (by omega) (sub j)
      (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    let factor := 1+∑ i, loadMultiplier e*C i*k
    have child (j : Fin k) : RecordsWithin (view n (c j)) (data j) ex (factor^n*T) :=
      ih (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (fun x => old _) (q.1 j)
    have pos : 0 < factor^n*T := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0 < 1) _) _) hT
    have saved := F.savedBankData_within S i c q.2 data ex pos (cert i c) child
    have stage_le : loadMultiplier e*C i*k ≤ factor :=
      (single_le_sum (f := fun j => loadMultiplier e*C j*k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (Nat.le_add_left _ _)
    intro t
    apply (saved t).trans
    exact (Nat.mul_le_mul_right (factor^n*T) stage_le).trans_eq (by dsimp only [factor]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryPrivateSites.lean
section

/-! # Private site tapes on the selected normalized history

Parallel composition and cable sorting keep each site's private work in place.
Sewing appends the sorted physical intervals at each old site and installs the
origin, terminal and paid programs at the newly created sites. Following the
actual child indices therefore keeps a complete observation fiber from each
site's birth to its saved terminal tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- A current site program, its intrinsic program at birth and its installed interval history. -/
structure Site.Lineage (inc : ℕ) where
  /-- Intrinsic bottom, origin, terminal or paid program. -/
  birth : Site
  /-- Current executable private program. -/
  program : Site
  /-- True successive interval installs from birth to this state. -/
  retention : birth.Retention program
  /-- All physical incidence words have their actual current extent. -/
  size : program.incoming = inc

/-- Start at the site's intrinsic program with its independent private choices. -/
def Site.Lineage.start (s : Site) {inc : ℕ} (h : s.incoming = inc) : Site.Lineage inc := ⟨s,s,.refl s,h⟩

/-- Reindex the incidence width while leaving the full private program and its history in place. -/
def Site.Lineage.castWidth {m n : ℕ} (s : Site.Lineage m) (h : m = n) : Site.Lineage n :=
  ⟨s.birth,s.program,s.retention,s.size.trans h⟩

open Crossing

/-- Actual installed private programs at every host of a network. -/
noncomputable abbrev Site.Programs {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits) :=
  (v : N.Site) → Site.Lineage (Inherited.incoming N v)

/-- Reindex the synthesized finite-port instance at a recursive boundary. -/
theorem incoming_instances {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (v : N.Site)
    {f g : Fintype P} : @Inherited.incoming D P f bits N v = @Inherited.incoming D P g bits N v :=
  congrArg (fun i => @Inherited.incoming D P i bits N v) (Subsingleton.elim f g)

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical

attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

private noncomputable abbrev oldEdge := CutCircuit.denseRows (raw child).layout s.slot
private noncomputable abbrev cuts (v : s.input.layout.Site) :=
  Layer.orderedCuts s.input (oldEdge s) portID v e s.label s.perm seedName s.orient (0,false) q edgeID

/-- The complete bank installed at all actual retained and newly born sites on this histogram. -/
noncomputable def privatePrograms : Site.Programs (s.result e q).pack.layout := by
  let previous : s.input.layout.Site → Site := fun v => (old v.1 v.2).program
  let actual := roundSites e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID previous (cuts e s q edgeID portID seedName)
  intro v
  rcases v with v | fresh
  · let prior := old v.1 v.2
    have size := prior.size.trans (s.input_incoming v.1 v.2).symm
    exact ⟨prior.birth,actual (.inl v),
      orderedRetention e s.input s.label s.perm seedName s.orient (0,false) q v (oldEdge s) edgeID portID prior.retention size,rfl⟩
  · exact Site.Lineage.start (actual (.inr fresh))
      (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q seedName position
        siteID edgeID portID previous _ (.inr fresh))

/-- Old work and the original program follow the genuine retained host of the public stage. -/
theorem privatePrograms_birth (v : (raw child).layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position
      ((normalizedStage e s q).site v)).birth = (old v.1 v.2).birth := rfl

end Stage

section Storage

variable {E : ℕ} {Q : Type} {widths : Q → ℕ} (p saved : PlacedPack D Q widths K I d)
    (edges : p.pack.layout.Edge ↪ Fin E) (stored : saved = p.dense edges)

/-- The actual second cable sort and the equality transporting it to the saved state. -/
noncomputable def privateStorage : Storage p.pack.layout saved.pack.layout := by
  rw [stored]
  exact Storage.dense _ edges

/-- Transport all installed programs through the second cable sort. Finiteness instances
for the same nested ports may be synthesized differently on the two sides. -/
noncomputable def carryPrivatePrograms {fin fin' : Fintype Q}
    (old : @Site.Programs D Q fin widths p.pack.layout) : @Site.Programs D Q fin' widths saved.pack.layout := by
  subst saved
  letI := fin
  exact fun v => (old v).castWidth ((dense_incoming p.pack.layout edges v).symm.trans (incoming_instances _ _))

omit [NeZero D] [Field K] in
/-- The site's birth program is carried by the very same saved host as the exterior ancestry. -/
theorem carryPrivatePrograms_birth {fin fin' : Fintype Q}
    (old : @Site.Programs D Q fin widths p.pack.layout) (v : p.pack.layout.Site) :
    (carryPrivatePrograms p saved edges stored (fin' := fin') old
      ((privateStorage p saved edges stored).site v)).birth = (old v).birth := by
  subst saved
  rfl

end Storage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames)

/-- The site, port and seed rows of the actual public serializer on each selected output.
Its cable directory comes from the very same dense save as the state transition. -/
structure SiteRows where
  /-- Number of public site rows on this output. -/
  nSite : ∀ i (c : Fin k → A i.val), (F.stage i c).Index e → ℕ
  /-- Site injection emitted on that histogram. -/
  sites : ∀ i c (q : (F.stage i c).Index e), ((F.stage i c).result e q).pack.layout.Site ↪ Fin (nSite i c q)
  /-- Width of the current nested port directory. -/
  nPort : ℕ → ℕ
  /-- Rows of the actual current ports. -/
  ports : ∀ i, Port k P i ↪ Fin (nPort i)
  /-- Seed names used in this round's stable interval row order. -/
  seeds : ∀ i : Fin rounds, ((I → Deck (depth (i.val+1)+1)) × Bin i) → ℕ

variable (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Carry the entire selected sewn site program through the actual dense cable save. -/
noncomputable def savePrivatePrograms (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout) :
    Site.Programs (view (i.val+1) (F.advance i c q)).pack.layout := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q)
    (rows.ports (i.val+1)) (rows.seeds i) number
  exact carryPrivatePrograms (st.result e q) _ (store.number i c q) (store.stored i c q) next

/-- Host transport at the second dense save in the attained history. -/
noncomputable def siteStorage : DenseReplay.Saved F := fun i c q =>
  privateStorage ((F.stage i c).result e q) _ (store.number i c q) (store.stored i c q)

/-- The private birth program and exterior port lineage follow the same concrete saved host. -/
theorem savePrivatePrograms_birth (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (v : (raw (fun j => view i.val (c j))).layout.Site) :
    (F.savePrivatePrograms store rows number i c q old
      ((F.siteStorage store i c q).site ((normalizedStage e (F.stage i c) q).site v))).birth =
      (old v.1 v.2).birth :=
  (carryPrivatePrograms_birth _ _ _ _ _ _).trans
    ((F.stage i c).privatePrograms_birth e q old _ _ _ _ _ v)

/-- Full private programs, including all earlier work tapes, on every attained saved histogram. -/
noncomputable def replayPrivatePrograms :
    (n : ℕ) → (hn : n ≤ rounds) → (a : Leaves k (A 0) n) →
    (initial : ∀ v : (parallelLeaves (fun x => (view 0 x).pack) n a).layout.Site, Site.Lineage
      (incoming (parallelLeaves (fun x => (view 0 x).pack) n a).layout v)) →
    (q : (F.system.histories n hn a).Index) →
    Site.Programs (view n (RowTrace.state F.system n hn a q)).pack.layout
  | 0, _, _, initial, _ => fun v => (initial v).castWidth (incoming_instances _ _)
  | n+1, hn, a, initial, q => by
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let old (j : Fin k) := replayPrivatePrograms n hl.le (a j) (fun v =>
      (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))) (q.1 j)
    exact F.savePrivatePrograms store rows number i c q.2 old

/-- Every original private bank has exactly its original birth program at the actual
saved host of this full selected histogram. Newly inserted sites do not disturb its prefix. -/
theorem replayPrivatePrograms_birth (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (q : (F.system.histories n hn a).Index)
    (v : (parallelLeaves (fun x => (view 0 x).pack) n a).layout.Site) :
    (F.replayPrivatePrograms store rows number n hn a initial q
      ((normalizedAncestry F (F.siteStorage store) n hn a q).site v)).birth = (initial v).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let src (j : Fin k) (w : (children j).Site) := (initial ⟨j,w⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j w))
    let old := fun j : Fin k => F.replayPrivatePrograms store rows number n hl.le (a j) (src j) (q.1 j)
    let here := (normalizedAncestry F (F.siteStorage store) n hl.le (a v.1) (q.1 v.1)).site v.2
    exact (F.savePrivatePrograms_birth store rows number i c q.2 old ⟨v.1,here⟩).trans
      (ih hl.le (a v.1) (src v.1) (q.1 v.1) v.2)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySiteModelRows.lean
section

/-! # Cable and port names carried by the private-program replay

Each state has the physical row names read by its successor. The child's
rectangular cable index is the one sorted by the public stage, and the
attained successor carries the sparse row IDs of the stage's second save.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Packing Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (directory : F.SiteRows)

/-- Actual capacity and sparse row witnesses of a coherent private-site traversal. -/
structure SiteModelRows where
  /-- Rectangular cable capacity at each level of the saved program. -/
  capacity : ℕ → ℕ
  /-- Cable identifiers actually used in each attained state. -/
  edges : ∀ n (x : A n), (view n x).pack.layout.Edge ↪ Fin (capacity n)
  /-- The parallel rectangle has one block for every selected child. -/
  inputCap : ∀ i c, (F.stage i c).rowCount = k*capacity i.val
  /-- Public cable slots are the same parallel block-and-row indices as in the child models. -/
  inputRows : ∀ i c z, ((F.stage i c).slot z).val = (parallelName (fun j => edges i.val (c j)) z).val
  /-- The destination's rectangular capacity agrees with the dense-save receipt. -/
  savedCap : ∀ i c q, capacity (i.val+1) = store.capacity i c q
  /-- Public IDs on the saved state are the actual occupied sparse result cable IDs. -/
  savedRows : ∀ i c q, HEq (edges (i.val+1) (F.advance i c q))
    (CutCircuit.denseRows ((F.stage i c).result e q).pack.layout (store.number i c q))
  /-- Exterior port rows have the parallel copy-block capacity. -/
  portCap : ∀ i : Fin b, directory.nPort (i.val+1) = k*directory.nPort i.val
  /-- Each copy has its original exterior ports at the actual offset assigned to that copy. -/
  portRows : ∀ (i : Fin b) u, (directory.ports (i.val+1) u).val =
    (Inherited.Parallel.portRows k (directory.ports i.val) u).val

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankCoupledReplay.lean
section

/-! # Coupled replay of site programs and their numerical record fields

Each physical program and its bank record use the same child tuple, public
histogram ordinal and destination cable ordering. A relation on the program
and its own two scalar fields therefore propagates at every physical host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Put each flat input occurrence's two fields at its own sites in the parallel leaf network. -/
noncomputable def parallelLeafData (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)) :
    ∀ (n : ℕ) (flat : Fin (k^n) → A 0) (_data : ∀ j, RecordData (view 0 (flat j)).pack.layout),
    RecordData (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout
  | 0, _, data => data 0
  | n+1, flat, data =>
    let sub (j : Fin k) := parallelLeafData view n (fun x => flat (copyIndex k n (j,x))) (fun x => data (copyIndex k n (j,x)))
    ⟨fun v => (sub v.1).prior v.2,fun v => (sub v.1).payload v.2⟩

omit [NeZero D] [Field K] in
private theorem carry_related {Q : Type} {widths : Q → ℕ} {d E : ℕ} {fin fin' : Fintype Q}
    (p saved : PlacedPack D Q widths K I d) (edge : p.pack.layout.Edge ↪ Fin E) (h : saved = p.dense edge)
    (old : @Site.Programs D Q fin widths p.pack.layout) (data : RecordData p.pack.layout)
    (R : Site → ℕ → ℕ → Prop) (good : ∀ v, R (old v).program (data.prior v) (data.payload v)) :
    let pr := carryPrivatePrograms p saved edge h (fin' := fin') old
    let fields := transferData h.symm ⟨data.prior,data.payload⟩
    ∀ v, R (pr v).program (fields.prior v) (fields.payload v) := by subst saved; exact good

variable (R : ℕ → Site → ℕ → ℕ → Prop)

/-- A relation between the newly installed program and the fields on that same site
survives the program's actual second dense save. -/
theorem savePrivatePrograms_bankRelation (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout)
    (good : ∀ v, let s := F.stage i c
      let pr := s.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
      let fields := s.bankRecordData e q data
      R (i.val+1) (pr v).program (fields.prior v) (fields.payload v)) :
    let pr := F.savePrivatePrograms store rows number i c q old
    let fields := F.saveBankData store i c q data
    ∀ v, R (i.val+1) (pr v).program (fields.prior v) (fields.payload v) := by
  exact carry_related _ _ _ (store.stored i c q) _ _ _ good

set_option maxHeartbeats 2000000 in
/-- Follow the literal program and numerical record recursions on the original flat
history ordinal. The relation may depend on both scalar fields of each physical site. -/
theorem replayPrivatePrograms_bankRelation
    (step : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
      (data : ∀ j, RecordData (view i.val (c j)).pack.layout),
      (∀ j v, R i.val (old j v).program ((data j).prior v) ((data j).payload v)) →
      ∀ v, let s := F.stage i c
           let pr := s.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
           let fields := s.bankRecordData e q data
           R (i.val+1) (pr v).program (fields.prior v) (fields.payload v))
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (data : ∀ j, RecordData (view 0 (flat j)).pack.layout)
    (initial : Site.Programs (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout)
    (base : ∀ v, let fields := parallelLeafData view n flat data
      R 0 (initial v).program (fields.prior v) (fields.payload v)) (q : F.FlatHist n hn flat) :
    let pr := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) initial q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, R n (pr v).program (fields.prior v) (fields.payload v) := by
  induction n with
  | zero =>
    intro pr fields v
    change R 0 (initial v).program ((data 0).prior v) ((data 0).payload v)
    exact base v
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let a (j : Fin k) := leavesEquiv k _ n (sub j)
    let c (j : Fin k) := RowTrace.state F.system n (by omega) (a j) (q.1 j)
    let networks := fun j : Fin k => (parallelLeaves (fun a => (view 0 a).pack) n (a j)).layout
    let src (j : Fin k) (v : (networks j).Site) := (initial ⟨j,v⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq networks j v))
    let subData (j : Fin k) (x : Fin (k^n)) := data (copyIndex k n (j,x))
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n (by omega) (a j) (src j) (q.1 j)
    let fields (j : Fin k) := F.replayBankRecords store n (by omega) (sub j) (subData j) (q.1 j)
    have good (j : Fin k) (v) : R n (old j v).program ((fields j).prior v) ((fields j).payload v) :=
      ih (by omega) (sub j) (subData j) (src j) (fun u => base ⟨j,u⟩) (q.1 j) v
    exact F.savePrivatePrograms_bankRelation store rows number R i c q.2 old fields (step i c q.2 old fields good)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInheritedDenseEpochs.lean
section

/-! # Cumulative bank records on complete normalized physical epochs

The measured normalized machine supplies the record factor of each chosen
stage and both public cable orderings. Initial subdivision and final rounding
put its cumulative fields on the actual expansion ordinals and routed sites.
The same per-epoch factor then applies throughout the outer physical tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Epoch Epoch.Round Shortening.Adaptive Packing.InheritedBank
open scoped Classical Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

/-- Fixed factor for the cumulative fields after a full normalized site epoch. -/
noncomputable def SiteSchedule.bankRecordFactor (S : SiteSchedule e) :=
  epochRecordFactor (Cube D) S.budget S.radius (fun i => loadMultiplier e*(S.source.pattern i).record*S.fanIn) S.finalCap

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route) (fields : ∀ i, RecordData (input i).layout)

/-- Cumulative fields at a given stored histogram over any subarray of the genuine input occurrences. -/
noncomputable def partialBankFields (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) : RecordData (Mch.F.flatPack n hn (run.flat ∘ pick) q).pack.layout :=
  Mch.F.replayBankRecords Mch.saveNames n hn (run.flat ∘ pick)
    (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i))) q

/-- Every chosen intermediate ordinal inherits the actual subdivided input cap, followed
by one normalized bank multiplier per selected stage. -/
theorem partialBankFields_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) :
    RecordsWithin (Mch.F.flatPack n hn (run.flat ∘ pick) q) (run.partialBankFields fields n hn pick q) ex
      ((1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n *
        ((1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*(1+M))) := by
  have hin := run.inputFields_bound fields ex M hm
  let init := (1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*(1+M)
  exact Mch.F.replayBankRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records ex init
    (by dsimp [init]; positivity) n hn (run.flat ∘ pick)
    (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i)))
    (fun i => (run.initialSites (pick i)).installedData_within _ ex M (hin (pick i))) q

/-- Cumulative fields of the normalized execution's original flattened summand. -/
noncomputable def expansionBankRecords (j : Fin run.expansion.terms) : RecordData (run.expansion.pack j).layout :=
  let result := run.partialBankFields fields S.rounds le_rfl id (run.enum j)
  ⟨result.prior,result.payload⟩

/-- The flat summand's original ordinal and actual terminal site motion obey the fixed
cumulative bank factor on each routed tile. -/
theorem expansionBankRecords_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) (j : Fin run.expansion.terms) (t) :
    1+localRecords (run.expansion.pack j).layout ex (run.expansionBankRecords fields j).prior
      (run.expansionBankRecords fields j).payload (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤
        S.bankRecordFactor*(1+M) := by
  let q := run.enum j
  let result := run.partialBankFields fields S.rounds le_rfl id q
  have replay := run.partialBankFields_bound fields ex M hm S.rounds le_rfl id q
  have rounded := flat_output_record_bound (Mch.F.terminal run.flat q) (run.out q) result ex (by positivity) replay t
  exact rounded.trans_eq (by unfold SiteSchedule.bankRecordFactor epochRecordFactor; ring)

end SiteExecution
end PackedHistoryCircuit.Normalized

namespace Packing.PhysicalEpochs.ExecutedRecords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical
open private cap_reindex from OAI.Computability.BorderVNP.CellPrivateProcedure
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable (U : Factory.Dense.Programs S) {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start)

/-- Feed each normalized epoch's actual cumulative fields into the next epoch of the outer tree. -/
noncomputable def denseBankRecordStep (t : ℕ)
    (child : Fin (S.fanIn^S.rounds) → (Factory.ofDenseSchedule U).State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout) :
    (Factory.ofDenseSchedule U).RecordStep child data ((Factory.ofDenseSchedule U).epoch deep t child) S.bankRecordFactor := by
  let F := Factory.ofDenseSchedule U
  by_cases ht : t < T
  · let input := fun i => (child i).pack
    let route := fun i => reindexRoutes (F.levels deep ht).2.2.symm (child i).route
    let actual := U.run _ (F.levels deep ht).1 _ _ input route
    let H := actual.expansion
    let Z : ProfileSum (F.State bits start (t+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep t child = Z from dite_eq_left ht]
    refine ⟨actual.expansionBankRecords data,?_⟩
    intro ex B hc j
    have hchild (i) := (cap_reindex (child i).route (F.levels deep ht).2.2.symm (data i) ex B).mpr (hc i)
    have hfan : 0 < F.fan := pow_pos S.positiveFanIn _
    have hpos := hchild ⟨0,hfan⟩ 1
    have hB : 1+(B-1) = B := by omega
    let tested (f : Fintype (Port F.fan P (t+1))) := @SiteCap D K _ _ f _ _ _ _
      (Z.term j).pack (Z.term j).route (actual.expansionBankRecords data j) ex (S.bankRecordFactor*B)
    apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := F.fan) (b := t+1))
      (instFintypeProd (Fin F.fan) (Port F.fan P t)))).mpr
    apply (cap_reindex (H.routes j) (F.levels deep ht).2.1 _ ex _).mpr
    intro tile
    have bound := actual.expansionBankRecords_bound data ex (B-1) (fun i x => by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact hchild i x) j tile
    rwa [hB] at bound
  · let Z : ProfileSum (F.State bits start (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep t child = Z from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

/-- The schedule's cumulative bank factor bounds every attained normalized outer history
at every routed site tile after any number of complete epochs. -/
theorem denseBankHistory_bound (bottom : (Factory.ofDenseSchedule U).State bits start 0)
    (base : RecordData bottom.pack.layout) (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.route base ex B)
    (t : ℕ) (j : ((Factory.ofDenseSchedule U).histories deep bottom t).Index) :
    SiteCap (((Factory.ofDenseSchedule U).histories deep bottom t).term j).route
      ((Factory.ofDenseSchedule U).historyRecords deep (denseBankRecordStep U deep) bottom base t j) ex (S.bankRecordFactor^t*B) :=
  (Factory.ofDenseSchedule U).historyRecords_bound deep (denseBankRecordStep U deep) bottom base ex B hbase t j

end Packing.PhysicalEpochs.ExecutedRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankEpochFactors.lean
section

/-! # Fixed record multipliers for an actual installed site epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing InheritedBank
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- One uniform factor for a complete outer epoch of genuinely stored public site programs. -/
noncomputable def SiteSchedule.publicProgramFactor := 1040*S.bankRecordFactor

/-- A partial sequence of inner stages and its initial subdivision fit the full
epoch factor, before the terminal route is applied. -/
theorem SiteSchedule.partialProgramFactor_le (n : ℕ) (hn : n≤S.rounds) (B : ℕ) :
    (1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n*
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) ≤
      S.publicProgramFactor*B := by
  let f := 1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn
  let subdiv := 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
  let b := 1040*subdiv*B
  have hf : 0 < f := Nat.add_pos_left (by decide : 0 < 1) _
  apply (Nat.mul_le_mul_right b (Nat.pow_le_pow_right hf hn)).trans
  apply (Nat.le_mul_of_pos_left (f^S.rounds*b) (show 0 < 1+S.finalCap by omega)).trans_eq
  change (1+S.finalCap)*(f^S.rounds*(1040*subdiv*B)) = 1040*((1+S.finalCap)*f^S.rounds*subdiv)*B
  ring

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkReplay.lean
section

/-! # Propagating the installed private programs along the actual encoded tree

The induction follows the canonical histogram guess for each node. The
child program arrays are those of the true geometric replay, including
the change of external port indexing at a parallel boundary. The output
is the evaluated Boolean circuit on that guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Diagonal.ExternalSew Diagonal.CellEntries
open Epoch.Round VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable (codec : Codec F.system G) (step : Steps k b W G)

/-- A property of both the physical output words and the complete private
program family installed at this particular state. -/
abbrev PrivateOutput (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
    (W : ℕ → Type) := ∀ n (a : A n), Site.Programs (view n a).pack.layout → (W n → Bool) → Prop

variable (read : PrivateOutput view W)

/-- Restrict the installed initial bank to one child of the current parallel
leaf collection, keeping the exact width transport used by the private replay. -/
noncomputable def privateChild {n : ℕ} (a : Leaves k (A 0) (n+1))
    (initial : Site.Programs (parallelLeaves (fun t => (view 0 t).pack) (n+1) a).layout) (j : Fin k) :
    Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n (a j)).layout :=
  let children := fun i : Fin k => (parallelLeaves (fun t => (view 0 t).pack) n (a i)).layout
  fun v => (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))

variable {σ : Type} [Fintype σ] (x : σ → Bool)

/-- Leaf widths are supplied by the actual initial-bank circuits. -/
def PrivateLeaves : (n : ℕ) → (a : Leaves k (A 0) n) →
    Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n a).layout →
    Leaves k (Frame σ (W 0)) n → Prop
  | 0, a, initial, f => read 0 a (fun v => (initial v).castWidth (incoming_instances _ _)) (f.eval x)
  | n+1, a, initial, fs => ∀ j, PrivateLeaves n (a j) (privateChild a initial j) (fs j)

/-- Apply the verified successor readback on each real node in order. Its
predecessor banks are exactly those of the recursively installed programs.
Every earlier rectangle is a shared subcircuit of the result. -/
theorem private_output
    (next : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (programs : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (y : Fin k → W i.val → Bool),
      (∀ j, read i.val (c j) (programs j) (y j)) →
      read (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q programs)
        (fun z => (step i.val i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word i.val i.isLt c q)) (.inl z)))
    (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n a).layout)
    (fs : Leaves k (Frame σ (W 0)) n) (h : PrivateLeaves read x n a initial fs)
    (q : (F.system.histories n hn a).Index) :
    read n (RowTrace.state F.system n hn a q) (F.replayPrivatePrograms store rows number n hn a initial q)
      (output step n hn fs x (encode codec n hn a q)) := by
  induction n with
  | zero =>
    rw [show output step 0 hn fs x (encode codec 0 hn a q) = fs.eval x from output_zero step fs x _]
    exact h
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let c (j : Fin k) := RowTrace.state F.system n i.isLt.le (a j) (q.1 j)
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n i.isLt.le (a j)
      (privateChild a initial j) (q.1 j)
    let y (j : Fin k) := output step n i.isLt.le (fs j) x (encode codec n i.isLt.le (a j) (q.1 j))
    have ok (j : Fin k) : read n (c j) (old j) (y j) := ih i.isLt.le (a j) _ (fs j) (h j) (q.1 j)
    have hout : output step (n+1) hn fs x (encode codec (n+1) hn a q) =
        fun z => (step n i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word n i.isLt c q.2)) (.inl z) :=
      funext (output_succ step n hn fs x (encode codec (n+1) hn a q))
    rw [hout]
    exact next i c q.2 old y ok

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEpochScales.lean
section

/-! # Choosing the two epoch exponents for the calibrated public schedule

The record multiplier, cover loss, copy multiplicity, and sparse row multiplier
come from the same finite schedule. The choices accommodate any further fixed
growth factor of the public program before any input length is supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit.Normalized Packing Cover Epoch
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- The number of source copies combined by the complete epoch. -/
def epochCopies (S : SiteSchedule e) := S.fanIn ^ S.rounds

/-- The multiplicative loss of tile count from the actual congruence drop. -/
def epochCoverLoss (S : SiteSchedule e) := CoverScale.factor (Cube D) ^ S.drop

/-- The row expansion including subdivision stripes and all seed rectangles. -/
noncomputable def epochRowFactor (S : SiteSchedule e) :=
  Shortening.PublicCapacity.epochFactor e S.fanIn S.rounds ⌈S.budget / S.radius⌉₊
    (Finset.univ.sup fun i => Fintype.card (S.source.pattern i).bins.Bin)

/-- The product inside the logarithm in (7.1), enlarged to cover the public
rectangular arrays and an additional fixed program multiplier. -/
noncomputable def epochGrowth (S : SiteSchedule e) (extra : ℕ) :=
  max (2 * epochCopies S * epochCoverLoss S * (1+S.recordFactor))
    (max (epochRowFactor S) (max (S.bankRecordFactor+1) (extra+1)))

theorem epochCopies_pos (S : SiteSchedule e) : 1 ≤ epochCopies S :=
  Nat.one_le_pow _ _ S.positiveFanIn

theorem epochCoverLoss_pos (S : SiteSchedule e) : 1 ≤ epochCoverLoss S :=
  Nat.one_le_pow _ _ (CoverScale.one_lt_factor (Cube D)).le

theorem epochGrowth_bounds (S : SiteSchedule e) (extra : ℕ) :
    1 ≤ epochGrowth S extra ∧ epochCopies S ≤ epochGrowth S extra ∧
    epochCoverLoss S ≤ epochGrowth S extra ∧ S.recordFactor ≤ epochGrowth S extra ∧
    epochRowFactor S ≤ epochGrowth S extra ∧ extra ≤ epochGrowth S extra := by
  have hc := epochCopies_pos S
  have hq := epochCoverLoss_pos S
  have h1 : epochCopies S ≤ 2 * epochCopies S * epochCoverLoss S :=
    (show epochCopies S ≤ 2*epochCopies S by omega).trans (Nat.le_mul_of_pos_right _ hq)
  have h2 : epochCoverLoss S ≤ 2 * epochCopies S * epochCoverLoss S :=
    Nat.le_mul_of_pos_left _ (by omega)
  let M := 2 * epochCopies S * epochCoverLoss S * (1+S.recordFactor)
  have h3 : 2 * epochCopies S * epochCoverLoss S ≤ M :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 1+S.recordFactor ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : M ≤ epochGrowth S extra := le_max_left ..
  have h6 : max (epochRowFactor S) (max (S.bankRecordFactor+1) (extra+1)) ≤ epochGrowth S extra := le_max_right ..
  omega

/-- Conditions on the rational parameters picked before the stretch exponents. -/
structure EpochScales (S : SiteSchedule e) (a extra : ℕ) where
  /-- Exponent of the initial pack multiplicity. -/
  α : ℚ
  /-- Epoch rate per binary logarithm of processor length. -/
  τ : ℚ
  alpha_pos : 0 < α
  alpha_cube : (α : ℝ) * a < 1 / 10^6
  alpha_small : (α : ℝ) < 1/1000
  tau_pos : 0 < τ
  tau_small : (τ : ℝ) < α/100
  growth : (τ : ℝ) * Real.logb 2 (epochGrowth S extra) < α/10

/-- All growth factors are chosen from the calibrated schedule before the
rational parameters. The cube dimension can be any previously chosen positive integer. -/
theorem exists_epochScales (S : SiteSchedule e) (a extra : ℕ) (ha : 1 ≤ a) :
    Nonempty (EpochScales S a extra) := by
  have hG : 1 ≤ (epochGrowth S extra : ℝ) := by exact_mod_cast (epochGrowth_bounds S extra).1
  obtain ⟨α,τ,ha0,ha1,ht0,ht1,hg⟩ := TeamScales.exists_epoch_scales a ha hG
  have harp : 0 < (α : ℝ) := by exact_mod_cast ha0
  have ar : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have ax : (α : ℝ) < (1/10)/(10^5*(a:ℝ)) := by
    have lifted := (Rat.cast_lt (K := ℝ)).mpr ha1
    push_cast at lifted
    exact lifted
  have ax' := (lt_div_iff₀ (show 0 < 10^5*(a:ℝ) by positivity)).mp ax
  have cube : (α : ℝ)*a < 1/10^6 := by linarith
  have small := mul_le_mul_of_nonneg_left ar harp.le
  exact ⟨⟨α,τ,ha0,cube,by linarith,ht0,by exact_mod_cast ht1,hg⟩⟩

/-- The same saving applies to every fixed positive subfactor of (7.1). -/
theorem EpochScales.rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    {c : ℕ} (hc : 1 ≤ c) (bound : c ≤ epochGrowth S extra) :
    (s.τ : ℝ)*Real.logb 2 c ≤ (s.α : ℝ)/10 := by
  have hτ : 0 ≤ (s.τ : ℝ) := by exact_mod_cast s.tau_pos.le
  have hlog := Real.logb_le_logb_of_le (by norm_num : 1 < (2:ℝ))
    (by exact_mod_cast (zero_lt_one.trans_le hc) : 0 < (c:ℝ))
    (by exact_mod_cast bound : (c:ℝ) ≤ epochGrowth S extra)
  exact (mul_le_mul_of_nonneg_left hlog hτ).trans s.growth.le

/-- The enlarged private descriptors carried by the dense bank construction
use the same saving as the original public records. -/
theorem EpochScales.bank_rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra) :
    (s.τ:ℝ)*Real.logb 2 (S.bankRecordFactor+1 : ℕ) ≤ (s.α:ℝ)/10 := by
  apply s.rate (by omega)
  exact (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPublicNodes.lean
section

/-!
# The public part of each sparse site directory

A public entry names each stored one-copy box. Its factors and sweeps are
delivered privately. The public serializer counts the row fields, wiring
guards, and box names throughout the same stable sorting and sewing history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- Words and guards of the public records and one public name per opaque box. -/
def Site.publicNodes (s : Site) : ℕ :=
  (Packet.fieldList Packet.record s.rows).length + Directory.recordNodes s.rows + s.boxes.length

/-- Every serialized public row word is included in the public bound. -/
theorem Site.packetRows_le_publicNodes (s : Site) :
    (Packet.fieldList Packet.record s.rows).length ≤ s.publicNodes := by unfold publicNodes; omega

/-- The bound on the full stored program also bounds its public fields. -/
theorem Site.publicNodes_le_staticNodes (s : Site) : s.publicNodes ≤ s.staticNodes := by
  unfold publicNodes staticNodes Directory.tableNodes
  omega

/-- Adding intervals costs only their public equalities and guards. The old
opaque table contents and one-copy sweeps are carried separately. -/
theorem Site.publicNodes_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).publicNodes = s.publicNodes + 1034*cuts.length := by
  have h := s.staticNodes_retain n cuts
  simp only [Site.staticNodes,s.retain_blocks,show (s.retain n cuts).boxes = s.boxes from rfl] at h
  unfold publicNodes
  rw [show (s.retain n cuts).boxes = s.boxes from rfl]
  omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- A physical sorting and sewing stage propagates the public count even when
the immutable private arrays at retained sites are much larger than the
input public allowance. A new template site has a fixed birth charge. -/
theorem roundSites_public_charged (prior : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).publicNodes ≤ prior v)
    (hlen : ∀ v, (cuts v).length = tieRows (L e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).publicNodes ≤
      nextPrior e p bin perm positive first q prior v := by
  change SiteShape e p S at v
  rcases v with v | v
  · dsimp only [roundSites,nextPrior,Sum.elim_inl]
    rw [Site.publicNodes_retain,hlen]
    exact Nat.add_le_add (hold v) (Nat.mul_le_mul_right _ (by decide : 1034 ≤ 1100))
  · have hs := roundSites_charged e p bin perm positive first q binName position siteID edgeID portID old cuts
      (fun u => (old u).staticNodes) (fun u => (old u).expandedLoad) hin (fun _ => ⟨le_rfl,le_rfl⟩) hlen (.inr v)
    exact (Site.publicNodes_le_staticNodes _).trans hs.1

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInheritedScalarCapacity.lean
section

/-! # Scalar capacities of retained site banks

The private payload and the current incoming words at a site occupy separate
parts of its expanded record count. After sewing, that payload includes the
previous incoming words as well as the previous private bank. The resulting
regional bound covers the full address range of a retained interval tie.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Epoch
open private localRecords_mono from OAI.Computability.BorderVNP.ShortenEpochSampleMean

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- A region containing a site counts at least its mandatory box descriptor. -/
theorem one_le_region (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site)
    (test : N.Site → Prop) (hv : test v) : 1 ≤ localRecords N ex prior payload test :=
  (one_le_siteRecords N ex prior payload v).trans
    (localRecords_mono N ex prior payload (fun _ h => h ▸ hv))

/-- Expanded regional records pay for the private payload and the distinct incoming words together. -/
theorem payload_incoming_le (prior payload : N.Site → ℕ) (v : N.Site)
    (test : N.Site → Prop) (hv : test v) :
    payload v + Inherited.incoming N v ≤ localRecords N true prior payload test := by
  let zero := fun _ : N.Site => 0
  have wires : Inherited.incoming N v ≤ localRecords N true zero zero (fun u => u = v) :=
    CellAddresses.wireCapacity_le N id v zero zero
  have boxes := exchange_site_records N true zero zero prior payload v
  change localRecords N true prior payload (fun u => u = v) + 1 =
    localRecords N true zero zero (fun u => u = v) + (prior v + (1 + payload v)) at boxes
  apply le_trans _ (localRecords_mono N true prior payload (s := fun u => u = v) (fun _ h => h ▸ hv))
  omega

end Packing.InheritedBank

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep InheritedBank

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    (e : PaidIdentity K D m) (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- The scalar extent used by a retained tie fits in any tested region containing its old site. -/
theorem retained_extent_le (old : p.layout.Site) (s : Site) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout old) (hwork : s.work ≤ payload old)
    (test : (G e p bin perm positive first q).Site → Prop) (hmem : test (.inl old)) :
    max 1 (s.size + incoming (G e p bin perm positive first q) (.inl old)) ≤
      localRecords (G e p bin perm positive first q) true (nextPrior e p bin perm positive first q prior)
        (nextPayload e p bin perm positive first q payload) test := by
  let L := G e p bin perm positive first q
  let hist := nextPrior e p bin perm positive first q prior
  let pay := nextPayload e p bin perm positive first q payload
  apply max_le (one_le_region L true hist pay (.inl old) test hmem)
  apply le_trans _ (payload_incoming_le L hist pay (.inl old) test hmem)
  apply Nat.add_le_add_right
  rw [Site.size, hin, incoming_eq_widths p.layout old]
  exact Nat.add_le_add_right hwork _

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
