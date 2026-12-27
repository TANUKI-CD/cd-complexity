-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.CubeLabelISAEdgeRows
import OAI.Computability.BorderVNP.CubeScatterPaddingSetup
import OAI.Computability.BorderVNP.PrivatePlacementProof
import OAI.Computability.BorderVNP.CubeISARowAccumDecoder
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout

-- OAI/Computability/BorderVNP/CubeScatterPadding.lean
section

/-! # Exact native check of all padding owned by the executing team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM HostScatter Finset

/-- A single owned endpoint stages the actual metadata and verifies its unused interval. -/
def endpoint (side : Bool) : Code :=
  .seq (ownerStep side) (.ifEq 33 29 (.seq (cacheStep side) bits) .nop)

/-- Complete finite instruction fragment from the published frame. -/
def verify : Code := .seq setup (forPairs endpoint)

/-- This fixed constant covers the two metadata stages, owner branch and bit-loop initialization. -/
def overhead := 64

/-- The physical time is linear in the number of candidate pairs plus actual assigned slots. -/
def Layout.budget (l : Layout) (m : ℕ → ℕ) :=
  setup.slots+2+l.count*(2*overhead+2)+bitCost*∑ i ∈ range l.count, (l.assigned m i false+l.assigned m i true)

private theorem keptReady {l : Layout} {a b : NatState} (h : l.Ready a) (keep : Kept a.reg b.reg) : l.Ready b := by
  unfold Layout.Ready at *
  repeat' apply And.intro
  all_goals exact (keep _ (by decide) (by decide)).trans (by tauto)

private theorem branch {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {x y : Reg} {s : Bank w} {m : Memory w} {a b : Code} {cost ok post}
    (test : TestRun pub mac (if s x=s y then a else b) s m cost ok post) :
    TestRun pub mac (.ifEq x y a b) s m (1+cost) ok post := by
  constructor
  · intro good
    obtain ⟨es,t,mt,run,bound,after⟩ := test.complete good
    exact ⟨_,t,mt,Runs.ifEq run,Nat.add_le_add_left bound _,after⟩
  · intro es t mt run
    obtain ⟨_,_,ht⟩ := CellDispatch.eq_split run
    exact test.sound ht

private def good (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  l.owner before i side = l.team → ∀ j < (l.fields before i side).width, before ((l.fields before i side).source j)=0

/-- Nonowned endpoints pay only the owner lookup. Owned endpoints read precisely
their own unused physical slots. All original RAM words survive each test. -/
theorem test_endpoint {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {i : ℕ} (hi : i<l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val=i) :
    TestRun pub mac (endpoint side) s m (overhead+bitCost*l.assigned (readings m) i side)
      (good l (readings m) i side) (fun z => l.Ready z ∧ z.reg 13=i ∧ z.mem=readings m) := by
  let owned := l.owner (readings m) i side = l.team
  let f := l.fields (readings m) i side
  let charge := if owned then (cacheStep side).slots+(2+f.width*bitCost) else 1
  have read := (run_ownerStep pub mac l hi side s m fit ready idx).asTest (by cases side <;> decide)
  apply (read.seq (cb := 1+charge) (ob := good l (readings m) i side) ?_).mono ?_ (by simp) (fun _ => id)
  · intro t mt h
    obtain ⟨rd,ix,who,mem⟩ := h
    have team : (t 29).val=l.team := by unfold Layout.Ready at rd; tauto
    change (t 33).val = l.owner (readings m) i side at who
    change readings mt = readings m at mem
    have actual : t 33=t 29 ↔ owned := by change _ ↔ _ = _; rw [Fin.ext_iff,who,team]
    apply branch
    by_cases yes : owned
    · rw [ite_eq_left (actual.mpr yes)]
      change TestRun _ _ _ _ _ (if owned then _ else _) _ _
      rw [ite_eq_left yes]
      have fit' : l.Fits w (readings mt) := mem.symm ▸ fit
      have load := (run_cacheStep pub mac l hi side t mt fit' rd ix).asTest (by cases side <;> decide)
      apply (load.seq (cb := 2+f.width*bitCost) (ob := ∀ j < f.width, readings m (f.source j)=0) ?_).mono le_rfl ?_ (fun _ => id)
      · intro u mu h
        obtain ⟨rd',ix',cached,same⟩ := h
        have fm : readings mu=readings m := same.trans mem
        rw [mem] at cached
        have cached' : f.Ready (.ofWords u mu) := cached
        have checked := run_bits pub mac f (fit.bits _ hi _ yes) u mu cached'
        refine checked.mono le_rfl (by rw [fm]) ?_
        rintro z ⟨keep,hmem⟩
        exact ⟨keptReady rd' keep,(keep 13 (by decide) (by decide)).trans ix',hmem.trans fm⟩
      · simp [good,f,show l.owner (readings m) i side = l.team from yes]
    · rw [ite_eq_right (fun h => yes (actual.mp h))]
      change TestRun _ _ _ _ _ (if owned then _ else _) _ _
      rw [ite_eq_right yes]
      have pass := ((Code.nop.runFixed pub mac t mt trivial).asTest (by decide))
      refine pass.mono le_rfl (by simp [good,show l.owner (readings m) i side ≠ l.team from yes]) ?_
      rintro z rfl
      exact ⟨rd,ix,mem⟩
  · by_cases yes : owned
    · simp only [charge,yes,ite_true,Layout.assigned,show l.owner (readings m) i side = l.team from yes,f]
      rw [Nat.mul_comm bitCost]
      cases side <;> change _ ≤ 64+_ <;> norm_num [ownerStep,cacheStep,Code.block,Code.slots] <;> omega
    · simp [charge,yes,Layout.assigned,show l.owner (readings m) i side ≠ l.team from yes]
      cases side <;> decide

/-- The complete instruction table accepts exactly when both ends of every owned
padding slot are zero, within the explicit candidate-and-assigned-slot time. -/
theorem test_verify {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (header : HeaderFits w frame (readings m))
    (fit : (Layout.fromFrame frame (readings m)).Fits w (readings m)) :
    let l := Layout.fromFrame frame (readings m)
    TestRun pub mac verify s m (l.budget (readings m)) (l.Valid (readings m)) (fun z => z.mem=readings m) := by
  intro l
  let stable (z : NatState) := l.Ready z ∧ z.mem=readings m
  let costs i side := overhead+bitCost*l.assigned (readings m) i side
  have init := (run_setup pub mac s m frame atFrame header).asTest (by decide)
  apply (init.seq (cb := pairBudget l.count costs) (ob := l.Valid (readings m)) (Q := fun z => z.mem=readings m) ?_).mono ?_ (by simp) (fun _ => id)
  · intro t mt h
    refine (test_forPairs pub mac endpoint l.count costs (good l (readings m)) stable ?_ ?_ ?_ t mt h).mono le_rfl Iff.rfl (fun _ hz => hz.1.2)
    · intro z hz; exact ⟨hz.1.1,hz.1.2.1,hz.1.2.2.2.2.2.1⟩
    · intro z v hz; refine ⟨?_,hz.2⟩
      simpa (config := {decide := true}) [Layout.Ready] using hz.1
    · intro i hi side u mu h ix
      have mem := h.2
      change readings mu = readings m at mem
      have pass := test_endpoint pub mac l hi side u mu (mem.symm ▸ fit) h.1 ix
      rw [mem] at pass
      exact pass.mono le_rfl Iff.rfl (fun _ z => ⟨⟨z.1,z.2.2⟩,z.2.1⟩)
  · exact (Nat.add_le_add_left (pairBudget_le l.count overhead bitCost costs (l.assigned (readings m)) (fun _ _ _ => le_rfl)) _).trans_eq (by simp [Layout.budget,Nat.add_assoc])

/-- The verifier has no branching instructions that introduce choices or signed factors. -/
theorem verify_unsigned : verify.unsigned = true := by decide

/-- Its native rows have at most one complete return trace, including all guard events. -/
theorem verify_deterministic : verify.deterministic = true := by decide

/-- A complete successful physical scan has a unique positive trace. Every event
consumes the empty choice string. The returned memory is exactly its original image. -/
theorem verify_iff_unique {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (header : HeaderFits w frame (readings m))
    (fit : (Layout.fromFrame frame (readings m)).Fits w (readings m)) :
    let l := Layout.fromFrame frame (readings m)
    l.Valid (readings m) ↔ ∃! es, ∃ t mt, Runs pub mac verify s m es t mt ∧
      traceCost es ≤ l.budget (readings m) ∧ readings mt = readings m ∧
      ∀ v ∈ es, v.choices = [] ∧ v.sign = .plus := by
  intro l
  have test := test_verify pub mac s m frame atFrame header fit
  constructor
  · intro good
    obtain ⟨es,t,mt,run,time,mem⟩ := test.complete good
    refine ⟨es,⟨t,mt,run,time,mem,?_⟩,?_⟩
    · exact run.unsigned_events verify_unsigned
    · rintro other ⟨u,mu,h,_,_,_⟩
      exact (h.unique_of_deterministic verify_deterministic run).1
  · rintro ⟨es,⟨t,mt,run,_,_,_⟩,_⟩
    exact (test.sound run).1

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterVisits.lean
section

/-! # The ordered packet and singleton streams of a declaration row

Packets appear in the order of the native mixed-radix trial counter. Each
accepted singleton pair contributes its bit offsets in increasing order
before the next pair starts. The two orientations of a strict row have
disjoint singleton streams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Owned
open scoped BigOperators

variable {n d : ℕ}

/-- The packet stream emitted by the ascending counter for this strict row. -/
def packetVisits (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) : List (Packet n d blocks) :=
  (List.finRange (packetTrials n d blocks)).filterMap (packetTrial i s)

/-- The two nested ascending native loops for one orientation of a singleton row. -/
def singleVisits (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) : List (SingleSlot n d blocks width) :=
  (List.finRange (singlePairTrials n d)).flatMap fun t =>
    (List.finRange (blocks*width)).filterMap (singleTrial i a b t)

/-- The counter obtained from the packet's remaining symbol pairs, orientation and block. -/
def packetOrdinal {blocks : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) : Fin (packetTrials n d blocks) :=
  (packetDigits n d blocks).symm (((fun j => (p.1.1 (i.succAbove j)).val),p.1.2),p.2)

/-- The pair counter reconstructed by removing the grouping coordinate from the two labels. -/
def singleCounter {blocks width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) : Fin (singlePairTrials n d) :=
  (singleOtherLabels n d).symm (i.removeNth z.1.val.1,i.removeNth z.1.val.2)

/-- The linear ordinal of the singleton in its two nested loops, with the bit offset varying fastest. -/
def singleOrdinal {blocks width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) : ℕ :=
  (singleCounter i z).val*(blocks*width)+z.2.val

private theorem packet_hit {blocks : ℕ} (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks))
    (p : Packet n d blocks) (h : packetTrial i s t = some p) : p.1.1 i = s ∧ packetOrdinal i p = t := by
  unfold packetTrial at h
  split at h
  · rename_i ht
    cases Option.some.inj h
    exact ⟨(packetRowEquiv i s ⟨t,ht⟩).property,congrArg Subtype.val ((packetRowEquiv i s).symm_apply_apply ⟨t,ht⟩)⟩
  · contradiction

private theorem single_hit {blocks width : ℕ} (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (j : Fin (blocks*width)) (z : SingleSlot n d blocks width) (h : singleTrial i a b t j = some z) :
    (z.1.val.1 i = a ∧ z.1.val.2 i = b) ∧ singleCounter i z = t ∧ z.2 = j := by
  obtain ⟨hx,hj⟩ := (singleTrial_some_iff i a b t j z).mp h
  have hs := (singleOrderedPairs i a b t).property
  rw [hx] at hs
  refine ⟨hs,?_,hj.symm⟩
  change (singleOrderedPairs i a b).symm ⟨z.1.val,hs⟩ = t
  rw [← (show singleOrderedPairs i a b t = ⟨z.1.val,hs⟩ from Subtype.ext hx), Equiv.symm_apply_apply]

/-- A packet is emitted exactly on the strict row of its grouping symbols. -/
theorem mem_packetVisits (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) (p : Packet n d blocks) :
    p ∈ packetVisits blocks i s ↔ p.1.1 i = s := by
  simp only [packetVisits,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨t,ht⟩; exact (packet_hit i s t p ht).1
  · intro hp
    exact ((packetTrial_exactly_once (width := 0) i s p).mpr ((packet_itemRow_eq_iff i s p).mpr hp)).exists

/-- The ordered singleton scan emits precisely the slots with its designated source and destination symbols. -/
theorem mem_singleVisits (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    z ∈ singleVisits blocks width i a b ↔ z.1.val.1 i = a ∧ z.1.val.2 i = b := by
  simp only [singleVisits,List.mem_flatMap,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨t,j,h⟩; exact (single_hit i a b t j z h).1
  · intro hz
    let x := (singleOrderedEquiv blocks width i a b).symm ⟨z,hz⟩
    have hx : singleOrderedEquiv blocks width i a b x = ⟨z,hz⟩ := Equiv.apply_symm_apply ..
    exact ⟨x.1.val,x.2,by simp only [singleTrial,dite_eq_left x.1.property,hx]⟩

/-- Every successive packet in the emitted list has a strictly larger actual trial ordinal. -/
theorem packetVisits_sorted (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) :
    (packetVisits blocks i s).Pairwise (fun p q => packetOrdinal i p < packetOrdinal i q) := by
  apply (List.pairwise_lt_finRange _).filterMap
  intro t u h p hp q hq
  rw [(packet_hit i s t p hp).2,(packet_hit i s u q hq).2]; exact h

/-- Both the outer pair counter and the inner bit scan preserve strict linear order. -/
theorem singleVisits_sorted (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    (singleVisits blocks width i a b).Pairwise (fun z y => singleOrdinal i z < singleOrdinal i y) := by
  unfold singleVisits
  rw [List.pairwise_flatMap]
  constructor
  · intro t _
    apply (List.pairwise_lt_finRange _).filterMap
    intro j k hj z hz y hy
    obtain ⟨_,ht,hj'⟩ := single_hit i a b t j z hz
    obtain ⟨_,hu,hk'⟩ := single_hit i a b t k y hy
    simp only [singleOrdinal,ht,hu,hj',hk',Nat.add_lt_add_iff_left]
    exact hj
  · apply (List.pairwise_lt_finRange _).imp
    intro t u htu z hz y hy
    obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hz
    obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hy
    obtain ⟨_,ht,hj'⟩ := single_hit i a b t j z hj
    obtain ⟨_,hu,hk'⟩ := single_hit i a b u k y hk
    simp only [singleOrdinal,ht,hu,hj',hk']
    have hm := Nat.mul_le_mul_right (blocks*width) (show t.val+1 ≤ u.val from htu)
    rw [Nat.succ_mul] at hm
    exact (Nat.add_lt_add_left j.isLt _).trans_le (hm.trans (Nat.le_add_right ..))

/-- No packet can be emitted twice. -/
theorem packetVisits_nodup (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) : (packetVisits blocks i s).Nodup :=
  (packetVisits_sorted blocks i s).imp fun h e => (ne_of_lt h) (congrArg (packetOrdinal i) e)

/-- No physical singleton bit can be emitted twice. -/
theorem singleVisits_nodup (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) : (singleVisits blocks width i a b).Nodup :=
  (singleVisits_sorted blocks width i a b).imp fun h e => (ne_of_lt h) (congrArg (singleOrdinal i) e)

/-- The two orientations taken together emit exactly the singletons of the unordered row. -/
theorem mem_singleVisits_append (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    z ∈ singleVisits blocks width i a b ++ singleVisits blocks width i b a ↔
      itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b := by
  rw [List.mem_append,mem_singleVisits,mem_singleVisits]
  exact Sym2.eq_iff.symm

/-- On a strict row the two orientations visit disjoint slots, so concatenating
both lists retains uniqueness. -/
theorem singleVisits_append_nodup (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (hab : a ≠ b) :
    (singleVisits blocks width i a b ++ singleVisits blocks width i b a).Nodup := by
  refine List.nodup_append.mpr ⟨singleVisits_nodup ..,singleVisits_nodup ..,?_⟩
  intro z hz y hy e
  subst y
  exact hab (((mem_singleVisits ..).mp hz).1.symm.trans ((mem_singleVisits ..).mp hy).1)

private theorem visitSum {X R : Type*} [Fintype X] [DecidableEq X] [AddCommMonoid R]
    (xs : List X) (row : X → Prop) [DecidablePred row] (nd : xs.Nodup) (mem : ∀ x, x ∈ xs ↔ row x) (f : X → R) :
    (xs.map f).sum = ∑ x : {x // row x}, f x.val := by
  have hs : xs.toFinset = Finset.univ.filter row := by ext x; simp [mem x]
  rw [← List.sum_toFinset f nd,hs,Finset.sum_subtype (p := row) _ (fun _ => by simp) f]

/-- An additive observable on the emitted packet list equals its sum on the physical row subtype. -/
theorem packetVisits_sum {R : Type*} [AddCommMonoid R] (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d)
    (f : Packet n d blocks → R) :
    ((packetVisits blocks i s).map f).sum = ∑ p : {p : Packet n d blocks // p.1.1 i = s}, f p.val :=
  visitSum _ _ (packetVisits_nodup blocks i s) (mem_packetVisits blocks i s) f

/-- An additive observable on the emitted singleton list equals its sum on the ordered physical row subtype. -/
theorem singleVisits_sum {R : Type*} [AddCommMonoid R] (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d)
    (f : SingleSlot n d blocks width → R) :
    ((singleVisits blocks width i a b).map f).sum =
      ∑ z : {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b}, f z.val :=
  visitSum _ _ (singleVisits_nodup blocks width i a b) (mem_singleVisits blocks width i a b) f

/-- The three consecutive strict-row streams contribute precisely the physical
row subtotal at every proposed cut coordinate. -/
theorem strictVisits_subtotal {blocks h K : ℕ} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    ((packetVisits blocks i sym).map fun p => crossCount b s select (.inl p) j).sum +
      ((singleVisits blocks (h*b) i sym.val.1 sym.val.2).map fun z => crossCount b s select (.inr z) j).sum +
      ((singleVisits blocks (h*b) i sym.val.2 sym.val.1).map fun z => crossCount b s select (.inr z) j).sum =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  rw [← RowAccum.strictRow_subtotal b s select i j sym,packetVisits_sum,singleVisits_sum,singleVisits_sum,
    Nat.add_assoc,Fintype.sum_sum_type]
  congr 1
  · exact (Equiv.sum_comp (packetRowEquiv (blocks := blocks) i sym)
      (fun p => crossCount b s select (.inl p.val) j)).symm
  · exact congrArg₂ (· + ·)
      (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i sym.val.1 sym.val.2)
        (fun z => crossCount b s select (.inr z.val) j)).symm
      (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i sym.val.2 sym.val.1)
        (fun z => crossCount b s select (.inr z.val) j)).symm

/-- One ordered singleton stream gives the entire diagonal-row subtotal. -/
theorem diagonalVisits_subtotal {blocks h K : ℕ} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (a : Fin d) :
    ((singleVisits blocks (h*b) i a a).map fun z => crossCount b s select (.inr z) j).sum =
      subtotals itemRow (crossCount b s select) i (Sym2.mk a a) j := by
  rw [← RowAccum.diagonalRow_subtotal b s select i j a,singleVisits_sum]
  exact (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i a a)
    (fun z => crossCount b s select (.inr z.val) j)).symm

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRows.lean
section

/-! # Executing the physical packet and singleton iterators

The only varying code is the local work for a selected packet or bit family.
Candidate generation, digit validation, address preparation, counter advance,
and skipped candidates use fixed ordinary instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube Cube.Physical.Owned

variable {n d blocks w : ℕ}

/-- Input registers for an owned packet row. -/
def packetReady (i : Fin (n+1)) (pair : Symbols d) (stride base cursor : ℕ) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ z.reg 10 = d ∧ z.reg 11 = d*d ∧
  z.reg 12 = (d*d)^i.val ∧ z.reg 13 = blocks ∧ z.reg 14 = pair.val.1.val ∧
  z.reg 15 = pair.val.2.val ∧ z.reg 16 = stride ∧ z.reg 17 = base ∧ z.reg 18 = cursor ∧
  z.reg 19 = packetTrials n d blocks

/-- Register-level address delivered to the packet callback. -/
def packetAt (i : Fin (n+1)) (pair : Symbols d) (stride base : ℕ)
    (t : Fin (packetTrials n d blocks)) (z : NatState) : Prop :=
  let k := trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val
  z.reg 24 = base+k*stride ∧ z.reg 25 = t.val/blocks%2 ∧ z.reg 26 = k

/-- The full local packet loop runs exactly the successful checks on the
physical row. Its output contains their accumulated state in the invariant. -/
theorem packetRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (pair : Symbols d) (stride base : ℕ) (body : Code)
    (cost : Fin (packetTrials n d blocks) → ℕ) (good : Fin (packetTrials n d blocks) → Prop)
    (I : ℕ → NatState → Prop) (stable : stableLow I)
    (regs : ∀ k z, I k z → packetReady (blocks := blocks) i pair stride base k z)
    (fit : packetTrials n d blocks < 2^w) (hs : 0 < stride)
    (room : ∀ t : Fin (packetTrials n d blocks),
      base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride < 2^w)
    (visit : ∀ t, packetTrialValid t → ∀ s m, I t.val (.ofWords s m) →
      packetAt i pair stride base t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t : Fin (packetTrials n d blocks), ¬packetTrialValid t →
      ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop (packetCandidate n) body) s m
      ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then cost t else 1))+1)
      (∀ t, packetTrialValid t → good t) (I (packetTrials n d blocks)) := by
  apply finiteRow_run pub macros (packetCandidate n) body (6*n+19) cost packetTrialValid good
    (packetAt i pair stride base) I fit stable ?_ ?_ (packetCandidate_deterministic n) visit skip s m start
  · intro k z hi
    obtain ⟨_,h1,_,_,_,_,_,_,_,_,_,hc,hN⟩ := regs k z hi
    exact ⟨h1,hc,hN⟩
  · intro t u mu hi
    obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,_⟩ := regs t.val _ hi
    apply (packetCandidate_run pub macros u mu i pair t r0 r1 r2 r10 r11 r12 r13 r14 r15
      r16 r17 r18 hs (room t)).mono le_rfl
    rintro z ⟨a,o,k,f,hl,hm⟩
    exact ⟨⟨a,o,k⟩,f,hl,hm⟩

/-- Input registers for one orientation of a singleton row. -/
def singleReady (i : Fin (n+1)) (a b : Fin d) (cursor : ℕ) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 10 = d ∧ z.reg 11 = d^n ∧ z.reg 12 = d^i.val ∧
  z.reg 14 = a.val ∧ z.reg 15 = b.val ∧ z.reg 18 = cursor ∧ z.reg 19 = singlePairTrials n d

/-- The callback reads the actual full label codes of the two endpoints. -/
def singleAt (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) (z : NatState) : Prop :=
  let p := (singleOrderedPairs i a b t).val
  z.reg 24 = (finFunctionFinEquiv p.1).val ∧ z.reg 25 = (finFunctionFinEquiv p.2).val

/-- The singleton family fragment is entered only for actual singleton pairs,
where registers 24 and 25 contain the true ordered endpoint labels. -/
theorem singleRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (a b : Fin d) (body : Code) (cost : Fin (singlePairTrials n d) → ℕ)
    (good : Fin (singlePairTrials n d) → Prop) (I : ℕ → NatState → Prop) (stable : stableLow I)
    (regs : ∀ k z, I k z → singleReady i a b k z)
    (fit : singlePairTrials n d < 2^w) (labels : d^(n+1) ≤ 2^w)
    (visit : ∀ t, singleTrialValid i a b t → ∀ s m, I t.val (.ofWords s m) →
      singleAt i a b t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t : Fin (singlePairTrials n d), ¬singleTrialValid i a b t →
      ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop (singleCandidate n) body) s m
      ((∑ t : Fin (singlePairTrials n d), (6*n+20 + if singleTrialValid i a b t then cost t else 1))+1)
      (∀ t, singleTrialValid i a b t → good t) (I (singlePairTrials n d)) := by
  apply finiteRow_run pub macros (singleCandidate n) body (6*n+17) cost (singleTrialValid i a b)
    good (singleAt i a b) I fit stable ?_ ?_ (singleCandidate_deterministic n) visit skip s m start
  · intro k z hi
    obtain ⟨_,h1,_,_,_,_,_,hc,hN⟩ := regs k z hi
    exact ⟨h1,hc,hN⟩
  · intro t u mu hi
    obtain ⟨r0,r1,r10,r11,r12,r14,r15,r18,_⟩ := regs t.val _ hi
    apply (singleCandidate_run pub macros u mu i a b t r0 r1 r10 r11 r12 r14 r15 r18
      (Fin.isLt _ |>.trans_le labels) (Fin.isLt _ |>.trans_le labels)).mono le_rfl
    rintro z ⟨src,dst,f,hl,hm⟩
    exact ⟨⟨src,dst⟩,f,hl,hm⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRowSetupModel.lean
section

/-! # Addressed inputs of the physical cube row iterators -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Primary and secondary scalars needed by the row setup code. -/
structure Layout where
  /-- Symbol alphabet. -/
  d : ℕ
  /-- Number of physical blocks. -/
  blocks : ℕ
  /-- Scalar block width. -/
  bc : ℕ
  /-- Base of the table of alphabet powers. -/
  power : ℕ
  /-- Secondary header base. -/
  header : ℕ
  /-- Packet bank base. -/
  bank : ℕ

/-- Real frame and table words read by the native setup. -/
structure Layout.Loaded (l : Layout) (n : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Alphabet. -/
  d : frameField pub mem 59 = l.d
  /-- Direction count. -/
  axes : frameField pub mem 60 = n+1
  /-- Scalar width. -/
  bc : frameField pub mem 61 = l.bc
  /-- Power table pointer. -/
  power : frameField pub mem 62 = l.power
  /-- Header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Physical blocks. -/
  blocks : mem (l.header+7) = l.blocks
  /-- Actual bank pointer. -/
  bank : mem (l.header+8) = l.bank
  /-- Every table entry used by a valid axis, including the last. -/
  powers : ∀ j ≤ n, mem (l.power+j) = l.d^j

/-- Address and arithmetic bounds for the mixed-radix row loop setup. -/
structure Layout.Fits (l : Layout) (w n frame : ℕ) : Prop where
  /-- Last primary-frame address read. -/
  primary : frame+63 < 2^w
  /-- Last secondary field read. -/
  header : l.header+8 < 2^w
  /-- Last addressed power. -/
  powers : l.power+n < 2^w
  /-- Symbol square radix. -/
  square : l.d*l.d < 2^w
  /-- Whole singleton trial bound. -/
  endpoints : l.d^n*l.d^n < 2^w
  /-- Bits in the oriented scalar-block rectangle. -/
  single : l.blocks*l.bc < 2^w

/-- Calling registers kept across each row setup. -/
abbrev Held (j : Reg) : Prop := j ∈ ([0,1,3,4,7,14,15,22,23,36,37] : List Reg)

/-- Native setup common to the packet and singleton iterators. It also computes the
singleton trial count and the per-orientation number of scalar bits. -/
def single : Code := .block [readFrame 10 62 63 59,readFrame 5 62 63 60,.binary .sub 5 5 1,
  readFrame 51 62 63 63,.constant 54 7,.binary .add 54 51 54,.load 13 54,
  .constant 54 8,.binary .add 54 51 54,.load 17 54,readFrame 52 62 63 62,
  .binary .add 53 52 4,.load 12 53,.binary .add 53 52 5,.load 11 53,
  .binary .mul 19 11 11,readFrame 55 62 63 61,.binary .mul 21 13 55,
  .copy 18 0,.constant 2 2]

/-- Read-only register result before selecting an orientation or a packet stride. -/
structure Prepared (l : Layout) (n i : ℕ) (reg : Reg → ℕ) : Prop where
  /-- Orientation radix. -/
  two : reg 2 = 2
  /-- Number of other coordinates. -/
  dim : reg 5 = n
  /-- Symbol radix. -/
  radix : reg 10 = l.d
  /-- Number of other-coordinate labels. -/
  labels : reg 11 = l.d^n
  /-- Grouping coordinate place. -/
  place : reg 12 = l.d^i
  /-- Packet blocks. -/
  blocks : reg 13 = l.blocks
  /-- Packet-bank base. -/
  bank : reg 17 = l.bank
  /-- Initial trial cursor. -/
  cursor : reg 18 = 0
  /-- Ordered endpoint label trial count. -/
  trials : reg 19 = singlePairTrials n l.d
  /-- Bits at one singleton orientation. -/
  bits : reg 21 = l.blocks*l.bc

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRowSetupSingle.lean
section

/-! # Native setup for the two orientations of an owned singleton row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Shared-frame reads compute the grouping place, number of trials and scalar width. -/
theorem prepare_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : l.Fits w n (readings pub 0)) (h0 : readings s 0 = 0) (h1 : readings s 1 = 1)
    (axis : readings s 4 = i.val) : BoundedRun pub mac single s m single.slots (fun z =>
      Prepared l n i.val z.reg ∧ (∀ j, Held j → z.reg j = readings s j) ∧ z.mem = readings m) := by
  obtain ⟨d,axes,bc,power,header,blocks,bank,powers⟩ := loaded
  simp only [frameField] at d axes bc power header
  have pi := powers i.val (Nat.le_of_lt_succ i.isLt)
  have pn := powers n le_rfl
  have frame (dst : Reg) (f : Word 8) (st : NatState) (h : f.val ≤ 63) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) st := readFrame_fixedSafe _ _ _ _ _
        ((Nat.add_le_add_left h _).trans_lt fit.primary)
  have room : single.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [single,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,NatState.ofWords,d,axes,bc,power,header,
      blocks,bank,pn,axis,h1,fit.header,fit.powers,fit.endpoints,fit.single,
      frame _ _ _ (by decide : (59 : Word 8).val ≤ 63),frame _ _ _ (by decide : (60 : Word 8).val ≤ 63),
      frame _ _ _ (by decide : (61 : Word 8).val ≤ 63),frame _ _ _ (by decide : (62 : Word 8).val ≤ 63),
      frame _ _ _ (by decide : (63 : Word 8).val ≤ 63)]
    have hi := i.isLt
    have hh := fit.header
    have hp := fit.powers
    omega
  apply (Code.runFixed single pub mac s m room).mono le_rfl
  rintro _ rfl
  refine ⟨?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [single,Code.block,readFrame_fixedEval,Code.fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,d,axes,bc,power,header,blocks,bank,pi,pn,axis,h0,h1,singlePairTrials]
  · intro j hj
    simp only [Held,List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;>
      simp (config := {decide := true}) [single,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,NatState.ofWords]
  · simp [single,Code.block,readFrame_fixedEval,Code.fixedEval,NatState.ofWords]

/-- Singleton row setup supplies the full iterator contract and the endpoint scalar-bit count. -/
theorem single_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (a b : Fin l.d)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (h0 : readings s 0 = 0) (h1 : readings s 1 = 1) (axis : readings s 4 = i.val)
    (ha : readings s 14 = a.val) (hb : readings s 15 = b.val) :
    BoundedRun pub mac single s m single.slots (fun z => Owned.singleReady i a b 0 z ∧ z.reg 5 = n ∧
      z.reg 21 = l.blocks*l.bc ∧ (∀ j, Held j → z.reg j = readings s j) ∧ z.mem = readings m) := by
  apply (prepare_run pub mac s m l i loaded fit h0 h1 axis).mono le_rfl
  rintro z ⟨p,keep,mem⟩
  exact ⟨⟨(keep _ (by decide)).trans h0,(keep _ (by decide)).trans h1,p.radix,p.labels,p.place,
    (keep _ (by decide)).trans ha,(keep _ (by decide)).trans hb,p.cursor,p.trials⟩,p.dim,p.bits,keep,mem⟩

/-- Reverse the two endpoint symbols for the second orientation. -/
def swap : Code := .block [.copy 54 14,.copy 14 15,.copy 15 54]

/-- The reversed row has exactly the interchanged endpoint symbols, with memory, trial
cursor and every other caller register preserved. -/
theorem swap_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    BoundedRun pub mac swap s m 3 (fun z => z.reg 14 = readings s 15 ∧ z.reg 15 = readings s 14 ∧
      (∀ j : Reg, j ≠ 14 → j ≠ 15 → j ≠ 54 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  apply (Code.runFixed swap pub mac s m (by exact ⟨trivial,trivial,trivial⟩)).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [swap,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords]
  intro j h14 h15 h54
  simp [h14,h15,h54]

/-- Both singleton setup and symbol reversal are deterministic. -/
theorem single_swap_deterministic : single.deterministic = true ∧ swap.deterministic = true := by decide

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISASingleTallyFamily.lean
section

/-! # Native local tallies for a whole accepted singleton interval

One classified ordered label pair supplies its two packed endpoint words.
Only that pair's occupied interval is traversed. Each offset executes the
physical cut scan, adding one precisely on directions where the two radix
digits differ.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube.RowAccum VPVNP.BurstRAM

/-- Initialize the actual row base, dimension, and radix for the accepted pair. -/
def setup : Code := .block [.copy 45 9, .binary .add 46 5 1, .copy 47 10]

/-- Run one actual coordinate-tally scan per scalar singleton offset. -/
def family : Code := .seq setup (Owned.bitLoop singleLoop)

/-- Memory after `k` bits of one singleton family have been added. -/
def familyImage (mem : ℕ → ℕ) (base dim d x y k addr : ℕ) :=
  mem addr + k*(if base ≤ addr ∧ addr < base+dim then unequalDigit d x y (addr-base) else 0)

private theorem image_step (mem : ℕ → ℕ) (base dim d x y k : ℕ) :
    singleImage (familyImage mem base dim d x y k) base d x y dim =
      familyImage mem base dim d x y (k+1) := by
  funext a
  by_cases h : base ≤ a ∧ a < base+dim <;> simp [singleImage, familyImage, h, Nat.succ_mul, Nat.add_assoc]

/-- The singleton callback computes its exact aggregate row image and
preserves the outer candidate registers. It accepts every legal layout. -/
theorem family_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base n d x y bits : ℕ)
    (r0 : (r 0).val = 0) (r1 : (r 1).val = 1) (rb : (r 9).val = base)
    (rn : (r 5).val = n) (rd : (r 10).val = d) (rx : (r 24).val = x) (ry : (r 25).val = y)
    (r21 : (r 21).val = bits) (hd : 0 < d) (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j < n+1, readings m (base+j) + bits*unequalDigit d x y j < 2^w) :
    TestRun pub macros family r m (5 + bits*(13*(n+1)+7)) True (fun z =>
      z.mem = familyImage (readings m) base (n+1) d x y bits ∧
      ∀ j : Reg, j.val < 24 → j ≠ 20 → z.reg j = (r j).val) := by
  let I (k : ℕ) (z : NatState) : Prop := z.reg 20 = k ∧ z.reg 21 = bits ∧ z.reg 1 = 1 ∧
    z.reg 45 = base ∧ z.reg 46 = n+1 ∧ z.reg 47 = d ∧ z.reg 24 = x ∧ z.reg 25 = y ∧
    z.mem = familyImage (readings m) base (n+1) d x y k ∧
    ∀ j : Reg, j.val < 24 → j ≠ 20 → z.reg j = (r j).val
  have regs (j : ℕ) (z : NatState) (hj : I j z) := And.intro hj.1 hj.2.1
  have visit (k : ℕ) (hk : k < bits) (u : Bank w) (mm : Memory w) (hh : I k (.ofWords u mm)) :
      TestRun pub macros singleLoop u mm (13*(n+1)+5) True (Owned.nextAt I 20 k) := by
    obtain ⟨h20,h21,h1,h45,h46,h47,h24,h25,hm,hr⟩ := hh
    have cap (j : ℕ) (hj : j < n+1) : readings mm (base+j) + unequalDigit d x y j < 2^w := by
      change (NatState.ofWords u mm).mem _ + _ < _
      rw [hm]
      simp only [familyImage, Nat.le_add_right, Nat.add_lt_add_iff_left, hj, and_self, ite_true,
        Nat.add_sub_cancel_left]
      have h := Nat.mul_le_mul_right (unequalDigit d x y j) hk
      rw [Nat.succ_mul] at h
      exact (by omega : readings m (base+j) + k*unequalDigit d x y j + unequalDigit d x y j ≤
        readings m (base+j)+bits*unequalDigit d x y j).trans_lt (fit j hj)
    have run := singleLoop_run pub macros u mm base (n+1) d x y h45 h46 h47 h24 h25 hd room cap
    obtain ⟨es,t,mt,rt,cost,mem⟩ := run
    have keep (j : Reg) (hj : j.val < 50) : (t j).val = (u j).val :=
      congrArg Fin.val (rt.keepsReg ((by decide : ∀ j : Reg, j.val < 50 → singleLoop.keeps j = true) j hj))
    have br : BoundedRun pub macros singleLoop u mm (13*(n+1)+5) (Owned.nextAt I 20 k) := by
      refine ⟨es,t,mt,rt,cost,(keep 1 (by decide)).trans h1,(keep 20 (by decide)).trans h20,?_⟩
      have hm' : readings mt = familyImage (readings m) base (n+1) d x y (k+1) := by
        change (NatState.ofWords t mt).mem = _
        rw [mem, show readings mm = _ from hm, image_step]
      have eq (j : Reg) (hj : j.val < 50) (hne : j ≠ 20) :
          (Owned.increment 20 (.ofWords t mt)).reg j = (u j).val :=
        (Function.update_of_ne hne ..).trans (keep j hj)
      refine ⟨?_, (eq 21 (by decide) (by decide)).trans h21, (eq 1 (by decide) (by decide)).trans h1,
        (eq 45 (by decide) (by decide)).trans h45, (eq 46 (by decide) (by decide)).trans h46,
        (eq 47 (by decide) (by decide)).trans h47, (eq 24 (by decide) (by decide)).trans h24,
        (eq 25 (by decide) (by decide)).trans h25, hm', fun j hj hne => (eq j (by omega) hne).trans (hr j hj hne)⟩
      simp [Owned.increment, NatState.ofWords, readings, keep 20 (by decide), show (u 20).val = k from h20]
    exact br.asTest (by decide)
  have safe : setup.fixedSafe w (readings pub) (.ofWords r m) := by
    simpa (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,NatState.ofWords,readings,rn,r1] using dim
  have init := (setup.runFixed pub macros r m safe).asTest (by decide)
  have run := init.seq (b := Owned.bitLoop singleLoop) (cb := 2 + bits*(13*(n+1)+7))
    (ob := True) (Q := I bits) (fun u mm hu => by
      have hz : readings u 0 = 0 := by
        have e := congrArg (fun z : NatState => z.reg 0) hu
        exact (e.trans (setup.fixedEval_protected _ _ (by decide : setup.protects 45 = true) 0 (by decide))).trans r0
      apply (Owned.bitLoop_run singleLoop bits (fun _ => 13*(n+1)+5) (fun _ => True) I
        (r21 ▸ (r 21).isLt) regs visit u mm hz ?_).mono (by simp) (by simp) (fun _ h => h)
      change I 0 ⟨Function.update (NatState.ofWords u mm).reg 20 0,(NatState.ofWords u mm).mem⟩
      rw [hu]
      refine ⟨by simp,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using r21
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using r1
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rb
      · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,rn,r1]
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rd
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rx
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using ry
      · funext a
        simp [setup,Code.block,Code.fixedEval,Code.evalNat,familyImage,NatState.ofWords]
      · intro j hj hne
        change Function.update _ _ _ _ = _
        rw [Function.update_of_ne hne]
        exact setup.fixedEval_protected _ _ (by decide : setup.protects 45 = true) j (by omega))
  exact run.mono (by change 3+(2+_) ≤ _; omega) (by simp) (fun _ hz => hz.2.2.2.2.2.2.2.2)

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISASingleTallyImage.lean
section

/-! # Exact memory image of a row's accepted singleton intervals

The prefix sum ranges over the numeric trials of one ordered row. A failed
trial contributes zero; an accepted pair contributes all scalar offsets in
its padded interval. These are exactly the physical singleton slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.RowAccum Cube.Physical.Owned Finset

variable {n d : ℕ} (i : Fin (n+1)) (a b : Fin d)

/-- The two full packed labels decoded at this ordered row trial. -/
def labels (t : Fin (singlePairTrials n d)) : ℕ × ℕ :=
  let u := (singleOrderedPairs i a b t).val
  ((finFunctionFinEquiv u.1).val, (finFunctionFinEquiv u.2).val)

/-- Contribution of one accepted trial to an individual addressed memory word. -/
def contribution (base bits : ℕ) (t : Fin (singlePairTrials n d)) (addr : ℕ) : ℕ :=
  if singleTrialValid i a b t then
    familyImage (fun _ => 0) base (n+1) d (labels i a b t).1 (labels i a b t).2 bits addr
  else 0

/-- Memory after processing the first `k` numeric trials. -/
def prefixImage (base bits : ℕ) (before : ℕ → ℕ) (k x : ℕ) : ℕ :=
  before x + ∑ t ∈ range k, if ht : t < singlePairTrials n d then
    contribution i a b base bits ⟨t,ht⟩ x else 0

/-- Every earlier memory subtotal is bounded by every later one. -/
theorem prefix_le (base bits : ℕ) (before : ℕ → ℕ) {k l : ℕ} (h : k ≤ l) (x : ℕ) :
    prefixImage i a b base bits before k x ≤ prefixImage i a b base bits before l x :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono h)) _

/-- A valid trial applies exactly the aggregate native family update. -/
theorem prefix_visit (base bits : ℕ) (before : ℕ → ℕ) (t : Fin (singlePairTrials n d))
    (hv : singleTrialValid i a b t) :
    prefixImage i a b base bits before (t.val+1) =
      familyImage (prefixImage i a b base bits before t.val) base (n+1) d (labels i a b t).1
        (labels i a b t).2 bits := by
  funext x
  simp [prefixImage, sum_range_succ, t.isLt, contribution, hv, familyImage, Nat.add_assoc]

/-- Failed label pairs consume no scalar-interval work and make no memory change. -/
theorem prefix_skip (base bits : ℕ) (before : ℕ → ℕ) (t : Fin (singlePairTrials n d))
    (hv : ¬singleTrialValid i a b t) :
    prefixImage i a b base bits before (t.val+1) = prefixImage i a b base bits before t.val := by
  funext x
  simp [prefixImage, sum_range_succ, t.isLt, contribution, hv]

/-- At a row word, the last prefix is the starting word plus the sum of
the actual physical crossing counts in this orientation. -/
theorem final_cut {blocks h K : ℕ} (base B s : ℕ) (before : ℕ → ℕ)
    (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    prefixImage i a b base (blocks*(h*B)) before (singlePairTrials n d) (base+j) =
      before (base+j) + ∑ k : SingleScan blocks (h*B) i a b,
        crossCount B s select (.inr (singleOrderedEquiv blocks (h*B) i a b k).val) j := by
  classical
  rw [prefixImage, ← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type]
  congr 1
  simp only [Fin.is_lt, dite_true, Fin.eta, contribution, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := singleTrialValid i a b) (Finset.univ.filter (singleTrialValid i a b)) (fun _ => by simp)]
  apply Finset.sum_congr rfl
  intro t _
  simp only [familyImage, zero_add, Nat.le_add_right, Nat.add_lt_add_iff_left,j.isLt,and_self,
    ite_true, Nat.add_sub_cancel_left]
  let f := fun k : Fin (blocks*(h*B)) => crossCount B s select (.inr (singleOrderedEquiv blocks (h*B)
    i a b (t,k)).val) j
  have he (k : Fin (blocks*(h*B))) : f k = unequalDigit d (labels i a b t.val).1 (labels i a b t.val).2 j :=
    (unequalDigit_crossCount B s select (singleOrderedEquiv blocks (h*B) i a b (t,k)).val j).symm
  change _ = ∑ k, f k
  simp [he]

/-- Memory words outside the declared row are invariant under the whole ordered pass. -/
theorem final_outside (base bits : ℕ) (before : ℕ → ℕ) (k x : ℕ) (hx : x < base ∨ base+(n+1) ≤ x) :
    prefixImage i a b base bits before k x = before x := by
  apply Nat.add_eq_left.mpr
  apply sum_eq_zero
  intro t _
  split
  · simp [contribution, familyImage, show ¬(base ≤ x ∧ x < base+(n+1)) by omega]
  · rfl

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISASingleTallyRow.lean
section

/-! # Computing a complete ordered singleton row on the native team machine

The public row trial loop hands only accepted ordered pairs to the scalar
interval scanner. Its loop invariant gives the exact accumulated memory
image after every numeric trial, including empty intervals and skipped pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM Finset

/-- Complete native cut tally for one orientation of a singleton symbol pair. -/
def row (n : ℕ) : Code := Owned.rowLoop (Owned.singleCandidate n) family

/-- The candidate overhead is paid once per compressed label pair, while the
bit loop is entered only for singleton pairs at the specified orientation. -/
def rowCost {n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (bits : ℕ) : ℕ :=
  (∑ t : Fin (singlePairTrials n d), (6*n+20 +
    if singleTrialValid i a b t then 5+bits*(13*(n+1)+7) else 1)) + 1

/-- All memory words after the actual native ordered row pass, starting
from any row subtotals. Only the numeric bound on final sums is needed. -/
theorem row_run {n d w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a b : Fin d) (base bits : ℕ)
    (start : Owned.singleReady i a b 0 (.ofWords r m))
    (r5 : (r 5).val = n) (r9 : (r 9).val = base) (r21 : (r 21).val = bits)
    (fit : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (room : base+(n+1) ≤ 2^w) (cap : ∀ j < n+1,
      prefixImage i a b base bits (readings m) (singlePairTrials n d) (base+j) < 2^w) :
    TestRun pub macros (row n) r m (rowCost i a b bits) True fun z =>
      z.mem = prefixImage i a b base bits (readings m) (singlePairTrials n d) ∧
      ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val := by
  let img := prefixImage i a b base bits (readings m)
  let I (k : ℕ) (z : NatState) : Prop := z.reg 18 = k ∧ z.mem = img k ∧
    ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val
  have stable : Owned.stableLow I := by
    intro k z y hz lo mem
    exact ⟨(lo 18 (by decide)).trans hz.1, mem.trans hz.2.1,
      fun j hj h18 h20 => (lo j hj).trans (hz.2.2 j hj h18 h20)⟩
  obtain ⟨sr0,sr1,sr10,sr11,sr12,sr14,sr15,sr18,sr19⟩ := start
  have regs (k : ℕ) (z : NatState) (hz : I k z) : Owned.singleReady i a b k z :=
    ⟨(hz.2.2 0 (by decide) (by decide) (by decide)).trans sr0,
     (hz.2.2 1 (by decide) (by decide) (by decide)).trans sr1,
     (hz.2.2 10 (by decide) (by decide) (by decide)).trans sr10,
     (hz.2.2 11 (by decide) (by decide) (by decide)).trans sr11,
     (hz.2.2 12 (by decide) (by decide) (by decide)).trans sr12,
     (hz.2.2 14 (by decide) (by decide) (by decide)).trans sr14,
     (hz.2.2 15 (by decide) (by decide) (by decide)).trans sr15,
     hz.1,(hz.2.2 19 (by decide) (by decide) (by decide)).trans sr19⟩
  have next (t : Fin (singlePairTrials n d)) (z : NatState) (cursor : z.reg 18 = t.val)
      (mem : z.mem = img (t.val+1))
      (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val) :
      I (t.val+1) (Owned.increment 18 z) :=
    ⟨by simp [Owned.increment,cursor], mem,
      fun j hj h18 h20 => (Function.update_of_ne h18 ..).trans (low j hj h18 h20)⟩
  have visit (t : Fin (singlePairTrials n d)) (hv : singleTrialValid i a b t) (u : Bank w) (mm : Memory w)
      (ht : I t.val (.ofWords u mm)) (ha : Owned.singleAt i a b t (.ofWords u mm)) :
      TestRun pub macros family u mm (5+bits*(13*(n+1)+7)) True (Owned.nextAt I 18 t.val) := by
    have eqn := prefix_visit i a b base bits (readings m) t hv
    have hmem : readings mm = img t.val := ht.2.1
    let x := (labels i a b t).1
    let y := (labels i a b t).2
    have good (j : ℕ) (hj : j < n+1) : readings mm (base+j) + bits*Cube.RowAccum.unequalDigit d x y j < 2^w := by
      have hm := (prefix_le i a b base bits (readings m) t.isLt (base+j)).trans_lt (cap j hj)
      rw [eqn] at hm
      simpa only [hmem, img, familyImage,Nat.le_add_right,Nat.add_lt_add_iff_left,hj,and_self,ite_true,
        Nat.add_sub_cancel_left] using hm
    have h := family_run pub macros u mm base n d x y bits
      ((ht.2.2 0 (by decide) (by decide) (by decide)).trans sr0)
      ((ht.2.2 1 (by decide) (by decide) (by decide)).trans sr1)
      ((ht.2.2 9 (by decide) (by decide) (by decide)).trans r9)
      ((ht.2.2 5 (by decide) (by decide) (by decide)).trans r5)
      ((ht.2.2 10 (by decide) (by decide) (by decide)).trans sr10) ha.1 ha.2
      ((ht.2.2 21 (by decide) (by decide) (by decide)).trans r21) (Nat.zero_lt_of_lt a.isLt) dim room good
    exact h.mono le_rfl Iff.rfl fun z hz => by
      have h18 := (hz.2 18 (by decide) (by decide)).trans ht.1
      refine ⟨(hz.2 1 (by decide) (by decide)).trans ((ht.2.2 1 (by decide) (by decide) (by decide)).trans sr1),
        h18, next t z h18 ?_ fun j hj h18 h20 => (hz.2 j hj h20).trans (ht.2.2 j hj h18 h20)⟩
      rw [hz.1,hmem]
      exact eqn.symm
  have skip (t : Fin (singlePairTrials n d)) (hv : ¬singleTrialValid i a b t) (z : NatState) (hz : I t.val z) :=
    next t z hz.1 (hz.2.1.trans (prefix_skip i a b base bits (readings m) t hv).symm) hz.2.2
  have zero : I 0 (.ofWords r m) := ⟨sr18,by ext k; simp [img,prefixImage,NatState.ofWords],
    fun _ _ _ _ => rfl⟩
  exact (Owned.singleRow_run pub macros i a b family (fun _ => 5+bits*(13*(n+1)+7))
    (fun _ => True) I stable regs fit labelFit visit skip r m zero).mono le_rfl (by simp) fun _ h => h.2

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISASingleTallyPhysical.lean
section

/-! # Preparing one physical orientation and computing its subtotal

The ordered row traversal starts from two specified grouping symbols. Before
a scan the native code loads its radix powers and resets its candidate cursor.
The opposite orientation uses the same row array and swaps the two symbols.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM

variable {n d : ℕ}

/-- Persistent row metadata shared by the scans of both orientations. -/
structure Config (i : Fin (n+1)) (a b : Fin d) (rowBase bits : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  dim : z.reg 5 = n
  tail : z.reg 6 = d^n
  place : z.reg 7 = d^i.val
  row : z.reg 9 = rowBase
  radix : z.reg 10 = d
  left : z.reg 14 = a.val
  right : z.reg 15 = b.val
  count : z.reg 21 = bits

/-- Carry the configuration across a fragment preserving its registers. -/
theorem Config.transfer {i : Fin (n+1)} {a b : Fin d} {base bits : ℕ} {x y : NatState}
    (hx : Config i a b base bits x) (keep : ∀ r : Reg, r.val < 24 → r ≠ 18 → r ≠ 20 → y.reg r = x.reg r) :
    Config i a b base bits y :=
  ⟨(keep 0 (by decide) (by decide) (by decide)).trans hx.zero,
   (keep 1 (by decide) (by decide) (by decide)).trans hx.one,
   (keep 5 (by decide) (by decide) (by decide)).trans hx.dim,
   (keep 6 (by decide) (by decide) (by decide)).trans hx.tail,
   (keep 7 (by decide) (by decide) (by decide)).trans hx.place,
   (keep 9 (by decide) (by decide) (by decide)).trans hx.row,
   (keep 10 (by decide) (by decide) (by decide)).trans hx.radix,
   (keep 14 (by decide) (by decide) (by decide)).trans hx.left,
   (keep 15 (by decide) (by decide) (by decide)).trans hx.right,
   (keep 21 (by decide) (by decide) (by decide)).trans hx.count⟩

/-- Restore the ordered label loop's radix and dimensions and reset its cursor. -/
def reset : Code := .block [.copy 11 6,.copy 12 7,.copy 18 0,.binary .mul 19 11 11]

/-- Swap the endpoint groups before running the second orientation of a strict row. -/
def swap : Code := .block [.copy 50 14,.copy 14 15,.copy 15 50]

/-- The complete ordered orientation starting with the common metadata. -/
def oriented (n : ℕ) : Code := .seq reset (row n)

/-- Mathematical width contributed at a cut by the physical slots in this orientation. -/
def countAt {blocks K h : ℕ} (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (a b : Fin d) (j : Fin (n+1)) : ℕ :=
  ∑ k : SingleScan blocks (h*B) i a b, crossCount B s select (.inr (singleOrderedEquiv blocks (h*B) i a b k).val) j

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- The actual orientation computes precisely the physical singleton subtotal. -/
theorem oriented_run {blocks K h : ℕ} (i : Fin (n+1)) (a b : Fin d) (base B s : ℕ)
    (select : Packet n d blocks → Selector n K h) (r : Bank w) (m : Memory w)
    (cfg : Config i a b base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w)
    (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (cap : ∀ j : Fin (n+1), readings m (base+j.val)+countAt B s select i a b j < 2^w) :
    BoundedRun pub mac (oriented n) r m (4+rowCost i a b (blocks*(h*B))) fun z =>
      Config i a b base (blocks*(h*B)) z ∧
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val)+countAt B s select i a b j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x := by
  let st := NatState.ofWords r m
  have safe : reset.fixedSafe w (readings pub) st := by
    simpa (config := {decide := true}) [reset,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,st,cfg.tail,singlePairTrials] using ctr
  apply (reset.runFixed pub mac r m safe).seq
  intro u mm hu
  have hu' : NatState.ofWords u mm = reset.fixedEval (readings pub) st := hu
  have hm : readings mm = readings m := congrArg NatState.mem hu'
  have c : Config i a b base (blocks*(h*B)) (.ofWords u mm) := by
    rw [hu']
    rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
    constructor <;> simp (config := {decide := true}) [reset,Code.block,Code.fixedEval,Code.evalNat,st, h0,h1,h5,h6,h7,h9,h10,h14,h15,h21]
  have ready : Owned.singleReady i a b 0 (.ofWords u mm) := by
    rw [hu']
    rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
    simp (config := {decide := true}) [Owned.singleReady,reset,Code.block,Code.fixedEval,Code.evalNat,
      st,addressOp,singlePairTrials, h0,h1,h6,h7,h10,h14,h15]
  have wordfit (j : ℕ) (hj : j < n+1) :
      prefixImage i a b base (blocks*(h*B)) (readings mm) (singlePairTrials n d) (base+j) < 2^w := by
    exact (final_cut i a b base B s (readings mm) select ⟨j,hj⟩).trans_lt (hm ▸ cap ⟨j,hj⟩)
  apply ((row_run pub mac u mm i a b base (blocks*(h*B)) ready c.dim c.row c.count
    ctr labelFit dim room wordfit).complete trivial).mono le_rfl
  intro z hz
  refine ⟨c.transfer hz.2, fun j => ?_, fun x hx => ?_⟩
  · rw [hz.1,hm]
    exact final_cut i a b base B s (readings m) select j
  · rw [hz.1,hm]
    exact final_outside i a b base (blocks*(h*B)) (readings m) (singlePairTrials n d) x hx

/-- The reverse orientation reuses the same subtotal array and all numeric metadata. -/
theorem swap_run (i : Fin (n+1)) (a b : Fin d) (base bits : ℕ) (r : Bank w) (m : Memory w)
    (cfg : Config i a b base bits (.ofWords r m)) :
    BoundedRun pub mac swap r m 3 fun z => Config i b a base bits z ∧ z.mem = readings m := by
  apply (swap.runFixed pub mac r m (by simp [swap,Code.block,Code.fixedSafe,Code.safeReadOnly])).mono le_rfl
  rintro z rfl
  refine ⟨?_,rfl⟩
  rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
  constructor <;> simp (config := {decide := true}) [swap,Code.block,Code.fixedEval,Code.evalNat, h0,h1,h5,h6,h7,h9,h10,h14,h15,h21]

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRowSetupPacket.lean
section

/-! # Native setup of the strict symbol-pair packet loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open Cube Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM

/-- Convert the loaded endpoint count and grouping place into packet trial counts. -/
def packetRadices : Code := .block [.binary .mul 11 10 10,.binary .mul 12 12 12,
  .binary .mul 19 19 13,.binary .mul 19 19 2]

/-- Native packet setup. The static gadget parameters use the fixed literal table;
all layout-dependent operands are loaded from the primary frame and its two arrays. -/
def packet (n b h K s : ℕ) : Code := .seq single (.seq packetRadices (parameters n b h K s))

/-- The initializer never branches on a guessed bit or invokes a private routine. -/
theorem packet_deterministic (n b h K s : ℕ) : (packet n b h K s).deterministic = true := by
  simp only [packet,Code.deterministic,single_swap_deterministic.1,
    show packetRadices.deterministic = true by decide,parameters_deterministic,Bool.and_true]

/-- Neither packet setup nor its fixed scalar construction emits signed events or private choices. -/
theorem packet_unsigned (n b h K s : ℕ) : (packet n b h K s).unsigned = true := by
  simp only [packet,Code.unsigned,show single.unsigned = true by decide,
    show packetRadices.unsigned = true by decide,parameters_unsigned,Bool.and_true]

private theorem held_ne {j : Reg} (hj : Held j) : j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 19 ∧ j ≠ 8 ∧ j ≠ 9 ∧
    j ≠ 16 ∧ j ≠ 57 ∧ j ≠ 58 := by
  simp only [Held,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> decide

/-- An addressed frame, the selected grouping coordinate and the endpoint registers supply
every input of the packet iterator and its vertex/selector callback. -/
theorem packet_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (pair : Symbols l.d) (b h K s : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (trials : packetTrials n l.d l.blocks < 2^w) (widthFit : selectorWidth n K h < 2^w)
    (countFit : Fintype.card (Selector n K h) < 2^w) (strideFit : bankWidth n b h K s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (ha : readings r 14 = pair.val.1.val) (hb : readings r 15 = pair.val.2.val) :
    BoundedRun pub mac (packet n b h K s) r m (packet n b h K s).slots (fun z =>
      Owned.packetReady (blocks := l.blocks) i pair (bankWidth n b h K s) l.bank 0 z ∧
      z.reg 5 = n ∧ z.reg 8 = selectorWidth n K h ∧ z.reg 9 = Fintype.card (Selector n K h) ∧
      (∀ j, Held j → z.reg j = readings r j) ∧ z.mem = readings m) := by
  apply (prepare_run pub mac r m l i loaded fit h0 h1 axis).seq
  rintro t mt ⟨p,keep,mem⟩
  have hi : l.d^i.val ≤ l.d^n := Nat.pow_le_pow_right (Nat.zero_lt_of_lt pair.val.1.isLt) (by omega)
  have place : l.d^i.val*l.d^i.val < 2^w := (Nat.mul_le_mul hi hi).trans_lt fit.endpoints
  have bound : singlePairTrials n l.d*l.blocks*2 = packetTrials n l.d l.blocks := by
    simp only [singlePairTrials,packetTrials,mul_pow]; ac_rfl
  have count : singlePairTrials n l.d*l.blocks*2 < 2^w := bound ▸ trials
  have h10 : readings t 10 = l.d := p.radix
  have h12 : readings t 12 = l.d^i.val := p.place
  have h13 : readings t 13 = l.blocks := p.blocks
  have h19 : readings t 19 = singlePairTrials n l.d := p.trials
  have h2 : readings t 2 = 2 := p.two
  have safe : packetRadices.fixedSafe w (readings pub) (.ofWords t mt) := by
    simp (config := {decide := true}) [packetRadices,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
      Code.safeReadOnly,addressOp,addressOpFits,NatState.ofWords,h10,h12,h13,h19,h2,place,fit.square,count]
    omega
  apply (Code.runFixed packetRadices pub mac t mt safe).seq
  rintro u mu eu
  have ur := congrArg NatState.reg eu
  have um : readings mu = readings mt := congrArg NatState.mem eu
  have ku (j : Reg) (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : readings u j = readings t j := by
    change (NatState.ofWords u mu).reg j = _
    rw [eu]
    simp [packetRadices,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,j11,j12,j19]
  have u11 : readings u 11 = l.d*l.d := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h10] using congrFun ur 11
  have u12 : readings u 12 = (l.d*l.d)^i.val := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h12,mul_pow] using congrFun ur 12
  have u19 : readings u 19 = packetTrials n l.d l.blocks := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h19,h13,h2,bound] using congrFun ur 19
  have hw : 1 < 2^w := by have h := fit.primary; omega
  apply (parameters_run pub mac u mu n b h K s widthFit countFit strideFit hw).mono le_rfl
  rintro z ⟨w8,c9,stride,kz,zm⟩
  have fixed (j : Reg) (hj : Held j) : z.reg j = readings r j := by
    obtain ⟨j11,j12,j19,j8,j9,j16,j57,j58⟩ := held_ne hj
    exact (kz _ j8 j9 j16 j57 j58).trans ((ku _ j11 j12 j19).trans (keep _ hj))
  have preserved (j : Reg) (j8 : j ≠ 8) (j9 : j ≠ 9) (j16 : j ≠ 16) (j57 : j ≠ 57) (j58 : j ≠ 58)
      (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : z.reg j = readings t j :=
    (kz _ j8 j9 j16 j57 j58).trans (ku _ j11 j12 j19)
  refine ⟨⟨(fixed _ (by decide)).trans h0,(fixed _ (by decide)).trans h1,?_,?_,?_,?_,?_,
    (fixed _ (by decide)).trans ha,(fixed _ (by decide)).trans hb,stride,?_,?_,?_⟩,?_,w8,c9,fixed,zm.trans (um.trans mem)⟩
  · exact (preserved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.two
  · exact (preserved 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.radix
  · exact (kz 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u11
  · exact (kz 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u12
  · exact (preserved 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.blocks
  · exact (preserved 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.bank
  · exact (preserved 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.cursor
  · exact (kz 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u19
  · exact (preserved 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.dim

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedVertexRow.lean
section

/-! # A full native directory of all vertices incident to one packet row

The candidate loop visits one strict unordered symbol row. On a selected
packet it validates the stored selector and appends the vertices at the
team's designated lower or upper group. The proof tracks the shared memory
after every counter, including skipped counter positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex VPVNP.BurstRAM
open RoutingISA.Owned

variable {n d blocks w : ℕ}

/-- Native vertex directory writer for a team endpoint of one strict row. -/
def vertexRow (n : ℕ) : Code := rowLoop (packetCandidate n) vertexCallback

private def At (orig : Reg → ℕ) (cursor : ℕ) (img : ℕ × (ℕ → ℕ)) (z : NatState) : Prop :=
  (∀ j : Reg, j.val < 24 → j ≠ 7 → j ≠ 18 → z.reg j = orig j) ∧
  z.reg 7 = img.1 ∧ z.reg 18 = cursor ∧ z.mem = img.2

private theorem advanceAt {orig : Reg → ℕ} {k : ℕ} {img : ℕ × (ℕ → ℕ)} {z : NatState}
    (h : At orig k img z) : At orig (k+1) img (increment 18 z) := by
  obtain ⟨rest,out,cursor,mem⟩ := h
  refine ⟨fun j hj h7 h18 => (Function.update_of_ne h18 ..).trans (rest j hj h7 h18),?_,?_,mem⟩
  · simpa (config := {decide := true}) [increment] using out
  · simp [increment,cursor]

/-- The native row returns exactly for binary, in-range selectors on all its
physical packets. It outputs the full half-cube directory, preserving the
input bank, and advances by three words per emitted vertex. -/
theorem vertexRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride out width count : ℕ)
    (s : Bank w) (m : Memory w) (ready : packetReady (blocks := blocks) i pair stride base 0 (.ofWords s m))
    (group : readings s 3 = (if high then pair.val.2 else pair.val.1).val)
    (coord : readings s 4 = i.val) (dim : readings s 5 = n) (output : readings s 7 = out)
    (bits : readings s 8 = width) (choices : readings s 9 = count)
    (hs : 0 < stride) (word : width ≤ w) (widthFit : width ≤ stride)
    (bankRoom : base + (d*d)^(n+1)*2*blocks*stride ≤ out)
    (directoryRoom : out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w)
    (loopFit : packetTrials n d blocks < 2^w) (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros (vertexRow n) s m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then 2+emitPacketCost n width else 1))+1)
      (∀ p : Packet n d blocks, p.1.1 i = pair →
        SelectorRead.Valid (readings m) (bankAt base stride p) width count) fun z =>
      z.mem = (rowImage (blocks := blocks) i pair high base stride width out (readings m) (packetTrials n d blocks)).2 ∧
      z.reg 7 = out+(2*blocks*(d.choose 2)^n)*(3*2^n) ∧
      z.reg 18 = packetTrials n d blocks ∧
      ∀ j : Reg, j.val < 24 → j ≠ 7 → j ≠ 18 → z.reg j = readings s j := by
  let N := packetTrials n d blocks
  let img := rowImage (blocks := blocks) i pair high base stride width out (readings m)
  let I k := At (readings s) k (img k)
  let addr (t : Fin N) := base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride
  let good (t : Fin N) := SelectorRead.Valid (readings m) (addr t) width count
  have outFit : out < 2^w := by omega
  have space (t : Fin N) : addr t + width ≤ out := by
    have b := Nat.mul_le_mul_right stride (trialPacketIndex_lt i pair t)
    rw [Nat.succ_mul] at b
    dsimp only [addr]
    omega
  have stable : stableLow I := by
    intro k z y ⟨rest,h7,h18,mem⟩ hl hm
    exact ⟨fun j hj a b => (hl j hj).trans (rest j hj a b), (hl 7 (by decide)).trans h7,
      (hl 18 (by decide)).trans h18, hm.trans mem⟩
  rcases ready with ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩
  have regs k z (hi : I k z) : packetReady (blocks := blocks) i pair stride base k z := by
    obtain ⟨keep,_,cursor,_⟩ := hi
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cursor,?_⟩ <;>
      apply Eq.trans (keep _ (by decide) (by decide) (by decide)) <;> assumption
  have visit (t : Fin N) (h : packetTrialValid t) u mu (hi : I t.val (.ofWords u mu))
      (atPacket : packetAt i pair stride base t (.ofWords u mu)) :
      TestRun pub macros vertexCallback u mu (2+emitPacketCost n width) (good t) (nextAt I 18 t.val) := by
    obtain ⟨rest,outPtr,cursor,mem⟩ := hi
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    obtain ⟨found,row,orient,rank⟩ := selected_fields i pair t h
    change packetAtNat i pair t.val = some p at found
    have haddr : addr t = bankAt base stride p := congrArg (fun q => base+q*stride) rank
    obtain ⟨hb,ho,_⟩ := atPacket
    have frame := (rowImage_frame (blocks := blocks) i pair high base stride width out (readings m) t.val).2
    have agree (j : ℕ) (hj : j < width) : readings mu (addr t+j) = readings m (addr t+j) :=
      (congrFun mem _).trans (frame _ (by have := space t; omega))
    have congruence := selector_read_congr (count := count) agree
    have countFit := Nat.mul_le_mul_right (3*2^n) (selectedPrefix_capacity i pair t h)
    rw [Nat.add_mul,one_mul] at countFit
    have outputFit : (img t.val).1+3*2^n < 2^w := by
      dsimp only [img]
      rw [rowImage_cursor]
      omega
    have g : readings u 3 = (groupSymbol p i high).val := by
      rw [groupSymbol,row]
      exact (rest 3 (by decide) (by decide) (by decide)).trans group
    have upper : readings u 15 = (p.1.1 i).val.2.val := by
      rw [row]
      exact (rest 15 (by decide) (by decide) (by decide)).trans r15
    have run := vertexCallback_run (pub := pub) (macros := macros) p i high u mu upper (ho.trans orient.symm)
      g ((rest 4 (by decide) (by decide) (by decide)).trans coord)
      ((rest 5 (by decide) (by decide) (by decide)).trans dim) hb outPtr
      ((rest 8 (by decide) (by decide) (by decide)).trans bits)
      ((rest 9 (by decide) (by decide) (by decide)).trans choices) word ((space t).trans outFit.le)
      outputFit indices small
    apply run.mono le_rfl congruence.2
    rintro z ⟨newPtr,newMem,keep⟩
    have next : img (t.val+1) = appendPacket i high base stride width (readings m) p (img t.val) := by
      dsimp only [img]
      rw [rowImage,found]
    refine ⟨(keep 1 (by decide) (by decide)).trans ((rest 1 (by decide) (by decide) (by decide)).trans r1),
      (keep 18 (by decide) (by decide)).trans cursor, advanceAt ?_⟩
    refine ⟨fun j hj h7 h18 => (keep j hj h7).trans (rest j hj h7 h18), ?_,
      (keep 18 (by decide) (by decide)).trans cursor, ?_⟩
    · rw [next]; exact newPtr
    · rw [next]
      change z.mem = image _ _ _ _ _ _ _
      change z.mem = image (img t.val).1 (addr t) (SelectorRead.decoded (readings mu) (addr t) width).val
        (2^i.val) (ownerBit i p.1.2 high).toNat (readings mu) (2^n) at newMem
      change readings mu = (img t.val).2 at mem
      rw [congruence.1,mem,haddr] at newMem
      exact newMem
  have skip (t : Fin N) (h : ¬packetTrialValid t) z (hz : I t.val z) :
      I (t.val+1) (increment 18 z) := by
    have same : img (t.val+1) = img t.val := by simp [img,rowImage,packetAtNat,packetTrial,h]
    change At _ _ (img (t.val+1)) _
    rw [same]
    exact advanceAt hz
  have start : I 0 (.ofWords s m) := ⟨fun _ _ _ _ => rfl,output,r18,rfl⟩
  have run := packetRow_run pub macros i pair stride base vertexCallback (fun _ => 2+emitPacketCost n width)
    good I stable regs loopFit hs (fun t => (Nat.le_add_right _ _).trans_lt ((space t).trans_lt outFit)) visit skip s m start
  apply run.mono le_rfl ?_ ?_
  · constructor
    · intro chk p hp
      let t := (packetRowEquiv i pair).symm ⟨p,hp⟩
      have he : (packetRowEquiv i pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
      have k := trialPacketIndex_eq i pair t
      rw [he] at k
      simpa only [good,addr,k,bankAt] using chk t.val t.property
    · intro chk t ht
      let p := packetRowEquiv i pair ⟨t,ht⟩
      simpa only [good,addr,trialPacketIndex_eq i pair ⟨t,ht⟩,bankAt,p] using chk p.val p.property
  · rintro z ⟨rest,pointer,cursor,mem⟩
    exact ⟨mem,pointer.trans ((rowImage_cursor i pair high base stride width out (readings m) N).trans
      (congrArg (fun k => out+k*(3*2^n)) (selectedPrefix_end i pair))),cursor,rest⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedVertexReadout.lean
section

/-! # Recovering the physical origin of every emitted vertex record

The compact packet rank counts successful earlier trials. Multiplying it
by the half-cube size and adding the local vertex rank gives the triple's
actual location in the owned directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex Finset

variable {n d blocks : ℕ}

private theorem retain (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) {k l : ℕ} (hkl : k ≤ l) :
    let st := rowImage (blocks := blocks) i pair high base stride width out initial
    (st k).1 ≤ (st l).1 ∧ ∀ a < (st k).1, (st l).2 a = (st k).2 a := by
  induction hkl with
  | refl => exact ⟨le_rfl,fun _ _ => rfl⟩
  | @step l _ ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair l with
    | none => exact ih
    | some p =>
      refine ⟨Nat.le_add_right_of_le ih.1,fun a ha => ?_⟩
      exact (image_outside _ _ _ _ _ _ _ a (.inl (ha.trans_le ih.1))).trans (ih.2 a ha)

/-- In the completed row, the three words at each dense rank are the bank of
the specified packet, its stored selector, and the canonical index of the
specified vertex at the local grouping symbol. -/
theorem rowImage_at (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) (j : Fin (2^n)) :
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    let bank := bankAt base stride p
    let sel := (SelectorRead.decoded initial bank width).val
    let a := out+3*(selectedPrefix (blocks := blocks) i pair t.val * 2^n+j.val)
    let M := (rowImage (blocks := blocks) i pair high base stride width out initial (packetTrials n d blocks)).2
    M a = bank ∧ M (a+1) = sel ∧ M (a+2) = (Tally.vertexOrder (n+1) (owned p i high j).val).val := by
  intro p bank sel a M
  let img := rowImage (blocks := blocks) i pair high base stride width out initial
  let v := img t.val
  have here : img (t.val+1) = appendPacket i high base stride width initial p v := by
    dsimp only [img]
    rw [rowImage, (selected_fields i pair t h).1]
  have ca : a = v.1+3*j.val := by
    dsimp only [a,v,img]
    rw [rowImage_cursor]
    ring
  have keep : ∀ a < (img (t.val+1)).1, (img (packetTrials n d blocks)).2 a = (img (t.val+1)).2 a :=
    (retain (blocks := blocks) i pair high base stride width out initial (k := t.val+1) (l := packetTrials n d blocks) t.isLt).2
  have below : a+2 < (img (t.val+1)).1 := by
    rw [here,ca]
    change _ < v.1+3*2^n
    have := j.isLt
    omega
  change (img _).2 a = _ ∧ (img _).2 (a+1) = _ ∧ (img _).2 (a+2) = _
  rw [keep a (by omega),keep (a+1) (by omega),keep (a+2) below,here,ca]
  obtain ⟨x,y,_⟩ := image_at j.isLt v.1 bank sel (2^i.val) (ownerBit i p.1.2 high).toNat v.2
  exact ⟨x,y,image_vertex p i high j v.1 bank sel v.2⟩

private theorem prefix_mono (i : Fin (n+1)) (pair : Symbols d) {k l : ℕ} (h : k ≤ l) :
    selectedPrefix (blocks := blocks) i pair k ≤ selectedPrefix (blocks := blocks) i pair l :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => Nat.zero_le _

/-- The counter's emitted prefix ranks enumerate every compact packet slot
exactly once. The inverse exists because the strict row cardinality is exact. -/
noncomputable def densePacketEquiv (i : Fin (n+1)) (pair : Symbols d) :
    {t : Fin (packetTrials n d blocks) // packetTrialValid t} ≃ Fin (2*blocks*(d.choose 2)^n) := by
  let rank (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) : Fin (2*blocks*(d.choose 2)^n) :=
    ⟨selectedPrefix (blocks := blocks) i pair t.val.val,selectedPrefix_capacity i pair t.val t.property⟩
  refine Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro x y e
    have strict (u v : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) (h : u.val < v.val) :
        (rank u).val < (rank v).val := by
      have step : selectedPrefix (blocks := blocks) i pair (u.val.val+1) =
          selectedPrefix (blocks := blocks) i pair u.val.val+1 := by
        unfold selectedPrefix
        rw [sum_range_succ, (selected_fields i pair u.val u.property).1]
        rfl
      have le := prefix_mono (blocks := blocks) i pair (k := u.val.val+1) (l := v.val.val) h
      change selectedPrefix (blocks := blocks) i pair u.val.val < _
      rwa [step] at le
    obtain h | h | h := lt_trichotomy x.val y.val
    · exact ((strict x y h).ne (congrArg Fin.val e)).elim
    · exact Subtype.ext h
    · exact ((strict y x h).ne (congrArg Fin.val e.symm)).elim
  · exact (Fintype.card_congr (packetRowEquiv i pair)).trans ((card_packets_row i pair).trans (Fintype.card_fin _).symm)

/-- The equivalence uses the numeric prefix seen by the executable loop. -/
theorem densePacketEquiv_val (i : Fin (n+1)) (pair : Symbols d)
    (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
    (densePacketEquiv i pair t).val = selectedPrefix (blocks := blocks) i pair t.val.val := rfl

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end
