-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.LabelIndexAllocation
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.BorderVNP.ShortenPublicPopulationJoint
import OAI.Computability.BorderVNP.CubeHostScatterCoupling

-- OAI/Computability/BorderVNP/CubeHostScatterReadback.lean
section

/-! # Reading back the bits scattered into each owned cell's exterior bank

The physical sparse order may interleave both ends of a cable with arbitrary unowned
or absorbed cables. Disjoint destination intervals ensure that each copied bit survives
all subsequent endpoints. All addresses outside the visited intervals retain their inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA.CompactWrite

/-- Distinct owned endpoints in the directory occupy disjoint half-open intervals. -/
def Layout.SeparateDestinations (l : Layout) (m : ℕ → ℕ) : Prop :=
  ∀ i < l.count, ∀ s, l.Owned m i s → ∀ k < l.count, ∀ t, l.Owned m k t →
    (i,s) ≠ (k,t) → Disjoint (l.dest m i s) (l.width m i) (l.dest m k t) (l.width m k)

/-- The actual owned endpoints to be placed among the cell bank's supplied words. -/
abbrev Layout.OwnedEnd (l : Layout) (m : ℕ → ℕ) :=
  {p : Fin l.count × Bool // l.Owned m p.1 p.2}

/-- The compact cell-bank layout gives disjoint destinations. Other supplied words may
share the same cell and occupy slots between the embedded crossing ends. -/
theorem Layout.separateDestinations_of_slabs {l : Layout} {m : ℕ → ℕ} {A : Type*}
    [Fintype A] {cells : ℕ} (cell : A → Fin cells) (row : A ↪ ℕ) (width : A → ℕ)
    (origin stride : ℕ) (room : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ stride)
    (ends : l.OwnedEnd m ↪ A)
    (widths : ∀ p, width (ends p) = l.width m p.val.1)
    (placed : ∀ p, l.dest m p.val.1 p.val.2 = origin + (cell (ends p)).val*stride +
      Packing.Directory.DataSlabs.base cell row width (ends p)) :
    l.SeparateDestinations m := by
  intro i hi s hs k hk t ht ne
  let p : l.OwnedEnd m := ⟨(⟨i,hi⟩,s),hs⟩
  let q : l.OwnedEnd m := ⟨(⟨k,hk⟩,t),ht⟩
  by_contra h
  change ¬(_ ≤ _ ∨ _ ≤ _) at h
  let a := max (l.dest m i s) (l.dest m k t)
  have pos := hs.1
  have pos' := ht.1
  have wp : a-l.dest m i s < width (ends p) := by
    rw [widths]; change a-l.dest m i s < l.width m i; dsimp [a]; omega
  have wq : a-l.dest m k t < width (ends q) := by
    rw [widths]; change a-l.dest m k t < l.width m k; dsimp [a]; omega
  let x : (v : A) × Fin (width v) := ⟨ends p,⟨a-l.dest m i s,wp⟩⟩
  let y : (v : A) × Fin (width v) := ⟨ends q,⟨a-l.dest m k t,wq⟩⟩
  have addr : Packing.Directory.DataSlabs.address cell row width origin stride x =
      Packing.Directory.DataSlabs.address cell row width origin stride y := by
    dsimp only [Packing.Directory.DataSlabs.address,x,y]
    rw [← placed p,← placed q]
    change l.dest m i s+(a-l.dest m i s) = l.dest m k t+(a-l.dest m k t)
    dsimp [a]; omega
  have equal := Packing.Directory.DataSlabs.address_injective cell row width origin stride room addr
  exact ne (congrArg (fun v : l.OwnedEnd m => (v.val.1.val,v.val.2))
    (ends.injective (congrArg Sigma.fst equal)))

variable {l : Layout} {before mem : ℕ → ℕ}

private theorem copyEnd_off {i a : ℕ} {side : Bool}
    (away : l.Owned before i side → a < l.dest before i side ∨ l.dest before i side+l.width before i ≤ a) :
    l.copyEnd before mem i side a = mem a := by
  apply ite_eq_right
  rintro ⟨owned,low,high⟩
  rcases away owned with h | h <;> omega

/-- Addresses outside all owned intervals of the first rows keep their input value.
This also covers the empty scan and a directory containing only absorbed cables. -/
theorem Layout.prefix_outside (l : Layout) (before : ℕ → ℕ) (n a : ℕ)
    (away : ∀ i < n, ∀ s, l.Owned before i s →
      a < l.dest before i s ∨ l.dest before i s + l.width before i ≤ a) :
    l.prefix before n a = before a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Layout.prefix,copyEnd_off (away n (Nat.lt_succ_self _) true),
      copyEnd_off (away n (Nat.lt_succ_self _) false)]
    exact ih fun i hi => away i (Nat.lt_succ_of_lt hi)

private theorem copyEnd_bit {i j : ℕ} {side : Bool} (owned : l.Owned before i side)
    (hj : j < l.width before i) :
    l.copyEnd before mem i side (l.dest before i side+j) = before (l.source before i side j) := by
  simp only [Layout.copyEnd,owned,Nat.le_add_right,Nat.add_lt_add_iff_left,hj,
    and_self,ite_true,Nat.add_sub_cancel_left]

private theorem copyEnd_other (apart : l.SeparateDestinations before) {i k j : ℕ} {s t : Bool}
    (hi : i < l.count) (hk : k < l.count) (owned : l.Owned before i s)
    (hj : j < l.width before i) (different : (i,s) ≠ (k,t)) :
    l.copyEnd before mem k t (l.dest before i s+j) = mem (l.dest before i s+j) := by
  apply copyEnd_off
  intro other
  rcases apart i hi s owned k hk t other different with h | h <;> omega

/-- After any prefix containing its row, each owned endpoint bit reads back exactly
the original singleton or antipodal packet bit chosen by its physical source address. -/
theorem Layout.prefix_owned_bit {l : Layout} {before : ℕ → ℕ}
    (apart : l.SeparateDestinations before) {i n : ℕ} (hin : i < n) (hn : n ≤ l.count)
    {s : Bool} (owned : l.Owned before i s) {j : ℕ} (hj : j < l.width before i) :
    l.prefix before n (l.dest before i s+j) = before (l.source before i s j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hi : i < l.count := hin.trans_le hn
    have hk : n < l.count := by omega
    rw [Layout.prefix]
    by_cases same : i = n
    · subst i
      cases s with
      | false =>
        rw [copyEnd_other apart hk hk owned hj (by simp : (n,false) ≠ (n,true))]
        exact copyEnd_bit owned hj
      | true => exact copyEnd_bit owned hj
    · rw [copyEnd_other apart hi hk owned hj (by simp [same] : (i,s) ≠ (n,true)),
        copyEnd_other apart hi hk owned hj (by simp [same] : (i,s) ≠ (n,false))]
      exact ih (by omega) (by omega)

/-- At the end of the directory, all owned source bits have arrived and every other
address retains the original word. -/
theorem Layout.prefix_readback (l : Layout) (before : ℕ → ℕ) (apart : l.SeparateDestinations before) :
    (∀ i < l.count, ∀ s, l.Owned before i s → ∀ j < l.width before i,
      l.prefix before l.count (l.dest before i s+j) = before (l.source before i s j)) ∧
    ∀ a, (∀ i < l.count, ∀ s, l.Owned before i s →
      a < l.dest before i s ∨ l.dest before i s+l.width before i ≤ a) →
      l.prefix before l.count a = before a :=
  ⟨fun _ hi _ owned _ hj => prefix_owned_bit apart hi le_rfl owned hj, prefix_outside l before l.count⟩

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeHostScatterProgram.lean
section

/-! # Running the physical host-cable scatter across the whole compressed directory

The outer scan charges a constant per cable and per owned incident bit. The
complete memory image includes both endpoint visits and all skipped cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Visit the two endpoints of each descriptor in its public order. -/
def traversal : Code := .seq (.copy 13 0) (.whileLt 13 5 rowStep)

/-- Load the shared public frame and scatter all owned host inputs. -/
def program : Code := setup.seq traversal

/-- Upper bound charging the bit loop only on the team's owned crossing endpoints. -/
def traversalTicks (l : Layout) (before : ℕ → ℕ) : ℕ :=
  2+l.count*(rowOverhead+1)+l.incident before*(scatterStep.slots+1)

/-- Numerical clock of the native code: 68 setup and terminating ticks,
82 per cable, and 22 per copied incident bit. -/
theorem program_ticks (l : Layout) (before : ℕ → ℕ) :
    setup.slots + traversalTicks l before = 68 + 82*l.count + 22*l.incident before := by
  rw [traversalTicks,setup_slots,show rowOverhead = 81 by decide,show scatterStep.slots = 21 by decide]
  omega

/-- The outer loop visits the actual compressed table, and the visited prefix
retains the input words needed to execute every later row. -/
theorem run_traversal {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (initial : readings m = before) :
    BoundedRun pub macros traversal s m (traversalTicks l before) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  let I (i : ℕ) (u : Bank w) (mu : Memory w) := l.Ready (.ofWords u mu) ∧ (u 13).val = i ∧
    readings mu = l.prefix before i ∧ l.Frozen before (readings mu)
  have fields (i : ℕ) (u : Bank w) (mu : Memory w) (h : I i u mu) :
      (u 13).val = i ∧ (u 5).val = l.count := ⟨h.2.1,h.1 5 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (u : Bank w) (mu : Memory w) (h : I i u mu) :
      ∃ es t mt, Runs pub macros rowStep u mu es t mt ∧ I (i+1) t mt ∧ traceCost es ≤ rowTicks l before i := by
    obtain ⟨es,t,mt,run,cost,ready',idx,mem⟩ := run_rowStep pub macros l before fit hi u mu h.1 h.2.1 h.2.2.2
    have both := ((h.2.2.2.copyEnd fit hi false).copyEnd fit hi true)
    change readings mt = _ at mem
    refine ⟨es,t,mt,run,⟨ready',idx,?_,mem ▸ both⟩,cost⟩
    simpa only [Layout.prefix,← h.2.2.1] using mem
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  obtain ⟨es,u,mu,load,loadCost,img⟩ := init
  have initI : I 0 u mu := by
    change l.Ready (.ofWords u mu) ∧ (NatState.ofWords u mu).reg 13 = 0 ∧
      (NatState.ofWords u mu).mem = l.prefix before 0 ∧ l.Frozen before (NatState.ofWords u mu).mem
    rw [img]
    refine ⟨fun r hr => ?_,ready 0 (by decide),initial,?_⟩
    · have ne : r ≠ 13 := by rintro rfl; norm_num at hr
      change Function.update _ 13 _ r = _
      rw [Function.update_of_ne ne]
      exact ready r hr
    · change l.Frozen before (readings m)
      rw [initial]
      exact fun _ _ => rfl
  obtain ⟨fs,t,mt,loop,done,cost⟩ := Transmission.loop_runs 13 5 rowStep l.count (rowTicks l before)
    I fields step 0 (Nat.zero_le _) u mu initI
  have sum : (∑ j ∈ Finset.Ico 0 l.count, (rowTicks l before j + 1)) =
      l.count*(rowOverhead+1) + l.incident before*(scatterStep.slots+1) := by
    rw [Nat.Ico_zero_eq_range]
    simp_rw [rowTicks,show ∀ x, rowOverhead+x+1 = (rowOverhead+1)+x by omega]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul,
      Layout.incident,Nat.cast_id,Nat.mul_add]
  rw [sum] at cost
  refine ⟨es++fs,t,mt,.seq load loop,?_,done.1,done.2.1,done.2.2.1⟩
  change traceCost es ≤ 1 at loadCost
  rw [Transmission.cost_append]
  dsimp only [traversalTicks]
  omega

/-- The fixed native program starts on the real physical frame and produces
the complete host-cable image, with time linear in descriptor and owned bit counts. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : readings pub 0 = l.frame) (frame : l.Frame (readings m))
    (frameFit : l.frame+94 < 2^w) (headerFit : readings m (l.frame+63)+8 < 2^w) :
    BoundedRun pub macros program s m (setup.slots+traversalTicks l (readings m)) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix (readings m) l.count) := by
  apply (run_setup pub macros l s m hf frame frameFit headerFit).seq
  intro u mu hu
  exact run_traversal pub macros l (readings m) fit u mu hu.1 hu.2

/-- Every completed native run on the physical frame has the stated clock and
output image. This uses uniqueness of the trace of the deterministic program. -/
theorem program_all_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : readings pub 0 = l.frame) (frame : l.Frame (readings m))
    (frameFit : l.frame+94 < 2^w) (headerFit : readings m (l.frame+63)+8 < 2^w)
    {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w} (run : Runs pub macros program s m es t mt) :
    traceCost es ≤ setup.slots+traversalTicks l (readings m) ∧ l.Ready (.ofWords t mt) ∧
      (t 13).val = l.count ∧ readings mt = l.prefix (readings m) l.count := by
  obtain ⟨fs,u,mu,ok,cost,done⟩ := run_program pub macros l s m fit hf frame frameFit headerFit
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (by decide) ok
  exact ⟨cost,done⟩

/-- Starting from just the public frame, the actual word arrays determine the
layout, final image, and numerical clock of the scatter. -/
theorem run_fromFrame {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w →
    BoundedRun pub macros program s m (68+82*l.count+22*l.incident before) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  intro before base l fit frameFit headerFit
  rw [← program_ticks]
  exact run_program pub macros l s m fit rfl (Layout.fromFrame_frame ..) frameFit headerFit

/-- Each successful native traversal reads back every owned cable bit at its
actual bank destination and leaves the exterior complement untouched. -/
theorem program_readback {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (run : Runs pub macros program s m es t mt) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w → l.SeparateDestinations before →
    traceCost es ≤ 68+82*l.count+22*l.incident before ∧
      (∀ i < l.count, ∀ side, l.Owned before i side → ∀ j < l.width before i,
        readings mt (l.dest before i side+j) = before (l.source before i side j)) ∧
      ∀ a, (∀ i < l.count, ∀ side, l.Owned before i side →
        a < l.dest before i side ∨ l.dest before i side+l.width before i ≤ a) → readings mt a = before a := by
  intro before base l fit frameFit headerFit apart
  obtain ⟨cost,_,_,mem⟩ := program_all_runs pub macros l s m fit rfl (Layout.fromFrame_frame ..) frameFit headerFit run
  rw [mem]
  exact ⟨(program_ticks l before) ▸ cost,l.prefix_readback before apart⟩


end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentStream.lean
section

/-! # The public sparse incoming-fragment stream

The two geometry passes visit all source endpoints and then all destination
endpoints. The third pass visits the populated placement rows. Private
description slots lie beyond the supplied interval. Every emitted quadruple
uses the cell's actual absolute bank pointer and relative supplied offset.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open RoutingISA RoutingISA.SparseExterior Packing.Directory BorderVNP.Cube
open VPVNP.BurstRAM

/-- The four scalar operands passed to the stable per-cell bucketer. -/
structure Quad where
  /-- Destination cell in the sparse geometry. -/
  cell : ℕ
  /-- Logical lane offset in the supplied cell input. -/
  start : ℕ
  /-- First physical source address. -/
  source : ℕ
  /-- Number of consecutive source words. -/
  width : ℕ
  deriving DecidableEq

/-- Concrete RAM words in source-stream order. -/
def Quad.words (q : Quad) := [q.cell,q.start,q.source,q.width]

/-- The corresponding three-word per-cell descriptor and genuine supplied data. -/
def Quad.span (q : Quad) (data : ℕ → ℕ → Bool) : Span :=
  ⟨q.start,q.source,List.ofFn fun j : Fin q.width => data q.cell (q.start+j.val)⟩

@[simp] theorem Quad.span_words (q : Quad) (data : ℕ → ℕ → Bool) :
    (q.span data).words = [q.start,q.source,q.width] := by simp [Quad.span,Span.words]

/-- The remaining absolute address is the native cell-table base plus its
relative supplied offset. -/
def cable (l : HostScatter.Layout) (m : ℕ → ℕ) (side : Bool) (i : ℕ) : Option Quad :=
  if l.cell m i false = l.cell m i true ∨ l.width m i = 0 then none else
    some ⟨l.cell m i side,m (l.relative+2*i+side.toNat),l.dest m i side,l.width m i⟩

/-- A populated data row contributes exactly when its destination begins
inside the supplied interval. Private descriptions begin after it. -/
def live (supplied base : ℕ → ℕ) (r : Row) : Option Quad :=
  if r.slot < supplied r.cell ∧ 0 < r.width then some ⟨r.cell,r.slot,base r.cell+r.slot,r.width⟩ else none

/-- The finite sequence emitted by the two cable loops and the actual
compact seven-word raw delivery loop. -/
def stream (l : HostScatter.Layout) (m : ℕ → ℕ) (supplied : ℕ → ℕ) (rows : List Row) : List Quad :=
  (List.range l.count).filterMap (cable l m false) ++ (List.range l.count).filterMap (cable l m true) ++
    rows.filterMap (live supplied fun c => m (l.cells+2*c+1))

/-- At most two rows per sparse cable ID and one per populated delivery. -/
theorem stream_length (l : HostScatter.Layout) (m supplied : ℕ → ℕ) (rows : List Row) :
    (stream l m supplied rows).length ≤ 2*l.count+rows.length := by
  have a := List.length_filterMap_le (l := List.range l.count) (f := cable l m false)
  have b := List.length_filterMap_le (l := List.range l.count) (f := cable l m true)
  have c := List.length_filterMap_le (l := rows) (f := live supplied fun c => m (l.cells+2*c+1))
  simp only [stream,List.length_append,List.length_range] at *
  omega

/-- No source quadruple contains a blank interval or names an address in a
different consumer's physical bank. -/
theorem stream_located (l : HostScatter.Layout) (m supplied : ℕ → ℕ) (rows : List Row)
    (q : Quad) (hq : q ∈ stream l m supplied rows) :
    0 < q.width ∧ q.source = m (l.cells+2*q.cell+1)+q.start := by
  simp only [stream,List.mem_append,List.mem_filterMap] at hq
  rcases hq with (⟨i,_,hi⟩ | ⟨i,_,hi⟩) | ⟨r,_,hr⟩
  · unfold cable at hi
    split at hi <;> simp_all [HostScatter.Layout.dest]
    subst q
    exact ⟨by change 0 < l.width m i; omega,rfl⟩
  · unfold cable at hi
    split at hi <;> simp_all [HostScatter.Layout.dest]
    subst q
    exact ⟨by change 0 < l.width m i; omega,rfl⟩
  · unfold live at hr
    split at hr <;> simp_all
    subst q
    exact ⟨(show r.slot < supplied r.cell ∧ 0 < r.width by assumption).2,rfl⟩

/-- The stable subsequence for one cell, read as the compact writer's real
source descriptors. -/
def spans (qs : List Quad) (data : ℕ → ℕ → Bool) (c : ℕ) := (qs.filter (·.cell = c)).map (·.span data)

/-- Monotone true occupied intervals induce the exact encoder ordering after
stable bucketing. Unused slots and a trailing gap need no row. -/
theorem spans_ordered {qs : List Quad} {c cap : ℕ} (data : ℕ → ℕ → Bool)
    (order : qs.Pairwise fun a b => a.cell = c → b.cell = c → a.start+a.width ≤ b.start)
    (fits : ∀ q ∈ qs, q.cell = c → q.start+q.width ≤ cap) : Ordered cap 0 (spans qs data c) := by
  suffices aux : ∀ (pos : ℕ), pos ≤ cap → (∀ q ∈ qs, q.cell = c → pos ≤ q.start) →
      Ordered cap pos (spans qs data c) by exact aux 0 (Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
  induction qs with
  | nil => exact fun _ h _ => h
  | cons a as ih =>
    intro pos hp bound
    have tail := ih order.tail (fun b hb => fits b (List.mem_cons_of_mem _ hb))
    by_cases ha : a.cell = c
    · have hpos := bound a List.mem_cons_self ha
      have hcap := fits a List.mem_cons_self ha
      simp only [spans,List.filter_cons,ha,decide_true,ite_true,List.map_cons]
      refine ⟨hpos,?_⟩
      change Ordered cap (a.span data).stop (spans as data c)
      rw [show (a.span data).stop = a.start+a.width by simp [Quad.span,Span.stop]]
      exact tail _ hcap fun b hb hbc => (List.pairwise_cons.mp order).1 b hb ha hbc
    · simp only [spans,List.filter_cons,ha]
      exact tail pos hp fun b hb hbc => bound b (List.mem_cons_of_mem _ hb) hbc

/-- Each descriptor reads precisely its interval of received bits. -/
theorem Quad.span_reads {w : ℕ} (q : Quad) (data : ℕ → ℕ → Bool) (m : Memory w)
    (read : ∀ j : Fin q.width, (m (q.source+j.val)).val = (data q.cell (q.start+j.val)).toNat) :
    (q.span data).Reads m := by
  intro i hi
  have h : i < q.width := by simpa [Quad.span] using hi
  simpa [Quad.span] using read ⟨i,h⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRows.lean
section

/-! # Native emission of the sparse external argument directory

Two passes emit the crossing cable ends, in source order and then destination
order. A third pass emits the populated seven-word data deliveries whose
destinations are in the supplied bank. Each output names the logical offset
and the physical source. Word 29 of the indirect control frame receives the
number of emitted quadruples.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Cube.HostScatter Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical lengths and pointers used by the sparse fragment scan. -/
structure Layout where
  /-- Host-scatter layout used to read both ends of each cable. -/
  host : Cube.HostScatter.Layout
  /-- Base address of the seven-word data-delivery rows. -/
  deliveries : ℕ
  /-- Number of data-delivery rows to examine. -/
  count : ℕ
  /-- Number of cells with supplied-width and cell-bank entries. -/
  cells : ℕ
  /-- Base address of the indirect frame holding the output pointer and emitted row count. -/
  control : ℕ
  /-- Base address for the four-word records emitted by the cable and data passes. -/
  quads : ℕ

/-- Decode the addresses used by the native program. -/
def Layout.fromFrame (head : ℕ) (m : ℕ → ℕ) : Layout :=
  ⟨Cube.HostScatter.Layout.fromFrame head m,m (head+8),m (head+9),m (head+11),m (head+92),m (m (head+92)+28)⟩

/-- First supplied-width word after the paired cable offsets. -/
def Layout.supplied (l : Layout) := l.host.relative+2*l.host.count

/-- Decode one seven-word data row in the public directory. -/
def Layout.row (l : Layout) (m : ℕ → ℕ) (i : ℕ) : Packing.Directory.Row :=
  let p := l.deliveries+7*i
  ⟨m p,m (p+1),m (p+2),m (p+3),m (p+4),m (p+5),m (p+6)⟩

/-- Supply intervals and cell-bank base addresses come from the actual geometry. -/
def Layout.liveRow (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  live (fun c => m (l.supplied+c)) (fun c => m (l.host.cells+2*c+1)) (l.row m i)

/-- Source arrays that must survive while the compact result is appended. -/
def Layout.Input (l : Layout) (a : ℕ) : Prop :=
  (l.host.cables ≤ a ∧ a < l.host.cables+3*l.host.count) ∨
  (l.deliveries ≤ a ∧ a < l.deliveries+7*l.count) ∨
  (l.host.relative ≤ a ∧ a < l.supplied+l.cells) ∨
  (l.host.cells ≤ a ∧ a < l.host.cells+2*l.cells)

/-- Exact finite allocation and source-row constraints. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  head : l.host.frame+92 < 2^w
  control : l.control+29 < 2^w
  cableEnd : l.host.cables+3*l.host.count ≤ 2^w
  dataEnd : l.deliveries+7*l.count ≤ 2^w
  relativeEnd : l.supplied+l.cells < 2^w
  cellEnd : l.host.cells+2*l.cells ≤ 2^w
  quadEnd : l.quads+4*(2*l.host.count+l.count) ≤ 2^w
  cableCell : ∀ i < l.host.count, ∀ side, l.host.width m i ≠ 0 → l.host.cell m i false ≠ l.host.cell m i true →
    l.host.cell m i side < l.cells
  dataCell : ∀ i < l.count, (l.row m i).cell < l.cells
  cableSource : ∀ i < l.host.count, ∀ side, l.host.width m i ≠ 0 → l.host.cell m i false ≠ l.host.cell m i true →
    l.host.dest m i side < 2^w
  dataSource : ∀ i < l.count, ∀ q, l.liveRow m i = some q → q.source < 2^w
  outside : ∀ a, l.Input a → a < l.quads ∨ l.quads+4*(2*l.host.count+l.count) ≤ a
  controlOutside : l.control+29 < l.quads ∨ l.quads+4*(2*l.host.count+l.count) ≤ l.control+29

/-- Bind the actual frame and indirect control words once. Register 14 counts
occupied output records, 15 is the local pass index. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 4,.constant 5 7,
  readFrame 6 62 63 6,readFrame 7 62 63 7,readFrame 8 62 63 8,readFrame 9 62 63 9,
  readFrame 10 62 63 87,readFrame 11 62 63 72,readFrame 12 62 63 92,
  .constant 25 28,.binary .add 25 12 25,.load 13 25,.copy 14 0,
  .binary .mul 16 2 7,.binary .add 16 10 16]

/-- Store one accepted interval and advance the occupied count. -/
def appendQuad : Code := .block [
  .binary .mul 24 2 20,.binary .add 24 11 24,.binary .add 24 24 1,.load 24 24,.binary .add 24 24 21,
  .binary .mul 25 4 14,.binary .add 25 13 25,
  .store 25 20,.binary .add 25 25 1,.store 25 21,.binary .add 25 25 1,.store 25 24,
  .binary .add 25 25 1,.store 25 22,.binary .add 14 14 1]

/-- Read the width, both cells, and the public within-cell offset for the
selected endpoint. Internal cables and width-zero padding produce no output. -/
def cableStep (side : Bool) : Code := .block [
  .binary .mul 26 3 15,.binary .add 26 6 26,.load 20 26,.binary .add 26 26 1,.load 27 26,
  .binary .add 26 26 1,.load 22 26,
  .ifEq 20 27 .nop (.ifEq 22 0 .nop (.block [
    (if side then .copy 20 27 else .nop),.binary .mul 26 2 15,.binary .add 26 10 26,
    (if side then .binary .add 26 26 1 else .nop),.load 21 26,appendQuad])),
  .binary .add 15 15 1]

/-- Check whether a populated row begins in the actual cell's supplied bank.
Private site tapes lie beyond it. -/
def dataStep : Code := .block [
  .binary .mul 26 5 15,.binary .add 26 8 26,.binary .add 26 26 4,.load 20 26,
  .binary .add 26 26 1,.load 21 26,.binary .add 26 26 1,.load 22 26,
  .binary .add 26 16 20,.load 27 26,
  .ifLt 21 27 (.ifEq 22 0 .nop appendQuad) .nop,.binary .add 15 15 1]

/-- Publish the actual length after all three ordered passes. -/
def finish : Code := .block [.constant 25 29,.binary .add 25 12 25,.store 25 14]

/-- The fixed sparse external argument source program. -/
def program : Code := setup.seq ((FragmentBucket.forEach 15 7 (cableStep false)).seq
  ((FragmentBucket.forEach 15 7 (cableStep true)).seq ((FragmentBucket.forEach 15 9 dataStep).seq finish)))

/-- Exact list specified by the three public scan passes. -/
def Layout.stream (l : Layout) (m : ℕ → ℕ) :=
  Diagonal.ExternalSew.Fragments.stream l.host m (fun c => m (l.supplied+c))
    ((List.range l.count).map (l.row m))

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
