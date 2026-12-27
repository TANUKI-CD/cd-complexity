-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedRetainedFields
import OAI.Computability.BorderVNP.PackedHistoryRectangleRange
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.PackedGridWidthBudget
import OAI.Computability.BorderVNP.ShortenPublicParallelNames

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedOuter.lean
section

/-! # Iterating the site-to-site frame on its complete stored rows

The physical state at each outer node retains its valued network, integral
routes, sparse row names and all bits returned by the preceding frame. The
next epoch runs on precisely these children. Its dependent local index is
the inner program's native joint histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Number of whole site packs entering one epoch. -/
abbrev fan := S.fanIn^S.rounds

/-- Outer congruence depth after the specified number of epochs. -/
def depth (start t : ℕ) := start-S.drop*t

/-- Output level parameter for the epoch above the children at stage t. -/
def offset (start t : ℕ) := depth S start (t+1)-1

/-- Both boundary levels agree exactly with the prescribed outer depths. -/
theorem levels {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) :
    S.floor ≤ offset S start t ∧ offset S start t+1 = depth S start (t+1) ∧
      S.high (offset S start t) = depth S start t := by
  have h := Nat.mul_le_mul_left S.drop (Nat.succ_le_of_lt ht)
  simp only [offset,depth,SiteSchedule.high,Nat.mul_succ] at *
  omega

/-- Actual physical boundary state, including the slots occupied by zero-width
cables and the entire assigned pin vector consumed by the next epoch. -/
structure State (start : ℕ) (P : Type) (bits : P → ℕ) (shape : ℕ → Shape) (W : ℕ → Type) (t : ℕ) where
  /-- Valued network on the true nested ports. -/
  pack : Pack D (Port (fan S) P t) (width bits (fan S) t) K
  /-- Integral site routing at its outer congruence level. -/
  route : SiteRoutes pack (Cube D) (depth S start t) S.budget
  /-- Stable occupied rows in the allocated rectangle. -/
  rows : Rows (shape t) pack.layout
  /-- Endpoint of the dummy loop used at a vacant cable row. -/
  dummy : Fin (shape t).edges → pack.layout.Site
  /-- All bits of the assigned outer frame. -/
  words : W t → Bool

variable {S} {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    {good : ∀ t, State S start P bits shape W t → Prop}

/-- Only physical rows satisfying the incoming invariant are used as children. -/
abbrev Admissible (good : ∀ t, State S start P bits shape W t → Prop) (t : ℕ) := {s // good t s}

variable (deep : S.floor+1+S.drop*T ≤ start)

/-- The actual child routes transported to the starting level of this inner program. -/
noncomputable def routes {t : ℕ} (ht : t<T) (c : Fin (fan S) → Admissible good t) (i : Fin (fan S)) :=
  reindexRoutes (levels S deep ht).2.2.symm (c i).val.route

/-- Count pins for one inner round inside this outer epoch. -/
abbrev Count (S : SiteSchedule e) (start t : ℕ) (w : ℕ → ℕ) :=
  Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level (offset S start t)) e.count w

/-- Input assignment at the single public subdivision frame. -/
def childWords {t : ℕ} (c : Fin (fan S) → Admissible good t) : Fin (fan S) × W t → Bool :=
  fun a => (c a.1).val.words a.2

variable [∀ j, Fintype (W j)]

/-- A uniform inner program and its physical frames at this level. Every
child tuple uses the same circuits, with its own actual input assignments. -/
structure Epoch {t : ℕ} (ht : t<T) (good : ∀ t, State S start P bits shape W t → Prop)
    (V : ℕ → Type) [∀ j, Fintype (V j)] (w : ℕ → ℕ) where
  /-- Complete admissible states used inside this epoch. -/
  Inner : ℕ → Type u
  /-- Actual placement of each complete state. -/
  view : S.GeometricView (offset S start t) (Port (fan S) P t) (width bits (fan S) t) Inner
  /-- Program installed on these states. -/
  F : S.EnrichedProgram (offset S start t) view
  /-- The destination cable numbering and dense saved state for each inner-round histogram. -/
  saveNames : F.SaveNames
  records : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record
  room : F.Fits w
  /-- All assigned bits of each stored state. -/
  pins : ∀ j, Inner j → V j → Bool
  /-- Public input subdivision, actual inner stages, and terminal placement. -/
  pre : Frame (Fin (fan S) × W t) (Fin (fan S) × V 0)
  /-- Inner-round circuits that read count pins and advance the stored state words. -/
  step : Steps S.fanIn S.rounds V (Count S start t w)
  /-- Terminal frame computing the next outer words from the original children and the final inner state. -/
  post : Frame ((Fin (fan S) × W t) ⊕ V S.rounds) (W (t+1))
  checked : LocalCorrect (F.codec room) (fun j z a => z = pins j a) step
  /-- Native enriched physical run on the supplied child packs and routes. -/
  run : ∀ c : Fin (fan S) → Admissible good t,
    SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c)
  initial : ∀ c i, (fun j => pre.eval (childWords c) (i,j)) = pins 0 ((run c).flat i)
  /-- Stable row names of each final routed histogram. -/
  rows : ∀ c (q : F.Hist (run c).flat),
    Rows (shape (t+1)) (flattenPack S.rounds (F.terminal (run c).flat q).pack).layout
  /-- Actual dummy loop endpoint carried by each vacant row. -/
  dummy : ∀ c (q : F.Hist (run c).flat),
    Fin (shape (t+1)).edges → (flattenPack S.rounds (F.terminal (run c).flat q).pack).layout.Site
  /-- The returned physical pack, names and computed pin vector meet the
  next stage's input invariant on this exact histogram. -/
  closed : ∀ c (q : F.Hist (run c).flat), good (t+1)
    ⟨flattenPack S.rounds (F.terminal (run c).flat q).pack,
      reindexRoutes (levels S deep ht).2.1 ((run c).output.out q).routes.flatten,
      rows c q,dummy c q,post.eval (Sum.elim (childWords c) (pins S.rounds ((run c).root q)))⟩

namespace Epoch

variable {deep} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch deep ht good V w) (c : Fin (fan S) → Admissible good t)

/-- The true stored successor, including every assigned post-frame output bit. -/
noncomputable def term (q : E.F.Hist (E.run c).flat) : Admissible good (t+1) :=
  ⟨_,E.closed c q⟩

/-- Every complete inner histogram appears once with its actual routed pack. -/
noncomputable def choice : ProfileSum (Admissible good (t+1)) :=
  ⟨E.F.Hist (E.run c).flat,inferInstance,E.term c⟩

/-- The local tensor equality uses the very native histogram index of the circuit. -/
theorem epochTensor (x : Ports (width bits (fan S) (t+1))) :
    (parallelPacks (fun i => (c i).val.pack)).tensor x =
      ∑ q : E.F.Hist (E.run c).flat, ((E.term c q).val.pack).tensor x := by
  have h := (E.run c).output.tensor x
  rwa [funext (E.run c).originalPack] at h

set_option maxHeartbeats 1400000 in
/-- Equation (6.1) for each actual returned routed branch on these children. -/
theorem epochBound (q : E.F.Hist (E.run c).flat) :
    (E.term c q).val.route.potential S.weight / (S.fanIn : ℝ)^S.rounds ≤
      maximumLeaf S.positiveFanIn id (fun i => (c i).val.route.potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (depth S start t+1)) := by
  have h := (E.run c).output.bound q
  rw [funext (E.run c).originalPotential] at h
  have left := reindexRoutes_potential (levels S deep ht).2.1 ((E.run c).output.out q).routes.flatten S.weight
  have inputs : (fun i => (routes deep ht c i).potential S.weight) =
      (fun i => (c i).val.route.potential S.weight) :=
    funext fun i => reindexRoutes_potential (levels S deep ht).2.2.symm _ _
  rw [inputs,(levels S deep ht).2.2] at h
  have heq : (E.term c q).val.route.potential S.weight = ((E.run c).output.out q).routes.potential S.weight :=
    left.trans (((E.run c).output.out q).routes.flatten_potential S.weight)
  rw [heq]
  exact h

end Epoch
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedMachine.lean
section

/-! # Exact profile transcripts of repeated enriched site epochs

Every node runs the fixed circuit for its outer level on the actual arrays
of its children. Accepted words name precisely the dependent histories of
this machine and preserve its complete returned state, including padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] (deep : S.floor+1+S.drop*T ≤ start)
    (good : ∀ t, State S start P bits shape W t → Prop)
    (V : ℕ → ℕ → Type) [∀ t i, Fintype (V t i)] (w : ℕ → ℕ → ℕ)

/-- The fixed public node program and its compiled physical frames at each
active outer depth, before the child states or their histograms are chosen. -/
abbrev Machine := ∀ t (ht : t<T), Epoch deep ht good (V t) (w t)

namespace Machine

variable {deep good V w} (M : Machine deep good V w)

/-- The exact native finite branching system, including the actual returned arrays. -/
noncomputable def system : System (fan S) T (Admissible good) :=
  ⟨fun t ht c => (M t ht).choice c⟩

/-- The same choice as an epoch family for the repeated physical pack history. -/
noncomputable def epoch (t : ℕ) (c : Fin (fan S) → Admissible good t) : ProfileSum (Admissible good (t+1)) :=
  if ht : t<T then (M t ht).choice c else ⟨Empty,inferInstance,Empty.elim⟩

/-- The two outer-history presentations use the same native local enumeration. -/
theorem system_eq : M.system = outerSystem T M.epoch := by
  unfold system outerSystem
  congr 1
  funext t ht c
  rw [epoch,dite_eq_left ht]

/-- Fixed guess pins of one full inner count tree at each outer node. -/
abbrev Guess (S : SiteSchedule e) (start : ℕ) (w : ℕ → ℕ → ℕ) (t : ℕ) :=
  Slot S.fanIn (Count S start t (w t)) S.rounds

/-- Encode each native outer choice by the canonical inner histogram count fields. -/
noncomputable def codec : Codec M.system (Guess S start w) where
  word t ht c := ((M t ht).run c).word (M t ht).room
  injective t ht c := ((M t ht).run c).word_injective (M t ht).room

/-- One copy of each level's actual subdivision, inner traversal and terminal placement. -/
noncomputable def steps : Steps (fan S) T W (Guess S start w) :=
  fun t ht => wrappedEpoch (M t ht).pre (M t ht).step (M t ht).post

/-- Every represented outer state carries exactly the complete bit vector produced at that node. -/
def represents : Represents (Admissible good) W := fun _ z a => z = a.val.words

/-- Each accepted outer word returns the actual post-frame assignment on the
enriched terminal state of that same physical branch. -/
theorem correct : LocalCorrect (A := Admissible good) (W := W) (G := Guess S start w)
    (k := fan S) (b := T) (S := M.system) M.codec (represents (good := good)) M.steps := by
  constructor
  · intro t ht c y g hy
    have h : y = fun i => (c i).val.words := funext hy
    subst y
    let E := M t ht
    change (wrappedEpoch E.pre E.step E.post).eval (Sum.elim (childWords c) g) (.inr ()) = true ↔
      ∃ q, g = (E.run c).word E.room q
    rw [wrappedEpoch_flag]
    exact (flatEpoch_correct (G := Count S start t (w t)) (W := V t) (E.F.codec E.room)
      (fun j z a => z = E.pins j a) E.step E.checked (E.run c).flat
      (fun i j => E.pre.eval (childWords c) (i,j)) (E.initial c) g).1
  · intro t ht c y g q hy hg
    have h : y = fun i => (c i).val.words := funext hy
    subst y
    let E := M t ht
    change g = (E.run c).word E.room q at hg
    change (fun j => (wrappedEpoch E.pre E.step E.post).eval (Sum.elim (childWords c) g) (.inl j)) =
      E.post.eval (Sum.elim (childWords c) (E.pins S.rounds ((E.run c).root q)))
    have hroot := (flatEpoch_correct (G := Count S start t (w t)) (W := V t) (E.F.codec E.room)
      (fun j z a => z = E.pins j a) E.step E.checked (E.run c).flat
      (fun i j => E.pre.eval (childWords c) (i,j)) (E.initial c) g).2 q hg
    exact (wrappedEpoch_state E.pre E.step E.post (childWords c) g).trans
      (congrArg (fun z => E.post.eval (Sum.elim (childWords c) z)) hroot)

/-- The checked native choice system preserves every external tensor entry at each level. -/
theorem exact : M.system.Exact (fun _ a => a.val.pack) :=
  fun t ht c x => (M t ht).epochTensor c x

/-- All genuine profiles on arbitrary inputs reproduce their full parallel
tensor, flattened back onto the row-major exterior port names. -/
theorem flat_tensor (n : ℕ) (hn : n ≤ T) (flat : Fin ((fan S)^n) → Admissible good 0)
    (x : Ports (fun z : Fin ((fan S)^n) × P => bits z.2)) :
    (parallelPacks (fun i => (flat i).val.pack)).tensor x =
      ∑ q, (flattenPack n ((state (S := M.system) n hn (leavesEquiv (fan S) _ n flat) q).val.pack)).tensor x :=
  M.system.tensor_flatHistories (fun _ a => a.val.pack) M.exact n hn flat x

omit [Fintype P] [∀ t, Fintype (W t)] in
private theorem flat_repeat (a : Admissible good 0) (n : ℕ) :
    leavesEquiv (fan S) _ n (fun _ => a) = repeatLeaf (fan S) a n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun _ => ih

/-- The public packing history on repeated bottom inputs has the same physical
tensor sum on its exact native terminals, with every branch multiplicity. -/
theorem repeated_tensor (bottom : Admissible good 0) (n : ℕ) (hn : n ≤ T)
    (x : Ports (fun z : Fin ((fan S)^n) × P => bits z.2)) :
    (parallelPacks (fun _ : Fin ((fan S)^n) => bottom.val.pack)).tensor x =
      ∑ q, (flattenPack n ((packHistory bottom M.epoch n).term q).val.pack).tensor x := by
  have h := M.flat_tensor n hn (fun _ => bottom) x
  rw [flat_repeat bottom n,M.system_eq] at h
  let E := outerEquiv bottom M.epoch n hn
  let f (q : (packHistory bottom M.epoch n).Index) :=
    (flattenPack n ((packHistory bottom M.epoch n).term q).val.pack).tensor x
  apply h.trans
  exact (Finset.sum_congr rfl (fun q _ => congrArg (fun a : Admissible good n => (flattenPack n a.val.pack).tensor x)
    (outerEquiv_state bottom M.epoch n hn q).symm)).trans (E.sum_comp f)

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedBoundary.lean
section

/-! # The admissible assigned boundary of the compiled site epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- All boundary route columns at the actual outer depth, including holes and active moves. -/
noncomputable abbrev Pins (start : ℕ) (shape : ℕ → Shape) (w t : ℕ) :=
  RouteRows.Pins (allowedMoves (Cube D) S.budget) (Fintype.card (Cube D)) (depth S start t+1)
    (shape t).sites (shape t).edges w

variable {S} {start : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {w : ℕ}

/-- The actual assigned route columns and the expanded physical record cap on each tile.
The witness keeps the same prior and payload fields when this pack enters a subdivision. -/
structure Good (budget : ℕ → ℕ) (t : ℕ) (a : State S start P bits shape (Pins S start shape w) t) : Prop where
  ready : RouteRows.Ready (factorEnum D) a.pack a.route a.rows a.dummy a.words
  expanded : ∃ r : RecordData a.pack.layout, ∀ tile, localRecords a.pack.layout true r.prior r.payload
    (fun v => reduceMove (depth S start t) (a.route.origin v) = tile) ≤ budget t

variable {budget : ℕ → ℕ} {t T : ℕ} (deep : S.floor+1+S.drop*T ≤ start)
    (ht : t<T) (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)

/-- Actual incoming fields, at the starting level used in the inner site execution. -/
theorem inputFields :
    ∃ fields : ∀ i, RecordData (c i).val.pack.layout, ∀ i tile, localRecords (c i).val.pack.layout true
      (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high (offset S start t)) ((routes deep ht c i).origin v) = tile) ≤ budget t := by
  choose fields within using fun i => (c i).property.expanded
  refine ⟨fields,fun i => ?_⟩
  let r := (c i).val.route
  let h := (levels S deep ht).2.2.symm
  exact RecordData.transfer_site_cap h.symm rfl (reindexRoutes_heq h r) (fields i) true (budget t) (within i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedTransport.lean
section

/-! # Exact boundary rows at equal congruence depths and rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive PublicCapacity

variable {q w a b : ℕ} {inner outer : Shape}

/-- Read the same route column after rewriting its depth and rectangle. -/
def returnedPin {Move : Type*} (hlev : a = b) (hshape : outer = inner) :
    RouteRows.Pins Move q (b+1) outer.sites outer.edges w →
    RouteRows.Pins Move q (a+1) inner.sites inner.edges w := by
  subst b; subst outer; exact id

variable {D : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {p : Pack D P bits K} {L : ℝ}

/-- Keep every real row number when the scheduled rectangle is rewritten. -/
def returnedRows (hshape : outer = inner) (rows : Rows inner p.layout) : Rows outer p.layout := hshape ▸ rows

/-- Keep the physical dummy endpoint attached to each vacant scheduled row. -/
def returnedDummy (hshape : outer = inner) (dummy : Fin inner.edges → p.layout.Site) :
    Fin outer.edges → p.layout.Site := hshape ▸ dummy

/-- The transported wires encode exactly the transported integral routes and
row directory, including dummy endpoints and the winning motion. -/
theorem returnedReady (enum : Fin q ≃ I) {route : SiteRoutes p I a L}
    {rows : Rows inner p.layout} {dummy : Fin inner.edges → p.layout.Site}
    {z : RouteRows.Pins (allowedMoves I L) q (a+1) inner.sites inner.edges w → Bool}
    (hlev : a = b) (hshape : outer = inner) (ready : RouteRows.Ready enum p route rows dummy z) :
    RouteRows.Ready enum p (reindexRoutes hlev route) (returnedRows hshape rows)
      (returnedDummy hshape dummy) (z ∘ returnedPin hlev hshape) := by
  subst b; subst outer; exact ready

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedBits.lean
section

/-! # Chronological words of the native enriched pack history

Each outer history stores the ordered tuple of child choices and an inner
histogram for those exact children. Concatenating their words in circuit slot
order recovers every choice, including choices with equal terminal states.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP.VerifierNetwork Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m start T : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
variable {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
variable {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
variable {deep : S.floor+1+S.drop*T ≤ start} (M : Machine deep good V w)

/-- The true inner count word on the active branch of the public outer epoch. -/
noncomputable def epochBits {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n) :
    (M.epoch n c).Index → Guess S start w n → Bool :=
  let same : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  ((M n hn).run c).word (M n hn).room ∘ Equiv.cast (congrArg ProfileSum.Index same)

theorem epochBits_injective {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n) :
    Function.Injective (M.epochBits hn c) := by
  unfold epochBits
  exact ((M n hn).run c).word_injective (M n hn).room |>.comp (Equiv.cast _).injective

variable (bottom : Admissible good 0)

/-- The joint guess assignment in tree order for the actual pack-history index. -/
noncomputable def packBits :
    (n : ℕ) → n ≤ T → (packHistory bottom M.epoch n).Index → Slot (fan S) (Guess S start w) n → Bool
  | 0, _, _, z => z.elim
  | n+1, hn, q, .inl (i,z) => packBits n (Nat.le_of_succ_le hn) (q.1 i) z
  | n+1, hn, q, .inr z => M.epochBits (Nat.lt_of_succ_le hn)
      (fun i => (packHistory bottom M.epoch n).term (q.1 i)) q.2 z

theorem packBits_injective (n : ℕ) (hn : n ≤ T) : Function.Injective (M.packBits bottom n hn) := by
  induction n with
  | zero => intro q q' _; exact Subsingleton.elim (α := PUnit) q q'
  | succ n ih =>
    rintro ⟨c,u⟩ ⟨d,v⟩ eq
    have hc : c = d := funext fun i =>
      ih (Nat.le_of_succ_le hn) (funext fun j => congrFun eq (.inl (i,j)))
    subst d
    have hu := M.epochBits_injective hn (fun i => (packHistory bottom M.epoch n).term (c i))
      (a₁ := u) (a₂ := v) (funext fun j => congrFun eq (.inr j))
    subst v
    rfl

private theorem term_cast {A : Type*} {p q : ProfileSum A} (h : p = q) (i : p.Index) :
    q.term (Equiv.cast (congrArg ProfileSum.Index h) i) = p.term i := by cases h; rfl

/-- Checking the native transcript accepts and reconstructs the state of the
same history at every subtree. -/
theorem packBits_correct {X : Type*} [Fintype X] (f : Frame X (W 0)) (x : X → Bool)
    (initial : f.eval x = bottom.val.words) (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    flag M.steps n hn (repeatLeaf (fan S) f n) x (M.packBits bottom n hn q) = true ∧
    output M.steps n hn (repeatLeaf (fan S) f n) x (M.packBits bottom n hn q) =
      ((packHistory bottom M.epoch n).term q).val.words := by
  induction n with
  | zero => exact ⟨flag_zero M.steps f x _, (output_zero M.steps f x _).trans initial⟩
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let y (i : Fin (fan S)) := output M.steps n h.le (repeatLeaf (fan S) f n) x (M.packBits bottom n h.le (q.1 i))
    have reps (i) : represents (good := good) n (y i) (c i) := (ih h.le (q.1 i)).2
    have same : M.epoch n c = (M n h).choice c := dite_eq_left h
    let j := Equiv.cast (congrArg ProfileSum.Index same) q.2
    have root := (M.correct.valid n h c y (M.epochBits h c q.2) reps).mpr ⟨j,rfl⟩
    have next := M.correct.next n h c y (M.epochBits h c q.2) j reps rfl
    refine ⟨(flag_succ M.steps n hn _ x _).mpr ⟨fun i => (ih h.le (q.1 i)).1,root⟩,?_⟩
    exact (funext (output_succ M.steps n hn _ x _)).trans
      (next.trans (congrArg (fun a : Admissible good (n+1) => a.val.words) (term_cast same q.2)))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedEnrichedHistoryRecords.lean
section

/-! # Records in the selected history of the named processor machine

The metadata of the children follows their actual routed state, allocated
rows and public words. The parent transports it through exactly the chosen
normalized program on that tuple, using one schedule-dependent multiplier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
open private cap_reindex from OAI.Computability.BorderVNP.CellPrivateProcedure
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}

/-- Metadata returned at each true histogram and its two physical tile cap
estimates. The record factor and the selected geometry refer to the same run. -/
structure ReturnedFields {t : ℕ} (c : Fin (fan S) → Admissible good t)
    (fields : ∀ i, RecordData (c i).val.pack.layout) (Z : ProfileSum (Admissible good (t+1))) where
  /-- Inherited data and newly installed profile records. -/
  field : ∀ j, RecordData (Z.term j).val.pack.layout
  /-- Both record modes use the same field maps on these branches. -/
  bound : ∀ ex B, (∀ i, SiteCap (c i).val.route (fields i) ex B) →
    ∀ j, SiteCap (Z.term j).val.route (field j) ex (S.recordFactor*B)

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)

set_option maxHeartbeats 1200000 in
/-- Actual fields of every output of this one named epoch. The source may
distinguish copies with the same unlabelled tensor and different sidecars. -/
noncomputable def returnedFields (fields : ∀ i, RecordData (c i).val.pack.layout) :
    ReturnedFields c fields (E.choice c) := by
  let run := E.run c
  refine ⟨fun q => run.recordFields fields E.saveNames q,?_⟩
  intro ex B hc j
  have hchild (i) := (cap_reindex (c i).val.route (levels S deep ht).2.2.symm (fields i) ex B).mpr (hc i)
  have hfan : 0 < fan S := pow_pos S.positiveFanIn _
  have hpos := hchild ⟨0,hfan⟩ 1
  have hB : 1+(B-1) = B := by omega
  let state := (E.term c j).val
  let tested (f : Fintype (Port (fan S) P (t+1))) := @SiteCap D K _ _ f _ _ _ _
    state.pack state.route (run.recordFields fields E.saveNames j) ex (S.recordFactor*B)
  apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := fan S) (b := t+1))
    (instFintypeProd (Fin (fan S)) (Port (fan S) P t)))).mpr
  apply (cap_reindex (run.output.out j).routes.flatten (levels S deep ht).2.1 _ ex _).mpr
  intro tile
  have bound := run.recordCertificate fields E.saveNames E.records ex (B-1) (fun i x => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact hchild i x) j tile
  rwa [hB] at bound

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w)

/-- Fields and cap for the actual branch index used by the outer profile tree. -/
noncomputable def nodeRecords (t : ℕ) (c : Fin (fan S) → Admissible good t)
    (fields : ∀ i, RecordData (c i).val.pack.layout) :
    ReturnedFields c fields (M.epoch t c) := by
  by_cases ht : t<T
  · rw [show M.epoch t c = (M t ht).choice c from dite_eq_left ht]
    exact (M t ht).returnedFields c fields
  · let empty : ProfileSum (Admissible good (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show M.epoch t c = empty from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

variable (bottom : Admissible good 0) (base : RecordData bottom.val.pack.layout)

/-- Recover the true accumulated box records from one selected complete
outer history, preserving the geometry and words of each chosen child. -/
noncomputable def historyFields : (t : ℕ) → (j : (packHistory bottom M.epoch t).Index) →
    RecordData ((packHistory bottom M.epoch t).term j).val.pack.layout
  | 0, _ => base
  | t+1, j => (M.nodeRecords t (fun i => (packHistory bottom M.epoch t).term (j.1 i))
      (fun i => historyFields t (j.1 i))).field j.2

/-- Both record modes at all selected terminal sites obey the iterated
factor times the initial tile cap. -/
theorem historyFields_bound (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base ex B)
    (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    SiteCap ((packHistory bottom M.epoch t).term q).val.route (M.historyFields bottom base t q) ex (S.recordFactor^t*B) := by
  induction t with
  | zero =>
    change SiteCap bottom.val.route base ex (S.recordFactor^0*B)
    simpa only [pow_zero,one_mul] using hbase
  | succ t ih =>
    rw [pow_succ',Nat.mul_assoc]
    unfold historyFields
    exact (M.nodeRecords t _ _).bound ex (S.recordFactor^t*B) (fun i => ih (q.1 i)) q.2

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewEnrichedOuter.lean
section

/-! # Host ancestry on the complete assigned outer state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Epoch Epoch.Round Cover Shortening Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- The site injection on the actual outer node uses the branch index
of its inner program on the supplied complete child states. -/
noncomputable def enrichedStepHosts {n : ℕ} (hn : n<T) (child : Fin (fan S) → Admissible good n) :
    ∀ q : (M.epoch n child).Index, Retains (parallelPacks fun i => (child i).val.pack).layout
      ((M.epoch n child).term q).val.pack.layout := by
  unfold Machine.epoch
  rw [dite_eq_left hn]
  exact enrichedEpochHosts ((M n hn).run child) (M n hn).saveNames

variable (bottom : Admissible good 0)

/-- Prefix the original host's address by its child number at each
active outer node and follow the particular inner histogram there. -/
noncomputable def enrichedNestedHosts :
    (n : ℕ) → (hn : n ≤ T) → (q : (packHistory bottom M.epoch n).Index) →
    Retains (parallelLeaves (fun _ : Unit => bottom.val.pack) n (leavesEquiv (fan S) Unit n fun _ => ())).layout
      ((packHistory bottom M.epoch n).term q).val.pack.layout
  | 0, _, _ => Retains.id _
  | n+1, hn, q => by
    let H := packHistory bottom M.epoch n
    let child := fun i : Fin (fan S) => H.term (q.1 i)
    exact (Retains.parallel fun i => enrichedNestedHosts n (Nat.le_of_succ_le hn) (q.1 i)).trans
      (enrichedStepHosts M (Nat.lt_of_succ_le hn) child q.2)

/-- Original host addresses in the flattened physical terminal of the exact
assigned geometry history, in the public row-major order of the copies. -/
noncomputable def enrichedOuterHosts (q : (packHistory bottom M.epoch T).Index) :
    Retains (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout
      (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout :=
  (flatOriginal (fun _ : Unit => bottom.val.pack) T (fun _ => ())).trans
    (enrichedNestedHosts M bottom T le_rfl q).flat

variable (q : (packHistory bottom M.epoch T).Index)

/-- Actual final cover tile reached by the host of an original bottom box. -/
noncomputable def enrichedOriginTile (i : Fin ((fan S)^T)) (v : bottom.val.pack.layout.Site) :=
  let state := ((packHistory bottom M.epoch T).term q).val
  reduceMove (depth S start T) (state.route.origin ((enrichedOuterHosts M bottom q).site ⟨i,v⟩))

/-- The original private host and the flattened external port of its copy
address the same tile of the returned route. -/
theorem enrichedOriginTile_attach (i : Fin ((fan S)^T)) (p : P) :
    let state := ((packHistory bottom M.epoch T).term q).val
    enrichedOriginTile M bottom q i (bottom.val.pack.layout.attach p) =
      reduceMove (depth S start T) (state.route.origin ((flattenPack T state.pack).layout.attach (i,p))) := by
  let hosts := enrichedOuterHosts M bottom q
  let state := ((packHistory bottom M.epoch T).term q).val
  exact congrArg (fun v => reduceMove _ (state.route.origin v)) (hosts.attach (i,p)).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedOuterReplay.lean
section

/-! # Tagged local replay on a full assigned outer geometry state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m exp start T t : ℕ} [NeZero D] {K E Team Param Gadget P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W V : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (V j)]
  {w : ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} {ht : t < T}
  (M : EnrichedOuter.Epoch.{u} deep ht good V w)

/-- Enumerate the nested row-major team labels in this public epoch. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

variable (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
  (pos : e.Entry → Gadget)

/-- Attach specialized factors to the very branch whose pin array, record directory
and histogram the installed public circuit returns. -/
noncomputable def emit (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)
    (q : (M.choice c).Index) :
    Tracked (Port (fan S) Team (t+1)) Param Gadget exp ((M.choice c).term q).val.pack.layout := by
  letI : Fintype (Port (fan S) P t) := portFintype
  exact EnrichedSiteReplay.term (M.run c) M.saveNames y hy pos tags q

/-- The product identity for this genuine compiled epoch, on its complete input states
and the exact local output indices of the outer public system. -/
theorem correct (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)
    (x : Ports (width bits (fan S) (t+1))) :
    (∏ i, ((tags i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((emit M y hy pos c tags q).valued values).tensor x := by
  let : Fintype (Port (fan S) P t) := portFintype
  exact EnrichedSiteReplay.sum_terms (M.run c) M.saveNames y hy pos tags values lookup x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedTerminal.lean
section

/-! # The complete cross-field tagged sum on the actual enriched geometry machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped BigOperators Classical BorderVNP.Epoch.Cube
open private move sum_move from OAI.Computability.BorderVNP.DiagonalExternalTileLookup
attribute [local instance] portFintype

universe u

variable {D m exp start T : ℕ} [NeZero D] {K E Team Param Gadget Hidden P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W : ℕ → Type} [∀ j, Fintype (W j)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
  {w : ℕ → ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- Enumerate the nested row-major team labels in this public epoch. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

variable (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
  (pos : e.Entry → Gadget)

/-- Tag exactly the active full-state machine branches. The dormant levels use
the same empty choice type as the genuine physical geometry program. -/
noncomputable def advance (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) :
    Outer.Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := exp)
      (fun _ (a : Admissible good _) => a.val.pack.layout) M.epoch := by
  intro n c tagged
  let f := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  by_cases hn : n < T
  · exact move (V := f) (dite_eq_left hn : M.epoch n c = _).symm (emit (M n hn) y hy pos c tagged)
  · exact move (V := f) (dite_eq_right hn : M.epoch n c = _).symm (fun j : Empty => j.elim)

/-- Every active outer step expands the conditioned product on precisely its
actual attained inner program histograms and complete routed successor states. -/
theorem advance_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) (n : ℕ) (hn : n < T)
    (c : Fin (fan S) → Admissible good n)
    (tagged : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (x : Ports (width bits (fan S) (n+1))) :
    (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance M y hy pos n c tagged q).valued values).tensor x := by
  let f := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let v := fun a (z : f a) => (z.valued values).tensor x
  refine (correct (M n hn) y hy pos values lookup c tagged x).trans ?_
  unfold advance
  rw [dite_eq_left hn]
  exact (sum_move (V := f) (dite_eq_left hn : M.epoch n c = _).symm (emit (M n hn) y hy pos c tagged) v).symm

variable [Fintype Hidden] (bottom : Admissible good 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- The tagged terminal for an actual accepted sequence of public histograms
and independent private inputs in the row-major physical bundle order. -/
noncomputable def terminal (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :
    Tracked (Port (fan S) Team T) Param Gadget exp ((packHistory bottom M.epoch T).term q).val.pack.layout :=
  Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base (advance M y hy pos) T z q

/-- Sum of the actual returned conditioned tensors over the enriched geometry
histories and the hidden bundle assignments. The reference field and enriched
machine can be fixed before choosing the specialized field of this evaluation. -/
theorem terminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun q : Fin ((fan S)^T) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z, ((terminal M y hy pos bottom base q z).flat.valued values).tensor x :=
  Outer.sum_private_and_public (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base
    (advance M y hy pos) values T (advance_sum M y hy pos values lookup) T le_rfl x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedTerminalPayload.lean
section

/-! # Scalar counts on the record payload of the full enriched physical history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped Classical BigOperators BorderVNP.Epoch.Cube
open private move from OAI.Computability.BorderVNP.DiagonalExternalTileLookup
attribute [local instance] portFintype

universe u

variable {D m exp start T : ℕ} [NeZero D] {K E Team Param Gadget Hidden P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W : ℕ → Type} [∀ j, Fintype (W j)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
  {w : ℕ → ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- Enumerate nested team labels in the actual outer recursion. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

omit [∀ j, Fintype (W j)] in
private theorem transported_bound {n : ℕ} {c : Fin (fan S) → Admissible good n}
    {r : ∀ i, RecordData (c i).val.pack.layout} {p q : ProfileSum (Admissible good (n+1))}
    (eq : p = q) (tag : ∀ j : p.Index, Tracked (Port (fan S) Team (n+1)) Param Gadget exp (p.term j).val.pack.layout)
    (recs : ReturnedFields c r p) (h : ∀ j, PayloadBound (tag j).tags (recs.field j).payload) :
    ∀ j : q.Index, PayloadBound
      ((move (V := fun a => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout) eq tag j).tags)
      (((congrArg (ReturnedFields c r) eq.symm).mpr recs).field j).payload := by
  subst q
  exact h

variable (y : e.Entry → E)
  (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
  (pos : e.Entry → Gadget)

/-- One active enriched outer node preserves the scalar count against the actual
payload recorded by this same node's returned-field operation. -/
theorem node_payloadBound (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (r : ∀ i, RecordData (c i).val.pack.layout) (old : ∀ i, PayloadBound (tag i).tags (r i).payload)
    (q : (M.epoch n c).Index) :
    PayloadBound (advance M y hy pos n c tag q).tags ((M.nodeRecords n c r).field q).payload := by
  let : Fintype (Port (fan S) P n) := portFintype
  let epoch := M n hn
  have h (i : (epoch.choice c).Index) :
      PayloadBound (emit epoch y hy pos c tag i).tags ((epoch.returnedFields c r).field i).payload :=
    EnrichedSiteReplay.term_payloadBound epoch.saveNames y hy pos (epoch.run c) tag r old i
  have eq : M.epoch n c = epoch.choice c := dite_eq_left hn
  unfold advance EnrichedOuter.Machine.nodeRecords
  rw [dite_eq_left hn,dite_eq_left hn]
  exact transported_bound eq.symm (emit epoch y hy pos c tag) (epoch.returnedFields c r) h q

variable [Fintype Hidden] (bottom : Admissible good 0)
  (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)
  (fields : RecordData bottom.val.pack.layout)

omit [Fintype Hidden] in
/-- All recursively computed specialized scalar occurrences are covered by the
corresponding original or paid box at the same terminal histogram, even when
several different private bottom assignments share a public transcript. -/
theorem history_payloadBound (leaf : ∀ z, PayloadBound (base z).tags fields.payload)
    (n : ℕ) (hn : n ≤ T) (z : Fin ((fan S)^n) → Hidden) (q : (packHistory bottom M.epoch n).Index) :
    PayloadBound (Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base
      (advance M y hy pos) n z q).tags (M.historyFields bottom fields n q).payload := by
  induction n with
  | zero => exact leaf (z 0)
  | succ n ih =>
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let tags (i : Fin (fan S)) := Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch
      base (advance M y hy pos) n (fun j => z (copyIndex (fan S) n (i,j))) (q.1 i)
    let r (i : Fin (fan S)) := M.historyFields bottom fields n (q.1 i)
    exact node_payloadBound M y hy pos n (Nat.lt_of_succ_le hn) c tags r
      (fun i => ih (by omega) (fun j => z (copyIndex (fan S) n (i,j))) (q.1 i)) q.2

omit [Fintype Hidden] in
/-- The flattened row-major terminal tag table uses the same site charge as the
true complete public history's accumulated `RecordData.payload`. -/
theorem terminal_payloadBound (leaf : ∀ z, PayloadBound (base z).tags fields.payload)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :
    PayloadBound (terminal M y hy pos bottom base q z).flat.tags (M.historyFields bottom fields T q).payload := by
  have h := history_payloadBound M y hy pos bottom base fields leaf T le_rfl z q
  exact fun v wires _ g => h v wires _ g

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedEnrichedOriginalPayload.lean
section

/-! # The original box payload at its terminal named site

The actual gate-selected outer history sends each original bundle and tile
to an injectively retained vertex. Its exact metadata survives there. This
connects per-site record caps to the private deliveries for the original
box descriptions, even with adaptive intermediate row directories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{_,u} deep good V w)

omit [∀ t, Fintype (W t)] in
private theorem transportEnriched {t : ℕ} (child : Fin (fan S) → Admissible good t)
    (data : ∀ i, RecordData (child i).val.pack.layout) {Z Y : ProfileSum (Admissible good (t+1))} (eq : Z = Y)
    (step : ReturnedFields child data Y)
    (sites : ∀ j : Y.Index, Retains (parallelPacks fun i => (child i).val.pack).layout (Y.term j).val.pack.layout)
    (h : ∀ j i v, boxFields (step.field j) ((sites j).site ⟨i,v⟩) = boxFields (data i) v) :
    ∀ j : Z.Index, ∀ i v, boxFields (((congrArg (fun z => ReturnedFields child data z) eq).mpr step).field j)
      (((congrArg (fun (z : ProfileSum (Admissible good (t+1))) =>
        ∀ j : z.Index, Retains (parallelPacks fun i => (child i).val.pack).layout (z.term j).val.pack.layout) eq).mpr sites j).site ⟨i,v⟩) =
      boxFields (data i) v := by cases eq; exact h

/-- The enriched machine preserves the fields at each input vertex in the
chosen child tuple, including its actual before/after public row sorts. -/
theorem enrichedStep_fields (t : ℕ) (ht : t<T) (child : Fin (fan S) → Admissible good t)
    (data : ∀ i, RecordData (child i).val.pack.layout) :
    ∀ q : (M.epoch t child).Index, ∀ i v, boxFields ((M.nodeRecords t child data).field q)
      ((enrichedStepHosts M ht child q).site ⟨i,v⟩) = boxFields (data i) v := by
  simp only [EnrichedOuter.Machine.nodeRecords,enrichedStepHosts,EnrichedOuter.Machine.epoch,dite_eq_left ht]
  apply transportEnriched child data (dite_eq_left ht)
  intro q i v
  let E := M t ht
  let run := E.run child
  exact originalFields E.F E.saveNames run.flat run.initialSites run.originalPack data q i v

variable (bottom : Admissible good 0) (base : RecordData bottom.val.pack.layout)

set_option maxHeartbeats 1200000 in
/-- Both inherited record counts at the true terminal image of a nested
bottom vertex. -/
theorem enrichedNested_fields (t : ℕ) (ht : t ≤ T) (q : (packHistory bottom M.epoch t).Index)
    (v : (parallelLeaves (fun _ : Unit => bottom.val.pack) t
      (leavesEquiv (fan S) Unit t fun _ => ())).layout.Site) :
    let z := originalNames (fun _ : Unit => bottom.val.pack) t (fun _ => ()) v
    boxFields (M.historyFields bottom base t q) ((enrichedNestedHosts M bottom t ht q).site v) = boxFields base z.2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases v with ⟨i,v⟩
    let H := packHistory bottom M.epoch t
    let c := fun i : Fin (fan S) => H.term (q.1 i)
    let r := fun i => M.historyFields bottom base t (q.1 i)
    let h := enrichedNestedHosts M bottom t (by omega) (q.1 i)
    exact (enrichedStep_fields M t (by omega) c r q.2 i (h.site v)).trans (ih (by omega) (q.1 i) v)

/-- Each physical description attached to an original bundle/site arrives
at a final site carrying the same private payload and prior descriptor count. -/
theorem enrichedOriginal_fields (q : (packHistory bottom M.epoch T).Index)
    (i : Fin ((fan S)^T)) (v : bottom.val.pack.layout.Site) :
    boxFields (M.historyFields bottom base T q) ((enrichedOuterHosts M bottom q).site ⟨i,v⟩) = boxFields base v := by
  let order := originalNames (fun _ : Unit => bottom.val.pack) T (fun _ : Fin ((fan S)^T) => ())
  let z : (parallelPacks (fun _ : Fin ((fan S)^T) => bottom.val.pack)).layout.Site := ⟨i,v⟩
  have he := enrichedNested_fields M bottom base T le_rfl q (order.symm z)
  change _ = boxFields base (order (order.symm z)).2 at he
  rw [order.apply_symm_apply] at he
  exact he

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedEnrichedHistoryDecay.lean
section

/-! # Normalized physical width along the actual named execution

The true named child tuple determines the program's retained directories,
private metadata and public terminal motion. Each true profile obeys the
half-potential bound at the measured depths, so the same per-copy estimate
holds even if equal unlabelled packs carry different physical pin arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs Filter TeamScales Finset
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}

private theorem volume_le {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t ≤ T) :
    CoverScale.sites (Cube D) (depth S start t) ≤ CoverScale.sites (Cube D) start := by
  have hmul := Nat.mul_le_mul_left S.drop ht
  let d := depth S start t
  have hd : 1 ≤ d := by dsimp [d,depth]; omega
  have hadd : d + S.drop*t = start := by dsimp [d,depth]; omega
  conv_rhs => rw [← hadd,CoverScale.sites_add _ hd]
  exact Nat.le_mul_of_pos_left _ (pow_pos (zero_lt_one.trans (CoverScale.one_lt_factor _)) _)

namespace Machine

variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}
variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w) (bottom : Admissible good 0)

set_option maxHeartbeats 1000000 in
/-- The normalized site potential of every returned named state after t
epochs. The geometric cost is evaluated on that state's actual physical
routes. -/
theorem normalizedPotential {b : ℕ} (hb : 0 < b) (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    ((packHistory bottom M.epoch t).term q).val.route.potential S.weight / ((b:ℝ)*(fan S : ℝ)^t) ≤
      bottom.val.route.potential S.weight / b / 2^t + 2*(S.error*CoverScale.sites (Cube D) start) := by
  let I (t : ℕ) (s : Admissible good t) := s.val.route.potential S.weight
  have hk : 0 < fan S := pow_pos S.positiveFanIn _
  apply history_potential_bound bottom M.epoch hk hb I (mul_nonneg S.error_pos.le (Nat.cast_nonneg _)) _ t q
  intro n c
  by_cases hn : n<T
  · let E := M n hn
    rw [show M.epoch n c = E.choice c from dite_eq_left hn]
    intro j
    have h := E.epochBound c j
    have hden : (S.fanIn:ℝ)^S.rounds = (fan S : ℝ) := (Nat.cast_pow S.fanIn S.rounds).symm
    rw [hden] at h
    apply h.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ S.error_pos.le
    apply Nat.cast_le.mpr
    exact (card_eq_sites (Cube D) (depth S start n) _).le.trans (volume_le deep hn.le)
  · let Z : ProfileSum (Admissible good (n+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show M.epoch n c = Z from dite_eq_right hn]
    exact fun j => Empty.elim j

end Machine

/-- Uniform exterior bound for every accepted enriched physical history.
The bottom-state coefficient and the schedule are chosen before the batch
size, the particular pin array and the adaptive geometric program. -/
theorem eventuallyNamedWidth {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/2) (uLog : ℕ) (S : SiteSchedule e) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A ε : ℝ, 0 ≤ A → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
    ∀ {start b : ℕ}, 0 < b → (CoverScale.sites (Cube D) start : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ) →
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
      {deep : S.floor+1+S.drop*epochs τ n ≤ start} {good : ∀ t, State S start P bits shape W t → Prop}
      {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
      (M : Machine.{_,u} deep good V w) (bottom : Admissible good 0),
      bottom.val.route.potential S.weight / b ≤ A*volume τ r n*(logWidth r n : ℝ)^uLog →
      ∀ q : (packHistory bottom M.epoch (epochs τ n)).Index,
        ((packHistory bottom M.epoch (epochs τ n)).term q).val.route.nonlocalWidth /
          ((b : ℝ)*(fan S : ℝ)^epochs τ n) ≤ ε*exterior (τ/5) r n := by
  obtain ⟨ω,hω,decay⟩ := eventually_charged_width hτ hτ' uLog
  refine ⟨ω,hω,?_⟩
  intro A ε hA hε
  have hcoef : 0 ≤ A+2*S.error := by linarith [S.error_pos]
  filter_upwards [eventually_ge_atTop 1,decay (A+2*S.error) S.error ε hcoef S.error_pos.le hε] with n hn hd
  intro r hr hr' start b hb hv P _ bits shape W _ deep good V _ w M bottom hbot q
  let loss := S.error*r*(n : ℝ)^(9/10 : ℝ)
  let x := bottom.val.route.potential S.weight / b
  let f (t : ℕ) : ℝ := x/2^t + 2*loss
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ logWidth r n := by
    rw [public_logWidth]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hpower : r*(n : ℝ)^(9/10 : ℝ) ≤ volume τ r n*(logWidth r n : ℝ)^uLog := by
    apply le_trans _ (le_mul_of_one_le_right (show 0 ≤ volume τ r n by unfold volume; positivity)
      (one_le_pow₀ (by exact_mod_cast hL)))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)) (Nat.cast_nonneg _)
  have hf : f 0 ≤ (A+2*S.error)*volume τ r n*(logWidth r n : ℝ)^uLog := by
    have h := mul_le_mul_of_nonneg_left hpower (show 0 ≤ 2*S.error by linarith [S.error_pos])
    dsimp [f,loss,x]
    simp only [pow_zero,div_one]
    linarith only [hbot,h]
  have hs (j : ℕ) (_ : j < epochs τ n) : f (j+1) ≤ f j / 2 + S.error*r*(n : ℝ)^(9/10 : ℝ) := by
    apply le_of_eq
    dsimp [f,loss]; rw [pow_succ]; ring
  have hh := hd r hr hr' f hf hs
  have hbnd := M.normalizedPotential bottom hb _ q
  apply le_trans _ hh
  apply le_trans _ (hbnd.trans _)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_right (mul_nonneg S.weight_pos.le
      ((packHistory bottom M.epoch (epochs τ n)).term q).val.route.nonneg_width_concentration.2)
  · apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [loss,mul_assoc] using mul_le_mul_of_nonneg_left hv S.error_pos.le

end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTrackedPowerHosts.lean
section

/-! # Exact original host of a tracked power slot throughout normalized shortening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Shortening.Adaptive Packing PackedHistoryCircuit.Normalized Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1200000

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (save : Saved F)

/-- The finite team digits of the normalized power-slot owner. -/
local instance hostPowerTeams {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

/-- Original unary owner as a vertex of the nested disjoint union of the exact leaf packs. -/
noncomputable def originalPowerSite (leaf : A 0 → Pack D P bits K) :
    (n : ℕ) → (a : Leaves k (A 0) n) → Replay.Inputs (fun z => (leaf z).layout) Team Param Gadget exp n a →
      PowerSlot (Port k Team n) Param exp → (parallelLeaves leaf n a).layout.Site
  | 0, _, t, w => t.words.site w
  | n+1, a, t, w => ⟨w.1.1,originalPowerSite (leaf := leaf) n (a w.1.1) (t w.1.1) (w.1.2,w.2)⟩

private noncomputable abbrev leaf := fun z => (view 0 z).pack
private noncomputable abbrev net := fun n (z : A n) => (view n z).pack.layout

/-- The selected private tables, arbitrary specialization of the scalar IDs, dense input
order and dense output save all preserve the true original power-slot owner. -/
theorem replay_power_site (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (input : Replay.Inputs (net (view := view) 0) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) (w : PowerSlot (Port k Team n) Param exp) :
    (Replay.publicReplay F.system (net (view := view)) (move F y hy pos save) n hn a input q).words.site w =
      (normalizedAncestry F save n hn a q).site (originalPowerSite (leaf (view := view)) n a input w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let c := fun j : Fin k => (F.system.layer n).state ((F.system.histories n h.le (a j)).term (q.1 j))
    let host := (normalizedStage e (F.stage i c) q.2).trans (Retains.store (save i c q.2))
    exact congrArg (fun v => host.site ⟨w.1.1,v⟩) (ih h.le (a w.1.1) (input w.1.1) (q.1 w.1.1) (w.1.2,w.2))

omit [NeZero D] [Field K] in
/-- The nested original owner resolves to the correct flat leaf and its own private
power position, using the same row-major child digits as the physical outer ports. -/
theorem originalPowerSite_flat (leaf : A 0 → Pack D P bits K) (n : ℕ) (flat : Fin (k^n) → A 0)
    (input : ∀ j, Tracked Team Param Gadget exp (leaf (flat j)).layout)
    (w : PowerSlot (Port k Team n) Param exp) :
    let z := portEquiv k Team n w.1
    originalNames leaf n flat (originalPowerSite leaf n (leavesEquiv k _ n flat)
      (Replay.flatInputs (fun a => (leaf a).layout) n flat input) w) =
      ⟨z.1,(input z.1).words.site (z.2,w.2)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let sub := fun j => flat (copyIndex k n (w.1.1,j))
    have h := ih sub (fun j => input (copyIndex k n (w.1.1,j))) (w.1.2,w.2)
    exact congrArg (fun z : (j : Fin (k^n)) × (leaf (sub j)).layout.Site =>
      (⟨copyIndex k n (w.1.1,z.1),z.2⟩ : (parallelPacks fun j => leaf (flat j)).layout.Site)) h

/-- Actual owner site of a power bit on a flattened, saved, publicly selected epoch. -/
theorem flat_power_site (flat : Fin (k^steps) → A 0)
    (input : ∀ j, Tracked Team Param Gadget exp (view 0 (flat j)).pack.layout)
    (q : F.Hist flat) (w : PowerSlot (Fin (k^steps) × Team) Param exp) :
    (Replay.publicFlat F.system (net (view := view)) (move F y hy pos save) steps le_rfl flat input q).words.site w =
      (normalizedHosts F save flat q).site ⟨w.1.1,(input w.1.1).words.site (w.1.2,w.2)⟩ := by
  let src := leaf (view := view)
  let wn : PowerSlot (Port k Team steps) Param exp := ((portEquiv k Team steps).symm w.1,w.2)
  let nested := Replay.flatInputs (fun z => (src z).layout) steps flat input
  have hn := replay_power_site F y hy pos save steps le_rfl (leavesEquiv k _ steps flat) nested q wn
  refine hn.trans (congrArg (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site ?_)
  apply (originalNames src steps flat).eq_symm_apply.mpr
  have hh := originalPowerSite_flat src steps flat input wn
  exact hh.trans (congrArg (fun z : Fin (k^steps) × Team =>
    (⟨z.1,(input z.1).words.site (z.2,w.2)⟩ : (parallelPacks fun j => src (flat j)).layout.Site))
    ((portEquiv k Team steps).apply_symm_apply w.1))

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOuterPowerHosts.lean
section

/-! # Tracked unary owner addresses on the genuine enriched outer machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity Diagonal.ExternalSew
open private sameStorage from OAI.Computability.BorderVNP.CellPrivateProcedure
open private move from OAI.Computability.BorderVNP.DiagonalExternalTileLookup
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
universe u

private theorem sameHost {D : ℕ} {P : Type} {bits : P → ℕ} {N M : Network D P bits}
    (h : N = M) (v : N.Site) : (sameStorage h).site v = (Retains.ofEq h).site v := by subst M; rfl

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The nested team digits naming the retained owner at an outer level. -/
noncomputable local instance outerHostPowerTeams {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

section Step
variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (M : EnrichedOuter.Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

/-- Subdivision preserves each actual slot at the left-summand endpoint of its old host. -/
theorem installed_power_site (i : Fin (fan S)) (w : PowerSlot (Port (fan S) Team t) Param exp) :
    let : Fintype (Port (fan S) P t) := portFintype
    (EnrichedSiteReplay.installed (M.run c) i (tags i)).words.site w =
      (enrichedInstalledHosts (M.run c).flat (M.run c).initialSites (M.run c).originalPack i).site ((tags i).words.site w) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) (run.initialSites i).realizes.symm
  exact (sameHost saved _).trans (congrArg (fun v => (Retains.ofEq saved).site (.inl v)) (sameHost orig _))

/-- The genuine flattened normalized epoch retains the correct original child and unary host. -/
theorem emit_power_site (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp) :
    let : Fintype (Port (fan S) P t) := portFintype
    (emit M y hy pos c tags q).words.site w =
      (enrichedEpochHosts (M.run c) M.saveNames q).site ⟨w.1.1,(tags w.1.1).words.site (w.1.2,w.2)⟩ := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  have h := DenseReplay.flat_power_site M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat
    (fun i => EnrichedSiteReplay.installed run i (tags i)) q w
  exact h.trans (congrArg (fun v => (normalizedHosts M.F (namesStorage M.F M.saveNames) run.flat q).site ⟨w.1.1,v⟩)
    (installed_power_site M c tags w.1.1 (w.1.2,w.2)))

end Step

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : EnrichedOuter.Machine.{0,u} deep good V width)

/-- Owner address of the actual outer transition, transported across its native branch index. -/
theorem advance_power_site (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (q : (M.epoch n c).Index) (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) :
    (advance M y hy pos n c tag q).words.site w =
      (enrichedStepHosts M hn c q).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩ := by
  let : Fintype (Port (fan S) P n) := portFintype
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j)) (g : hosts z')
      (hf : ∀ j, (f j).words.site w = (g j).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩) :
      ∀ j : z.Index, (move (V := state) he.symm f j).words.site w =
        ((Eq.mpr (congrArg hosts he) g) j).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩ := by
    subst z'
    exact hf
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  unfold advance
  rw [dite_eq_left hn]
  exact carry he (emit (M n hn) y hy pos c tag) (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    (fun q => emit_power_site y hy pos (M n hn) c tag q w) q

variable {Hidden : Type} (bottom : Admissible good 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- The host of a power slot after every chosen outer epoch is the genuine retained
leaf host of the same hidden assignment and original parameter/bit. -/
theorem terminal_power_site (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp) :
    let idx := portEquiv (fan S) Team T w.1
    (terminal M y hy pos bottom base q z).words.site w =
      (enrichedOuterHosts M bottom q).site ⟨idx.1,(base (z idx.1)).words.site (idx.2,w.2)⟩ := by
  let layout := fun (n : ℕ) (c : Admissible good n) => c.val.pack.layout
  let leaf := fun _ : Unit => bottom.val.pack
  have nested (n : ℕ) (hn : n≤T) (q' : (packHistory bottom M.epoch n).Index) (z' : Fin ((fan S)^n) → Hidden)
      (w' : PowerSlot (Port (fan S) Team n) Param exp) :
      let idx := portEquiv (fan S) Team n w'.1
      (Outer.term layout bottom M.epoch base (advance M y hy pos) n z' q').words.site w' =
        (enrichedNestedHosts M bottom n hn q').site ((originalNames leaf n (fun _ => ())).symm
          ⟨idx.1,(base (z' idx.1)).words.site (idx.2,w'.2)⟩) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let h := Nat.lt_of_succ_le hn
      let H := packHistory bottom M.epoch n
      let c := fun j : Fin (fan S) => H.term (q'.1 j)
      let sub := fun j : Fin (fan S) => fun i => z' (copyIndex (fan S) n (j,i))
      let tag := fun j => Outer.term layout bottom M.epoch base (advance M y hy pos) n (sub j) (q'.1 j)
      have hb := advance_power_site y hy pos M n h c tag q'.2 w'
      have hc := ih h.le (q'.1 w'.1.1) (sub w'.1.1) (w'.1.2,w'.2)
      refine hb.trans ((congrArg (fun v => (enrichedStepHosts M h c q'.2).site ⟨w'.1.1,v⟩) hc).trans ?_)
      let orig := originalNames (k := fan S) leaf n (fun _ => ())
      let big := originalNames (k := fan S) leaf (n+1) (fun _ => ())
      let idx := portEquiv (fan S) Team n w'.1.2
      let v : (parallelPacks fun _ : Fin ((fan S)^n) => bottom.val.pack).layout.Site :=
        ⟨idx.1,(base (sub w'.1.1 idx.1)).words.site (idx.2,w'.2)⟩
      let includeSite (z : (parallelPacks fun _ : Fin ((fan S)^n) => bottom.val.pack).layout.Site) :
          (parallelPacks fun _ : Fin ((fan S)^(n+1)) => bottom.val.pack).layout.Site :=
        ⟨copyIndex (fan S) n (w'.1.1,z.1),z.2⟩
      have he : big ⟨w'.1.1,orig.symm v⟩ = includeSite v := congrArg includeSite (orig.apply_symm_apply v)
      exact congrArg (enrichedNestedHosts M bottom (n+1) hn q').site (big.eq_symm_apply.mpr he)
  exact nested T le_rfl q z w

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicDirectoryOccupancyMerge.lean
section

/-! # Merging the independent cable presence column

Each child occupies one public rectangle. Its presence column follows the same
permutation as its cable rows, while the existing merge translates its pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments Crossing
open VPVNP.VerifierNetwork (Frame)

variable {B X : Type*} [Fintype B] [Fintype X] {copies V E w : ℕ}

/-- One Boolean frame for presence and the existing merged table. Presence is direct wiring. -/
noncomputable def occupiedMerge
    (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) :
    Frame (Fin copies × (Fin E ⊕ Raw B V E w w)) (Fin (copies*E) ⊕ Raw B (copies*V) (copies*E) w w) :=
  let child : Frame (Fin copies × (Fin E ⊕ Raw B V E w w)) (Fin copies × Raw B V E w w) :=
    Frame.initial fun z => (z.1,.inr z.2)
  (merge.subst child).withInput.select (Sum.elim (fun j =>
    let z := finProdFinEquiv.symm j
    Sum.inl (z.1,Sum.inl z.2)) Sum.inr)

/-- The merged table uses no extra gates for the presence column. -/
theorem occupiedMerge_size
    (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) :
    (occupiedMerge merge).size = merge.size := by
  simp [occupiedMerge]

variable (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
variable (x : Fin copies × (Fin E ⊕ Raw B V E w w) → Bool)

/-- The merged segment table is precisely the ordinary merger applied to the child tables. -/
theorem occupiedMerge_raw :
    (occupiedMerge merge).eval x ∘ Sum.inr = merge.eval (fun z => x (z.1,.inr z.2)) := by
  funext j
  simp only [Function.comp_apply,occupiedMerge,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.subst_eval]
  apply congrArg (fun t => merge.eval t j)
  funext z
  exact Frame.initial_eval _ _ _

/-- Reading the presence column at a flat row reads the corresponding child bit. -/
theorem occupiedMerge_flag (i : Fin copies) (r : Fin E) :
    (occupiedMerge merge).eval x (.inl (flat i r)) = x (i,.inl r) := by
  simp only [occupiedMerge,Frame.select_eval,Sum.elim_inl,unflat_flat,Frame.withInput_eval_inl]

/-- The global presence bit holds exactly on the stable names of the parallel layout. -/
theorem occupiedMerge_occupied {Edge : Fin copies → Type*} (rows : ∀ i, Edge i ↪ Fin E)
    (present : ∀ i r, x (i,.inl r) = true ↔ r ∈ Set.range (rows i))
    (j : Fin (copies*E)) :
    (occupiedMerge merge).eval x (.inl j) = true ↔ j ∈ Set.range (parallelName rows) := by
  obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [show finProdFinEquiv (i,r) = flat i r from rfl,occupiedMerge_flag,present,parallelName_mem]

/-- Build every occupied child once before applying the merged directory reader.
The budget includes the shared pointer-offset circuit and no additional occupancy gates. -/
theorem occupied_children_frames (child : Fin copies → Frame X (Fin E ⊕ Raw B V E w w)) :
    ∃ (g : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
      (out : Frame X (Fin (copies*E) ⊕ Raw B (copies*V) (copies*E) w w)),
      MergeRows g ∧ out.size ≤ 2 + (∑ i, (child i).size) + copies*E*600*(w+1)^2 ∧
      ∀ y, out.eval y = (occupiedMerge g).eval (fun z => (child z.1).eval y z.2) := by
  obtain ⟨g,hg,hr⟩ := merge_frames B copies V E w
  obtain ⟨f,hf,he⟩ := exists_parallelFrames child
  let bank := f.select (fun j : Fin copies × (Fin E ⊕ Raw B V E w w) => ⟨j.1,j.2⟩)
  refine ⟨g,(occupiedMerge g).subst bank,hr,?_,?_⟩
  · simp only [Frame.subst_size,occupiedMerge_size,bank,Frame.select_size]
    omega
  · intro y
    have hbank : bank.eval y = fun z => (child z.1).eval y z.2 := by
      funext z
      simp only [bank,Frame.select_eval,he]
    funext j
    rw [Frame.subst_eval,hbank]

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end
