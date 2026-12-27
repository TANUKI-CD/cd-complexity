-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords
import OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.DiagonalPostInputMap
import OAI.Computability.BorderVNP.PackedGridRepeat
import OAI.Computability.BorderVNP.CrossingCellBoxRecords

-- OAI/Computability/BorderVNP/ShortenEpochSewnRecords.lean
section

/-!
# Local physical size after joint histogram sewing

The new end of a hook is charged to the original cable end exposed there.
Every old endpoint is counted at its own position, even for an uncharged
nonlocal cable. Each nearby seed contributes the fixed cost of its public
profile and, in expanded mode, a linear cost in its matched blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

private theorem ite_record_mono (w : ℕ) {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then w else 0) ≤ if q then w else 0 := by by_cases hp : p <;> simp [hp,h]

private theorem tested_mono {E : Type*} [Fintype E] (w : E → ℕ) {p q : E → Prop}
    (h : ∀ x, p x → q x) : testedWidth w p ≤ testedWidth w q :=
  sum_le_sum fun x _ => ite_record_mono _ (h x)

private theorem tested_keep_le {E : Type*} [Fintype E] (w : E → ℕ) (S : Finset E)
    {p : {x : E // x ∉ S} → Prop} {q : E → Prop} (h : ∀ x, p x → q x.val) :
    testedWidth (fun x => w x.val) p ≤ testedWidth w q := by
  classical
  refine (tested_mono _ h).trans ?_
  let f (x : E) := if q x then w x else 0
  change (∑ x : {x : E // x ∉ S}, f x.val) ≤ ∑ x, f x
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ S) f]
  exact Nat.le_add_right _ _

private theorem sew_tested_sums {U V A : Type} [Fintype U] [Fintype V] [Fintype A]
    {E : A → Type} [∀ a, Fintype (E a)] (w : U ⊕ (V ⊕ Σ a, E a) → ℕ)
    (p : U ⊕ (V ⊕ Σ a, E a) → Prop) :
    testedWidth w p =
      testedWidth (fun u => w (.inl u)) (fun u => p (.inl u)) +
      testedWidth (fun v => w (.inr (.inl v))) (fun v => p (.inr (.inl v))) +
      ∑ a, testedWidth (fun e => w (.inr (.inr ⟨a,e⟩))) (fun e => p (.inr (.inr ⟨a,e⟩))) := by
  simp only [testedWidth,Fintype.sum_sum_type,Fintype.sum_sigma,add_assoc]

variable {D m : ℕ} {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)
    {p : Pack D P bits K} (t : AddressPartition p.layout A)
    (b : ∀ a, Bundle p.layout (t.part a) (j a*m)) (q : ProfileCounts e j)

/-- The public history at each original site remains accessible there. A new
box has its own record and no previous local history. -/
def sewnPrior (prior : p.layout.Site → ℕ) : (sewnProfile e j t b q).Site → ℕ :=
  Sum.elim prior (fun _ => 0)

/-- In a new bank site, one use is charged for each copy of the represented
term. Private data at retained sites are carried to the actual output layout. -/
def sewnPayload (payload : p.layout.Site → ℕ) : (sewnProfile e j t b q).Site → ℕ :=
  Sum.elim payload (fun z => bankUses e (j z.1) (q z.1).val z.2)

/-- Tile record cost of an actual replacement. The hypotheses specify the
locality of old sites, hook ends and inserted seed boxes. -/
theorem sewnProfile_records_le (expanded : Bool) (prior payload : p.layout.Site → ℕ)
    (region : p.layout.Site → Prop) (near : Finset A)
    (post : (sewnProfile e j t b q).Site → Prop)
    (hold : ∀ v, post (.inl v) → region v)
    (hhook : ∀ k, post (.inr ((t.parallel (seedNetwork e j t b q)).attach k)) →
      region (oldHookSite p.layout t.selected k))
    (hnew : ∀ a v, post (.inr ⟨a,v⟩) → a ∈ near) :
    localRecords (sewnProfile e j t b q) expanded (sewnPrior e j t b q prior)
      (sewnPayload e j t b q payload) post ≤
      3 * localRecords p.layout expanded prior payload region +
      ∑ a ∈ near, (profileDescriptorBound e + if expanded then profilePayloadBound e * j a else 0) := by
  classical
  let N := p.layout
  let G := seedNetwork e j t b q
  let S := sewnProfile e j t b q
  let bo (v : N.Site) := boxCost expanded (prior v) (payload v)
  let bn (a : A) (v : (G a).Site) := recordCost expanded (bankUses e (j a) (q a).val v)
  let ho (k : N.CutPorts t.selected) := recordCost expanded (N.cutWidths t.selected k)
  let eo (c : N.Edge) := recordCost expanded (N.width c)
  let en (a : A) (c : (G a).Edge) := recordCost expanded ((G a).width c)
  let ew (c : S.Edge) := recordCost expanded (S.width c)
  let pw (i : P) := recordCost expanded (bits i)
  let pin (a : A) (v : (G a).Site) := post (.inr ⟨a,v⟩)
  let new (a : A) := testedWidth (bn a) (pin a) +
    testedWidth (en a) (fun c => pin a ((G a).src c)) +
    testedWidth (en a) (fun c => pin a ((G a).dst c))
  let hout (k : N.CutPorts t.selected) := post (.inl (oldHookSite N t.selected k))
  let hin (k : N.CutPorts t.selected) := post (.inr ((t.parallel G).attach k))
  let keep (get : N.Edge → N.Site) := testedWidth (fun c : {c : N.Edge // c ∉ t.selected} => eo c.val)
    (fun c => post (.inl (get c.val)))
  have hbox : testedWidth bo (fun v => post (.inl v)) ≤ testedWidth bo region := tested_mono _ hold
  have hp : testedWidth pw (fun i => post (.inl (N.attach i))) ≤
      testedWidth pw (fun i => region (N.attach i)) := tested_mono _ (fun i => hold _)
  have hk (get : N.Edge → N.Site) : keep get ≤ testedWidth eo (fun c => region (get c)) :=
    tested_keep_le eo t.selected (fun c => hold _)
  have hook0 : testedWidth ho hout ≤ endRecords N expanded region :=
    (tested_mono _ (fun k => hold (oldHookSite N t.selected k))).trans (hook_records_le _ _ _ _)
  have hook1 : testedWidth ho hin ≤ endRecords N expanded region :=
    (tested_mono _ hhook).trans (hook_records_le _ _ _ _)
  have hh (a : A) : new a ≤ if a ∈ near then
      profileDescriptorBound e + (if expanded then profilePayloadBound e * j a else 0) else 0 := by
    by_cases ha : a ∈ near
    · rw [ite_eq_left ha]
      refine le_trans ?_ (seed_internal_records_le e expanded (j a) (q a).val (profileCounts_total e j q a))
      have full {E : Type} [Fintype E] (w : E → ℕ) (test : E → Prop) : testedWidth w test ≤ ∑ x, w x :=
        sum_le_sum fun x _ => by change (if test x then w x else 0) ≤ w x; split_ifs <;> omega
      change testedWidth _ _ + testedWidth _ _ + testedWidth _ _ ≤ (∑ v, bn a v) + 2 * ∑ c, en a c
      have h1 := full (bn a) (pin a)
      have h2 := full (en a) (fun c => pin a ((G a).src c))
      have h3 := full (en a) (fun c => pin a ((G a).dst c))
      omega
    · have hn (v) : ¬pin a v := fun h => ha (hnew a v h)
      simp [new,testedWidth,hn,ha]
  have hall : (∑ a, new a) ≤ ∑ a ∈ near,
      (profileDescriptorBound e + if expanded then profilePayloadBound e * j a else 0) :=
    (sum_le_sum (s := univ) fun a _ => hh a).trans_eq (by rw [←sum_filter,filter_mem_eq_inter,univ_inter])
  have src := sew_tested_sums ew (fun c => post (S.src c))
  have dst := sew_tested_sums ew (fun c => post (S.dst c))
  change testedWidth ew (fun c => post (S.src c)) =
    testedWidth ho hout + keep N.src + ∑ a, testedWidth (en a) (fun c => pin a ((G a).src c)) at src
  change testedWidth ew (fun c => post (S.dst c)) =
    testedWidth ho hin + keep N.dst + ∑ a, testedWidth (en a) (fun c => pin a ((G a).dst c)) at dst
  have site : testedWidth (fun v => boxCost expanded (sewnPrior e j t b q prior v)
      (sewnPayload e j t b q payload v)) post = testedWidth bo (fun v => post (.inl v)) +
      ∑ a, testedWidth (bn a) (pin a) := by
    change (∑ v : N.Site ⊕ Σ a, (G a).Site, if post v then boxCost expanded
      (sewnPrior e j t b q prior v) (sewnPayload e j t b q payload v) else 0) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [testedWidth,bo,bn,pin,boxCost,sewnPrior,sewnPayload,Sum.elim]
    congr 1
  change testedWidth _ post + testedWidth ew _ + testedWidth ew _ + testedWidth pw _ ≤ _
  rw [site,src,dst]
  dsimp only [new] at hall
  rw [sum_add_distrib,sum_add_distrib] at hall
  change _ ≤ 3 * (testedWidth bo region + testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) + testedWidth pw (fun i => region (N.attach i))) + _
  change testedWidth ho hout ≤ testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) at hook0
  change testedWidth ho hin ≤ testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) at hook1
  have hs := hk N.src
  have hd := hk N.dst
  change _ + testedWidth pw (fun i => post (.inl (N.attach i))) ≤ _
  omega

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRecordCap.lean
section

/-!
# Uniform local size of a physical combining step

Each donor bin is counted at most once. In expanded mode its entire width
can be paid by the cable-end data of a bounded neighborhood. Public mode
pays once per nearby seed, even if no blocks were matched at that seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals Finset
open scoped Classical

variable {D m : ℕ} [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ}
variable {K : Type*} [Field K] {A : Type} [Fintype A]
variable (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- Expanded costs of all matched blocks at the nearby seeds are paid by old
source-end records in the input neighborhood. -/
theorem nearby_blocks_le (hm : 0 < m) (prior payload : p.layout.Site → ℕ)
    (near : Finset A) (region : p.layout.Site → Prop)
    (hdonor : ∀ c a, a ∈ near → bin c = some (perm 0 a) → region (p.layout.src c)) :
    ∑ a ∈ near, blocks p.layout bin perm m a ≤ localRecords p.layout true prior payload region := by
  classical
  have hp (c : p.layout.Edge) : (∑ a ∈ near, if bin c = some (perm 0 a) then p.layout.width c else 0) ≤
      if region (p.layout.src c) then recordCost true (p.layout.width c) else 0 := by
    by_cases ex : ∃ a ∈ near, bin c = some (perm 0 a)
    · obtain ⟨a,ha,hc⟩ := ex
      have eq (b : A) : (bin c = some (perm 0 b)) ↔ b = a := by rw [hc]; simp [eq_comm]
      simp [eq,ha,hdonor c a ha hc,recordCost]
    · have hn (a) (ha : a ∈ near) : bin c ≠ some (perm 0 a) := fun he => ex ⟨a,ha,he⟩
      rw [sum_eq_zero (fun a ha => ite_eq_right (hn a ha))]; exact Nat.zero_le _
  have hsum : (∑ a ∈ near, count p.layout bin (perm 0 a)) ≤
      testedWidth (fun c => recordCost true (p.layout.width c)) (fun c => region (p.layout.src c)) := by
    simp_rw [count_eq_sum]
    rw [sum_comm]
    exact sum_le_sum fun c _ => hp c
  have h := (sum_le_sum (s := near) (fun a _ => blocks_le_donor p bin perm hm a)).trans hsum
  unfold localRecords
  omega

set_option maxHeartbeats 1000000 in
/-- Per-tile descriptor or expanded cost of the actual sorted, matched and sewn
pack. Both neighborhood cardinalities are independent of the old tile load,
histogram, and quotient depth. -/
theorem physical_records_le {T : Type*} (e : PaidIdentity K D m) (hm : 0 < m)
    (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
    (expanded : Bool) (prior payload : p.layout.Site → ℕ) (tile : p.layout.Site → T)
    (tiles : Finset T) (near : Finset A) (post : (physical p bin perm e positive q).Site → Prop)
    (M U V : ℕ) (hcap : ∀ o, localRecords p.layout expanded prior payload (fun v => tile v = o) ≤ M)
    (hu : tiles.card ≤ U) (hv : near.card ≤ V)
    (hold : ∀ v, post (.inl v) → tile v ∈ tiles)
    (hhook : ∀ k, post (.inr (((partition p.layout bin perm m).parallel
      (seedNetwork e _ (p := pieces (m := m) p bin perm) _ (bundle p.layout bin perm m positive) q)).attach k)) →
      tile (oldHookSite (layout p.layout bin perm m) _ k) ∈ tiles)
    (hnew : ∀ a v, post (.inr ⟨a,v⟩) → a ∈ near)
    (hdonor : ∀ c a, a ∈ near → bin c = some (perm 0 a) → tile (p.layout.src c) ∈ tiles) :
    let t := partition p.layout bin perm m
    let b := bundle p.layout bin perm m positive
    let j := blocks p.layout bin perm m
    1 + localRecords (physical p bin perm e positive q) expanded
      (sewnPrior e j (p := pieces (m := m) p bin perm) t b q prior) (sewnPayload e j (p := pieces (m := m) p bin perm) t b q payload) post ≤
      (1 + (3 * Fintype.card (Band D) + profilePayloadBound e) * U +
        V * profileDescriptorBound e) * (1 + M) := by
  classical
  let t := partition p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let j := blocks p.layout bin perm m
  let region (v : p.layout.Site) := tile v ∈ tiles
  let C := Fintype.card (Band D)
  have hreg : localRecords p.layout expanded prior payload region ≤ U * M := by
    rw [localRecords_near]
    exact (sum_le_sum (s := tiles) (fun o _ => hcap o)).trans (by simpa using Nat.mul_le_mul_right M hu)
  have hband := (bands_localRecords p.layout (label p.layout bin perm m) expanded prior payload region).trans
    (Nat.mul_le_mul_left C hreg)
  have hfixed : (∑ _a ∈ near, profileDescriptorBound e) ≤ V * profileDescriptorBound e := by
    simpa using Nat.mul_le_mul_right (profileDescriptorBound e) hv
  have huse : (∑ a ∈ near, if expanded then profilePayloadBound e * j a else 0) ≤
      profilePayloadBound e * (U * M) := by
    cases expanded with
    | false => simp
    | true =>
      have h := (nearby_blocks_le p bin perm hm prior payload near region hdonor).trans hreg
      simpa only [ite_true, ← mul_sum] using Nat.mul_le_mul_left (profilePayloadBound e) h
  have hs := sewnProfile_records_le e j (p := pieces (m := m) p bin perm) t b q expanded prior payload
    region near post hold hhook hnew
  rw [sum_add_distrib] at hs
  change localRecords (pieces (m := m) p bin perm).layout expanded prior payload region ≤ C * (U*M) at hband
  change 1 + localRecords (physical p bin perm e positive q) expanded _ _ post ≤
    (1 + (3*C + profilePayloadBound e)*U + V * profileDescriptorBound e)*(1+M)
  linarith only [hs,hband,hfixed,huse,Nat.zero_le M,Nat.zero_le ((3*C+profilePayloadBound e)*U),
    Nat.zero_le (V*profileDescriptorBound e*M)]

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSeedDescriptorPorts.lean
section

/-!
# Wiring the compressed interval descriptors into sparse cells

A slice advances only the lane base of the original port. The copy and lane
strides may be arbitrary. Every matched interval is represented by a single
repeated equality record between its old-cable and crossing-terminal slices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

namespace CutDescriptor

/-- Advance a port by an offset in lanes; its two strides are preserved. -/
def slice (p : Port) (offset : ℕ) : Port :=
  ⟨p.base + offset * p.laneStride, p.copyStride, p.laneStride⟩

/-- Looking up a lane in a shifted port adds the offset to its original lane index. -/
theorem slice_atBit (p : Port) (offset copy lane : ℕ) :
    (slice p offset).atBit copy lane = p.atBit copy (offset + lane) := by
  unfold slice Port.atBit
  ring

/-- The slice on the old cable, in original bit order. -/
def oldPort (d : CutDescriptor) (p : Port) := slice p d.localStart

/-- The slice on the crossing terminal, in common matched-prefix order. -/
def terminalPort (d : CutDescriptor) (p : Port) := slice p d.ordinal

/-- One sparse concatenation record for all retained lanes across all copies. -/
def concatRow (d : CutDescriptor) (copies : ℕ) (old terminal : Port) : Record :=
  .equal copies d.span (d.oldPort old) (d.terminalPort terminal)

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

/-- The source address of the sparse equality is the old allocation's physical bit address. -/
theorem oldPort_atBit {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (old : Port) (copy : ℕ) (k : Fin ((layout N bin perm m).width (e.val,b))) :
    ((descriptor N bin perm m binName e b).oldPort old).atBit copy k.val =
      old.atBit copy (N.bandOrder (label N bin perm m) e.val b k).val.val := by
  rw [bandOrder_eq_oldBit N bin perm m binName]
  exact CutDescriptor.slice_atBit old _ _ _

/-- The destination address is the bundle's original, public matched ordinal in every copy. -/
theorem terminalPort_atBit (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (terminal : Port) (copy : ℕ)
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((descriptor N bin perm m binName e (some (d,true))).terminalPort terminal).atBit copy k.val =
      terminal.atBit copy ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val := by
  rw [bundle_order_eq_terminalBit N bin perm m binName]
  exact CutDescriptor.slice_atBit terminal _ _ _

/-- Equality of the sparse slices checks exactly the original cable-to-terminal concatenation
at both endpoint orientations, including empty intervals and zero copies. -/
theorem concatRow_iff (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (old terminal : Port) (copies : ℕ)
    (bank : ℕ → Bool) :
    let desc := descriptor N bin perm m binName e (some (d,true))
    (∀ copy < copies, ∀ i < desc.span,
      bank ((desc.oldPort old).atBit copy i) = bank ((desc.terminalPort terminal).atBit copy i)) ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (old.atBit copy (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.val) =
          bank (terminal.atBit copy
            ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val) := by
  dsimp only
  let hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    rw [← oldPort_atBit N bin perm m binName e (some (d,true)),
      ← terminalPort_atBit N bin perm m binName positive a d e]
    exact h copy hc k.val (k.isLt.trans_eq hw)
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) old copy k)).trans
      ((h copy hc k).trans (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e terminal copy k)).symm)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSeedDescriptorEndpoints.lean
section

/-!
# Names of the two endpoint records of a matched segment

The seed ID, direction and side identify the terminal. The old site name and
source/destination bit identify the retained slot. The two rows share the same
cable name, width and starting ordinal in the common terminal word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing

/-- Public fields identifying one endpoint of a matched piece. -/
structure EndpointRecord where
  /-- Cable descriptor, including its original local offset and common matched ordinal. -/
  wire : CutDescriptor
  /-- Public address of the seed. -/
  seedId : ℕ
  /-- Axis of the terminal pair. -/
  axis : ℕ
  /-- Which end of the old cable this row represents. -/
  source : Bool
  /-- Positive or negative crossing terminal. -/
  side : Bool
  /-- Public name of the retained endpoint's site. -/
  oldSite : ℕ

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool)

/-- Serialize the actual old site, seed, direction, sign and interval at a single cut end. -/
noncomputable def endpointRecord (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (source : Bool) : EndpointRecord :=
  ⟨descriptor N bin perm m binName e (some (d,true)), binName a, d.val, source,
    if source then positive e.val else !(positive e.val),
    siteName (if source then N.src e.val else N.dst e.val)⟩

/-- The actual cut slot to which one public endpoint record refers. -/
noncomputable def cutSlot (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) : (layout N bin perm m).CutPorts ((partition N bin perm m).part a) :=
  if source then .inl (prefixEdge N bin perm m a d e).val else .inr (prefixEdge N bin perm m a d e).val

/-- The public site name agrees with the old endpoint's actual attachment in the cut network. -/
theorem endpointRecord_attach (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    siteName (((layout N bin perm m).cut ((partition N bin perm m).part a)).attach
      (.inr (cutSlot N bin perm m a d e source))) = row.oldSite := by
  cases source <;> rfl

/-- The axis and sign fields of the record agree with the bundle's actual terminal map. -/
theorem endpointRecord_terminal (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    let terminal := (bundle N bin perm m positive a).terminal (cutSlot N bin perm m a d e source)
    (terminal.1.val, terminal.2) = (row.axis, row.side) := by
  cases source <;> rfl

/-- The record's terminal-side field and relative ordinal read the old source or destination
slot, even when the orientation flag reverses the pair of terminals. -/
theorem endpointRecord_gather (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) (s : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    let b := bundle N bin perm m positive a
    b.gather s (d, row.side) (b.order d ⟨prefixEdge N bin perm m a d e,k⟩) =
      if source then s (.inl (prefixEdge N bin perm m a d e).val) k
      else s (.inr (prefixEdge N bin perm m a d e).val) k := by
  let b := bundle N bin perm m positive a
  let z := (prefixEdge N bin perm m a d e).val
  cases source with
  | false =>
    have h := b.gather_order s z k (!(positive e.val))
    change b.gather s (d, !(positive e.val)) (b.order d ⟨⟨z,rfl⟩, k⟩) = s (.inr z) k
    change b.gather s (d, !(positive e.val)) (b.order d ⟨⟨z,rfl⟩, k⟩) = (if positive e.val = !(positive e.val) then s (.inl z) k else s (.inr z) k) at h
    cases hp : positive e.val <;> simpa only [hp, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ite_false] using h
  | true =>
    have h := b.gather_order s z k (positive e.val)
    change b.gather s (d, positive e.val) (b.order d ⟨⟨z,rfl⟩, k⟩) = s (.inl z) k
    change b.gather s (d, positive e.val) (b.order d ⟨⟨z,rfl⟩, k⟩) = (if positive e.val = positive e.val then s (.inl z) k else s (.inr z) k) at h
    simpa only [ite_true] using h

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStaticRowsAccess.lean
section

/-!
# Accessing the static rows of the sewn pack

Old intervals retain their own sites. Each chosen prefix supplies one hook
at each old end, terminating at the appropriate signed terminal in the
seed bank. Inside the bank the endpoints are fixed and only widths depend
on the histogram counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable {nSites nEdges nSeeds : ℕ}
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges)
variable (seed : A ↪ Fin nSeeds)

/-- Arithmetic address of an interval in the old-band rectangle. -/
def bandAddress (c : p.layout.Edge × Band D) : ℕ := (bandRow D c.2).val + (2*D+1)*(oldEdge c.1).val

omit [NeZero D] [Fintype A] in
/-- Static site names keep the old site numbers and shift seed sites into fixed bank rectangles. -/
theorem siteRow_old (v : p.layout.Site) :
    (siteRows e p oldSite seed (.inl v)).val = (oldSite v).val := rfl

omit [NeZero D] [Fintype A] in
/-- Arithmetic address of a seed's site in the fixed paid bank. -/
theorem siteRow_seed (a : A) (v : TemplateSite e) :
    (siteRows e p oldSite seed (.inr ⟨a,v⟩)).val =
      nSites + ((Fintype.equivFin (TemplateSite e) v).val + Fintype.card (TemplateSite e)*(seed a).val) := rfl

/-- Every selected cable has exactly these two reserved hook addresses. -/
theorem hookRows (c : ↥((partition p.layout bin perm m).selected)) :
    (edgeRows e p bin perm oldEdge seed (.inl (.inl c))).val = bandAddress p oldEdge c.val ∧
      (edgeRows e p bin perm oldEdge seed (.inl (.inr c))).val =
        nEdges*(2*D+1) + bandAddress p oldEdge c.val := ⟨rfl,rfl⟩

/-- Arithmetic address of an unselected band, after both hook rectangles. -/
theorem retainedRow (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    (edgeRows e p bin perm oldEdge seed (.inr (.inl c))).val =
      (nEdges*(2*D+1)+nEdges*(2*D+1)) + bandAddress p oldEdge c.val := rfl

/-- Arithmetic address of a bank edge, after the two hook rectangles and retained-band rectangle. -/
theorem bankRow (a : A) (c : TemplateEdge e) :
    (edgeRows e p bin perm oldEdge seed (.inr (.inr ⟨a,c⟩))).val =
      (nEdges*(2*D+1)+nEdges*(2*D+1)) + (nEdges*(2*D+1) +
        ((Fintype.equivFin (TemplateEdge e) c).val + Fintype.card (TemplateEdge e)*(seed a).val)) := rfl

/-- Fixed initial site of a selector spoke, bank feeder, or original paid-network wire. -/
def templateSrc : TemplateEdge e → TemplateSite e
  | .inl _ => .inl ()
  | .inr (.inl (_,u)) => .inr (.inl u)
  | .inr (.inr ⟨a,z⟩) => .inr (.inr ⟨a,(e.net a).src z⟩)

/-- Fixed destination site of a selector spoke, bank feeder, or original paid-network wire. -/
def templateDst : TemplateEdge e → TemplateSite e
  | .inl u => .inr (.inl u)
  | .inr (.inl (a,u)) => .inr (.inr ⟨a,(e.net a).attach u⟩)
  | .inr (.inr ⟨a,z⟩) => .inr (.inr ⟨a,(e.net a).dst z⟩)

/-- The exact width formula for the three cable kinds in a bank template. -/
def templateWidth (j : ℕ) (histogram : Fin e.count → ℕ) : TemplateEdge e → ℕ
  | .inl _ => j * Nat.clog 2 e.count
  | .inr (.inl (a,_)) => histogram a * m
  | .inr (.inr ⟨a,z⟩) => histogram a * (e.net a).width z

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Source, destination and width accessors for retained old bands in the actual sewn layout. -/
theorem retained_fields
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    let L := (output e p bin perm positive first q).layout
    let z : L.Edge := .inr (.inl c)
    L.src z = .inl (p.layout.src c.val.1) ∧ L.dst z = .inl (p.layout.dst c.val.1) ∧
      L.width z = (layout p.layout bin perm m).width c.val := ⟨rfl,rfl,rfl⟩

/-- All bank endpoint and width columns come from the fixed template and actual public histogram. -/
theorem bank_fields (a : A) (u : TemplateEdge e) :
    let L := (output e p bin perm positive first q).layout
    let z : L.Edge := .inr (.inr ⟨a,u⟩)
    L.src z = .inr ⟨a,templateSrc e u⟩ ∧ L.dst z = .inr ⟨a,templateDst e u⟩ ∧
      L.width z = templateWidth e (blocks p.layout bin perm m a) (q a).val u := by
  rcases u with _ | ⟨u,v⟩ | ⟨u,z⟩ <;> exact ⟨rfl,rfl,rfl⟩

/-- The global hook name of one concrete selected cable endpoint. -/
noncomputable def seedHook (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)})
    (source : Bool) : EdgeShape e p bin perm :=
  .inl ((partition p.layout bin perm m).includePort a (cutSlot p.layout bin perm m a d c source))

/-- The public endpoint row gives the exact attachment sites and width of its sewn hook.
In particular no inverse search over the selected cables is needed at a terminal. -/
theorem hook_fields (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d c source
    L.src z = .inl (if source then p.layout.src c.val else p.layout.dst c.val) ∧
      L.dst z = .inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩ ∧
      L.width z = (descriptor p.layout bin perm m binName c (some (d,true))).span := by
  let t := partition p.layout bin perm m
  let j := blocks p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  have hg := t.attach_include G a (cutSlot p.layout bin perm m a d c source)
  refine ⟨?_,?_,?_⟩
  · cases source <;> rfl
  · change Sum.inr ((t.parallel G).attach (t.includePort a (cutSlot p.layout bin perm m a d c source))) = _
    rw [hg]
    cases source <;> rfl
  · cases source <;> exact descriptor_width p.layout bin perm m binName c (some (d,true))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStaticRowsOccupancy.lean
section

/-!
# Occupancy of the static hook and retained rectangles

A charged, matched-prefix band occupies both hook rows. Every other band
occupies its retained row. A hook's seed is recovered from the original
bin by the inverse public direction permutation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- Matched-prefix rows at the actual permuted source bin have one unique recovered seed. -/
theorem prefix_mem_iff (a : A) (d : Fin D) (c : p.layout.Edge) :
    (c, some (d,true)) ∈ (partition p.layout bin perm m).part a ↔ bin c = some (perm d a) := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2.2
  · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,h⟩

omit [Field K] in
/-- The hook rectangle is occupied exactly for a direction prefix of a charged old cable. -/
theorem selected_iff (c : p.layout.Edge) (b : Band D) :
    (c,b) ∈ (partition p.layout bin perm m).selected ↔
      (bin c).isSome = true ∧ ∃ d : Fin D, b = some (d,true) := by
  constructor
  · intro h
    let t := partition p.layout bin perm m
    obtain ⟨⟨a,v⟩,he⟩ := t.edgeIndex.surjective ⟨(c,b),h⟩
    have hv : v.val = (c,b) := congrArg Subtype.val he
    have ha : (c,b) ∈ t.part a := hv ▸ v.property
    obtain ⟨hb,hc⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨by rw [hc]; rfl, ⟨direction b,hb⟩⟩
  · rintro ⟨hc,d,rfl⟩
    cases h : bin c with
    | none => simp [h] at hc
    | some x =>
      let t := partition p.layout bin perm m
      have hs : (c, some (d,true)) ∈ t.part ((perm d).symm x) :=
        (prefix_mem_iff (m := m) p bin perm _ _ _).mpr (by rw [Equiv.apply_symm_apply]; exact h)
      exact (t.includeEdge _ ⟨(c,some (d,true)),hs⟩).property

omit [Field K] [Fintype A] in
private theorem prefix_preimage (a : A) (c : ↥((partition p.layout bin perm m).part a)) :
    ∃ (d : Fin D) (u : {u : p.layout.Edge // bin u = some (perm d a)}),
      (prefixEdge p.layout bin perm m a d u).val = c := by
  let d := direction c.val.2
  let u : {u : p.layout.Edge // bin u = some (perm d a)} := ⟨c.val.1, bin_selected p.layout bin perm m c⟩
  refine ⟨d,u,Subtype.ext ?_⟩
  change (c.val.1, some (d,true)) = c.val
  exact Prod.ext rfl (Finset.mem_filter.mp c.property).2.1.symm

/-- The explicit named hook rows exhaust the actual cut ports of the sewn graph. -/
theorem hook_exhaustive (u : (layout p.layout bin perm m).CutPorts (partition p.layout bin perm m).selected) :
    ∃ (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool),
      seedHook e p bin perm a d c source = Sum.inl u := by
  let t := partition p.layout bin perm m
  obtain ⟨⟨a,s⟩,hs⟩ := t.portIndex.surjective u
  cases s with
  | inl c =>
    obtain ⟨d,v,h⟩ := prefix_preimage p bin perm a c
    refine ⟨a,d,v,true,?_⟩
    change Sum.inl (t.includePort a (.inl (prefixEdge p.layout bin perm m a d v).val)) = Sum.inl u
    rw [h]
    exact congrArg Sum.inl hs
  | inr c =>
    obtain ⟨d,v,h⟩ := prefix_preimage p bin perm a c
    refine ⟨a,d,v,false,?_⟩
    change Sum.inl (t.includePort a (.inr (prefixEdge p.layout bin perm m a d v).val)) = Sum.inl u
    rw [h]
    exact congrArg Sum.inl hs

/-- The row number of a physical edge is identical in any two histogram branches. -/
theorem same_histogram_rows {nEdges nSeeds : ℕ} (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q r : Counts e p bin perm)
    (c : EdgeShape e p bin perm) :
    outputRows e p bin perm positive first q old seed c = outputRows e p bin perm positive first r old seed c := rfl

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStaticRowHoles.lean
section

/-! # Reading unused positions in the three old-band rectangles

A public row is occupied exactly when its old cable exists and the band's
selection agrees with the rectangle. The padded presentation places every
other position at its reserved dummy site as a loop of width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m nEdges nSeeds : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

private def withinBand (row : Fin nEdges) (b : Band D) : Fin (nEdges*(2*D+1)) :=
  finProdFinEquiv (row, bandRow D b)

private theorem withinBand_eq {r r' : Fin nEdges} {b b' : Band D}
    (h : (withinBand r b).val = (withinBand r' b').val) : r = r' ∧ b = b' := by
  have hp := finProdFinEquiv.injective (Fin.ext h : withinBand r b = withinBand r' b')
  exact ⟨congrArg Prod.fst hp, (bandRow D).injective (congrArg Prod.snd hp)⟩

/-- Candidate public row for an old band. Kinds zero and one name its two
hooks, and kind two names its retained cable. -/
def bandCandidate (nSeeds : ℕ) (kind : Fin 3) (row : Fin nEdges) (b : Band D) :
    Fin (edgeCapacity e nEdges nSeeds) :=
  ⟨kind.val*(nEdges*(2*D+1)) + (withinBand row b).val, by
    have h := (withinBand row b).isLt
    have hk : kind.val ≤ 2 := by omega
    have hmul := Nat.mul_le_mul_right (nEdges*(2*D+1)) hk
    dsimp only [edgeCapacity]
    omega⟩

/-- The public candidate number uses only the old row, the band number and the fixed stride. -/
theorem bandCandidate_val (kind : Fin 3) (row : Fin nEdges) (b : Band D) :
    (bandCandidate e nSeeds kind row b).val =
      kind.val*(nEdges*(2*D+1)) + ((bandRow D b).val + (2*D+1)*row.val) := rfl

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- The two hook names of every selected old band agree with their public candidates. -/
theorem hook_candidate (c : ↥((partition p.layout bin perm m).selected)) :
    edgeRows e p bin perm old seed (.inl (.inl c)) = bandCandidate e nSeeds 0 (old c.val.1) c.val.2 ∧
    edgeRows e p bin perm old seed (.inl (.inr c)) = bandCandidate e nSeeds 1 (old c.val.1) c.val.2 := by
  constructor <;> apply Fin.ext
  · simp only [bandCandidate, Fin.val_zero, zero_mul, zero_add]
    rfl
  · simp only [bandCandidate, Fin.val_one, one_mul]
    rfl

/-- Every unselected old band is named by its kind-two candidate. -/
theorem retained_candidate
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    edgeRows e p bin perm old seed (.inr (.inl c)) = bandCandidate e nSeeds 2 (old c.val.1) c.val.2 := by
  apply Fin.ext
  rw [retainedRow, bandCandidate_val]
  simp only [bandAddress]
  omega

omit [NeZero D] in
private theorem candidate_inj {k k' : Fin 3} {r r' : Fin nEdges} {b b' : Band D}
    (hc : bandCandidate e nSeeds k r b = bandCandidate e nSeeds k' r' b') :
    k = k' ∧ r = r' ∧ b = b' := by
  have hval := congrArg Fin.val hc
  change k.val*(nEdges*(2*D+1)) + (withinBand r b).val =
    k'.val*(nEdges*(2*D+1)) + (withinBand r' b').val at hval
  have h := (withinBand r b).isLt
  have h' := (withinBand r' b').isLt
  have hk : k = k' := by
    fin_cases k <;> fin_cases k' <;> simp_all <;> omega
  subst k'
  exact ⟨rfl, withinBand_eq (Nat.add_left_cancel hval)⟩

/-- Occupancy of all three static rectangles, including old row names that
have no cable. The selected bands appear only in kinds zero and one. -/
theorem bandCandidate_mem_iff (k : Fin 3) (r : Fin nEdges) (b : Band D) :
    bandCandidate e nSeeds k r b ∈ Set.range (edgeRows e p bin perm old seed) ↔
      ∃ c : p.layout.Edge, old c = r ∧ ((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2) := by
  constructor
  · rintro ⟨(u|u),hu⟩
    · rcases u with c | c
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((hook_candidate e p bin perm old seed c).1.symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_true c.property (by decide)⟩
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((hook_candidate e p bin perm old seed c).2.symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_true c.property (by decide)⟩
    · rcases u with c | ⟨a,c⟩
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((retained_candidate e p bin perm old seed c).symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_false c.property (by decide)⟩
      · have hx := congrArg Fin.val hu
        rw [bankRow] at hx
        change _ = k.val*(nEdges*(2*D+1)) + (withinBand r b).val at hx
        have hr := (withinBand r b).isLt
        have hmul := Nat.mul_le_mul_right (nEdges*(2*D+1)) (show k.val ≤ 2 by omega)
        omega
  · rintro ⟨c,rfl,hc⟩
    fin_cases k
    · let v : ↥((partition p.layout bin perm m).selected) := ⟨(c,b),hc.mpr (by decide)⟩
      exact ⟨.inl (.inl v),(hook_candidate e p bin perm old seed v).1⟩
    · let v : ↥((partition p.layout bin perm m).selected) := ⟨(c,b),hc.mpr (by decide)⟩
      exact ⟨.inl (.inr v),(hook_candidate e p bin perm old seed v).2⟩
    · let v : {z : (layout p.layout bin perm m).Edge // z ∉ (partition p.layout bin perm m).selected} :=
        ⟨(c,b),fun h => (by decide : ¬(2 : Fin 3).val < 2) (hc.mp h)⟩
      exact ⟨.inr (.inl v),retained_candidate e p bin perm old seed v⟩

/-- A missing input cable leaves all three candidate rectangles unoccupied. -/
theorem bandCandidate_missing (k : Fin 3) (r : Fin nEdges) (b : Band D) (hr : r ∉ Set.range old) :
    bandCandidate e nSeeds k r b ∉ Set.range (edgeRows e p bin perm old seed) := by
  intro h
  obtain ⟨c,hc,_⟩ := (bandCandidate_mem_iff e p bin perm old seed k r b).mp h
  exact hr ⟨c,hc⟩

/-- At an occupied old row, a rectangle of the wrong kind stays empty. -/
theorem bandCandidate_wrong_kind (k : Fin 3) (c : p.layout.Edge) (b : Band D)
    (wrong : ¬((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2)) :
    bandCandidate e nSeeds k (old c) b ∉ Set.range (edgeRows e p bin perm old seed) := by
  intro h
  obtain ⟨u,hu,hkind⟩ := (bandCandidate_mem_iff e p bin perm old seed k (old c) b).mp h
  exact wrong (old.injective hu ▸ hkind)

/-- The real padded output gives dummy endpoints and width zero exactly as
required when the old row is missing or its band belongs in another rectangle. -/
theorem bandCandidate_hole (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
    (k : Fin 3) (r : Fin nEdges) (b : Band D)
    (hole : ¬∃ c : p.layout.Edge, old c = r ∧ ((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2)) :
    let N := (output e p bin perm positive first q).layout
    let L := Packing.Names.layout N (outputRows e p bin perm positive first q old seed) dummy
    let i := Packing.Names.rowSlot (bandCandidate e nSeeds k r b)
    L.src i = dummy i ∧ L.dst i = dummy i ∧ L.width i = 0 :=
  Packing.Names.unused_row (output e p bin perm positive first q).layout
    (outputRows e p bin perm positive first q old seed) dummy (bandCandidate e nSeeds k r b)
    (fun h => hole ((bandCandidate_mem_iff e p bin perm old seed k r b).mp h))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSeedDescriptorBank.lean
section

/-!
# Capacity of local bank slices for repeated interval records

A cable name identifies the record. Bit lookups use the bank addresses of
the owning cell. Restricting an existing rectangular port to any selected
interval preserves the cell's address bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

/-- Every copy and lane of a rectangular port lies in the given cell's local bit bank. -/
def FitsBank (capacity copies width : ℕ) (p : Port) : Prop :=
  ∀ copy < copies, ∀ lane < width, p.atBit copy lane < capacity

/-- A single upper-endpoint test suffices for a nonempty repeated, strided port. -/
theorem fitsBank_iff (capacity copies width : ℕ) (p : Port) :
    FitsBank capacity copies width p ↔ copies = 0 ∨ width = 0 ∨
      p.atBit (copies-1) (width-1) < capacity := by
  constructor
  · intro h
    by_cases hc : copies = 0
    · exact Or.inl hc
    by_cases hw : width = 0
    · exact Or.inr (Or.inl hw)
    exact Or.inr (Or.inr (h _ (by omega) _ (by omega)))
  · rintro (rfl | rfl | hend) copy hc lane hl
    · omega
    · omega
    · apply lt_of_le_of_lt _ hend
      unfold Port.atBit
      gcongr <;> omega

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Both sides of the sparse concatenation row stay in their owning cell's bank whenever the
original full cable port and the common terminal-word port fit there. -/
theorem concatRow_fits (binName : A → ℕ) (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (capacity copies : ℕ) (old terminal : Port)
    (ho : FitsBank capacity copies (N.width e.val) old)
    (ht : FitsBank capacity copies (blocks N bin perm m a * m) terminal) :
    let desc := descriptor N bin perm m binName e (some (d,true))
    FitsBank capacity copies desc.span (desc.oldPort old) ∧
      FitsBank capacity copies desc.span (desc.terminalPort terminal) := by
  dsimp only
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor <;> intro copy hc lane hl
  · let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨lane,hl.trans_eq hw.symm⟩
    exact (oldPort_atBit N bin perm m binName e (some (d,true)) old copy k).trans_lt
      (ho copy hc _ (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.isLt)
  · let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨lane,hl.trans_eq hw.symm⟩
    exact (terminalPort_atBit N bin perm m binName positive a d e terminal copy k).trans_lt
      (ht copy hc _ ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).isLt)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenHookStaging.lean
section

/-!
# Staging a cut hook separately at its two physical ends

Each incident cell ties its staging slice to the word of the physical hook.
The old end uses original-cable ordinals; the inserted end uses the common
crossing ordinals. The two records can therefore be evaluated in different
cell banks, with the hook itself carrying their shared cable word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

/-- Tie the appropriate staging slice to the actual cable word at one end of a physical hook. -/
def CutDescriptor.hookRow (d : CutDescriptor) (oldEnd : Bool) (copies : ℕ) (stage wire : Port) : Record :=
  .equal copies d.span (if oldEnd then d.oldPort stage else d.terminalPort stage) wire

/-- Semantic equality tested by a repeated slice-to-wire record in one cell bank. -/
def CutDescriptor.hookEq (d : CutDescriptor) (oldEnd : Bool) (copies : ℕ) (stage wire : Port)
    (bank : ℕ → Bool) : Prop :=
  ∀ copy < copies, ∀ i < d.span,
    bank ((if oldEnd then d.oldPort stage else d.terminalPort stage).atBit copy i) =
      bank (wire.atBit copy i)

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (positive : N.Edge → Bool) (a : A) (d : Fin D)
variable (e : {e : N.Edge // bin e = some (perm d a)})

/-- At the retained site, the sparse local equality record ties exactly the original cable
positions to their corresponding lanes of the hook word. -/
theorem oldHookEq_iff (copies : ℕ) (stage wire : Port) (bank : ℕ → Bool) :
    (descriptor N bin perm m binName e (some (d,true))).hookEq true copies stage wire bank ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (stage.atBit copy (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.val) =
          bank (wire.atBit copy k.val) := by
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) stage copy k)).symm.trans
      (h copy hc k.val (k.isLt.trans_eq hw))
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) stage copy k)).trans (h copy hc k)

/-- At the inserted site, the local equality record uses the exact bundle ordinals of the
same hook. The orientation flag changes which terminal's staging area is supplied. -/
theorem terminalHookEq_iff (copies : ℕ) (stage wire : Port) (bank : ℕ → Bool) :
    (descriptor N bin perm m binName e (some (d,true))).hookEq false copies stage wire bank ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (stage.atBit copy ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val) =
          bank (wire.atBit copy k.val) := by
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    exact (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e stage copy k)).symm.trans
      (h copy hc k.val (k.isLt.trans_eq hw))
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e stage copy k)).trans (h copy hc k)

/-- Across all the interval records of one original cable, there is exactly one possible
staged old word for any given collection of physical band words. Empty bands need no bits. -/
theorem unique_oldStage (old : N.Edge)
    (read : ∀ b : Band D, Fin ((layout N bin perm m).width (old,b)) → Bool) :
    ∃! stage : Fin (N.width old) → Bool, ∀ b (k : Fin ((layout N bin perm m).width (old,b))),
      stage (N.bandOrder (label N bin perm m) old b k).val = read b k := by
  let E := N.bandIndex (label N bin perm m) old
  let get := fun q : Σ b : Band D, Fin ((layout N bin perm m).width (old,b)) => read q.1 q.2
  refine ⟨fun k => get (E.symm k),?_,?_⟩
  · intro b k
    exact congrArg get (E.symm_apply_apply ⟨b,k⟩)
  · intro stage hs
    funext k
    obtain ⟨⟨b,i⟩,rfl⟩ := E.surjective k
    exact (hs b i).trans (congrArg get (E.symm_apply_apply ⟨b,i⟩)).symm

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankHooks.lean
section

/-! # Canonical hook words at a sewn terminal

A physical hook in the sewn layout already carries only the clipped interval.
Its local source index therefore starts at zero. At the gathered terminal the
interval starts at its public ordinal. Both orientation choices use that same
ordinal. The complete set of sparse rows forces every bit of the gathered word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open CellSparse Shortening Shortening.SeedIntervals Crossing
open scoped Classical

/-- Bind an already clipped physical hook to the common terminal word. -/
def directHook (desc : CutDescriptor) (hook gathered : Port) : Record :=
  .equal 1 desc.span hook (desc.terminalPort gathered)

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool) (a : A)

private abbrev Old (d : Fin D) := {e : N.Edge // bin e = some (perm d a)}

private noncomputable abbrev W (d : Fin D) (e : Old N bin perm a d) := (layout N bin perm m).width (e.val,some (d,true))

/-- Every axis interval in the ordered matched bundle has its public old-cable preimage. -/
theorem prefixEdge_onto (d : Fin D) : Function.Surjective (prefixEdge N bin perm m a d) := by
  intro z
  have hbin := (bin_selected N bin perm m z.val).trans (by rw [z.property])
  refine ⟨⟨z.val.val.1,hbin⟩,Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
  have h := (Finset.mem_filter.mp z.val.property).2.1
  rw [z.property] at h
  exact h.symm

variable (s : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))

/-- The physical value on a specific retained source or destination hook. -/
noncomputable def hookBit (d : Fin D) (e : Old N bin perm a d) (source : Bool) (k : Fin (W N bin perm m a d e)) : Bool :=
  let z := (prefixEdge N bin perm m a d e).val
  if source then s (.inl z) k else s (.inr z) k

variable (hooks : ∀ d, Old N bin perm a d → Bool → Port) (terminal : Fin D × Bool → Port)
private theorem hook_interval_iff (d : Fin D) (e : Old N bin perm a d) (source : Bool)
    (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hread : ∀ k, bank ((hooks d e source).atBit 0 k.val) = hookBit N bin perm m a s d e source k) :
    let B := bundle N bin perm m positive a
    let r := endpointRecord N bin perm m binName siteName positive a d e source
    (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid boxes bank ↔
        ∀ k : Fin (W N bin perm m a d e), let i := B.order d ⟨prefixEdge N bin perm m a d e,k⟩
          bank ((terminal (d,r.side)).atBit 0 i.val) = B.gather s (d,r.side) i := by
  intro B r
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  have hslot (k : Fin (W N bin perm m a d e)) :=
    terminalPort_atBit N bin perm m binName positive a d e (terminal (d,r.side)) 0 k
  have hvalue (k : Fin (W N bin perm m a d e)) :=
    endpointRecord_gather N bin perm m binName siteName positive a d e source s k
  constructor
  · intro h k i
    exact (congrArg bank (hslot k)).symm.trans
      ((h 0 (by decide) k.val (k.isLt.trans_eq hw)).symm.trans
        ((hread k).trans (hvalue k).symm))
  · intro h copy hcopy k hk
    have hzero : copy = 0 := by omega
    subst copy
    let i : Fin (W N bin perm m a d e) := ⟨k,hk.trans_eq hw.symm⟩
    exact (hread i).trans ((hvalue i).symm.trans
      ((h i).symm.trans (congrArg bank (hslot i)).symm))


/-- Exactly the clipped rows owned by a specified terminal fix its gathered word;
the other cells' wire assignments can be chosen independently. -/
theorem directHooksOne_iff (t : Fin D × Bool) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hread : ∀ d e src, let r := endpointRecord N bin perm m binName siteName positive a d e src
      (d,r.side) = t → ∀ k, bank ((hooks d e src).atBit 0 k.val) = hookBit N bin perm m a s d e src k) :
    (∀ d e src, let r := endpointRecord N bin perm m binName siteName positive a d e src
      (d,r.side) = t → (directHook r.wire (hooks d e src) (terminal t)).Valid boxes bank) ↔
      ∀ k, bank ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k := by
  let B := bundle N bin perm m positive a
  obtain ⟨d,side⟩ := t
  constructor
  · intro h k
    obtain ⟨⟨z,i⟩,rfl⟩ := (B.order d).surjective k
    obtain ⟨e,rfl⟩ := prefixEdge_onto N bin perm m a d z
    have fromSide (src : Bool) (hs : (endpointRecord N bin perm m binName siteName positive a d e src).side = side) :
        bank ((terminal (d,side)).atBit 0 (B.order d ⟨prefixEdge N bin perm m a d e,i⟩).val) =
          B.gather s (d,side) (B.order d ⟨prefixEdge N bin perm m a d e,i⟩) := by
      have hpair := congrArg (Prod.mk d) hs
      have hi := hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d e src boxes bank
        (hread d e src hpair)
      dsimp only at hi
      rw [hs] at hi
      exact hi.mp (h d e src hpair) i
    by_cases hs : positive e.val = side
    · exact fromSide true hs
    · have hn : (!(positive e.val)) = side := by cases he : positive e.val <;> cases side <;> simp_all
      exact fromSide false hn
  · intro h d' e src r he
    have hi := hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d' e src boxes bank
      (hread d' e src he)
    dsimp only at hi
    change (directHook r.wire (hooks d' e src) (terminal (d',r.side))).Valid boxes bank ↔ _ at hi
    rw [he] at hi
    exact hi.mpr (fun _ => h _)

/-- In the assignment bank of each terminal's owning cell, the clipped-hook rows
recover the concatenated word at every public ordinal and both orientations. -/
theorem directHooksAt_iff
    (boxesAt : Fin D × Bool → List (List Factor)) (bankAt : Fin D × Bool → ℕ → Bool)
    (hread : ∀ d e source k, let r := endpointRecord N bin perm m binName siteName positive a d e source
      bankAt (d,r.side) ((hooks d e source).atBit 0 k.val) =
      hookBit N bin perm m a s d e source k) :
    (∀ d e source,
      let r := endpointRecord N bin perm m binName siteName positive a d e source
      (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid (boxesAt (d,r.side)) (bankAt (d,r.side))) ↔
      ∀ t k, bankAt t ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k := by
  let B := bundle N bin perm m positive a
  have one (d : Fin D) (e : Old N bin perm a d) (source : Bool) :=
    let r := endpointRecord N bin perm m binName siteName positive a d e source
    hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d e source
      (boxesAt (d,r.side)) (bankAt (d,r.side)) (fun k => hread d e source k)
  constructor
  · intro h ⟨d,side⟩ k
    obtain ⟨⟨z,t⟩,rfl⟩ := (B.order d).surjective k
    obtain ⟨e,rfl⟩ := prefixEdge_onto N bin perm m a d z
    by_cases hs : positive e.val = side
    · exact hs ▸ (one d e true).mp (h d e true) t
    · have hn : (!(positive e.val)) = side := by
        cases he : positive e.val <;> cases side <;> simp_all
      exact hn ▸ (one d e false).mp (h d e false) t
  · intro h d e source
    exact (one d e source).mpr (fun _ => h _ _)

variable (boxes : List (List Factor)) (bank : ℕ → Bool)

/-- All the physical clipped-hook rows are valid exactly when the bank's gathered
terminal words agree with the bundle's true concatenation, at every public ordinal. -/
theorem directHooks_iff
    (hread : ∀ d e source k, bank ((hooks d e source).atBit 0 k.val) =
      hookBit N bin perm m a s d e source k) :
    (∀ d e source,
      let r := endpointRecord N bin perm m binName siteName positive a d e source
      (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid boxes bank) ↔
      ∀ t k, bank ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k :=
  directHooksAt_iff N bin perm m binName siteName positive a s hooks terminal (fun _ => boxes) (fun _ => bank) hread

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCellCapacity.lean
section

/-! # Compact bank size is charged to the actual incident records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

private theorem filter_sum {A : Type*} [Fintype A] (p : A → Prop) (f : A → ℕ) :
    (∑ t : {t // p t}, f t.val) = ∑ t, if p t then f t else 0 := by
  rw [← sum_filter, sum_subtype (p := p) _ (fun _ => by simp) f]

/-- Summing both endpoint widths counts every internal wire twice and every crossing
endpoint once. All attached port widths occur once. -/
theorem incidence_width :
    guessedSize N cell c + suppliedSize N cell c + guessedSize N cell c =
    testedWidth N.width (fun e => cell (N.src e) = c) +
    testedWidth N.width (fun e => cell (N.dst e) = c) +
    testedWidth bits (fun p => cell (N.attach p) = c) := by
  have inside : guessedSize N cell c = ∑ e : N.Edge,
      if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0 := by
    unfold guessedSize
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro e he
      simp only [Set.mem_range,Subtype.exists,exists_prop,exists_eq_right] at he
      simp [he]
    · intro e
      simp [e.property]
  have crossing : (∑ e : Boundary N cell c, N.width e.val.val) = ∑ e : N.Edge,
      if cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c) then N.width e else 0 := by
    apply Fintype.sum_of_injective (fun e : Boundary N cell c => e.val.val) (Subtype.val_injective.comp Subtype.val_injective)
    · intro e he
      have hn : ¬(cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c)) :=
        fun h => he ⟨⟨⟨e,h.1⟩,h.2⟩,rfl⟩
      simp [hn]
    · intro e
      simp [e.val.property,e.property]
  unfold suppliedSize testedWidth
  simp only [inside,Fintype.sum_sum_type,suppliedWidth,Sum.elim_inl,Sum.elim_inr]
  have portEq := filter_sum (fun p => cell (N.attach p) = c) bits
  rw [crossing,portEq]
  have point (e : N.Edge) :
      (if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0) +
      (if cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c) then N.width e else 0) +
      (if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0) =
      (if cell (N.src e) = c then N.width e else 0) + (if cell (N.dst e) = c then N.width e else 0) := by
    by_cases hs : cell (N.src e) = c <;> by_cases hd : cell (N.dst e) = c <;>
      by_cases he : cell (N.src e) = cell (N.dst e) <;> simp_all
  have heq := congrArg (fun f : N.Edge → ℕ => ∑ e, f e) (funext point)
  simp only [sum_add_distrib] at heq
  omega

private theorem mono {A : Type*} [Fintype A] (f : A → ℕ) (p : A → Prop) :
    testedWidth f p ≤ testedWidth (fun x => recordCost true (f x)) p := by
  unfold testedWidth
  apply sum_le_sum
  intro x _
  by_cases h : p x <;> simp [h,recordCost]


/-- All canonical wire and supplied bits fit in the paper's local expanded record count. -/
theorem wireCapacity_le (prior payload : N.Site → ℕ) :
    guessedSize N cell c + suppliedSize N cell c ≤
      localRecords N true prior payload (fun v => cell v = c) := by
  have hs := mono N.width (fun e => cell (N.src e) = c)
  have hd := mono N.width (fun e => cell (N.dst e) = c)
  have hp := mono bits (fun p => cell (N.attach p) = c)
  have he := incidence_width N cell c
  unfold localRecords
  dsimp only
  omega

omit [Fintype P] in
/-- Site staging uses exactly the sum of the required widths on the owning cell. -/
theorem siteSize_eq (aux : N.Site → ℕ) : siteSize N cell c aux = testedWidth aux (fun v => cell v = c) :=
  filter_sum _ _

end Packing.CellAddresses

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

/-- The sum of per-site staging costs in a cell is controlled by the sum of
the original physical charges in that cell. -/
theorem stagedCapacity_le (aux prior payload : N.Site → ℕ) (K : ℕ)
    (stage : ∀ v, aux v ≤ K*localRecords N true prior payload (fun u => u = v)) :
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c ≤
      (K+1)*localRecords N true prior payload (fun v => cell v = c) := by
  let sites := univ.filter (fun v : N.Site => cell v = c)
  have cost := localRecords_near N true prior payload id sites
  have same : (fun u : N.Site => id u ∈ sites) = (fun u => cell u = c) := by
    funext u; apply propext; simp [sites]
  rw [same] at cost
  simp only [id_eq] at cost
  have ha : siteSize N cell c aux = ∑ v ∈ sites, aux v := by
    rw [siteSize_eq,testedWidth,←sum_filter]
  have hb := sum_le_sum (s := sites) (fun v _ => stage v)
  rw [← mul_sum,← cost,← ha] at hb
  have hw := wireCapacity_le N cell c prior payload
  rw [Nat.add_mul,one_mul]
  omega

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankIncidenceCharges.lean
section

/-! # Pointwise and regional charges for local wire gathering

A site can gather each selected incident cable once, including a self-loop,
and each attached external port once. These counts and widths fit in the
network's own local endpoint records. Singleton bounds can be summed for any
tested region of the same network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Finset
open scoped Classical
open OAI.Computability.BorderVNP.Packing.CellAddresses (filter_sum)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- Rows to tie selected incident cables and the site's external ports.
A cable meeting the site at both ends contributes one row. -/
noncomputable def tieRows (keep : N.Edge → Prop) (v : N.Site) : ℕ :=
  Fintype.card {c : N.Edge // keep c ∧ (N.src c = v ∨ N.dst c = v)} +
  Fintype.card {t : P // N.attach t = v}

/-- Unique incident cables and ports with bounded weights fit in the physical
site's charge. The two endpoints of a self-loop are available in that charge. -/
theorem local_incidence_le (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site)
    (keep : N.Edge → Prop) (cw : N.Edge → ℕ) (pw : P → ℕ)
    (hc : ∀ c, cw c ≤ recordCost ex (N.width c)) (hp : ∀ t, pw t ≤ recordCost ex (bits t)) :
    (∑ c : {c : N.Edge // keep c ∧ (N.src c = v ∨ N.dst c = v)}, cw c.val) +
      (∑ t : {t : P // N.attach t = v}, pw t.val) ≤
      localRecords N ex prior payload (fun u => u = v) := by
  have heq := filter_sum (fun c : N.Edge => keep c ∧ (N.src c = v ∨ N.dst c = v)) cw
  have hpq := filter_sum (fun t : P => N.attach t = v) pw
  have same {I : Type} (a b : Fintype I) (f : I → ℕ) :
      (∑ i ∈ @univ I a, f i) = ∑ i ∈ @univ I b, f i :=
    congrArg (fun t : Fintype I => ∑ i ∈ @univ I t, f i) (Subsingleton.elim a b)
  refine le_trans ((Nat.add_le_add ((same _ _ (fun c : {c : N.Edge // keep c ∧
      (N.src c = v ∨ N.dst c = v)} => cw c.val)).trans heq).le
      hpq.le)) ?_
  unfold localRecords testedWidth
  have he := sum_le_sum (s := (univ : Finset N.Edge)) (f := fun c =>
      if keep c ∧ (N.src c = v ∨ N.dst c = v) then cw c else 0)
    (g := fun c => (if N.src c = v then recordCost ex (N.width c) else 0) +
      (if N.dst c = v then recordCost ex (N.width c) else 0)) (fun c _ => by
      by_cases h : keep c <;> by_cases hs : N.src c = v <;> by_cases hd : N.dst c = v <;>
        simp [h,hs,hd] <;> have := hc c <;> omega)
  have hports := sum_le_sum (s := (univ : Finset P)) (f := fun t => if N.attach t = v then pw t else 0)
    (g := fun t => if N.attach t = v then recordCost ex (bits t) else 0) (fun t _ => by
      by_cases h : N.attach t = v <;> simp [h,hp t])
  rw [sum_add_distrib] at he
  have middle := Nat.add_le_add he hports
  refine le_trans ?_ ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _))
  convert! middle using 1
  congr! 3

/-- The sparse tie list fits in the public or expanded count of the owning site. -/
theorem tieRows_le (ex : Bool) (prior payload : N.Site → ℕ) (keep : N.Edge → Prop) (v : N.Site) :
    tieRows N keep v ≤ localRecords N ex prior payload (fun u => u = v) := by
  have h := local_incidence_le N ex prior payload v keep (fun _ => 1) (fun _ => 1)
    (fun c => Nat.le_add_right 1 _) (fun t => Nat.le_add_right 1 _)
  simpa [tieRows] using h

/-- Every singleton of an actual network includes its own mandatory box record. -/
theorem one_le_siteRecords (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    1 ≤ localRecords N ex prior payload (fun u => u = v) := by
  simp [localRecords,testedWidth,boxCost,recordCost]
  omega

/-- Changing only the history and payload at the sites adds exactly the
corresponding local box charge. The incident records coincide pointwise. -/
theorem exchange_site_records (ex : Bool) (prior payload newPrior newPayload : N.Site → ℕ) (v : N.Site) :
    localRecords N ex newPrior newPayload (fun u => u = v) + boxCost ex (prior v) (payload v) =
      localRecords N ex prior payload (fun u => u = v) + boxCost ex (newPrior v) (newPayload v) := by
  simp [localRecords,testedWidth]
  omega

/-- Regional local records inherit any common multiplicative singleton bound. -/
theorem localRecords_of_singletons (ex : Bool) (prior payload newPrior newPayload : N.Site → ℕ)
    (C : ℕ) (h : ∀ v, localRecords N ex newPrior newPayload (fun u => u = v) ≤
      C * localRecords N ex prior payload (fun u => u = v)) (test : N.Site → Prop) :
    localRecords N ex newPrior newPayload test ≤ C * localRecords N ex prior payload test := by
  let near := univ.filter test
  have he : test = fun u => id u ∈ near := by funext u; apply propext; simp [near]
  rw [he,localRecords_near N ex newPrior newPayload id near,localRecords_near N ex prior payload id near,
    mul_sum]
  exact sum_le_sum (fun v _ => h v)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingCellBoxStaging.lean
section

/-!
# Sparse copies of a local row into a fixed-stride bank

The incident cable lanes of a site can have different copy strides. A
single sparse equality record per fixed one-copy lane gathers them into
rows of a common stride. All temporary bits are forced, so staging neither
changes the path multiplicity nor replicates a box description per copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse

/-- The location of one lane in each consecutive staged row. -/
def stagePort {d : ℕ} (base : ℕ) (k : Fin d) : Port := ⟨base + k.val, d, 1⟩

/-- Copy the lane into every occurrence with one strided equality record. -/
def stageRecords {d : ℕ} (copies base : ℕ) (src : Fin d → Port) : List Record :=
  List.ofFn fun k => .equal copies 1 (src k) (stagePort base k)

/-- The public record count is the fixed one-copy lane count. -/
theorem stageRecords_length {d : ℕ} (copies base : ℕ) (src : Fin d → Port) :
    (stageRecords copies base src).length = d := by simp [stageRecords]

private theorem stagePort_addr {d : ℕ} (base i : ℕ) (k : Fin d) :
    (stagePort base k).atBit i 0 = base + (i*d+k.val) := by
  change base + k.val + i*d + 0*1 = _
  omega

/-- Checking the actual sparse equality records is precisely the assertion
that every staged bit equals its source. -/
theorem stageRecords_valid_iff {d copies : ℕ} (base : ℕ) (src : Fin d → Port)
    (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ stageRecords copies base src, r.Valid boxes bank) ↔
      ∀ (i : Fin copies) (k : Fin d), bank (base + (i.val*d+k.val)) = bank ((src k).atBit i.val 0) := by
  constructor
  · intro h i k
    have hv := h (.equal copies 1 (src k) (stagePort base k)) (List.mem_ofFn.mpr ⟨k,rfl⟩)
    simpa only [stagePort_addr] using (hv i.val i.isLt 0 (by decide)).symm
  · intro h r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    intro i hi l hl
    have hzero : l = 0 := by omega
    subst l
    simpa only [stagePort_addr] using (h ⟨i,hi⟩ k).symm

/-- Adjoin the unique canonical row-major staging bank after the old cell storage. -/
def stageBank {d copies : ℕ} (old : ℕ → Bool) (base : ℕ) (src : Fin d → Port) (t : ℕ) : Bool :=
  if t < base then old t else
    packedBank (copies := copies) (fun i k => old ((src k).atBit i.val 0)) (t-base)

/-- The appended bank respects every strided lane equality and preserves the old prefix. -/
theorem stageBank_valid {d copies : ℕ} (old : ℕ → Bool) (base : ℕ) (src : Fin d → Port)
    (hsrc : ∀ (i : Fin copies) (k : Fin d), (src k).atBit i.val 0 < base)
    (boxes : List (List Factor)) :
    (∀ t < base, stageBank (copies := copies) old base src t = old t) ∧
    ∀ r ∈ stageRecords copies base src, r.Valid boxes (stageBank (copies := copies) old base src) := by
  refine ⟨fun t ht => by simp [stageBank, ht], (stageRecords_valid_iff ..).mpr ?_⟩
  intro i k
  simp [stageBank, hsrc i k, packedBank_read]

/-- The new assignment is uniquely determined throughout the allocated
prefix and all `copies * d` appended bits. -/
theorem stageBank_unique {d copies : ℕ} (old bank : ℕ → Bool) (base : ℕ) (src : Fin d → Port)
    (hsrc : ∀ (i : Fin copies) (k : Fin d), (src k).atBit i.val 0 < base)
    (hold : ∀ t < base, bank t = old t) (boxes : List (List Factor))
    (hvalid : ∀ r ∈ stageRecords copies base src, r.Valid boxes bank) :
    ∀ t < base + copies*d, bank t = stageBank (copies := copies) old base src t := by
  intro t ht
  by_cases h : t < base
  · simp [stageBank, h, hold t h]
  · let u : Fin (copies*d) := ⟨t-base, by omega⟩
    obtain ⟨⟨i,k⟩, hik⟩ := finProdFinEquiv.surjective u
    have hi : i.val*d+k.val = t-base := by
      simpa [u, Nat.add_comm, Nat.mul_comm] using congrArg Fin.val hik
    have he : t = base + (i.val*d+k.val) := by omega
    have hv := (stageRecords_valid_iff base src boxes bank).mp hvalid i k
    rw [he, hv, hold _ (hsrc i k)]
    simp [stageBank, packedBank_read]

end Crossing.CellBox

end BorderVNP
end Computability
end OAI

end
