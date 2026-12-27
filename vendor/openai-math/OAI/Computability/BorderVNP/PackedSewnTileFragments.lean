-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedInheritedWorkSave
import OAI.Computability.BorderVNP.ShortenDenseFitted
import OAI.Computability.BorderVNP.ShortenPublicDenseOperands
import OAI.Computability.BorderVNP.PackedSubdivisionGateRows
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.FiniteCellEvaluation
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.PackedGridPadding
import OAI.Computability.BorderVNP.PackedBottomGridRowSize
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection

-- OAI/Computability/BorderVNP/PackedInheritedHookLive.lean
section

/-! # Immutable terminal hook compilation on the actual saved dense pack

The shared public cut frame is fixed before its incoming layout is known.
Its span and ordinal words are those of the stored cable after reindexing
the physical layout by stable sparse cable number. These are precisely the
intervals used by the combining step and its terminal-site verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

/-- The actual allocator's three public fields on every represented old input. -/
def ComputesCuts : Prop :=
  ∀ {P : Type} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option S) (slot : N.Edge ↪ Fin old)
    (x : σ → Bool), PublicPopulation.Represents pop N bin slot binCode x →
      (∀ a, count N bin a < 2^w) → (∀ z, value (x ∘ pop.width (slot z)) = N.width z) →
      ∀ z b field, value (fun j => cut.eval x ((slot z,b),field,j)) =
        field.read (CutCircuit.liveDescriptor N slot bin perm m (fun a => (binCode a).val) z b)

/-- Existence and true gate budget of the one shared population, pool, and clipping pass.
The saved layout, charges, and all future profile branches follow this choice. -/
theorem exists_shared_cut (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C exp : ℕ, ∀ (old binBits w : ℕ) {S : Type} {σ : Type*} [Fintype S] [Fintype σ]
      (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
      (perm : Fin D → Equiv.Perm S), ∃ cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w),
        cut.size ≤ (PublicPopulation.offsets pop).size +
          PoolCircuit.scatterCost (Fintype.card S) old D C exp binBits w +
          old*Fintype.card (Band D)*(48*w) + 1 + old*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ComputesCuts (m := m) pop binCode perm cut :=
  CutCircuit.live_cut_frames D m hm

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

private noncomputable abbrev dense := densePack p slot
private noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev priorID := CutCircuit.denseRows p.layout slot
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense p slot) (which p slot bin) perm)
private noncomputable abbrev G := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G perm e p slot bin positive first q).Site → ℕ)

local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => G perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- The chosen old live cable in the physically reordered bin, preserving its true slot. -/
noncomputable def savedCable (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) :
    {u : (p₀).layout.Edge // b₀ u = some (perm i a)} :=
  ⟨Names.denseSlot p.layout slot z.val,by simpa [which,CutCircuit.denseBin] using z.property⟩

/-- Exact nine-word physical output and owner of every eligible saved hook, using the
actual live population/interval frame and both directions of the original cable. -/
theorem native_saved (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (rep : Represents G₀ cell aux sID eID portID F x) (room : ∀ v,incoming G₀ v < 2^w)
    (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool) (hone : 1 < 2^w) :
    let z' := savedCable perm p slot bin a i z
    let edge := seedHook e p₀ b₀ perm a i z' src
    let j := blocks (p₀).layout b₀ perm m a
    let r : Row old D := (slot z.val,i,src)
    value (fun k => counts.eval x (a,none,k)) = j →
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j +
        incoming G₀ ((G₀).dst edge) + count (p₀).layout b₀ (perm i a) < 2^w →
      value (fun k => (native e seed F counts cut occupied).eval x (r,.inr (.inl k))) = (F.sites (sID ((G₀).dst edge))).val ∧
        ∀ j : Fin 9, value (fun k => (native e seed F counts cut occupied).eval x (r,.inr (.inr (j,k)))) =
          (Packet.record (terminalHook e p₀ b₀ perm or₀ first q a id (workAt e p₀ b₀ perm or₀ first q)
            sID eID portID (fun a => (binCode a).val) i z' src))[j.val]?.getD 0 := by
  intro z' edge j r hcount fit
  have hslot : old₀ z'.val = slot z.val := by
    change slot ((Names.denseSlot p.layout slot).symm ((Names.denseSlot p.layout slot) z.val)) = _
    rw [Equiv.symm_apply_apply]
  have hf (col : CutCircuit.Result) : value (fun j => cut.eval x ((old₀ z'.val,some (i,true)),col,j)) =
      col.read (descriptor (p₀).layout b₀ perm m (fun a => (binCode a).val) z' (some (i,true))) := by
    rw [hslot]
    exact (hc p.layout bin slot x hpop htotal hwidth z.val (some (i,true)) col).trans
      (congrArg col.read (CutCircuit.live_charged p.layout slot bin perm m (fun a => (binCode a).val)
        z.val (perm i a) z.property (some (i,true))))
  have hz := native_live e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux rep room
    (fun a => (binCode a).val) a i z' src hcount hf hone fit
  have hr : (old₀ z'.val,i,src) = r := Prod.ext hslot rfl
  exact hr ▸ hz

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenOperands.lean
section

/-! # Clipped intervals and histogram counts of the selected physical operand frame

The old population and pointer pins are aliases of one measured source
table. A common input frame can carry that table, the actual histogram
guess, the saved directory and prior frozen rows. The two real arithmetic
passes require only the table's published pins and the guess coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicDenseReceipt Shortening.SeedIntervals
open DirectoryCircuit PackedHistoryCircuit.Normalized ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m M w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D M w)
variable (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ)

/-- The two compiled outputs on the shared native register assignment. -/
structure OperandPass where
  /-- Span, start and ordinal of each physical clipped cable band. -/
  cut : Frame σ ((Fin M × Band D) × CutCircuit.Result × Fin w)
  /-- The computed number of matched blocks and each guessed histogram count. -/
  counts : Frame σ (A × Option (Fin e.count) × Fin w)
  /-- This very clipping pass satisfies the shared terminal-hook contract. -/
  clips : InheritedHook.ComputesCuts (m := m) (mapPins selectPin O.pop) O.code O.perm cut
  /-- Count words read the measured bin and its assigned guessed input. -/
  histogram : ∀ {P : Type} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
    (slot : N.Edge ↪ Fin M) (x : σ → Bool), PublicPopulation.Represents (mapPins selectPin O.pop) N bin slot O.code x →
    (∀ a, count N bin a < 2^w) →
    (∀ a, value (fun j => counts.eval x (a,none,j)) = blocks N bin O.perm m a) ∧
      ∀ a u j, counts.eval x (a,some u,j) = x (guess a u j)

/-- Both true circuits have one common coefficient and degree fixed before the seed alphabet,
sparse row count, input pins and address width. The number of public sites does not enter
either of these source scans. -/
theorem exists_operandPass (hm : 0 < m) :
    ∃ G p : ℕ, ∀ {M w : ℕ} {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ]
      (O : Operands I A D M w) (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      ∃ run : OperandPass e O selectPin guess, ∀ L,
        1≤L → Nat.clog 2 (Fintype.card A+M)+O.keyBits+w+1 ≤ L → w+Nat.clog 2 (e.count+1)+1 ≤ L →
        run.cut.size+run.counts.size ≤ (M+Fintype.card A+1)*G*L^p := by
  obtain ⟨C,j,cuts⟩ := InheritedHook.exists_shared_cut D m hm
  obtain ⟨F,k,counts⟩ := histogram_frames e hm
  obtain ⟨G,p,budget⟩ := round_cost_polylog e C j F k 0 0
  refine ⟨G,p,?_⟩
  intro M w I A σ _ _ _ O selectPin guess
  let pop := mapPins selectPin O.pop
  obtain ⟨cut,cutSize,correct⟩ := cuts M O.keyBits w pop O.code O.perm
  obtain ⟨hc,countSize,read⟩ := counts M O.keyBits w pop O.code O.perm guess
  let result : OperandPass e O selectPin guess := ⟨cut,hc,correct,fun N bin slot x represented room => by
    obtain ⟨blocks',digits⟩ := read N bin slot x represented room
    exact ⟨fun a => by simpa only [blocks,CutCircuit.dense_count] using blocks' a,digits⟩⟩
  refine ⟨result,?_⟩
  intro L hL hkey hword
  have h := budget M 0 O.keyBits w 0 L pop O.code hL (by omega) hkey hword
  simp only [Nat.zero_add] at h
  apply le_trans _ h
  change cut.size + hc.size ≤ _
  unfold roundSourceCost
  omega

/-- The fixed coefficient of the two physical source scans. -/
noncomputable def passCoefficient (hm : 0 < m) := (exists_operandPass e hm).choose

/-- The fixed logarithmic degree of the two physical source scans. -/
noncomputable def passDegree (hm : 0 < m) := (exists_operandPass e hm).choose_spec.choose

/-- The actual clipping and histogram circuits selected once for these source and guess pins. -/
noncomputable def selectedPass (hm : 0 < m) : OperandPass e O selectPin guess :=
  ((exists_operandPass e hm).choose_spec.choose_spec O selectPin guess).choose

/-- Uniform size bound of the same two circuits returned by `selectedPass`. -/
theorem selectedPass_size (hm : 0 < m) {L : ℕ} (positive : 1≤L)
    (keys : Nat.clog 2 (Fintype.card A+M)+O.keyBits+w+1 ≤ L)
    (terms : w+Nat.clog 2 (e.count+1)+1 ≤ L) :
    (selectedPass e O selectPin guess hm).cut.size+(selectedPass e O selectPin guess hm).counts.size ≤
      (M+Fintype.card A+1)*passCoefficient e hm*L^(passDegree e hm) :=
  ((exists_operandPass e hm).choose_spec.choose_spec O selectPin guess).choose_spec L positive keys terms

variable {D' lev prior copies sites rows seeds w' : ℕ} [NeZero D']
variable {e' : PaidIdentity K D' m} {B Input Shared : Type} [Fintype B] [Fintype Input] [Fintype Shared]
variable {P : Type} {bits : P → ℕ} {child : Fin copies → PlacedPack D' P bits K (Cube D') prior}
variable {op : Operands Input ((Cube D' → Deck (lev+1)) × B) D' rows w'}
variable {pins : op.Pin → Shared} {histogramPins : ((Cube D' → Deck (lev+1)) × B) → Fin e'.count → Fin w' → Shared}
variable (run : OperandPass e' op pins histogramPins) (s : Stage m B lev child)
variable (old : (raw child).layout.Site ↪ Fin sites) (slot : (raw child).layout.Edge ↪ Fin rows)
variable (seed : ((Cube D' → Deck (lev+1)) × B) ≃ Fin seeds) (y : Input → Bool) (x : Shared → Bool)
variable (selected : op.OnStage e' s old slot seed y) (assigned : x ∘ pins = op.frame.eval y)

omit [NeZero D] in
include selected assigned in
/-- On the concrete selected stage, every cut row is the same span and ordinal
used by its original stable cable table. This includes all frozen cable widths. -/
theorem OperandPass.selected_cut (z : (raw child).layout.Edge) (b : Band D') (field : CutCircuit.Result) :
    value (fun j => run.cut.eval x ((slot z,b),field,j)) =
      field.read (CutCircuit.liveDescriptor (raw child).layout slot s.bin s.perm m (fun a => (op.code a).val) z b) := by
  obtain ⟨perm,_,ready⟩ := selected
  have lifted := ready_map e' pins op.pop op.col op.code seed (raw child) s.bin s.positive old slot _ x
    (assigned ▸ ready)
  have μ : 1 ≤ widthMultiplier e' := by unfold widthMultiplier; omega
  rw [perm]
  exact run.clips _ _ _ x lifted.population
    (fun a => (Nat.le_mul_of_pos_left _ μ).trans_lt (lifted.room a)) lifted.widths z b field

omit [NeZero D] in
include selected assigned in
/-- The selected histogram reads the true matched block total on this same
stage, alongside the unchanged source guess digits. -/
theorem OperandPass.selected_counts :
    (∀ a, value (fun j => run.counts.eval x (a,none,j)) = s.matched a) ∧
      ∀ a u j, run.counts.eval x (a,some u,j) = x (histogramPins a u j) := by
  obtain ⟨perm,_,ready⟩ := selected
  have lifted := ready_map e' pins op.pop op.col op.code seed (raw child) s.bin s.positive old slot _ x
    (assigned ▸ ready)
  have μ : 1 ≤ widthMultiplier e' := by unfold widthMultiplier; omega
  obtain ⟨hc,hh⟩ := run.histogram (raw child).layout s.bin slot x lifted.population
    (fun a => (Nat.le_mul_of_pos_left _ μ).trans_lt (lifted.room a))
  exact ⟨fun a => by simpa only [Stage.matched_eq,perm] using hc a,hh⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenLayerSaved.lean
section

/-! # Immutable interval tape on the represented dense saved layout

The physical endpoint table comes from the old sparse names. The single shared cut pass
furnishes the clipped operands on those same names for charged and uncharged cables.
The actual successor tile load bounds all old and new local incidences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing Shortening DirectoryCircuit CellAddressCircuit ParseBatchSort
open scoped Classical

variable {D s n np C d k w : ℕ} {P : Type*} {bits : P → ℕ} {R σ : Type*} [Fintype σ]
variable (p : Pack D P bits R) (F : Fields s n np C d k w σ)
variable (sites : p.layout.Site ↪ Fin s) (slot : p.layout.Edge ↪ Fin n) (ports : P ↪ Fin np)

omit [Fintype σ] in
/-- Stable sorting of the real cables preserves the endpoint table, all external ports,
and the zero-width conditions for holes in both physical row rectangles. -/
theorem EndpointData.dense {x : σ → Bool} (h : EndpointData p.layout F sites slot ports x) :
    EndpointData (densePack p slot).layout F sites (CutCircuit.denseRows p.layout slot) ports x := by
  have name (z) : CutCircuit.denseRows p.layout slot (Names.denseSlot p.layout slot z) = slot z := by
    simp [CutCircuit.denseRows]
  constructor
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hv : (densePack p slot).layout.src (Names.denseSlot p.layout slot z) = p.layout.src z :=
      Names.src_slot p.layout _ _ z
    exact (congrArg (fun r => value (x ∘ F.ptr (.inl (.inl r)))) (name z)).trans
      ((h.src z).trans (congrArg (fun v => (F.sites (sites v)).val) hv.symm))
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hv : (densePack p slot).layout.dst (Names.denseSlot p.layout slot z) = p.layout.dst z :=
      Names.dst_slot p.layout _ _ z
    exact (congrArg (fun r => value (x ∘ F.ptr (.inl (.inr r)))) (name z)).trans
      ((h.dst z).trans (congrArg (fun v => (F.sites (sites v)).val) hv.symm))
  · exact h.attach
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    exact (congrArg (fun r => value (x ∘ F.edgeWidth r)) (name z)).trans
      ((h.edge z).trans (dense_width p.layout slot z).symm)
  · exact h.port
  · intro i absent
    apply h.edgeHole i
    rintro ⟨z,rfl⟩
    exact absent ⟨Names.denseSlot p.layout slot z,name z⟩
  · exact h.portHole

end Packing.Inherited.Views

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening DirectoryCircuit Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w binBits : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) {σ : Type*} [Fintype σ]
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ) (successor : Fin (edgeCapacity e old seeds) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A]
variable (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
local notation3 "dense" => densePack p slot
local notation3 "labels" => CutCircuit.denseBin p.layout slot bin
local notation3 "oldID" => CutCircuit.denseRows p.layout slot
local notation3 "orient" => positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm)
variable (siteID : p.layout.Site ↪ Fin s) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
local notation3 "G" => (output e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q).layout
local notation3 "nextID" => outputRows e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q (CutCircuit.denseRows p.layout slot) seed
local notation3 "nextSite" => siteRows e (densePack p slot) siteID seed
variable (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ)
local notation3 "hist" => nextPrior e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q prior
local notation3 "pay" => nextPayload e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q payload

/-- The shared physical cut pass and the genuine successor tile cap supply all operands and
field-size bounds of the frozen layer on the dense save. No additional cut or address
values need to be provided at the time the nine-word emitter is chosen. -/
theorem saved_inputs (pop : PublicPopulation.Pins (Fin old) σ binBits w) (code : A ↪ Fin (2^binBits))
    (hc : InheritedHook.ComputesCuts (m := m) pop code perm cut) (name : A → ℕ) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot code x)
    (htotal : ∀ a, count p.layout bin a < 2^w) (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (previous : Views.EndpointData p.layout oldF siteID slot portID x)
    (current : Views.EndpointData G newF nextSite nextID portID x)
    (hw : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
    (he : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
    (mask : ∀ i, x (successor i) = true ↔ i ∈ Set.range nextID)
    (hin : ∀ v, (states v).incoming = incoming p.layout v)
    (hwcap : ∀ v, (states v).work ≤ payload v)
    {T : Type*} (tile : (G).Site → T)
    (cap : ∀ t, localRecords G true hist pay (fun v => tile v = t) < 2^w) :
    Layer.RealInputs e oldF newF cut work extent successor dense labels perm name orient first q
      siteID oldID portID seed states prior payload x := by
  have hd (v : p.layout.Site) : (states v).incoming = incoming (dense).layout v :=
    (hin v).trans (dense_incoming p.layout slot v).symm
  refine ⟨previous.dense _ _ _ _ _,current,?_,?_,hw,he,?_,mask,hd,hwcap,?_⟩
  · intro v
    have h := (retained_extent_le e dense labels perm orient first q v (states v) prior payload (hd v)
      (hwcap v) (fun u => tile u = tile (.inl v)) rfl).trans_lt (cap (tile (.inl v)))
    change max 1 ((states v).work + (states v).incoming + _) < _ at h
    exact (hd v).symm.le.trans_lt (by omega)
  · intro v
    exact (Nat.le_add_left _ _).trans_lt ((payload_incoming_le G hist pay v
      (fun u => tile u = tile v) rfl).trans_lt (cap (tile v)))
  · intro a b r
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hr := (hc p.layout bin slot x hpop htotal hwidth z b r).trans
      (Layer.live_prior (m := m) p slot bin perm (fun a => (code a).val) name z b r)
    have row : oldID (Names.denseSlot p.layout slot z) = slot z := by simp [CutCircuit.denseRows]
    exact (congrArg (fun i => value fun j => cut.eval x ((i,b),r,j)) row).trans hr
  · intro v
    exact ⟨fun u => tile u = tile (.inl v),rfl,cap (tile (.inl v))⟩

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenScheduledRange.lean
section

/-! # Address and sorting widths of the immutable writer on selected geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Cover Cover.AddressCircuit Epoch Crossing Shortening Shortening.StaticRows Shortening.PublicDenseReceipt
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule PublicCapacity TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Fixed address-width multiplier for interval, histogram, and site-local writer passes. -/
noncomputable def writerWidth :=
  140 + Nat.clog 2 (bins S) + 90*Fintype.card (Cube D)*66 + Nat.clog 2 (e.count+1)

/-- The immutable writer's lookup keys, cut and count pass widths, and actual
successor rectangle sorting width all fit the same fixed multiple of the public word. -/
theorem writer_ranges {r n start t : ℕ} {i : Fin S.rounds} {den cut : ℕ}
    (ready : Ranges S r n start t i den cut) (hn : 1≤n) (hr : 1≤r) :
    let lev := stageLevel S start t (i.val+1)
    let M := S.fanIn*(before S start t i).edges
    let A := seedCount S start t i
    let w := 60*logWidth r n
    let L := writerWidth S*logWidth r n
    let next := before S start t (i.val+1)
    1≤L ∧ w≤L ∧ Nat.clog 2 (A+M)+operandBits D (S.source.pattern i).bins.Bin lev+w+1 ≤ L ∧
      w+Nat.clog 2 (e.count+1)+1 ≤ L ∧ Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ L := by
  intro lev M A w L next
  let l := logWidth r n
  have hl : 1≤l := by
    rw [show l=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  let T := 2^w
  obtain ⟨_,_,_,_,rows,seeds,sites,edges,_,_,logs⟩ := ready.words
  change M ≤ T at rows
  change A ≤ T at seeds
  change next.sites ≤ T at sites
  change next.edges ≤ T at edges
  have sort : Nat.clog 2 (A+M) ≤ w+1 := Nat.clog_le_of_le_pow (by rw [pow_succ]; change A+M ≤ T*2; omega)
  have hT : 1 ≤ T := Nat.one_le_two_pow
  have high : Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ w+6 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change 12*(next.sites+next.edges+1) ≤ T*64
    omega
  let vol := CoverScale.sites (Cube D) lev
  change Nat.clog 2 (T+vol+2)+1 ≤ 63*l at logs
  have v := Nat.clog_mono_right 2 (show vol ≤ T+vol+2 by omega)
  have depth := PublicPopulation.depth_le_clog_tiles (Cube D) (lev+1)
  change lev+1 ≤ Nat.clog 2 vol+2 at depth
  have dl : lev+2 ≤ 66*l := by omega
  let B := Nat.clog 2 (bins S)
  let q := Fintype.card (Cube D)
  have bin : Nat.clog 2 (Fintype.card (S.source.pattern i).bins.Bin) ≤ B :=
    Nat.clog_mono_right 2 (Finset.le_sup (f := fun j => Fintype.card (S.source.pattern j).bins.Bin) (Finset.mem_univ i))
  have key : operandBits D (S.source.pattern i).bins.Bin lev ≤ (B+90*q*66)*l := by
    change Nat.clog 2 (Fintype.card (S.source.pattern i).bins.Bin)+q*(30*((lev+1)+1)*3) ≤ _
    nlinarith only [bin,Nat.le_mul_of_pos_right B hl,Nat.mul_le_mul_left (90*q) dl]
  have total : (140+B+90*q*66+Nat.clog 2 (e.count+1))*l = L := rfl
  have term := Nat.le_mul_of_pos_right (Nat.clog 2 (e.count+1)) hl
  have word : w=60*l := rfl
  rw [←total]
  constructor
  · nlinarith only [hl]
  constructor
  · nlinarith only [word]
  constructor
  · nlinarith only [sort,key,word,hl]
  constructor
  · nlinarith only [word,hl,term]
  · nlinarith only [high,word,hl]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCubeDirectories.lean
section

/-! # Expanding the field-valued host into all actual sparse private work tapes

The independently opened endpoints supply each inherited site's incoming
lanes in the same order as the public geometry. Each site's tensor entry
is the sum of its field-weighted observations over all private work bits.
Distributing these sums retains every successful sign and selected scalar
ID, as well as zero-valued observations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing Packing.Inherited BorderVNP.Cube.Physical
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits} {F : Type*} [Field F]

/-- The inherited sparse directories realizing the actual field table of
one selected packed host. -/
structure FieldSiteDirectory (N : Network D P bits) (T : N.Tables F) where
  /-- Edge directory capacity. -/
  edgeCapacity : ℕ
  /-- External port directory capacity. -/
  portCapacity : ℕ
  /-- The actual numbered edge and port rows. -/
  edgeID : N.Edge ↪ Fin edgeCapacity
  /-- Public row number of each external port. -/
  portID : P ↪ Fin portCapacity
  /-- Sparse field site attached at each original position. -/
  site : N.Site → Inherited.Site
  /-- Every numbered scalar entry has a fixed field value. -/
  values : ℕ → F
  /-- Incident rows supply the precise width recorded at the site. -/
  incoming : ∀ v, (site v).incoming = Inherited.incoming N v
  /-- Field-valued site realizations, propagated through the genuine history. -/
  models : ∀ v, (site v).Models N edgeID portID v (incoming v) (fieldWeight values) T

namespace FieldSiteDirectory

variable {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)

/-- All private work bits of all inherited sparse sites, in their actual local lengths. -/
abbrev Work := ∀ v : N.Site, Fin (S.site v).work → Bool

/-- The incoming lanes, after the two packet endpoints have been opened. -/
noncomputable def input (x : Ports bits) (a : L.Path) (v : N.Site) :
    Fin (S.site v).incoming → Bool :=
  fun k => inputWords N S.edgeID S.portID v
    (fun i => siteWord N L.cell v i a.1 (fun dir j => readEnd a.2.1 a.2.2.1 dir (L.slot j)))
    (fun p => x p.val) (Fin.cast (S.incoming v) k)

/-- Actual scalar contribution of one site's parsed list of signs and table positions. -/
noncomputable def siteValue (x : Ports bits) (a : L.Path) (v : N.Site)
    (work : Fin (S.site v).work → Bool) : F :=
  ((S.site v).observe (Inherited.bits work (S.input L x a v))).elim 0 (fieldWeight S.values)

/-- The row validity tests and private factors are now all evaluated at
fixed bits, without contracting any hidden original or paid site. -/
noncomputable def hostValue (x : Ports bits) (a : L.Path) (work : S.Work) : F :=
  if ∀ z ∉ Set.range L.slot, readEnd a.2.1 a.2.2.1 false z = false ∧ readEnd a.2.1 a.2.2.1 true z = false then
    ∏ v, S.siteValue L x a v (work v)
  else 0

/-- Product of the fully opened host and cube on one complete assignment. -/
noncomputable def pathValue (x : Ports bits) (a : L.Path) (work : S.Work) : F :=
  S.hostValue L x a work * cubeTermWeight L.table (fun _ _ => 1) a.2

/-- Each host entry at independently supplied endpoint words has the full
sum over the real site work bits, including all bottom private choices. -/
theorem host_eq_sum (x : Ports bits) (a : L.Path) :
    L.scalarHost T x a.1 a.2.1 a.2.2.1 = ∑ work : S.Work, S.hostValue L x a work := by
  by_cases hp : ∀ z ∉ Set.range L.slot, readEnd a.2.1 a.2.2.1 false z = false ∧
      readEnd a.2.1 a.2.2.1 true z = false
  · simp only [FieldPacketPlan.scalarHost,hostValue,ite_eq_left hp]
    let read (v : N.Site) := T v
      (fun i => siteWord N L.cell v i a.1 (fun dir j => readEnd a.2.1 a.2.2.1 dir (L.slot j)))
      (fun p => x p.val)
    trans ∏ v, read v
    · exact Fintype.prod_fiberwise L.cell read
    · refine (Finset.prod_congr rfl (fun v _ => (S.models v _ _).symm)).trans ?_
      exact Fintype.prod_sum (S.siteValue L x a)
  · simp only [FieldPacketPlan.scalarHost,hostValue,ite_eq_right hp,Finset.sum_const_zero]

/-- At every full cube assignment, the true scalar weight is the sum of
the sparse physical table products on the fine work assignments. -/
theorem weight_eq_sum (x : Ports bits) (a : L.Path) :
    L.weight T x a = ∑ work : S.Work, S.pathValue L x a work := by
  rw [L.weight_eq_cubeTermWeight]
  simp only [pathValue,← Finset.sum_mul]
  simp only [cubeTermWeight,one_mul]
  rw [S.host_eq_sum L x a]

end FieldSiteDirectory
end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteHistoryFieldDirectories.lean
section

/-! # Reading the actual modeled site programs as field directories

A history's edge rows, port rows, scalar dictionary, and current sparse
programs supply the field directory consumed by the packet expansion. The
flat version uses the physical port reindex of the last adaptive step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Shortening Shortening.Adaptive Packing Packing.Inherited
open scoped Classical

variable {D ne np : ℕ} {F : Type*} [Field F] {P : Type} [Fintype P] {bits : P → ℕ}

/-- Form the raw-assignment directory from the current executable programs and
their proven field invariant at the actual row numbers. -/
noncomputable def ofPrograms (p : Pack D P bits F) (edges : p.layout.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → F)
    (h : Site.Programs.FieldModels p edges ports programs values) : FieldSiteDirectory p.layout p.table where
  edgeCapacity := ne
  portCapacity := np
  edgeID := edges
  portID := ports
  site v := (programs v).program
  values := values
  incoming v := (programs v).size
  models v := (h v).2

/-- Flattening the terminal port labels gives the same executable private
programs, with the flat port ordinals and the true flattened field tables. -/
noncomputable def ofFlatPrograms {k : ℕ} (n : ℕ) [Fintype (Port k P n)] (p : Pack D (Port k P n) (width bits k n) F)
    (edges : p.layout.Edge ↪ Fin ne) (ports : Port k P n ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → F)
    (h : Site.Programs.FieldModels p edges ports programs values) :
    FieldSiteDirectory (flattenPack n p).layout (flattenPack n p).table where
  edgeCapacity := ne
  portCapacity := np
  edgeID := edges
  portID := Flat.portRows n ports
  site v := (programs v).program
  values := values
  incoming v := (programs v).size.trans (Flat.incoming_eq n p v).symm
  models v := Site.Models.flattenPack n p edges ports v (programs v).program (programs v).size
    (fieldWeight values) (h v).2

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnFieldDirectory.lean
section

/-! # Actual executable field directories at the exterior-sewn terminal

The inherited original and paid programs read the old lanes reconstructed
by maximal sparse interval records. The new directory realizes the complete
fine view, interval sewing, and free-port grouping on every assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew FiniteDiagonal
open scoped Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {be bp : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)
    {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (loc : ∀ v, (S.site v).Local)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "source" => sewnRead N lane B gw freeLane owner aligned S.edgeID S.portID edge port

/-- Original site's private source numbering pulled back through its true
incoming-width equality. -/
noncomputable def programRead (v : N.Site) (k : Fin (S.site v).incoming) : Option (Fin (incoming out v)) :=
  source v (Fin.cast (S.incoming v) k)

local notation "read₀" => programRead N lane B gw freeLane owner aligned edge port S

/-- The current terminal program retains every original box and scalar
visit and appends the real zero/equality interval constraints for sewing. -/
noncomputable def sewnSite (v : N.Site) : Site :=
  stage (S.site v) (incoming out v) (intervals (read₀ v))

local notation "site₀" => sewnSite N lane B gw freeLane owner aligned edge port S

include loc in
/-- At every final site, all physical staged reads lie within its own full bank. -/
theorem sewnSite_local (v : N.Site) : (site₀ v).Local :=
  stage_local (S.site v) (loc v) _ _ (intervals_cover (read₀ v))

include loc in
/-- Every actual final site's executable scalar value equals the fine-view
table with its partner wires sewn and remaining port slots grouped. -/
theorem sewnSite_models (v : N.Site) :
    (site₀ v).Models out edge port v rfl (fieldWeight S.values)
      (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T))) := by
  intro z x
  let input := inputWords out edge port v z x
  have reads := sewnRead_table N lane B gw freeLane owner aligned S.edgeID S.portID edge port T v z x
  obtain ⟨physical,table⟩ := reads
  change (stage (S.site v) (incoming out v) (intervals (read₀ v))).value (fieldWeight S.values) input = _
  rw [stage_value (S.site v) (loc v) _ _ (intervals_cover (read₀ v)),table]
  refine Eq.trans ?_ (S.models v _ _)
  apply congrArg ((S.site v).value (fieldWeight S.values))
  exact funext (fun k => physical (Fin.cast (S.incoming v) k))

/-- The field raw-assignment expansion's actual exterior-sewn directory,
using the true new named sparse edge and port rows. -/
noncomputable def sewnDirectory : FieldSiteDirectory out
    (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T))) where
  edgeCapacity := be
  portCapacity := bp
  edgeID := edge
  portID := port
  site := site₀
  values := S.values
  incoming _ := rfl
  models := sewnSite_models N lane B gw freeLane owner aligned edge port S loc

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnFieldScalarBounds.lean
section

/-! # Relative scalar bounds after restoring the old field site's supplied intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew CellSparse FiniteDiagonal

/-- A staged zero or equality row contains only unit tags, its width, and
the actual starting positions of the selected old and new intervals. -/
theorem Interval.marked_le (p : Interval) (s : Site) {n : ℕ} (old : p.oldStart+p.width ≤ s.incoming)
    (new : ∀ j, p.source=some j → j+p.width ≤ n) :
    ∀ a ∈ marked (p.record s), a.2 ≤ max 1 (s.size+n) := by
  intro a ha
  cases h : p.source with
  | none =>
    rw [Interval.record,h] at ha
    change a ∈ [(Kind.plain,0),(.plain,1),(.plain,p.width),(.bitAddress,s.work+p.oldStart),(.plain,0),(.plain,1)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [Site.size] <;> omega
  | some j =>
    rw [Interval.record,h] at ha
    exact Slice.marked_le ⟨p.oldStart,j,p.width⟩ s old (new j h) a ha

/-- The maximum of the previous scalar bound and the actual successor site
extent controls all retained and newly appended row operands. -/
theorem stage_scalarBound (s : Site) {n U : ℕ} (before : s.ScalarBound U) (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read) :
    (stage s n runs).ScalarBound (max U (max 1 (s.size+n))) := by
  intro a ha
  rw [Site.markedWords,stage_rows,List.flatMap_append,List.mem_append] at ha
  rcases ha with old | extra
  · exact (before a old).trans (le_max_left ..)
  · obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp extra
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact (p.marked_le s (cover.oldFit p hp) (cover.newFit p hp) a h).trans (le_max_right ..)

variable {D : ℕ} {A P Free Cable U : Type} [Fintype A] [Fintype P] [Fintype Cable] [Fintype U]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {be bp : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)
    {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "site₀" => sewnSite N lane B gw freeLane owner aligned edge port S

/-- Apply the scalar bound to the actual private sewn site. The published
incoming widths and the genuine `programRead` provide every interval bound. -/
theorem sewnSite_scalarBound (v : N.Site) {bound : ℕ} (old : (S.site v).ScalarBound bound) :
    (site₀ v).ScalarBound (max bound (max 1 (site₀ v).size)) :=
  let f := programRead N lane B gw freeLane owner aligned edge port S v
  stage_scalarBound (S.site v) old (intervals f) f (intervals_cover f)

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnRecordImage.lean
section

/-! # Exterior-sewn site directories from physically compiled unordered fragments

Correctness uses the actual physical rows' unique cover of the old incidence
word. The chronological order, maximal ranges, looked-up site prefixes and
numeric equality or clamp records are then all determined by the compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew FiniteDiagonal
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

variable {σ V : Type*} [Fintype σ] {s n w : ℕ}
    (code : Fin s ↪ Fin (2^w)) (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)
    (x : σ → Bool) (site : V ↪ Fin s) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v : V, Fin (prior v).incoming → Option (Fin (size v)))
local notation "key" => (site.trans code).trans Fin.valEmbedding
local notation "xs" => Fragment.list (raw.eval x)

variable (owned : ∀ a ∈ (Fragment.list (raw.eval x)), ∃ v : V, a.site = (code (site v)).val)
    (cover : ∀ v : V, SewnField.Covers (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))) (source v))
    (unique : ∀ v : V, Fragment.UniqueCover (prior v).incoming (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))))
    (widths : ∀ (v : V) (b : Bool), value (fun j => x (col (site v,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v : V, (prior v).size + size v < 2^w) (one : 1 < 2^w)

include owned cover unique widths fit one in
/-- Every emitted byte and relocation tag agrees with the true site's canonical
sewing intervals, although the authentic input may list pieces in any order. -/
theorem tape_section : (schema n w).Section ((tape code raw col).eval x) key
    (fun v => (intervals (source v)).map (SewnField.Interval.record (prior v))) := by
  let g := sourceFrame code raw col
  let y := g.eval x
  let old := fun v => (prior v).incoming
  have oldRoom (v) : old v < 2^w := by
    have h := fit v
    change (prior v).work+old v+size v < 2^w at h
    omega
  have newRoom (v) : size v < 2^w := (Nat.le_add_left _ _).trans_lt (fit v)
  have rawFit := Fragment.raw_fits key old size source owned cover oldRoom newRoom
  have merged := source_fragment code raw col x
  have ev : (tape code raw col).eval x = (frame n w).eval y := funext fun z => Frame.subst_eval _ _ _ z
  rw [ev]
  apply frame_section y key prior size source _ _ _ fit one
  · intro i live
    change Fragment.active ((sourceFrame code raw col).eval x ∘ Sum.inl) i = true at live
    rw [merged] at live
    change ∃ v, (Fragment.parse ((sourceFrame code raw col).eval x ∘ Sum.inl) i).site = key v
    rw [merged]
    exact (Fragment.maximal_active_owner_fits key old size source (raw.eval x) owned cover oldRoom newRoom i live).1
  · intro v
    change Fragment.siteRuns (key v) (Fragment.list ((sourceFrame code raw col).eval x ∘ Sum.inl)) = _
    rw [merged]
    exact Fragment.maximal_siteRuns_of_cover _ (fun a ha _ => rawFit a ha) (key v) (source v) (cover v) (unique v)
  · intro i v owner b
    change (Fragment.parse ((sourceFrame code raw col).eval x ∘ Sum.inl) i).site = key v at owner
    rw [merged] at owner
    exact (source_base code raw col x i (site v) b owner).trans (widths v b)

variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (hist : Frame σ (Pins R B w))

/-- Preserve the entire accumulated selected history and append the real sewing operands. -/
noncomputable def complete := appendFrame hist (tape code raw col)

include owned cover unique widths fit one in
/-- The jointly emitted public image agrees with the actual staged private programs. -/
theorem complete_image (before : S.Image (hist.eval x) key prior) :
    (S.append (schema n w)).Image ((complete code raw col hist).eval x) key
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have added := tape_section code raw col x site prior size source owned cover unique widths fit one
  have full := appendFrame_section S (schema n w) hist (tape code raw col) x key _ _ (before.toSection S) added
  exact full.image _ _ (fun v => (stage_rows ..).symm)

/-- The predecessor is computed once and its immutable fields are wired directly to the append. -/
theorem complete_size : (complete code raw col hist).size = hist.size + (tape code raw col).size :=
  appendFrame_size _ _

private theorem cast_cover {a b next : ℕ} (h : a=b) (read : Fin b → Option (Fin next)) (runs : List SewnField.Interval)
    (cov : SewnField.Covers runs read) : SewnField.Covers runs (fun k : Fin a => read (Fin.cast h k)) := by subst b; exact cov

private theorem cast_unique {a b : ℕ} (h : a=b) (runs : List SewnField.Interval)
    (u : Fragment.UniqueCover b runs) : Fragment.UniqueCover a runs := h.symm ▸ u

section Directory
variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {oldWidth : A → ℕ} (N : Network D A oldWidth) (lane : P ↪ Σ a, Fin (oldWidth a))
    {cw : Cable → ℕ} (bundle : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = bundle.layout.attach f)
    {ne np : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin ne) (port : U ↪ Fin np)
    {K : Type*} [Field K] {T : N.Tables K} (dir : FieldSiteDirectory N T) (loc : ∀ v, (dir.site v).Local)
    (names : N.Site ↪ Fin s)

local notation "sewn" => Network.packExternal bundle.layout gw owner
local notation "realKey" => (names.trans code).trans Fin.valEmbedding
local notation "readLane" => sewnRead N lane bundle gw freeLane owner aligned dir.edgeID dir.portID edge port
local notation "finalDir" => sewnDirectory N lane bundle gw freeLane owner aligned edge port dir loc

/-- The actual finite or signed field directory at the sewn terminal has the physically
emitted immutable row image, with the exact predecessor and successor incidence orderings. -/
theorem directory_image (before : S.Image (hist.eval x) realKey dir.site)
    (owns : ∀ a ∈ xs, ∃ v : N.Site, a.site=realKey v)
    (covers : ∀ v : N.Site, SewnField.Covers (Fragment.siteRuns (realKey v) xs) (readLane v))
    (once : ∀ v : N.Site, Fragment.UniqueCover (incoming N v) (Fragment.siteRuns (realKey v) xs))
    (reads : ∀ v b, value (fun j => x (col (names v,b,j))) = if b then (dir.site v).size else (dir.site v).work)
    (fits : ∀ v, (dir.site v).size + incoming sewn v < 2^w) (one : 1 < 2^w) :
    (S.append (schema n w)).Image ((complete code raw col hist).eval x) realKey (finalDir).site :=
  complete_image code raw col x names dir.site (incoming sewn)
    (programRead N lane bundle gw freeLane owner aligned edge port dir) owns
    (fun v => cast_cover (dir.incoming v) (readLane v) _ (covers v))
    (fun v => cast_unique (dir.incoming v) _ (once v)) reads fits one S hist before

end Directory

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnTileCount.lean
section

/-! # Public row charge of the real finite candidate's sewn programs

For each site, the final incidence stage uses at most one interval for
each retained incident edge and six for each copy of an attached original
grouped word. Free and linked words are read at the true new row ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

/-- The real candidate's exterior sewing supplies a complete public
interval cover with the explicit per-site row bound. -/
theorem sewn_intervals_le (small : g ≤ link) :
    (intervals read₀).length ≤ Fintype.card (Incident N v) + 6*copies*Fintype.card (Attached N v) := by
  let who (a : Attached N v) (i : Fin copies) := (tm).symm (a.val.1,i)
  let perCopy (a : Attached N v) (i : Fin copies) :=
    (TileRuns.runs (r:=r) (w:=literalWidth) (who a i) a.val.2.val hg small).map (piece₀ a i)
  let chunks (a : Attached N v) := copyIntervals copies g (perCopy a)
  have covers (a : Attached N v) : Covers (chunks a)
      (fun k : Fin (copies*g) => read₀ (ord (.inr ⟨a,k⟩))) :=
    copies_cover _ (perCopy a) fun i => tile_cover G hV count N h hg oldEdge oldPort edge port v a i small
  have bounded (a : Attached N v) : (chunks a).length ≤ 6*copies := by
    rw [show (chunks a).length = ∑ i, (perCopy a i).length from copyIntervals_length _]
    calc
      _ ≤ ∑ _ : Fin copies, 6 := Finset.sum_le_sum fun i _ => by
        simpa only [perCopy,List.length_map] using (TileRuns.runs_length (r:=r) (w:=literalWidth) (who a i) a.val.2.val hg small)
      _ = 6*copies := by simp [Nat.mul_comm]
  calc
    _ ≤ Fintype.card (Incident N v) + ∑ a, (chunks a).length :=
      port_words_count N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
        oldEdge oldPort edge port v chunks covers
    _ ≤ Fintype.card (Incident N v) + ∑ _ : Attached N v, 6*copies := Nat.add_le_add_left
      (Finset.sum_le_sum fun a _ => bounded a) _
    _ = _ := by simp [Nat.mul_comm]

private theorem intervals_cast {a b c : ℕ} (h : a=b) (read : Fin b → Option (Fin c)) :
    intervals (fun k : Fin a => read (Fin.cast h k)) = intervals read := by
  subst b
  rfl

/-- The sparse physical program adds only these new descriptors to its
previous public rows, with no changes to its old ordered box visits. -/
theorem sewnSite_rows_le {F : Type*} [Field F] {T : N.Tables F} (S : FiniteDiagonal.FieldSiteDirectory N T)
    (small : g ≤ link) :
    (sewnSite N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
      edge port S v).rows.length ≤ (S.site v).rows.length +
      (Fintype.card (Incident N v) + 6*copies*Fintype.card (Attached N v)) := by
  change (stage (S.site v) (incoming out v) (intervals (programRead N groupLane h.bundle (fun _ : FreeBlock R V => g)
    free owner (h.groupAligned hg room) edge port S v))).rows.length ≤ _
  rw [stage_rows,List.length_append,List.length_map]
  apply Nat.add_le_add_left
  change (intervals (fun k => sewnRead N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner
    (h.groupAligned hg room) S.edgeID S.portID edge port v (Fin.cast (S.incoming v) k))).length ≤ _
  rw [intervals_cast]
  exact sewn_intervals_le G hV count N h hg S.edgeID S.portID edge port v small

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnTileSourcePartition.lean
section

/-! # The exact old-input partition of every grouped physical exterior-sewn host -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open private disjoint_run from OAI.Computability.BorderVNP.PackedBottomGridRowSize
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

/-- The affine descriptors of one retained tile in one original copy, with the actual
post-sewing source pointer for its free, linked, or clamped lanes. -/
noncomputable def copyRoster (small : g ≤ link) (a : Attached N v) (i : Fin copies) : List Interval :=
  (TileRuns.runs (r:=r) (w:=literalWidth) ((tm).symm (a.val.1,i)) a.val.2.val hg small).map (piece₀ a i)

local notation "copyList" => copyRoster G hV count N h hg oldEdge oldPort edge port v

/-- Distinct physical source kinds inside a single copy never claim the same old lane. -/
theorem copyRoster_separate (small : g ≤ link) (a : Attached N v) (i : Fin copies) :
    (copyList small a i).Pairwise Interval.Separate := by
  let u := (tm).symm (a.val.1,i)
  let tile := a.val.2
  apply List.pairwise_map.mpr
  have nodup := (TileRuns.runs_nodup_kind (r:=r) (w:=literalWidth) u tile.val hg small).of_map TileRuns.Run.kind
  apply nodup.imp_of_mem
  intro a b ha hb ne k ka kb
  change a.first ≤ k ∧ k < a.first+a.width at ka
  change b.first ≤ k ∧ k < b.first+b.width at kb
  have sep := disjoint_run u tile hg small ha hb ne (by omega) (by omega)
  omega

/-- The complete per-site raw roster before suppression of zero-width reservations. Each
old cable appears once at this host, and each attached original tile contributes its
true per-copy descriptors with their old and new physical ordinals. -/
noncomputable def siteRoster (small : g ≤ link) : List Interval :=
  (Finset.univ.toList.map (wireInterval N groupLane h.bundle (fun _ : FreeBlock R V => g) owner oldEdge oldPort edge port v)) ++
    (Finset.univ.toList.flatMap fun a : Attached N v =>
      (copyIntervals copies g (copyList small a)).map (atOffset (portStart N oldEdge oldPort v a)))

local notation "roster" => siteRoster G hV count N h hg oldEdge oldPort edge port v

/-- The old incidence offsets of this site's entire physical descriptor roster give a
complete source map, and no two physical occurrences use the same old lane. -/
theorem siteRoster_partition (small : g ≤ link) :
    Covers (roster small) read₀ ∧ (roster small).Pairwise Interval.Separate := by
  let chunks (a : Attached N v) := copyIntervals copies g (copyList small a)
  have localCover (a : Attached N v) (i : Fin copies) := tile_cover G hV count N h hg oldEdge oldPort edge port v a i small
  have words (a : Attached N v) : Covers (chunks a) (fun k : Fin (copies*g) => read₀ (ord (.inr ⟨a,k⟩))) :=
    copies_cover _ (copyList small a) (localCover a)
  refine ⟨covers_port_words N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
    oldEdge oldPort edge port v chunks words,?_⟩
  apply port_words_separate N groupLane h.bundle (fun _ : FreeBlock R V => g) owner oldEdge oldPort edge port v chunks
    (fun a => (words a).oldFit)
  intro a
  exact copyIntervals_separate _ (fun i => (localCover a i).oldFit)
    (fun i => copyRoster_separate G hV count N h hg oldEdge oldPort edge port v small a i)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnGridSourceImage.lean
section

/-! # Exact old-lane coverage and maximal row image of the joined physical sewing operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork (Frame)

/-- A gate-free join transfers the disjoint complete cover of the two mathematical
rosters to the filtered lists of actual positive descriptors at each site. -/
theorem joinFrame_cover {σ : Type} [Fintype σ] {l r w old next : ℕ}
    (a : Frame σ (Pin l w)) (b : Frame σ (Pin r w)) (x : σ → Bool) (v : ℕ)
    (xs ys : List Interval) (read : Fin old → Option (Fin next))
    (one : Covers (xs++ys) read ∧ (xs++ys).Pairwise Interval.Separate)
    (pre : (siteRuns v (list (a.eval x))).Perm (xs.filter fun p => decide (0<p.width)))
    (post : (siteRuns v (list (b.eval x))).Perm (ys.filter fun p => decide (0<p.width))) :
    let rows := siteRuns v (list ((joinFrame a b).eval x))
    Covers rows read ∧ UniqueCover old rows := by
  intro rows
  let pos := fun p : Interval => decide (0<p.width)
  have eq : rows.Perm ((xs++ys).filter pos) := by
    dsimp only [rows]
    rw [joinFrame_siteRuns,List.filter_append]
    exact pre.append post
  have cov := one.1.keep_positive
  have full : Covers rows read := by
    refine ⟨fun p hp => cov.oldFit p (eq.subset hp),fun p hp => cov.newFit p (eq.subset hp),
      fun p hp => cov.agrees p (eq.subset hp),?_⟩
    intro k
    obtain ⟨p,hp,j,hj,he⟩ := cov.covers k
    exact ⟨p,eq.symm.subset hp,j,hj,he⟩
  have sep : rows.Pairwise Interval.Separate := (eq.pairwise_iff fun h k hk hl => h k hl hk).mpr (one.2.filter _)
  exact ⟨full,full.unique_index sep⟩

end Packing.SewnField.Fragment

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

local notation "wires" => Finset.univ.toList.map (wireInterval N groupLane h.bundle (fun _ : FreeBlock R V => g)
  owner oldEdge oldPort edge port v)
local notation "copyList" => copyRoster G hV count N h hg oldEdge oldPort edge port v
local notation "roster" => siteRoster G hV count N h hg oldEdge oldPort edge port v

variable (small : blockWidth (r*n) V ≤ link)
local notation "portRows" => Finset.univ.toList.flatMap (fun a : Attached N v =>
  List.map (atOffset (portStart N oldEdge oldPort v a)) (copyIntervals copies g (copyList small a)))
local notation "positive" => (fun q : Interval => decide (0 < Interval.width q))
variable {σ : Type} [Fintype σ] {left right w : ℕ} (wireFrame : Frame σ (Fragment.Pin left w))
    (portFrame : Frame σ (Fragment.Pin right w)) (x : σ → Bool) (siteID : ℕ)
local notation "input" => Frame.eval (Fragment.joinFrame wireFrame portFrame) x
local notation "site" => Fragment.siteRuns siteID (Fragment.list input)

/-- The two physical gate images combine to give the exact set of original ordinals at
this site, with a unique physical row index for each lane. All actual source ranges fit
and agree with the true sewn map, including clamps and retained cable loops. -/
theorem joined_source_image
    (wireImage : (Fragment.siteRuns siteID (Fragment.list (wireFrame.eval x))).Perm ((wires).filter positive))
    (portImage : (Fragment.siteRuns siteID (Fragment.list (portFrame.eval x))).Perm ((portRows).filter positive))
    : Covers site read₀ ∧ Fragment.UniqueCover (incoming N v) site := by
  exact Fragment.joinFrame_cover wireFrame portFrame x siteID wires portRows read₀
    (siteRoster_partition G hV count N h hg oldEdge oldPort edge port v small) wireImage portImage

/-- The emitted maximal staging rows of this actual joined source are the canonical
intervals of the genuine exterior-sewn site map. -/
theorem joined_maximal_image
    (wireImage : (Fragment.siteRuns siteID (Fragment.list (wireFrame.eval x))).Perm ((wires).filter positive))
    (portImage : (Fragment.siteRuns siteID (Fragment.list (portFrame.eval x))).Perm ((portRows).filter positive))
    (fit : ∀ a ∈ Fragment.list input, 0 < a.run.width → a.Fits w) :
    Fragment.siteRuns siteID (Fragment.list ((Fragment.maximal (left+right) w).eval input)) = intervals read₀ := by
  have data := joined_source_image G hV count N h hg oldEdge oldPort edge port v small wireFrame portFrame x siteID wireImage portImage
  exact Fragment.maximal_siteRuns_of_cover _ fit siteID _ data.1 data.2

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnTileFragments.lean
section

/-! # Six typed public fragment slots per original team and tile

The static descriptors use the original grouped port, the true free port,
or the named end of the unique sewn exterior cable. The physical site
number and both local word starts are read from dynamic addressed columns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open Diagonal.ExternalSew Diagonal.ExternalSew.TileRuns Diagonal.ExternalSew.GridHosts
open CellAddressCircuit Inherited ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {R r field link g V groups copies old : ℕ}

/-- Row-major sparse rectangle, with the six probes varying fastest. -/
def ordinal (R V : ℕ) : (Fin (R+1) × Fin V × Fin 6) ≃ Fin (6*(R+1)*V) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans (finCongr (by ring))

/-- Parameter-only fragment operands, with both directory coordinates bounded. -/
structure Item (p m n : ℕ) where
  /-- The previous grouped port whose input contains this interval. -/
  port : Fin p
  /-- First lane of this interval within the previous grouped port. -/
  offset : ℕ
  /-- Number of consecutive lanes in the interval. -/
  span : ℕ
  /-- New port or cable end supplying the interval, when it has a source. -/
  endpoint : Option (End m n)
  /-- First lane within the new supplying port or cable end. -/
  displacement : ℕ

/-- A genuine tile interval in the row-major physical schema. A low cable
endpoint selects the source and a high endpoint selects the destination. -/
def item (count : groups*copies=R+1) (u : Fin (R+1)) (tile : Fin V) (old : ℕ)
    (hg : 0<g) (small : g≤link) (room : r*(2*field+R*link)≤V*g)
    (a : Run R r field link g u tile.val) : Item (groups*V) (old+4*(R+1)*V) ((R+1)*V) :=
  let group := teamBlocks groups copies count u
  let dst := match a.kind with
    | .zero => none
    | .free => some (.inr (finProdFinEquiv (u,tile)))
    | .cable side c => some (Layer.edgeEnd (FourSlot.pieceOrdinal old V hg small (by omega) room c) (!side))
  ⟨finProdFinEquiv (group.1,tile),group.2.val*g+a.first,a.width,dst,(match a.kind with | .free => a.first | _ => 0)⟩

/-- Recover the numerical metadata of the published `copyRows` schema. -/
def Item.target {p m n : ℕ} (a : Item p m n) : Target :=
  match a.endpoint with
  | none => .zero
  | some (.inl (.inl e)) => .wire false e.val
  | some (.inl (.inr e)) => .wire true e.val
  | some (.inr port) => .port port.val

theorem item_metadata (count : groups*copies=R+1) (u : Fin (R+1)) (tile : Fin V) (old : ℕ)
    (hg : 0<g) (small : g≤link) (room : r*(2*field+R*link)≤V*g)
    (a : Run R r field link g u tile.val) :
    let b := item count u tile old hg small room a
    copyRow u tile copies old hg small room a =
      ⟨b.port.val,u.val%copies,b.offset,b.span,b.target,b.displacement⟩ := by
  intro b
  have parts := teamBlocks_coordinates groups copies count u
  have first := congrArg Prod.fst parts
  have second := congrArg Prod.snd parts
  change ((teamBlocks groups copies count) u).1.val = _ at first
  change ((teamBlocks groups copies count) u).2.val = _ at second
  cases h : a.kind with
  | zero | «free» =>
    simp [b,item,copyRow,h,Item.target,finProdFinEquiv_apply_val,first,second,Nat.mul_comm,Nat.add_comm]
  | cable side c =>
    cases side <;> simp [b,item,copyRow,h,Item.target,Layer.edgeEnd,finProdFinEquiv_apply_val,first,second,Nat.mul_comm,Nat.add_comm]

/-- The exact interval installed at one reserved public address. -/
noncomputable def slot (count : groups*copies=R+1) (old : ℕ) (hg : 0<g) (small : g≤link)
    (room : r*(2*field+R*link)≤V*g) (i : Fin (6*(R+1)*V)) :
    Option (Item (groups*V) (old+4*(R+1)*V) ((R+1)*V)) :=
  let a := (ordinal R V).symm i
  ((runs (r:=r) (w:=field) a.1 a.2.1.val hg small)[a.2.2.val]?).map (item count a.1 a.2.1 old hg small room)

/-- Each of the six fixed probes reads exactly the corresponding `copyRows` entry. -/
theorem slot_metadata (count : groups*copies=R+1) (old : ℕ) (hg : 0<g) (small : g≤link)
    (room : r*(2*field+R*link)≤V*g) (u : Fin (R+1)) (v : Fin V) (j : Fin 6) :
    (slot count old hg small room (ordinal R V (u,v,j))).map (fun b =>
      CopyRow.mk b.port.val (u.val%copies) b.offset b.span b.target b.displacement) =
      (copyRows u v copies old hg small room)[j.val]? := by
  unfold slot
  rw [Equiv.symm_apply_apply]
  simp only [copyRows,List.getElem?_map,Option.map_map]
  have h : (fun b => CopyRow.mk b.port.val (u.val%copies) b.offset b.span b.target b.displacement) ∘
      item count u v old hg small room = copyRow u v copies old hg small room := by
    funext a
    exact (item_metadata count u v old hg small room a).symm
  rw [h]

/-- Physical input wires for the old port owner and start, and the new
endpoint start. All three banks use most-significant-first words. -/
structure Inputs (σ : Type*) (p m n w : ℕ) where
  /-- Public bits of the original host site number for each old port. -/
  owner : Fin p → Fin w → σ
  /-- Public bits of the within-site base address of each old port. -/
  oldStart : Fin p → Fin w → σ
  /-- Public bits of the new within-site base address of each cable end or port. -/
  newStart : End m n → Fin w → σ

variable {σ : Type*} {p m n w slots : ℕ} [Fintype σ] (f : Inputs σ p m n w)

/-- The actual source site and interval obtained from the addressed bit columns. -/
def Inputs.parsed (x : σ → Bool) (a : Item p m n) : Parsed :=
  ⟨value (x ∘ f.owner a.port),⟨value (x ∘ f.oldStart a.port)+a.offset,a.span,
    a.endpoint.map fun e => value (x ∘ f.newStart e)+a.displacement⟩⟩

/-- The interval widths and both addressed starts are representable in the public word. -/
def Inputs.Fits (x : σ → Bool) (a : Item p m n) : Prop :=
  value (x ∘ f.oldStart a.port)+a.offset < 2^w ∧ a.span < 2^w ∧
    ∀ e, a.endpoint=some e → value (x ∘ f.newStart e)+a.displacement < 2^w

private def lit (v : ℕ) (j : Fin w) : Expr σ := .const (v.testBit (w-1-j.val))

private def plus (v : Fin w → σ) (a : ℕ) := addWord (fun j => .input (v j)) (lit a)

private def scalar (a : Item p m n) (k : Fin 4) : Fin w → Expr σ :=
  ![(fun j => .input (f.owner a.port j)),plus (f.oldStart a.port) a.offset,lit a.span,
    (match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement)] k

private def expr (rows : Fin slots → Option (Item p m n)) : Pin slots w → Expr σ
  | (i,c) => match rows i with
    | none => .const false
    | some a => match c with
      | .inl false => .const (decide (0<a.span))
      | .inl true => .const a.endpoint.isSome
      | .inr (k,j) => scalar f a k j

/-- Actual shared Boolean circuit. Each scalar is a selection or one
ordinary word addition with a static lane offset. -/
noncomputable def frame (rows : Fin slots → Option (Item p m n)) : Frame σ (Pin slots w) :=
  (Frame.initial id).step (expr f rows)

private theorem eval_expr (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) (i : Pin slots w) :
    (frame f rows).eval x i = (expr f rows i).eval x := by
  have h : (Frame.initial (id : σ → σ)).eval x = x := funext (Frame.initial_eval id x)
  simp only [frame,Frame.step_eval,h]

omit [Fintype σ] in
private theorem plus_size (v : Fin w → σ) (a : ℕ) (j : Fin w) : (plus v a j).size ≤ 16*w+22 :=
  sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) _

/-- All probes cost linearly in the number of rows and quadratically in
the word width, including every inactive slot. -/
theorem frame_size (rows : Fin slots → Option (Item p m n)) :
    (frame f rows).size ≤ slots*(2+4*w)*(16*w+22) := by
  have each (i : Pin slots w) : (expr f rows i).size ≤ 16*w+22 := by
    obtain ⟨r,b|⟨k,j⟩⟩ := i
    · cases h : rows r <;> cases b <;> simp [expr,h,StatementCircuit.Expr.size]
    · cases h : rows r with
      | none => simp [expr,h,StatementCircuit.Expr.size]
      | some a =>
        simp only [expr,h]
        fin_cases k <;> first | exact plus_size .. | (change 1≤16*w+22; omega) | skip
        change ((match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement) j).size ≤ _
        cases a.endpoint <;> first | exact plus_size .. | (change 1≤16*w+22; omega)
  simpa only [frame,Frame.initial_size,zero_add,Pin,Column,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_sum] using Frame.step_size_le (Frame.initial (id : σ → σ)) (expr f rows) _ each

/-- The active flag is precisely a present interval of positive width. -/
theorem active_iff (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) (i : Fin slots) :
    active ((frame f rows).eval x) i = true ↔ ∃ a, rows i=some a ∧ 0<a.span := by
  cases h : rows i <;> simp [active,eval_expr,expr,h,StatementCircuit.Expr.eval]

omit [Fintype σ] in
private theorem lit_value (x : σ → Bool) (a : ℕ) (fit : a<2^w) : wordValue x (lit (w:=w) a) = a :=
  (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt fit)

omit [Fintype σ] in
private theorem plus_value (x : σ → Bool) (v : Fin w → σ) (a : ℕ) (fit : value (x ∘ v)+a<2^w) :
    wordValue x (plus v a) = value (x ∘ v)+a := by
  have constant := lit_value x a ((Nat.le_add_left _ _).trans_lt fit)
  have sum := addWord_value x (fun j => .input (v j)) (lit a) (by rw [constant]; exact fit)
  change wordValue x (addWord _ _) = wordValue x (fun j => .input (v j)) + a
  simpa only [constant] using sum

/-- For every true address the four emitted words give the actual source
site and the two within-site intervals. -/
theorem parse_eq (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) {i : Fin slots} {a : Item p m n}
    (row : rows i = some a) (fit : f.Fits x a) : parse ((frame f rows).eval x) i = f.parsed x a := by
  have field (j : Fin 4) : word (fun c => (frame f rows).eval x (i,c)) j = wordValue x (scalar f a j) := by
    simp [word,eval_expr,expr,row,wordValue]
  have fst := plus_value x (f.oldStart a.port) a.offset fit.1
  have width := lit_value (w:=w) x a.span fit.2.1
  have owner : word (fun c => (frame f rows).eval x (i,c)) 0 = value (x ∘ f.owner a.port) := (field 0).trans rfl
  have off : word (fun c => (frame f rows).eval x (i,c)) 1 = value (x ∘ f.oldStart a.port)+a.offset :=
    (field 1).trans fst
  have span : word (fun c => (frame f rows).eval x (i,c)) 2 = a.span := (field 2).trans width
  have flag : (frame f rows).eval x (i,.inl true) = a.endpoint.isSome := by simp [eval_expr,expr,row,StatementCircuit.Expr.eval]
  simp only [parse,parseRow,owner,off,span,flag,Inputs.parsed]
  cases ht : a.endpoint with
  | none => rfl
  | some e =>
    have src := plus_value x (f.newStart e) a.displacement (fit.2.2 e ht)
    have last := field 3
    change _ = wordValue x (match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement) at last
    rw [ht] at last
    simp only [last,src,Option.isSome_some,ite_true,Option.map_some]

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end
