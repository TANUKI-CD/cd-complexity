-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalExternalSewVolume
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.BorderVNP.FiniteEvaluatorHistories
import OAI.Computability.BorderVNP.DiagonalSpecializedFlatReplay
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
import OAI.Computability.BorderVNP.CoverFrameProducts
import OAI.Computability.BorderVNP.PackedGridRoutedUse
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.PackedSiteEpochs
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.PackedInitialLayout

-- OAI/Computability/BorderVNP/DiagonalExternalSewPhysical.lean
section

/-! # Sewing the actual partner fields on a compressed physical pack

An original processor input keeps its initial block number through the
history, although the host of that block moves and its sparse name may
change. A paired interval uses the two resulting stored vertices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {R r w link g D : ℕ} {P : Type}
    {N M : Network D P (fun _ => 1)} {physical : PublicPort R r w link ≃ P}

/-- The initial block of a fine public processor slot, in team-local order. -/
def rawBlock (g : ℕ) (p : PublicPort R r w link) : Fin (R+1) × ℕ :=
  (p.1, (p.2.1.val*(2*w+R*link) + p.2.2.val)/g)

/-- The real final vertex occupied by each original input block. -/
structure BlockHosts (N : Network D P (fun _ => 1)) (physical : PublicPort R r w link ≃ P) (g : ℕ) where
  /-- Vertex where the original team and block are read. -/
  host : Fin (R+1) × ℕ → N.Site
  attach : ∀ p, N.attach (physical p) = host (rawBlock g p)

/-- The initial block association persists under an actual retained-site map. -/
def BlockHosts.retained (h : BlockHosts N physical g) (s : Retains N M) : BlockHosts M physical g :=
  ⟨s.site ∘ h.host,fun p => (s.attach _).trans (congrArg s.site (h.attach p))⟩

/-- Actual live cable intervals, obtained by cutting each processor's
partner field at the site-block boundaries at both ends. -/
abbrev Cables (R r w link g : ℕ) :=
  Pieces (fieldStart (R := R) (r := r) w (2*w+R*link) link) g link

/-- Number of ordered bit positions in the physical cable interval. -/
abbrev cableWidth (c : Cables R r w link g) := pieceWidth _ _ c

/-- The exterior bit named by each physical cable and offset. -/
noncomputable def cableBits (R r w link g : ℕ) :
    (Σ c : Cables R r w link g, Fin (cableWidth c)) ≃ Exterior R r link :=
  (pieceBits _ g).trans (Equiv.prodAssoc _ _ _)

/-- This physical cable bit names the unordered team pair, the original
processor, and the increasing offset within that partner field. -/
theorem cableBits_at (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    cableBits R r w link g ⟨c,j⟩ = (c.1.1,c.1.2,pieceOffset _ _ c j) := rfl

/-- The actual pairing at the terminal host, with literals and pins still free. -/
noncomputable def BlockHosts.bundle (h : BlockHosts N physical g) :
    Bundle N (FreePort R r w) (Cables R r w link g) cableWidth where
  ports := ((Equiv.sumCongr (Equiv.refl _) ((Equiv.refl Bool).prodCongr (cableBits R r w link g))).trans
    (publicPortEquiv R r w link)).trans physical
  endpoint c side := h.host (fieldBlock w (2*w+R*link) link g c side)
  atEnd c side j := by
    change N.attach (physical (publicPortEquiv R r w link
      (.inr (side,c.1.1,c.1.2,pieceOffset _ _ c j)))) = _
    rw [h.attach, publicPortEquiv_exterior, fieldBlock_bit w (2*w+R*link) link g c side j]
    simp only [rawBlock, Nat.add_assoc]

/-- Assigning the physical interval words is exactly assigning one Boolean
to each original exterior wire in the diagonal. -/
noncomputable def exteriorAssignments (R r w link g : ℕ) :
    (Exterior R r link → Bool) ≃ Ports (cableWidth (R := R) (r := r) (w := w) (link := link) (g := g)) :=
  ((cableBits R r w link g).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.piCurry fun _ _ => Bool)

/-- Each bit of the resulting interval word reads the same global wire
assignment as the two physical ends. -/
theorem exteriorAssignments_at (ext : Exterior R r link → Bool) (c : Cables R r w link g)
    (j : Fin (cableWidth c)) :
    exteriorAssignments R r w link g ext c j = ext (cableBits R r w link g ⟨c,j⟩) := rfl

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)

/-- The joined inputs, with the physical free literal and pin values, are
the actual prewired processor words at every public slot. -/
theorem physical_inputs (pin : Fin d → Bool) (ext : Exterior R r link → Bool) :
    h.bundle.joined (fun p _ => freeBits G pin p) (exteriorAssignments R r _ link g ext) =
      fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2 := by
  funext p j
  obtain ⟨s,rfl⟩ := h.bundle.ports.surjective p
  rw [Bundle.joined, Equiv.symm_apply_apply]
  let z := (Equiv.sumCongr (Equiv.refl (FreePort R r (G.program.length+t)))
    ((Equiv.refl Bool).prodCongr (cableBits R r (G.program.length+t) link g))) s
  change Bundle.slotValue _ _ s j =
    Prewire.publicBits G (physical.symm (physical (publicPortEquiv R r _ link z))).1 pin ext
      (physical.symm (physical (publicPortEquiv R r _ link z))).2
  rw [physical.symm_apply_apply, publicBits_at G pin ext z]
  cases s <;> rfl

/-- The contraction of this genuine post-sew network on the supplied
literals and pin equals the sum over the original physical exterior
variables, over any coefficient semiring. -/
theorem physical_value {S : Type*} [CommSemiring S] (T : N.Tables S) (pin : Fin d → Bool) :
    h.bundle.layout.value (h.bundle.tables T) (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, N.value T
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) := by
  rw [h.bundle.value]
  let eqv := exteriorAssignments R r (G.program.length+t) link g
  apply Fintype.sum_equiv eqv.symm
  intro y
  exact congrArg (N.value T) ((congrArg (h.bundle.joined _) (eqv.apply_symm_apply y).symm).trans
    (physical_inputs G h pin (eqv.symm y)))

/-- The same physical sum retains the unary owners and the formal
parameter and gadget factors that the cube evaluator consumes. -/
theorem physical_tracked {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t0 : Tracked Team Param Gadget b N) (values : Gadget → E) (pin : Fin d → Bool) :
    ((h.bundle.tracked t0).valued values).tensor (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) :=
  physical_value G h (t0.valued values).table pin

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalGridBlockHosts.lean
section

/-! # Sewing the exterior fields at the retained hosts of the real bottom grids

The original host is determined by the team group and the block ordinal in
the public deck order. A shortening history's retained-site map gives the
final attachment of every port, even when several teams share a bottom box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch CellEntries
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (h : groups*copies = R+1)

/-- Number of original tiles in a bottom deck grid. -/
noncomputable abbrev tileCount (q depth : ℕ) := Fintype.card (Fin q → Deck (depth+2))

/-- Original integral processor block width for a bottom grid. -/
noncomputable abbrev inputBlockWidth (r n q depth : ℕ) := blockWidth (r*n) (tileCount q depth)

/-- The actual parallel array of repeated bottom wired grids with one
copy-sliced word per physical tile. -/
noncomputable abbrev groupedBottom :=
  Network.parallel fun _ : Fin groups =>
    (wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (tileCount q depth) => inputBlockWidth r n q depth) order copies

variable (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies * inputBlockWidth r n q depth))
    (retain : Retains (groupedBottom G q depth order position groups copies) L)

/-- The exterior blocks of a compressed grouped pack are hosted at the images
of their actual bottom grid tiles under the history's retained-site map. -/
noncomputable def blockHosts
    (retain : Retains (groupedBottom G q depth order position groups copies) L) :
    BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
      (FineView.layout L (groupedLane G (tileCount q depth) Fintype.card_pos groups copies h))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (inputBlockWidth r n q depth) := by
  refine ⟨fun z => retain.site ⟨(teamBlocks groups copies h z.1).1,
    baseHost (S := Fin q → Deck (depth+2)) order z.2⟩,?_⟩
  intro p
  change L.attach (groupedLane G (tileCount q depth) Fintype.card_pos groups copies h p).1 = _
  rw [retain.attach]
  have hp : rawBlock (w := G.program.length+t) (link := link) (inputBlockWidth r n q depth) p =
      (p.1,(teamOrdinal p).val / inputBlockWidth r n q depth) := by
    rw [teamOrdinal_val]
    rfl
  rw [hp]
  exact congrArg retain.site (grouped_attach G q depth order position groups copies h p)

/-- Sewing the real exterior intervals of the retained network contracts
each global exterior assignment once in the grouped polynomial tensor. -/
theorem compressed_tensor {Team Param Gadget K : Type*} [Fintype Team] [Fintype Param]
    [CommSemiring K] {b : ℕ} (t0 : Tracked Team Param Gadget b L) (values : Gadget → K)
    (pin : Fin pins → Bool) :
    let lane := groupedLane G (tileCount q depth) Fintype.card_pos groups copies h
    let hosts := blockHosts G q depth order position groups copies h L retain
    ((hosts.bundle.tracked (FineView.tracked L lane t0)).valued values).tensor
      (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (FineView.extend lane (fun p _ => Prewire.publicBits G p.1 pin ext p.2)) := by
  dsimp only
  exact physical_tracked G (blockHosts G q depth order position groups copies h L retain)
    (FineView.tracked L _ t0) values pin

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFreeNetwork.lean
section

/-! # The physically sewn pack with one free argument word per team and grid site

The immutable original processor ordinals give the lanes. The attained shortening
history supplies the receiving host. Every power use and every coefficient are
retained after replacing the individual free leaves by their grouped argument words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries
open scoped Classical BigOperators

variable {D R r w link V g : ℕ} {P Cable : Type} [Fintype Cable] {width : Cable → ℕ}
    {N : Network D P (fun _ => 1)} (B : Bundle N (FreePort R r w) Cable width)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- Terminal grouped network in the physical team-major grid-site order. -/
abbrev Bundle.freeGroups (hosts : FreeBlock R V → N.Site) :=
  B.layout.packExternal (fun _ : FreeBlock R V => g) hosts

/-- A retained site carries precisely the same free processor bits as its original
grid-site interval. The paired exterior ends have already become cables. -/
theorem Bundle.free_aligned {N₀ : Network D P (fun _ => 1)} (ret : Retains N₀ N)
    (physical : PublicPort R r w link ≃ P) (hosts : FreeBlock R V → N₀.Site)
    (leaves : ∀ p, N₀.attach (physical p) = hosts (publicLane hg room p).1)
    (named : ∀ p, B.ports (.inl p) = physical (publicPortEquiv R r w link (.inl p))) :
    ∀ p, ret.site (hosts (freeLane hg room p).1) = B.layout.attach p := by
  intro p
  change ret.site (hosts (publicLane hg room (publicPortEquiv R r w link (.inl p))).1) = N.attach (B.ports (.inl p))
  rw [named,ret.attach,leaves]

/-- The native slot table may leave unaddressed exterior and tail lanes arbitrary.
Every supplied genuine bit has exactly its original selected value. -/
theorem readExternal_fill (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    Network.readExternal (fun _ : FreeBlock R V => g) (freeLane hg room) (fillFree hg room input unused) =
      (fun p _ => input p) := by
  funext p _
  exact fillFree_read hg room input unused p

/-- Grouping the post-sewing argument rows preserves the full tracked tensor with
all of its named unary occurrences and the sum over the physical exterior cables. -/
theorem Bundle.grouped_tensor {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    [CommSemiring E] {b : ℕ} (t : Tracked Team Param Gadget b N) (values : Gadget → E)
    (hosts : FreeBlock R V → N.Site) (aligned : ∀ p, hosts (freeLane hg room p).1 = B.layout.attach p)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    ((((B.tracked t).packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) hosts aligned).valued values).tensor
      (fillFree hg room input unused)) =
    ∑ y : Ports width, (t.valued values).tensor (B.joined (fun p _ => input p) y) := by
  have val := B.layout.value_packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) hosts aligned
    ((B.tracked t).valued values).table (fillFree hg room input unused)
  rw [readExternal_fill hg room] at val
  exact val.trans (B.tracked_tensor t values _)

/-- One public argument descriptor per original team and grid site, irrespective
of the number of literal and pinned bits on that site. -/
theorem freeGroups_port_count (R V : ℕ) : Fintype.card (FreeBlock R V) = (R+1)*V := by simp [FreeBlock]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFreePhysical.lean
section

/-! # Contraction at the actual grouped literal and pinned processor slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction ParseBatch
open scoped Classical BigOperators

variable {R r w link V g D : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- Select the actual stored host of a named original grid block. -/
def BlockHosts.groupOwner (a : FreeBlock R V) : N.Site := h.host (a.1,a.2.val)

/-- The sewn network and the free slot packing use the same retained original
grid-block host at every literal and pin bit. -/
theorem BlockHosts.groupAligned (p : FreePort R r w) :
    h.groupOwner (freeLane hg room p).1 = h.bundle.layout.attach p := by
  let u := publicPortEquiv R r w link (.inl p)
  change h.host (u.1,(teamOrdinal u).val/g) = N.attach (physical u)
  rw [h.attach,teamOrdinal_val]
  rfl

/-- The fully sewn and grouped network retains every tracked use bit and tag. -/
noncomputable def BlockHosts.grouped {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {b : ℕ} (t : Tracked Team Param Gadget b N) :=
  (h.bundle.tracked t).packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner (h.groupAligned hg room)

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

/-- Whatever bits the receiver stores in exterior gaps or padding, the contraction
reads exactly its actual free-field deliveries and sums over all real exterior wire
assignments. No branch depends on the contents of an unused lane. -/
theorem physical_grouped {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t0 : Tracked Team Param Gadget b N) (values : Gadget → E) (pin : Fin d → Bool)
    (bank : Ports (fun _ : FreeBlock R V => g))
    (delivered : ∀ p, bank (freeLane hg room p).1 (freeLane hg room p).2 = freeBits G pin p) :
    ((h.grouped hg room t0).valued values).tensor bank =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) := by
  have eq : Network.readExternal _ (freeLane hg room) bank = fun p _ => freeBits G pin p :=
    funext fun p => funext fun _ => delivered p
  have val := h.bundle.layout.value_packExternal (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) ((h.bundle.tracked t0).valued values).table bank
  rw [eq] at val
  exact val.trans (physical_tracked G h t0 values pin)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewFactory.lean
section

/-! # Exterior sewing for a physical packing factory

The public factory fixes the exact history index and final layout. Two
properties of its geometry enter this construction: the actual site map
retaining each input attachment, and the sum of its tagged terms over those
same attained histories. Cable order within an epoch can therefore be
chosen by the factory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {D : ℕ} {K E : Type} [Field K] [Field E] (F : Factory D K)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ)
    (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ} (deep : F.floor+1+F.drop*T ≤ start) (count : F.fan^T*copies = R+1)
    (bottom : F.State (fun _ : Fin (GridHosts.tileCount axes gridDepth) =>
      copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- The retained input vertices in each actual flattened output of the public factory. -/
abbrev FactoryHosts :=
  ∀ q : (F.histories deep bottom T).Index,
    Retains (parallelPacks (fun _ : Fin (F.fan^T) => bottom.pack)).layout
      (flattenPack T ((F.histories deep bottom T).term q).pack).layout

variable (hosts : FactoryHosts F axes gridDepth deep bottom)
    {Team Owners Param Gadget Hidden : Type}
    [Fintype Team] [Fintype Owners] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (tags : ∀ (q : (F.histories deep bottom T).Index) (_ : Fin (F.fan^T) → Hidden),
      Tracked Owners Param Gadget exp ((F.histories deep bottom T).term q).pack.layout)

/-- The actual grouped network and its private tables for one public history
and one array of private bottom choices. All exterior wires connect the
stored hosts of the original ordered processor fields. -/
noncomputable def factorySewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (F.histories deep bottom T).Index) (z : Fin (F.fan^T) → Hidden) :=
  let L := (flattenPack T ((F.histories deep bottom T).term q).pack).layout
  let retained := (Retains.parallel (fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm)).trans (hosts q)
  let h := GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos (F.fan^T) copies count
  h.grouped hg (GridHosts.gridRoom G Fintype.card_pos) (FineView.tracked L lane (tags q z).flat)

/-- The physical processor words of this particular grouped exterior assignment. -/
noncomputable def factoryInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth)
    Fintype.card_pos (F.fan^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

/-- Each bottom copy reads the original team and processor at the actual
grid lane under either physical factory. -/
theorem factoryInputs_read (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (i : Fin (F.fan^T)) (c : Fin copies) (v : Fin r × Fin (Prewire.publicWidth G)) :
    let V := GridHosts.tileCount axes gridDepth
    let g := GridHosts.inputBlockWidth r n axes gridDepth
    let lane := Network.repeatLane (fun _ : Fin V => g) (GridHosts.wiredLane G V Fintype.card_pos) copies (c,v)
    factoryInputs F G axes gridDepth count pin ext (i,lane.1) lane.2 =
      Prewire.publicBits G ((GridHosts.teamBlocks (F.fan^T) copies count).symm (i,c)) pin ext v :=
  GridHosts.grouped_publicBits G Fintype.card_pos (F.fan^T) copies count pin ext i c v

set_option maxHeartbeats 2000000 in
/-- A factory's own tagged history expansion remains exact after connecting
the physical shared exterior bits and supplying the delivered literals and
pin. Both sides use the original layout and the same public histograms. -/
theorem sum_factory_sewn (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)
    (values : Gadget → E)
    (expansion : ∀ x : Ports (fun _ : Fin (F.fan^T) × Fin (GridHosts.tileCount axes gridDepth) =>
        copies*GridHosts.inputBlockWidth r n axes gridDepth),
      (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
        ∑ q : (F.histories deep bottom T).Index, ∑ z : Fin (F.fan^T) → Hidden,
          ((tags q z).flat.valued values).tensor x)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin (F.fan^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p => factoryInputs F G axes gridDepth count pin ext (i,p))) =
    ∑ q : (F.histories deep bottom T).Index, ∑ z : Fin (F.fan^T) → Hidden,
      ((factorySewnTerm F G axes gridDepth order position deep count bottom installed hosts tags hg q z).valued values).tensor bank := by
  let H := F.histories deep bottom T
  let input := factoryInputs F G axes gridDepth count pin
  let term := fun (q : H.Index) (z : Fin (F.fan^T) → Hidden) (ext : Exterior R r link → Bool) =>
    ((tags q z).flat.valued values).tensor (input ext)
  calc
    _ = ∑ ext, ∑ q : H.Index, ∑ z : Fin (F.fan^T) → Hidden, term q z ext :=
      Finset.sum_congr rfl fun ext _ => expansion (input ext)
    _ = ∑ q : H.Index, ∑ z : Fin (F.fan^T) → Hidden, ∑ ext, term q z ext := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro z _
      let L := (flattenPack T (H.term q).pack).layout
      let retained := (Retains.parallel (fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm)).trans (hosts q)
      let h := GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained
      let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos (F.fan^T) copies count
      exact (physical_grouped G h hg (GridHosts.gridRoom G Fintype.card_pos)
        (FineView.tracked L lane (tags q z).flat) values pin bank delivered).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTapeBottom.lean
section

/-! # Grouped bottom substitution on the actual programmed tape and team wires -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts PhysicalEpochs VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r pins link k D q depth a regs w e width s copies groups : ℕ}
    (count : groups*copies = R+1)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w e width ≤ k+1)
    {order : Fin (tileCount q depth) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

private theorem product_teams {teams packs copies : ℕ} {E : Type*} [CommMonoid E]
    (e : Fin packs × Fin copies ≃ Fin teams) (v : Fin teams → E) :
    (∏ i, v i) = ∏ j, ∏ c, v (e (j,c)) := by
  have h := e.prod_comp v
  rw [Fintype.prod_prod_type] at h
  exact h.symm

/-- On all later literal tails, the true initial bundles' polynomial tensor
sum equals the substituted row of the physical input layout. The exterior
wire choices are shared across teams and the interior wires have already
been summed separately inside each routed verifier. -/
theorem tape_groups {Gadget E : Type} [Field E] (values : Gadget → E)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (pin : Fin pins → Bool) :
    let G := tapeWiring p free (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width))
      pins link (k+1) fit
    substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ i : Fin (groups), ∑ z : Fin copies → W.Hidden position,
        ((W.bundle position copies z).valued values).tensor (fun b =>
          FineView.extend (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count)
            (fun p _ => publicBits G p.1 pin ext p.2) (i,b)) := by
  intro G
  let state : ParseTable.State (Fin (k+1) × Bool) s := 0
  let d := Fin.last k
  rw [substituted_wired_queries]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  let team := (teamBlocks (groups) copies count).symm
  let value := fun u => MvPolynomial.map (Int.castRingHom E)
    (∑ int : Wires.Edge r regs w e width → Bool, ∏ j : Fin r, labelQuery d state (G.word pin ext int u j))
  refine Eq.trans ?_ ((product_teams team value).trans ?_)
  · apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro u _
    apply congrArg (MvPolynomial.map (Int.castRingHom E))
    exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  apply Finset.prod_congr rfl
  intro i _
  let y := fun b => FineView.extend (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count)
            (fun p _ => publicBits G p.1 pin ext p.2) (i,b)
  let fields := fun c => publicBits G (team (i,c)) pin ext
  refine Eq.trans ?_ (W.bundle_read position values copies y fields
    (fun c v => grouped_publicBits G Fintype.card_pos (groups) copies count pin ext i c v)).symm
  apply Finset.prod_congr rfl
  intro c _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  refine Eq.trans ?_ ((wired_queries_actual G d state (team (i,c)) pin ext).symm.trans ?_)
  · exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

/-- Apply the grouped-input identity to the row-major leaves of an actual
public site factory, with the same program and literal field on both sides. -/
theorem tape_bottom {K : Type} [Field K] (F : Factory D K) {T : ℕ} (count : F.fan^T*copies = R+1)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w e width ≤ k+1)
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget E : Type} [Field E] (values : Gadget → E)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (pin : Fin pins → Bool) :
    let G := tapeWiring p free (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width))
      pins link (k+1) fit
    substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ i : Fin (F.fan^T), ∑ z : Fin copies → W.Hidden position,
        ((W.bundle position copies z).valued values).tensor (fun b =>
          factoryInputs F G q depth count pin ext (i,b)) :=
  W.tape_groups count p fit position values free pin

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOuterReplay.lean
section

/-! # Independent private assignments on the public outer tree of site epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Outer

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

universe u

variable {D K b : ℕ} {P Team Param Gadget Hidden E : Type} [Fintype Team] [Fintype Param]
    [Fintype Hidden] [Field E] {bits : P → ℕ} {A : ℕ → Type u}
    (layout : ∀ n, A n → Network D (Port K P n) (width bits K n))
    (bottom : A 0) (epoch : ∀ n, (Fin K → A n) → ProfileSum (A (n+1)))

/-- Row-major enumeration of the original batches after these packing stages. -/
local instance {n : ℕ} : Fintype (Port K Team n) := Replay.batchFinite K Team n

/-- The local evaluator for one actual site epoch, with a separate
conditioned tagged table for every child. `SiteReplay.term` supplies this
map on the geometric execution and its attained profile index. -/
abbrev Advance :=
  ∀ n (child : Fin K → A n),
    (∀ i, Tracked (Port K Team n) Param Gadget b (layout n (child i))) →
    (q : (epoch n child).Index) →
      Tracked (Port K Team (n+1)) Param Gadget b (layout (n+1) ((epoch n child).term q))

variable (base : Hidden → Tracked Team Param Gadget b (layout 0 bottom))
    (advance : Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := b) layout epoch)

/-- Replay the very same public epoch index used by the packing procedure.
The independently supplied bottom private strings are indexed row-major. -/
noncomputable def term : (n : ℕ) → (Fin (K^n) → Hidden) →
    (q : (packHistory bottom epoch n).Index) →
      Tracked (Port K Team n) Param Gadget b (layout n ((packHistory bottom epoch n).term q))
  | 0, z, _ => base (z 0)
  | n+1, z, q =>
    let h := packHistory bottom epoch n
    let child := fun i : Fin K => h.term (q.1 i)
    let tagged := fun i : Fin K => term n (fun j => z (copyIndex K n (i,j))) (q.1 i)
    advance n child tagged q.2

omit [Fintype Hidden] in
/-- The product over the conditioned inputs is the sum over exactly the
public profile histories returned by the recursive outer packing procedure. -/
theorem sum_terms (values : Gadget → E) (top : ℕ)
    (exact : ∀ n, n < top → ∀ child tagged x, (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance n child tagged q).valued values).tensor x)
    (n : ℕ) (hn : n ≤ top) (z : Fin (K^n) → Hidden) (x : Ports (fun q : Fin (K^n) × P => bits q.2)) :
    (∏ i, ((base (z i)).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((term layout bottom epoch base advance n z q).valued values).tensor
        (nestedPorts bits K n x) := by
  induction n with
  | zero =>
    exact (Fintype.prod_unique (fun i : Fin 1 => ((base (z i)).valued values).tensor (fun p => x (i,p)))).trans
      (Fintype.sum_unique (fun _ : PUnit => ((base (z 0)).valued values).tensor (fun p => x (0,p)))).symm
  | succ n ih =>
    let h := packHistory bottom epoch n
    let val := fun i : Fin (K^(n+1)) => ((base (z i)).valued values).tensor (fun p => x (i,p))
    have flat := (copyIndex K n).prod_comp val
    rw [Fintype.prod_prod_type] at flat
    refine flat.symm.trans ?_
    let z' := fun (i : Fin K) (j : Fin (K^n)) => z (copyIndex K n (i,j))
    let x' := fun (i : Fin K) (p : Fin (K^n) × P) => x (copyIndex K n (i,p.1),p.2)
    trans ∏ i : Fin K, ∑ q : h.Index,
      ((term layout bottom epoch base advance n (z' i) q).valued values).tensor (nestedPorts bits K n (x' i))
    · exact Finset.prod_congr rfl fun i _ => ih (by omega) (z' i) (x' i)
    rw [Fintype.prod_sum]
    change _ = ∑ q : Σ c : Fin K → h.Index, (epoch n (fun i => h.term (c i))).Index, _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact exact n (by omega) (fun i => h.term (c i))
      (fun i => term layout bottom epoch base advance n (z' i) (c i)) (nestedPorts bits K (n+1) x)

/-- Sum over all fine inputs as well, commuting the finite hidden choices
past the public profile enumeration. This order matches a processor that
chooses the common public history before reading private cell factors. -/
theorem sum_private_and_public (values : Gadget → E) (top : ℕ)
    (exact : ∀ n, n < top → ∀ child tagged x, (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance n child tagged q).valued values).tensor x)
    (n : ℕ) (hn : n ≤ top) (x : Ports (fun q : Fin (K^n) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z : Fin (K^n) → Hidden, ((term layout bottom epoch base advance n z q).valued values).tensor
        (nestedPorts bits K n x) := by
  rw [Fintype.prod_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => sum_terms layout bottom epoch base advance values top exact n hn z x

end Diagonal.CellEntries.Outer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFactoryReplay.lean
section

/-! # Tagged replay on an arbitrary physical factory's own output indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.FactoryReplay

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs
open scoped BigOperators Classical

variable {D exp : ℕ} {K E Team Param Gadget P Hidden : Type}
    [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P]
    {bits : P → ℕ} (F : Factory D K) {T start : ℕ} (deep : F.floor+1+F.drop*T ≤ start)

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance {n : ℕ} : Fintype (Port F.fan Team n) := Replay.batchFinite F.fan Team n

/-- Tagged output on the very same index returned by the geometric factory. -/
abbrev Emit := ∀ (t : ℕ) (ht : t < T) (child : Fin F.fan → F.State bits start t)
  (_tagged : ∀ i, Tracked (Port F.fan Team t) Param Gadget exp (child i).pack.layout)
  (j : Fin (F.output deep ht child).terms), Tracked (Port F.fan Team (t+1)) Param Gadget exp
    ((F.output deep ht child).pack j).layout

variable (emit : Emit (Team := Team) (Param := Param) (Gadget := Gadget) (exp := exp) (bits := bits) F deep)

private def move {A : Type*} {V : A → Type*} {p q : ProfileSum A} (h : p = q)
    (terms : ∀ j : p.Index, V (p.term j)) : ∀ j : q.Index, V (q.term j) := h ▸ terms

private theorem sum_move {A R : Type*} [AddCommMonoid R] {V : A → Type*} {p q : ProfileSum A}
    (h : p = q) (terms : ∀ j : p.Index, V (p.term j)) (eval : ∀ a, V a → R) :
    (∑ j, eval (q.term j) (move h terms j)) = ∑ j, eval (p.term j) (terms j) := by cases h; rfl

/-- Insert the tagged arithmetic terms at the corresponding factory node.
There are no public histories beyond the chosen terminal level. -/
noncomputable def advance : Outer.Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := exp)
    (fun _ (p : F.State bits start _) => p.pack.layout) (F.epoch deep) := by
  intro t child tagged
  let V := fun p : F.State bits start (t+1) => Tracked (Port F.fan Team (t+1)) Param Gadget exp p.pack.layout
  by_cases ht : t < T
  · exact move (V := V) (dite_eq_left ht : F.epoch deep t child = _).symm (emit t ht child tagged)
  · exact move (V := V) (dite_eq_right ht : F.epoch deep t child = _).symm (fun j : Empty => j.elim)

variable (values : Gadget → E)
    (correct : ∀ t ht child tagged x,
      (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((emit t ht child tagged j).valued values).tensor x)

include correct in
private theorem advance_sum (t : ℕ) (ht : t < T) (child : Fin F.fan → F.State bits start t)
    (tagged : ∀ i, Tracked (Port F.fan Team t) Param Gadget exp (child i).pack.layout)
    (x : Ports (width bits F.fan (t+1))) :
    (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance F deep emit t child tagged q).valued values).tensor x := by
  let V := fun p : F.State bits start (t+1) => Tracked (Port F.fan Team (t+1)) Param Gadget exp p.pack.layout
  let v := fun p (w : V p) => (w.valued values).tensor x
  refine (correct t ht child tagged x).trans ?_
  unfold advance
  rw [dite_eq_left ht]
  exact (sum_move (V := V) (dite_eq_left ht : F.epoch deep t child = _).symm (emit t ht child tagged) v).symm

variable [Fintype Hidden] (bottom : F.State bits start 0) (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

/-- The terminal tagged term before flattening, with its own private bottom assignments. -/
noncomputable def terminal (q : (F.histories deep bottom T).Index) (z : Fin (F.fan^T) → Hidden) :
    Tracked (Port F.fan Team T) Param Gadget exp ((F.histories deep bottom T).term q).pack.layout :=
  Outer.term (fun _ (p : F.State bits start _) => p.pack.layout) bottom (F.epoch deep) base
    (advance F deep emit) T z q

include correct in
/-- On the very histories and public layouts of the factory, with any actual
proved local arithmetic replay, independent private input choices can be
summed after the public histogram. -/
theorem terminal_sum (x : Ports (fun q : Fin (F.fan^T) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z, ((terminal F deep emit bottom base q z).flat.valued values).tensor x :=
  Outer.sum_private_and_public (fun _ (p : F.State bits start _) => p.pack.layout)
    bottom (F.epoch deep) base (advance F deep emit) values T
    (advance_sum F deep emit values correct) T le_rfl x

end Diagonal.CellEntries.FactoryReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewPhysicalVolume.lean
section

/-! # Physical partner-rank cables in Proposition 7.2

At one initial site of one team, the ordered intervals for the actual
processor and skipped partner rank use at most four public cable records
and at most one block of bit incidences. After the epochs, each exterior
bit contributes at most one unit of intercell width regardless of which
cells received its two ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical


variable {R r : ℕ} (literal stride link g : ℕ)

/-- Positive intervals add at most four public exterior descriptors per site and copy. -/
theorem physical_ends_per_block (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link)
    (u : Fin (R+1)) (s : ℕ) :
    (univ.filter fun x : Bool × Pieces (fieldStart (r := r) literal stride link) g link =>
      fieldBlock literal stride link g x.2 x.1 = (u,s)).card ≤ 4 := by
  exact ends_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg small u s

/-- The sum of the widths of all exterior ends at one site fits its real block. -/
theorem physical_width_per_block (fits : R*link ≤ stride) (hg : 0 < g) (u : Fin (R+1)) (s : ℕ) :
    (∑ x : {x : Bool × Pieces (fieldStart (r := r) literal stride link) g link //
      fieldBlock literal stride link g x.2 x.1 = (u,s)}, pieceWidth _ _ x.val.2) ≤ g := by
  exact width_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg u s

/-- Counting both ends of each physical exterior bit gives exactly the per-team
link incidence summed over the teams. -/
theorem twice_physical_width :
    2 * (∑ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link, pieceWidth _ _ c) =
      (R+1)*(r*R*link) := by
  have h := Fintype.card_congr (endpointEquiv R)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  rw [sum_pieceWidth,Fintype.card_prod,Fintype.card_fin]
  calc
    2 * (Fintype.card (Routing.Block (R+1)) * r * link) =
      (2 * Fintype.card (Routing.Block (R+1))) * r * link := by ring
    _ = _ := by rw [h]; ring

variable {D : ℕ} {P Free : Type} {N : Network D P (fun _ => 1)}
variable (B : Bundle N Free (Pieces (fieldStart (R := R) (r := r) literal stride link) g link)
    (pieceWidth _ _))

/-- Exact bound on the two kinds of exterior cable records at a concrete initial
block, even when the endpoint carrying the corresponding fine input is renamed. -/
theorem Bundle.physical_endRecords (block : N.Site → Fin (R+1) × ℕ)
    (stored : ∀ c a, block (B.endpoint c a) = fieldBlock literal stride link g c a)
    (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link) (u : Fin (R+1)) (s : ℕ)
    (expanded : Bool) :
    B.endRecords expanded (fun v => block v = (u,s)) ≤ 4 + if expanded then g else 0 := by
  let A := Bool × Pieces (fieldStart (R := R) (r := r) literal stride link) g link
  let pred (x : A) := fieldBlock literal stride link g x.2 x.1 = (u,s)
  have he : B.endRecords expanded (fun v => block v = (u,s)) =
      ∑ x : {x : A // pred x}, recordCost expanded (pieceWidth _ _ x.val.2) := by
    unfold Bundle.endRecords testedWidth
    simp only [stored]
    rw [← sum_filter]
    apply sum_subtype (p := pred)
    intro x
    simp only [mem_filter,mem_univ,true_and,pred]
  have hc := physical_ends_per_block (r := r) literal stride link g fits hg small u s
  have hw := physical_width_per_block (r := r) literal stride link g fits hg u s
  rw [he]
  have hn : Fintype.card {x : A // pred x} ≤ 4 := by simpa only [Fintype.card_subtype] using hc
  cases expanded
  · change (∑ _ : {x : A // pred x}, (1 : ℕ)) ≤ 4 + 0
    simpa only [sum_const,card_univ,nsmul_one,Nat.cast_id,Nat.add_zero] using hn
  · change (∑ x : {x : A // pred x}, (1 + pieceWidth _ _ x.val.2)) ≤ 4 + g
    rw [sum_add_distrib,sum_const,card_univ,nsmul_one,Nat.cast_id]
    exact Nat.add_le_add hn hw

/-- When the shortened internal cables fit the normalized budget and each team's
physical exterior incidence fits `X₀`, all intercell cables fit the bound of
Proposition 7.2(i). -/
theorem Bundle.physical_intercell_le {C : Type*} (cell : N.Site → C) (X₀ : ℕ)
    (inside : intercellWidth N cell ≤ (R+1)*X₀) (exterior : r*R*link ≤ X₀) :
    intercellWidth B.layout cell ≤ 2*(R+1)*X₀ := by
  have h := twice_physical_width (R := R) (r := r) literal stride link g
  have hb := Nat.mul_le_mul_left (R+1) exterior
  have hi := B.intercell_le cell
  rw [show 2*(R+1)*X₀ = 2*((R+1)*X₀) by ring]
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewGlobalRecords.lean
section

/-! # Total number of live exterior cable descriptors

The half-open address ranges of all processors fit inside the initial site
blocks. Counting the records in each block counts every occupied interval
twice, once at each of its ordered ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {R r : ℕ} (literal stride link g : ℕ)

/-- The site block of each stored end exists inside the public array of sites. -/
theorem fieldBlock_lt (V : ℕ) (hg : 0 < g) (fit : literal + R*link ≤ stride) (room : r*stride ≤ V*g)
    (c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link) (a : Bool) :
    (fieldBlock literal stride link g c a).2 < V := by
  let j : Fin (pieceWidth _ _ c) := ⟨0,pieceWidth_pos _ _ c⟩
  rw [fieldBlock_bit literal stride link g c a j]
  apply (Nat.div_lt_iff_lt_mul hg).mpr
  have h₁ := Nat.mul_le_mul_right link (Nat.succ_le_of_lt (fieldRank c.1.1 a).isLt)
  have h₂ := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt c.1.2.isLt)
  have h₃ := (pieceOffset _ _ c j).isLt
  rw [Nat.succ_mul] at h₁ h₂
  omega

/-- The true number of occupied cable intervals is at most twice the total
number of initial sites across the teams. -/
theorem physical_pieces_le (V : ℕ) (hg : 0 < g) (small : g ≤ link) (fit : literal + R*link ≤ stride)
    (room : r*stride ≤ V*g) :
    Fintype.card (Pieces (fieldStart (R := R) (r := r) literal stride link) g link) ≤ 2*((R+1)*V) := by
  let C := Pieces (fieldStart (R := R) (r := r) literal stride link) g link
  let addr (x : Bool × C) := fieldBlock literal stride link g x.2 x.1
  let loc (x : Bool × C) : Fin (R+1) × Fin V :=
    ((addr x).1,⟨(addr x).2,fieldBlock_lt _ _ _ _ V hg fit room x.2 x.1⟩)
  have iff (x : Bool × C) (y : Fin (R+1) × Fin V) : loc x = y ↔ addr x = (y.1,y.2.val) := by
    constructor
    · rintro rfl; rfl
    · intro h
      have ht := congrArg Prod.fst h
      have hs := congrArg Prod.snd h
      exact Prod.ext ht (Fin.ext hs)
  have hs (y : Fin (R+1) × Fin V) : (univ.filter fun x => loc x = y).card ≤ 4 := by
    simp only [iff]
    exact physical_ends_per_block (r := r) literal stride link g (by omega) hg small y.1 y.2.val
  have h : (∑ y : Fin (R+1) × Fin V, (univ.filter fun x => loc x = y).card) = 2*Fintype.card C := by
    simpa using sum_card_fiberwise_eq_card_filter (univ : Finset (Bool × C)) univ loc
  have hz := sum_le_sum fun y (_ : y ∈ univ) => hs y
  rw [h] at hz
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hz
  change Fintype.card C ≤ _
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewCellBudget.lean
section

/-! # Records charged at the true final cells after exterior sewing

Different teams in one bottom bundle retain the same physical site. The
bounds below sum by the original team and block, allowing all their
images to coincide in the final cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped BigOperators Classical

variable {D R r w link g V : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (small : g ≤ link) (room : r*(2*w+R*link) ≤ V*g)

private def originKey (c : Bool × Cables R r w link g) : FreeBlock R V :=
  let a := fieldBlock w (2*w+R*link) link g c.2 c.1
  (a.1,⟨a.2,fieldBlock_lt _ _ _ _ V hg (by omega) room c.2 c.1⟩)

private theorem originKey_iff (c : Bool × Cables R r w link g) (a : FreeBlock R V) :
    originKey hg room c = a ↔ fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val) := by
  constructor
  · rintro rfl
    rfl
  · intro he
    have ht : (fieldBlock w (2*w+R*link) link g c.2 c.1).1 = a.1 := congrArg Prod.fst he
    have hs : (fieldBlock w (2*w+R*link) link g c.2 c.1).2 = a.2.val := congrArg Prod.snd he
    exact Prod.ext ht (Fin.ext hs)

include small in
private theorem perBlock (a : FreeBlock R V) (expanded : Bool) :
    (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
      recordCost expanded (cableWidth c.val.2)) ≤ 4 + if expanded then g else 0 := by
  let pred := fun c : Bool × Cables R r w link g =>
    fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val)
  let eqv := Equiv.subtypeEquivRight (fun c => originKey_iff hg room c a)
  have reorder :
      (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
        recordCost expanded (cableWidth c.val.2)) =
      ∑ c : {x // pred x}, recordCost expanded (cableWidth c.val.2) :=
    Fintype.sum_equiv eqv _ _ (fun _ => rfl)
  have hc : Fintype.card {x // pred x} ≤ 4 := by
    simpa only [Fintype.card_subtype] using
      physical_ends_per_block (r := r) w (2*w+R*link) link g (by omega) hg small a.1 a.2.val
  have hw := physical_width_per_block (r := r) w (2*w+R*link) link g (by omega) hg a.1 a.2.val
  rw [reorder]
  cases expanded
  · change (∑ _ : {x // pred x}, (1 : ℕ)) ≤ 4+0
    simpa using hc
  · change (∑ c : {x // pred x}, (1+cableWidth c.val.2)) ≤ 4+g
    rw [sum_add_distrib,sum_const,card_univ,nsmul_one,Nat.cast_id]
    exact Nat.add_le_add hc hw

include hg small room in
/-- At an arbitrary set of final host vertices, charge the exterior
incidences to the original team and block of each end. -/
theorem BlockHosts.endRecords_cell (expanded : Bool) (test : N.Site → Prop) :
    h.bundle.endRecords expanded test ≤
      testedWidth (fun _ : FreeBlock R V => 4 + if expanded then g else 0)
        (fun a => test (h.groupOwner a)) := by
  let A := Bool × Cables R r w link g
  let key := originKey (R := R) (r := r) (w := w) (link := link) hg room
  let val := fun c : A => if test (h.bundle.endpoint c.2 c.1) then recordCost expanded (cableWidth c.2) else 0
  have atKey (c : A) : h.bundle.endpoint c.2 c.1 = h.groupOwner (key c) := rfl
  change (∑ c : A, val c) ≤ ∑ a : FreeBlock R V, if test (h.groupOwner a) then _ else 0
  rw [← Fintype.sum_fiberwise key val]
  apply Finset.sum_le_sum
  intro a _
  have same (x : {x : A // key x = a}) : h.bundle.endpoint x.val.2 x.val.1 = h.groupOwner a :=
    (atKey x.val).trans (congrArg h.groupOwner x.property)
  by_cases ha : test (h.groupOwner a)
  · simp only [val,same,ite_eq_left ha]
    exact perBlock hg small room a expanded
  · simp only [val,same,ite_eq_right ha,sum_const_zero,le_refl]

include hg small room in
/-- The true compact network costs the unchanged boxes and internal cables,
plus at most five public records and two blocks of bits for each retained
team and original site in the cell. -/
theorem BlockHosts.grouped_cell (expanded : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R V) (fun _ => g))
        expanded prior payload test ≤
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : FreeBlock R V => 5 + if expanded then 2*g else 0)
          (fun a => test (h.groupOwner a)) := by
  have before := h.bundle.localRecords_layout expanded prior payload test
  let free := testedWidth (fun _ : FreePort R r w => recordCost expanded 1)
    (fun f => test (N.attach (h.bundle.ports (.inl f))))
  change boxCableRecords h.bundle.layout expanded prior payload test + free =
    boxCableRecords N expanded prior payload test + free + h.bundle.endRecords expanded test at before
  have boxes : boxCableRecords h.bundle.layout expanded prior payload test =
      boxCableRecords N expanded prior payload test + h.bundle.endRecords expanded test := by omega
  change boxCableRecords h.bundle.layout expanded prior payload test +
    testedWidth (fun _ : FreeBlock R V => recordCost expanded g) (fun a => test (h.groupOwner a)) ≤ _
  rw [boxes, Nat.add_assoc]
  apply Nat.add_le_add_left
  refine (Nat.add_le_add_right (h.endRecords_cell hg small room expanded test) _).trans ?_
  unfold testedWidth
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (h.groupOwner a) <;> cases expanded <;> simp [ha,recordCost]
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewGroupedBudget.lean
section

/-! # Per-cell sewing costs on the actual group of repeated bottom grids -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Shortening Packing Packing.DeckGrid TeamContraction
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (tileCount q depth) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies*inputBlockWidth r n q depth))
    (ret : Retains (groupedBottom G q depth order position groups copies) L)

/-- The repeated teams in one bottom bundle use the original grouped
port of that bundle and tile at the true compressed vertex. -/
theorem groupOwner_eq (a : FreeBlock R (tileCount q depth)) :
    (blockHosts G q depth order position groups copies count L ret).groupOwner a =
      L.attach ((teamBlocks groups copies count a.1).1,a.2) := by
  rw [ret.attach]
  change ret.site ⟨_,baseHost (S := Fin q → Deck (depth+2)) order a.2.val⟩ = ret.site ⟨_,order a.2⟩
  rw [baseHost_val]

variable (h : BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
    (FineView.layout L (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count))
    (Equiv.refl (PublicPort R r (G.program.length+t) link)) (inputBlockWidth r n q depth))
    (owner : ∀ a : FreeBlock R (tileCount q depth),
      h.groupOwner a = L.attach ((teamBlocks groups copies count a.1).1,a.2))

include owner in
private theorem sum_owners (k : ℕ) (test : L.Site → Prop) :
    testedWidth (fun _ : FreeBlock R (tileCount q depth) => k)
      (fun a => test (h.groupOwner a)) =
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => copies*k) (fun a => test (L.attach a)) := by
  let Y := Fin groups × Fin (tileCount q depth)
  let pair := (teamBlocks groups copies count).trans (Equiv.prodComm _ _)
  let eqv : FreeBlock R (tileCount q depth) ≃ Fin copies × Y :=
    (pair.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let f := fun a : Y => if test (L.attach a) then k else 0
  unfold testedWidth
  calc
    _ = ∑ z : Fin copies × Y, f z.2 := by
      apply Fintype.sum_equiv eqv
      intro a
      change (if test (h.groupOwner a) then k else 0) = f (eqv a).2
      rw [owner a]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Fin copies, ∑ a : Y, f a) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hp : test (L.attach a) <;> simp [f,hp]

include owner in
/-- On a chosen final cell, charge all exterior cable ends and all literal
and pin groups against the true grouped input ports retained in that cell.
No counted address represents a different original team. -/
theorem grouped_records_of_owner (hg : 0 < inputBlockWidth r n q depth) (small : inputBlockWidth r n q depth ≤ link)
    (expanded : Bool) (prior payload : L.Site → ℕ) (test : L.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) expanded prior payload test ≤
      (if expanded then 7 else 5*copies) * localRecords L expanded prior payload test := by
  let g := inputBlockWidth r n q depth
  let room := gridRoom G (V := tileCount q depth) Fintype.card_pos
  have hbound := h.grouped_cell hg small room expanded prior payload test
  refine hbound.trans ?_
  rw [sum_owners G q depth groups copies count L h owner]
  let factor := if expanded then 7 else 5*copies
  have hc : 0 < copies := by
    by_contra! hx
    have : copies = 0 := by omega
    simp [this] at count
  have hf : 1 ≤ factor := by
    cases expanded <;> simp [factor]
    omega
  have hbox : boxCableRecords L expanded prior payload test ≤ factor * boxCableRecords L expanded prior payload test :=
    Nat.le_mul_of_pos_left _ hf
  change boxCableRecords L expanded prior payload test + _ ≤ factor *
    (boxCableRecords L expanded prior payload test +
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => recordCost expanded (copies*g))
        (fun a => test (L.attach a)))
  rw [Nat.mul_add factor (boxCableRecords L expanded prior payload test) _]
  apply Nat.add_le_add hbox
  unfold testedWidth
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (L.attach a)
  · simp only [ite_eq_left ha]
    cases expanded
    · simp [factor,recordCost]
      omega
    · change copies * (5+2*g) ≤ 7*(1+copies*g)
      have hn : copies ≤ copies*g := Nat.le_mul_of_pos_right _ hg
      nlinarith
  · simp [ha]

/-- Specialization to the block hosts retained from the original repeated bottom grids. -/
theorem grouped_records (hg : 0 < inputBlockWidth r n q depth) (small : inputBlockWidth r n q depth ≤ link)
    (expanded : Bool) (prior payload : L.Site → ℕ) (test : L.Site → Prop) :
    let h := blockHosts G q depth order position groups copies count L ret
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) expanded prior payload test ≤
      (if expanded then 7 else 5*copies) * localRecords L expanded prior payload test :=
  grouped_records_of_owner G q depth groups copies count L _ (groupOwner_eq G q depth order position groups copies count L ret)
    hg small expanded prior payload test

/-- Closing the physical exterior links adds at most the total per-team
incidence budget to the intercell width of the actual compressed pack. -/
theorem grouped_intercell_increment_of_hosts {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (exterior : r*R*link ≤ X₀) :
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ intercellWidth L cell + (R+1)*X₀ := by
  let w := G.program.length+t
  let g := inputBlockWidth r n q depth
  have full : 2*(∑ c : Cables R r w link g, cableWidth c) = (R+1)*(r*R*link) :=
    twice_physical_width (R := R) (r := r) w (2*w+R*link) link g
  have cap := Nat.mul_le_mul_left (R+1) exterior
  have sumBound : (∑ c : Cables R r w link g, cableWidth c) ≤ (R+1)*X₀ := by omega
  exact (h.bundle.intercell_le cell).trans (Nat.add_le_add_left sumBound _)

/-- Width increment for the block hosts retained from the original repeated bottom grids. -/
theorem grouped_intercell_increment {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (exterior : r*R*link ≤ X₀) :
    let h := blockHosts G q depth order position groups copies count L ret
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ intercellWidth L cell + (R+1)*X₀ :=
  grouped_intercell_increment_of_hosts G q depth groups copies count L _ cell X₀ exterior

/-- The final compact free words use the same original cables and actual
sewn interval edges as the cube input. Every added crossing between cells
is paid for by the physical exterior incidence budget. -/
theorem grouped_intercell {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (inside : intercellWidth L cell ≤ (R+1)*X₀) (exterior : r*R*link ≤ X₀) :
    let h := blockHosts G q depth order position groups copies count L ret
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ 2*(R+1)*X₀ := by
  let h := blockHosts G q depth order position groups copies count L ret
  exact Bundle.physical_intercell_le (G.program.length+t) (2*(G.program.length+t)+R*link) link
    (inputBlockWidth r n q depth) h.bundle cell X₀ inside exterior

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewResourceScale.lean
section

/-! # Absorbing the post-sew local records in the physical §7.3 budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamScales Packing Filter

/-- Even charging all previous public records once for each copy in the
bottom group fits the required public-record exponent. -/
theorem eventually_public_sewn {α τ C : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ) (hC : 1 ≤ C)
    (growth : τ*Real.logb 2 C ≤ α/10) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) ≤ width n (1/100) := by
  have goal := eventually_le_rounded_width (show α/10+α+α < 1/100 by linarith)
    (by norm_num) (by norm_num : (0:ℝ) < 1) (5*A)
  filter_upwards [goal,eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have he := epoch_growth_le hC hn1 hτ growth
  have hw : (width n α : ℝ) ≤ (n : ℝ)^α := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  calc
    _ = (5*A)*(C^(epochs τ n)*(width n α : ℝ)*(width n α : ℝ)) := by ring
    _ ≤ (5*A)*((n : ℝ)^(α/10)*(n : ℝ)^α*(n : ℝ)^α) := by gcongr
    _ = (5*A)*(n : ℝ)^(α/10+α+α) := by rw [Real.rpow_add hn0,Real.rpow_add hn0]
    _ ≤ _ := by simpa only [one_mul] using hn

/-- On the same processor-length regime, the final cost factors for public
and expanded records preserve both rounded thresholds of Proposition 7.2. -/
theorem eventually_sewn_resources {α τ C : ℝ} {K : ℕ} (hα : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (hk : 1 ≤ K) (hteam : τ*Real.logb 2 K ≤ α)
    (hC : 1 ≤ C) (growth : τ*Real.logb 2 C ≤ α/10) (d : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ (oldPublic oldExpanded : ℕ),
      (oldPublic : ℝ) ≤ A*C^(epochs τ n)*width n α →
      (oldExpanded : ℝ) ≤ A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d →
      5*width n α*oldPublic ≤ width n (1/100) ∧ 7*oldExpanded ≤ width n (1/5) := by
  obtain ⟨ω,hω,resource⟩ := eventually_sparse_resources hα hτ ht hk hteam hC growth d
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [resource (7*A) (by positivity),eventually_public_sewn hα hτ.le hC growth A hA] with n hmass hpub
  intro r hr room pub mass hp hm
  constructor
  · exact_mod_cast (calc
      5*(width n α : ℝ)*(pub : ℝ) ≤ 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) := by gcongr
      _ ≤ _ := hpub)
  · exact_mod_cast (calc
      7*(mass : ℝ) ≤ 7*(A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d) := by gcongr
      _ = _ := by ring
      _ ≤ (width n (1/5) : ℝ) := (hmass r hr room).1)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewScale.lean
section

/-! # Exterior interval widths for the actual initial product cover

For the team count and initial depth chosen in §7.1, a consecutive site
block fits inside either the literal or a single physical exterior field.
The threshold is uniform over every positive processor count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Filter Packing TeamScales Crossing
open scoped Classical

variable (I : Type) [Fintype I] [Nonempty I]

private theorem eventually_blockWidth (e : ℝ) (he : 1/10 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      blockWidth (r*n) V ≤ width n e := by
  let F := CoverScale.factor I
  have hF : 0 < (F : ℝ) := by exact_mod_cast (zero_lt_one.trans (CoverScale.one_lt_factor I))
  have hslack := eventually_le_rounded_width he (by linarith) (show (0 : ℝ) < 1 by norm_num) (F : ℝ)
  have hbase := eventually_rpow_gap (show (0 : ℝ) < 9/10 by norm_num) (CoverScale.sites I 1 : ℝ)
  filter_upwards [hslack,hbase,eventually_ge_atTop 1] with n hw hb hn
  simp only [one_mul] at hw
  simp only [Real.rpow_zero,mul_one] at hb
  intro r hr V
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hb' := hb.trans (le_mul_of_one_le_left (Real.rpow_nonneg hn'.le _) hr')
  have hv := (CoverScale.initial_sites I hb').1
  change (r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F < (V : ℝ) at hv
  have hV : 0 < V := Fintype.card_pos
  apply (ceilDiv_le_iff_le_mul hV).mpr
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_mul]
  calc
    (r : ℝ)*n = ((r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F) * ((F : ℝ)*(n : ℝ)^(1/10 : ℝ)) := by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      field_simp
      rw [← Real.rpow_add hn']
      norm_num
    _ ≤ (V : ℝ)*(width n e : ℝ) := mul_le_mul hv.le hw (by positivity) (by positivity)

/-- Uniform site-block hypotheses for the exact ceiling allocation, for either
all processor slots or any positive retained prefix no larger than `r*n`. -/
theorem eventually_block_fields {α τ : ℝ} {K : ℕ} (hα : 0 < α) (hα' : α < 1/1000)
    (hτ : 0 ≤ τ) (hτ' : τ < α/100) (hK : 1 ≤ K) (fan : τ * Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ slots : ℕ, 0 < slots → slots ≤ r*n →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let g := blockWidth slots V
      0 < g ∧ slots ≤ V*g ∧ g ≤ literal α n ∧ g ≤ link (τ/5) (teams α τ K n) n := by
  have hlit := eventually_blockWidth I (1-α/3) (by linarith)
  have hext := eventually_blockWidth I (1-τ/5-2*α) (by linarith)
  have ht := eventually_many_teams hα τ hK 1
  filter_upwards [hlit,hext,ht,eventually_ge_atTop 1] with n h₁ h₂ ht hn
  intro r hr slots hs hslots V g
  have hv : 0 < V := Fintype.card_pos
  have hroom : slots ≤ V*g := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hg : 0 < g := by
    by_contra! hz
    rw [Nat.le_zero.mp hz,mul_zero] at hroom
    omega
  have htotal : r*n ≤ V*blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hmono : g ≤ blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mpr (hslots.trans htotal)
  refine ⟨hg,hroom,hmono.trans (h₁ r hr),?_⟩
  exact hmono.trans ((h₂ r hr).trans (link_lower hn ht (teams_le hK hn hτ fan)))

/-- Exterior field widths from the manuscript's floor division automatically
meet the per-team incidence bound used in the sewn intercell estimate. -/
theorem physical_exterior_le (ξ : ℝ) (R r n : ℕ) :
    r*R*link ξ (R+1) n ≤ exterior ξ r n := by
  simpa only [exterior,Nat.add_sub_cancel,Nat.mul_assoc] using
    Nat.mul_le_mul_left r (exterior_links_le ξ (R+1) n)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalTileLookup.lean
section

/-! # Original fine input lane of a terminal team tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical

variable {R r w link g : ℕ}

/-- Fine inputs after sewing, with both ends of a cable distinguished. -/
abbrev Slot (R r w link g : ℕ) :=
  FreePort R r w ⊕ (Bool × Σ c : Cables R r w link g, Fin (cableWidth c))

/-- Decode the public port of a free bit or a physical cable bit. -/
noncomputable def port (R r w link g : ℕ) : Slot R r w link g ≃ PublicPort R r w link :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.refl Bool).prodCongr (cableBits R r w link g))).trans
    (publicPortEquiv R r w link)

/-- The slot at a lane of a tile, including the unoccupied suffix of the final tile. -/
noncomputable def lookup (u : Fin (R+1)) (tile : ℕ) (j : Fin g) : Option (Slot R r w link g) :=
  if h : tile*g+j.val < r*(2*w+R*link) then
    some ((port R r w link g).symm (u,finProdFinEquiv.symm ⟨tile*g+j.val,h⟩)) else none

/-- An occupied lane is identified uniquely by its original team and ordinal. -/
theorem lookup_some (u : Fin (R+1)) (tile : ℕ) (j : Fin g) (a : Slot R r w link g) :
    lookup u tile j = some a ↔ (port R r w link g a).1 = u ∧
      (teamOrdinal (port R r w link g a)).val = tile*g+j.val := by
  unfold lookup
  split
  next h =>
    rw [Option.some.injEq,Equiv.symm_apply_eq]
    constructor
    · intro H
      rw [← H]
      exact ⟨rfl,congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)⟩
    · rintro ⟨hu,hj⟩
      exact Prod.ext hu.symm (finProdFinEquiv.symm_apply_eq.mpr (Fin.ext hj.symm))
  next h =>
    constructor
    · intro H; cases H
    · rintro ⟨_,hj⟩
      exact (h (hj ▸ (teamOrdinal (port R r w link g a)).isLt)).elim

/-- Unoccupied lanes are exactly those after the processor array. -/
theorem lookup_none (u : Fin (R+1)) (tile : ℕ) (j : Fin g) :
    lookup (r := r) (w := w) (link := link) u tile j = none ↔ r*(2*w+R*link) ≤ tile*g+j.val := by
  unfold lookup
  split <;> simp_all

/-- A retained free lane has the same physical tile and within-tile offset. -/
theorem lookup_free_lane {V : ℕ} (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (u : Fin (R+1)) (tile : Fin V) (j : Fin g) (f : FreePort R r w)
    (h : lookup (link := link) u tile.val j = some (.inl f)) :
    freeLane hg room f = ⟨(u,tile),j⟩ := by
  obtain ⟨hu,hj⟩ := (lookup_some ..).mp h
  change (publicPortEquiv R r w link (.inl f)).1 = u at hu
  change (teamOrdinal (publicPortEquiv R r w link (.inl f))).val = tile.val*g+j.val at hj
  let p := publicPortEquiv R r w link (.inl f)
  have div : (teamOrdinal p).val/g = tile.val := (Nat.div_eq_iff hg).mpr (by dsimp [p]; rw [hj]; have := j.isLt; omega)
  have rem : (teamOrdinal p).val%g = j.val := by
    have H := Nat.div_add_mod' (teamOrdinal p).val g
    rw [div] at H
    dsimp only [p] at H ⊢
    omega
  exact Sigma.ext (Prod.ext hu (Fin.ext div)) (heq_of_eq (Fin.ext rem))

/-- Absolute processor-array position of the first lane of this directed cable end. -/
def cableStart (s : Bool) (c : Cables R r w link g) :=
  c.1.2.val*(2*w+R*link)+w+(fieldRank c.1.1 s).val*link + (pieceBounds (fieldStart w (2*w+R*link) link) g c).1

/-- Cable bit ordinals form an affine interval in the original physical input. -/
theorem cable_ordinal (hg : 0 < g) (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    (teamOrdinal (port R r w link g (.inr (s,⟨c,j⟩)))).val = cableStart s c+j.val := by
  change (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val = _
  rw [publicPortEquiv_exterior,teamOrdinal_val]
  dsimp only
  rw [pieceOffset_eq_start_add _ _ hg c j]
  change c.1.2.val*(2*w+R*link)+(w+((fieldRank c.1.1 s).val*link+_)) =
    c.1.2.val*(2*w+R*link)+w+(fieldRank c.1.1 s).val*link+_+j.val
  omega

/-- The team at a sewn cable end is the same original team at each lane. -/
theorem cable_team (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    (port R r w link g (.inr (s,⟨c,j⟩))).1 = fieldTeam c.1.1 s := by
  change (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j))).1 = _
  rw [publicPortEquiv_exterior]

/-- A positive lookup belongs to the physical endpoint's tile. -/
theorem lookup_fieldBlock (u : Fin (R+1)) (tile : ℕ) (k : Fin g) (s : Bool) (c : Cables R r w link g)
    (j : Fin (cableWidth c)) (h : lookup u tile k = some (.inr (s,⟨c,j⟩))) :
    fieldBlock w (2*w+R*link) link g c s = (u,tile) := by
  have hg : 0 < g := Nat.zero_lt_of_lt k.isLt
  obtain ⟨hu,hj⟩ := (lookup_some ..).mp h
  rw [cable_team] at hu
  change (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val = _ at hj
  rw [publicPortEquiv_exterior,teamOrdinal_val] at hj
  rw [fieldBlock_bit w (2*w+R*link) link g c s j]
  apply Prod.ext hu
  apply (Nat.div_eq_iff hg).mpr
  dsimp only at hj ⊢
  have := k.isLt
  omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end
