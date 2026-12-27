-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.PackedFrozenOldPorts
import OAI.Computability.BorderVNP.PackedRetainedFields
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.ShortenDenseFitted
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
import OAI.Computability.BorderVNP.PackedBottomSelectedReports

-- OAI/Computability/BorderVNP/PackedFrozenTapeRound.lean
section

/-! # A shortening node's complete immutable public tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedBank InheritedProfile
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- Existing history at a retained site. Seed sites start at the current stage. -/
def carriedRows : SiteShape e p A → List Record := Sum.elim (fun v => (old v).rows) (fun _ => [])

/-- New interval rows at the old endpoint, in the physical cut order. -/
def layerRows : SiteShape e p A → List Record :=
  Sum.elim (fun v => (cuts v).map (Slice.record (old v))) (fun _ => [])

/-- Main intrinsic row block of a newly inserted origin, terminal or paid site. -/
noncomputable def birthRows : SiteShape e p A → List Record :=
  Sum.elim (fun _ => []) (fun z => emitted e first (relativeRaw e p bin perm positive first q z.1 edgeID portID) z.2)

/-- A terminal's compact gathered-hook rows follow its main profile checks. -/
noncomputable def terminalRows : SiteShape e p A → List Record
  | .inr ⟨a,.inr (.inl t)⟩ => hookRows e p bin perm positive first q a siteID edgeID portID binName t
  | _ => []

local notation3 "tapes₀" => roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts

/-- Every site in the genuine sewn branch has exactly these four chronological
blocks. Old choices, paid-box rows and the separate clipped terminal checks
retain their physical order. -/
theorem round_rows (v : SiteShape e p A) :
    carriedRows e p old v ++ (layerRows e p old cuts v ++
      (birthRows e p bin perm positive first q edgeID portID v ++
        terminalRows e p bin perm positive first q binName siteID edgeID portID v)) = (tapes₀ v).rows := by
  rcases v with v | ⟨a,⟨⟩ | t | ⟨b,v⟩⟩
  · simp [carriedRows,layerRows,birthRows,terminalRows,roundSites,Site.retain_rows]
  · have he := profile_emitted e p bin perm positive first q siteID edgeID portID a (.inl ())
    simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites,originSite,Site.rows,profileNode] using he
  · have he := profile_emitted e p bin perm positive first q siteID edgeID portID a (.inr t)
    simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites,terminalSite,Site.rows,profileNode] using
      congrArg (· ++ hookRows e p bin perm positive first q a siteID edgeID portID binName t) he
  · simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites] using
      PaidSite.relative_emitted e p bin perm positive first q a b v edgeID portID position

section Joint

variable {R₀ R₁ R₂ R₃ B₀ B₁ B₂ B₃ σ : Type*} [Fintype σ]
variable [Fintype R₀] [Fintype R₁] [Fintype R₂] [Fintype R₃]
variable [Fintype B₀] [Fintype B₁] [Fintype B₂] [Fintype B₃]
variable (S₀ : Schema R₀ B₀) (S₁ : Schema R₁ B₁) (S₂ : Schema R₂ B₂) (S₃ : Schema R₃ B₃)
variable {d : ℕ} (f₀ : Frame σ (Pins R₀ B₀ d)) (f₁ : Frame σ (Pins R₁ B₁ d))
variable (f₂ : Frame σ (Pins R₂ B₂ d)) (f₃ : Frame σ (Pins R₃ B₃ d))

/-- Fixed schema of the carried, newly clipped, seed-main and terminal-hook arrays. -/
def nodeSchema := S₀.append (S₁.append (S₂.append S₃))

/-- Join the four real emitters on their common source table. This frame is independent
of the geometric branch and retains both presence and complete scalar payloads. -/
noncomputable def nodeFrame := appendFrame f₀ (appendFrame f₁ (appendFrame f₂ f₃))

/-- Each component gate list is charged once. Chronological wiring adds no gates. -/
theorem nodeFrame_size : (nodeFrame f₀ f₁ f₂ f₃).size = f₀.size + (f₁.size + (f₂.size+f₃.size)) := by
  simp only [nodeFrame,appendFrame_size]

/-- The owner keys of the public frame can be any common injection of the real sites.
Physical operand addresses still use the actual cable and site ordinals. -/
theorem node_image_key (key : SiteShape e p A ↪ ℕ) (x : σ → Bool)
    (h₀ : S₀.Section (f₀.eval x) key (carriedRows e p old))
    (h₁ : S₁.Section (f₁.eval x) key (layerRows e p old cuts))
    (h₂ : S₂.Section (f₂.eval x) key (birthRows e p bin perm positive first q edgeID portID))
    (h₃ : S₃.Section (f₃.eval x) key
      (terminalRows e p bin perm positive first q binName siteID edgeID portID)) :
    (nodeSchema S₀ S₁ S₂ S₃).Image ((nodeFrame f₀ f₁ f₂ f₃).eval x) key tapes₀ := by
  have z := appendFrame_section S₂ S₃ f₂ f₃ x key _ _ h₂ h₃
  have y := appendFrame_section S₁ (S₂.append S₃) f₁ (appendFrame f₂ f₃) x key _ _ h₁ z
  have whole := appendFrame_section S₀ (S₁.append (S₂.append S₃)) f₀ (appendFrame f₁ (appendFrame f₂ f₃)) x key _ _ h₀ y
  exact Schema.Section.image _ whole tapes₀ (round_rows e p bin perm positive first q binName position siteID edgeID portID old cuts)

/-- On the shared physical source, the four actual public sections form a complete
image of the persistent site programs on this histogram. -/
theorem node_image (x : σ → Bool)
    (h₀ : S₀.Section (f₀.eval x) (siteID.trans Fin.valEmbedding) (carriedRows e p old))
    (h₁ : S₁.Section (f₁.eval x) (siteID.trans Fin.valEmbedding) (layerRows e p old cuts))
    (h₂ : S₂.Section (f₂.eval x) (siteID.trans Fin.valEmbedding) (birthRows e p bin perm positive first q edgeID portID))
    (h₃ : S₃.Section (f₃.eval x) (siteID.trans Fin.valEmbedding)
      (terminalRows e p bin perm positive first q binName siteID edgeID portID)) :
    (nodeSchema S₀ S₁ S₂ S₃).Image ((nodeFrame f₀ f₁ f₂ f₃).eval x) (siteID.trans Fin.valEmbedding) tapes₀ :=
  node_image_key e p bin perm positive first q binName position siteID edgeID portID old cuts
    S₀ S₁ S₂ S₃ f₀ f₁ f₂ f₃ (siteID.trans Fin.valEmbedding) x h₀ h₁ h₂ h₃

end Joint

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenBirthSection.lean
section

/-! # Main birth section at the actual coded directory keys

The directory's static injection can assign an arbitrary binary key to each
physical row. The owner circuit emits that key directly, and the same field
pins still give the true main birth section in source order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S : Type} [Fintype S] {n s d w : ℕ} (seed : S ↪ Fin n) (code : Fin (siteCapacity e s n) ↪ Fin (2^d))
    {σ : Type*} [Fintype σ] (packet : Frame σ (S × Output e first × Fin w))

private noncomputable def codedLiteral (r : Row e first S) : Unit ⊕ Fin d → Bool
  | .inl _ => true
  | .inr b => (numberWords d).symm (code (slot e seed s r.1)) b

/-- Constant directory keys and direct wiring of the already compiled seed
packet words. The source packet frame is shared by all the output rows. -/
noncomputable def codedFrame : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d) :=
  let keys := (Frame.initial (id : σ → σ)).step fun r : Row e first S × (Unit ⊕ Fin d) =>
    .const (codedLiteral e first seed code r.1 r.2)
  parallelFrame keys packet

/-- A constant flag and fixed-width key for each native row. -/
theorem codedFrame_size : (codedFrame e first seed code packet).size ≤
    Fintype.card (Row e first S)*(1+d)+packet.size := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ))
    (fun r : Row e first S × (Unit ⊕ Fin d) => StatementCircuit.Expr.const (codedLiteral e first seed code r.1 r.2))
    1 (fun _ => le_rfl)
  simp only [Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,mul_one] at h
  unfold codedFrame
  rw [parallelFrame_size]
  exact Nat.add_le_add_right h _

private theorem coded_active (x : σ → Bool) (r : Row e first S) :
    (codedFrame e first seed code packet).eval x (.inl (r,.inl ())) = true := by
  simp [codedFrame,codedLiteral,StatementCircuit.Expr.eval]

/-- This row's enable and owner name are the actual ones in the physical directory. -/
theorem coded_owner (x : σ → Bool) (r : Row e first S) :
    owner ((codedFrame e first seed code packet).eval x) r = (code (slot e seed s r.1)).val := by
  simp [owner,codedFrame,codedLiteral,StatementCircuit.Expr.eval,value_encode]

private theorem coded_at (x : σ → Bool) (key : Fin (siteCapacity e s n)) :
    (schema e first S w).atSite ((codedFrame e first seed code packet).eval x) (code key).val =
      (schema e first S w).atSite ((frame (d := d) e first seed s packet).eval x) key.val := by
  have fit : siteCapacity e s n ≤ 2^d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code code.injective
  rw [Schema.atSite,Schema.atSite]
  apply List.filterMap_congr
  intro r _
  have h : (schema e first S w).read ((codedFrame e first seed code packet).eval x) r =
      (schema e first S w).read ((frame (d := d) e first seed s packet).eval x) r := by
    simp only [Schema.read,codedFrame,frame,parallelFrame_eval_inr]
  simp only [coded_active,active,coded_owner,owner_value e first seed s packet fit,true_and,Fin.val_inj,
    code.injective.eq_iff,h]

variable [NeZero D] {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (q : Counts e p bin perm) (oldSite : p.layout.Site ↪ Fin s) {ne np : ℕ}
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- The immutable seed packets form the exact main section on all real sewn
sites, with no live owner outside the directory's physical image. -/
theorem successor_section (x : σ → Bool)
    (words : ∀ a (z : Output e first), value (fun j => packet.eval x (a,z,j)) =
      (Packet.fieldList Packet.record (emitted e first (relativeRaw e p bin perm positive first q a edgeID portID)
        z.1))[z.2.val]?.getD 0) :
    (schema e first S w).Section ((codedFrame e first seed code packet).eval x)
      ((siteRows e p oldSite seed).trans (code.trans Fin.valEmbedding))
      (birthRows e p bin perm positive first q edgeID portID) := by
  have fit : siteCapacity e s n ≤ 2^d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code code.injective
  constructor
  · intro r _ _
    exact ⟨.inr ⟨r.1.1,r.1.2⟩,coded_owner e first seed code packet x r⟩
  · rintro (v|⟨a,v⟩)
    · exact (coded_at e first seed code packet x _).trans (at_old e first seed s packet fit x p oldSite v)
    · exact (coded_at e first seed code packet x _).trans
        (at_seed e first seed s packet fit x _ words a v)

section Compile

variable {k u C h : ℕ} (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- A single finite circuit, chosen before the geometry and histogram, realizes
the complete main section at the keys stored in the actual public field frame. -/
theorem exists_mainSection (hm : 0 < m) :
    ∃ f : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d),
      f.size ≤ Fintype.card (Row e first S)*(1+d) + (counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2))) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
        (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
        (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
        let G := (output e p bin perm positive first q).layout
        let site := siteRows e p oldSite seed
        let edge := outputRows e p bin perm positive first q oldEdge seed
        ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
          (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          ∀ (prior payload : p.layout.Site → ℕ) (M : ℕ),
          (∀ c, localRecords G true (Sum.elim prior (fun _ => 0))
            (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (BankCharges.bound e * M + M + 1) < 2^w →
          (schema e first S w).Section (f.eval x) (site.trans (F.sites.trans Fin.valEmbedding))
            (birthRows e p bin perm positive first q edge portID) := by
  obtain ⟨packets,hsize,hword⟩ := exists_seedPackets e first hm seed F counts
  refine ⟨codedFrame e first seed F.sites packets,
    (codedFrame_size e first seed F.sites packets).trans (Nat.add_le_add_left hsize _),?_⟩
  intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hist prior payload M cap room
  exact successor_section e first seed F.sites packets p bin perm positive q oldSite edge portID x
    (hword p bin perm positive q oldSite oldEdge portID cell aux x rep hist prior payload M cap room)

end Compile

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNamedCarry.lean
section

/-! # Executable child history carry on the physical saved site rectangle

The public circuit is chosen before the child states and histogram. Its
only input wires are aliases for the immutable child tapes. The selected
histogram determines the actual receiving site's directory address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open VPVNP.VerifierNetwork
open scoped Classical

variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] {k s d w : ℕ}
    (oldRoom : s ≤ 2^d) (newRoom : k*s ≤ 2^w) (childPin : Fin k × Pins R B d → σ)

/-- Public gate sequence for rekeying and preserving all child tapes in one
common input array. The aliasing step has no Boolean gates. -/
noncomputable def carryFrame : Frame σ (Pins (Fin k × R) (Fin k × B) w) :=
  parallelFramePins ((exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom)
    (Fin.castLEEmb newRoom)).choose.subst (Frame.initial childPin))

/-- Each child pays only its owner-key lookup. Reindexing the pins introduces
no additional gates, even when the common input also carries geometry. -/
theorem carryFrame_size :
    (carryFrame oldRoom newRoom childPin).size ≤ 1+k*lookupCost s (Fintype.card R) d w := by
  simpa only [carryFrame,parallelFramePins,Frame.select_size,Frame.subst_size,
    Frame.initial_size,Nat.zero_add] using
    (exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom)).choose_spec.1

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing Packing.Inherited Inherited.FrozenTape
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m b k last high w d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
    {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
    (oldRoom : V i.val ≤ 2^d)
    (physicalFit : siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))) ≤ 2^w)
    (childPin : Fin k × Pins R B d → σ) (x : σ → Bool)
    (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)

local notation3 "st" => r.program.stage i c
local notation3 "seed" => (r.directorySeed i).toEmbedding
local notation3 "site₁" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) seed

include q in
set_option backward.isDefEq.respectTransparency false in
/-- Every carried row is the row of the genuine old child at the address of
the saved physical directory. The fresh sites receive empty carried sections.
The circuit and its size bound are uniform in both child choices and histogram. -/
theorem carried_tape
    (image : ∀ j : Fin k, S.Image (fun pin => x (childPin (j,pin))) ((c j).val.names.sites.trans Fin.valEmbedding)
      (fun v => (old j v).program)) :
    let newRoom := (Nat.le_add_right _ _).trans physicalFit
    (S.parallel k).Section ((carryFrame oldRoom newRoom childPin).eval x)
      ((site₁).trans ((Fin.castLEEmb physicalFit).trans Fin.valEmbedding))
      (carriedRows e (st).input (fun z => (old z.1 z.2).program)) := by
  intro newRoom
  let pass := exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom)
  let frame := pass.choose
  have h := carried_section r i c q S oldRoom newRoom frame pass.choose_spec.2 (x ∘ childPin)
    (fun j v => (old j v).program) image
  have bitsEq : (carryFrame oldRoom newRoom childPin).eval x = (frame.eval (x ∘ childPin)) ∘ parallelPin := by
    funext z
    simp only [carryFrame,parallelFramePins,Frame.select_eval,Frame.subst_eval,Function.comp_apply]
    exact congrArg (fun y => frame.eval y (parallelPin z)) (funext fun _ => Frame.initial_eval _ _ _)
  have keyEq : ((r.directory i c q).sites.trans Fin.valEmbedding) =
      ((site₁).trans ((Fin.castLEEmb physicalFit).trans Fin.valEmbedding)) := by
    apply DFunLike.ext
    exact (r.directorySeed_spec i c q).1
  rw [bitsEq,← keyEq]
  exact h

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPrivateSubdivisionScalars.lean
section

/-! # Scalar words in the installed subdivision programs

The new endpoint fields address intervals in the extended site bank.
A relay stores the two intrinsic hop addresses and their common width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

private theorem relay_scalarBound (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).ScalarBound (max 1 (relaySite N routes newID portID j).size) := by
  intro a ha
  obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
  have eqn : r = relayRecord N routes newID portID j := by simpa [relaySite,Site.rows] using hr
  subst r
  let left := wireStart G newID portID (.inr j) (leftHop N routes j)
  let right := wireStart G newID portID (.inr j) (rightHop N routes j)
  let inc := incoming G (.inr j)
  have hl : left + N.width j.1 ≤ inc := wireEnd_le G newID portID (.inr j) (leftHop N routes j)
  have hr : right + N.width j.1 ≤ inc := wireEnd_le G newID portID (.inr j) (rightHop N routes j)
  change a ∈ [(Kind.plain,1),(.plain,1),(.plain,N.width j.1),(.bitAddress,left),
    (.plain,0),(.plain,1),(.bitAddress,right),(.plain,0),(.plain,1)] at ha
  change a.2 ≤ max 1 (0+inc)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- Retention bounds each new scalar by the extended size. At a relay the width and both
hop bases fit in its current incidence bank, also for zero-width words. -/
theorem subdividePrivatePrograms_scalarBound (old : Site.Programs N) (U : ℕ)
    (bound : ∀ v, (old v).program.ScalarBound (max U (max 1 (old v).program.size))) (z : (G).Site) :
    let s := (subdividePrivatePrograms N routes oldID newID portID old z).program
    s.ScalarBound (max U (max 1 s.size)) := by
  dsimp only
  cases z with
  | inl v =>
    let s := (old v).program
    let inc := incoming G (.inl v)
    let fits := covers N routes v oldID newID portID
    have h := s.scalarBound_retain (n := inc) (bound v)
      (fun p hp => (fits.oldFit p hp).trans (old v).size.symm.le) fits.newFit
    intro a ha
    have val := h a ha
    change a.2 ≤ max (max U (max 1 s.size)) (max 1 (s.size+inc)) at val
    change a.2 ≤ max U (max 1 (s.size+inc))
    omega
  | inr j =>
    intro a ha
    exact (relay_scalarBound N routes newID portID j a ha).trans (le_max_right ..)

end Packing.Inherited.Subdivision

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem same_scalarBound {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N M : Network D P bits}
    (eqn : N = M) (old : Site.Programs N) (U : ℕ)
    (bound : ∀ v, (old v).program.ScalarBound (max U (max 1 (old v).program.size))) (v : M.Site) :
    let s := (samePrivatePrograms eqn old v).program
    s.ScalarBound (max U (max 1 s.size)) := by
  subst M
  exact bound v

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1600000 in
/-- The scalar invariant follows the actual child rows, subdivision and saved network of
this enriched epoch, with the full current site extent at each installed leaf program. -/
theorem installedPrivatePrograms_scalarBound (U : ℕ)
    (bound : ∀ i v, (old i v).program.ScalarBound (max U (max 1 (old i v).program.size)))
    (i : Fin (fan S)) (v : (E.view 0 ((E.run c).flat i)).pack.layout.Site) :
    let s := (E.installedPrivatePrograms rows c old i v).program
    s.ScalarBound (max U (max 1 s.size)) := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let changed := changePrivateInstance (fin' := portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0))
    a.pack.layout prior
  have cap (u) : (changed u).program.ScalarBound (max U (max 1 (changed u).program.size)) :=
    same_scalarBound orig (old i) U (bound i) u
  let installed := subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) changed
  exact same_scalarBound saved installed U
    (subdividePrivatePrograms_scalarBound a.pack.layout (a.routes.routes S.radius)
      raw.edge new.edge (rows.ports 0) changed U cap) v

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedOuterInstalledModels.lean
section

/-! # Field factors on each actual routed subdivision

Both ends of an original cable are staged in the true physical incidence
order. New intermediate sites impose their equality guard. The prior field
models are transported through the original pack and saved placement equalities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Shortening

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {K : Type*} [Field K]
    (p : Pack D P bits K) (edge : p.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (s : Site.Programs p.layout) (values : ℕ → K)

/-- Equal capacities and occupied ordinals preserve every field model in the new naming. -/
theorem FieldModels.renumber {nf nq : ℕ} (model : FieldModels p edge port s values)
    (next : p.layout.Edge ↪ Fin nf) (ports : P ↪ Fin nq) (cap : nf = ne) (pcap : nq = np)
    (hc : ∀ z, (next z).val = (edge z).val) (hp : ∀ z, (ports z).val = (port z).val) :
    FieldModels p next ports s values := by
  subst nf; subst nq
  obtain rfl : next = edge := DFunLike.ext _ _ fun z => Fin.ext (hc z)
  obtain rfl : ports = port := DFunLike.ext _ _ fun z => Fin.ext (hp z)
  exact model

/-- Reconcile the finite enumeration of nested ports with the enumeration at the outer boundary. -/
theorem FieldModels.changePrivate {D ne np : ℕ} {P : Type} {bits : P → ℕ} {K : Type} [Field K]
    (f g : Fintype P) (p : Pack D P bits K) (edge : p.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (programs : @Site.Programs D P f bits p.layout) (values : ℕ → K)
    (model : @FieldModels D ne np K _ P f bits p edge port programs values) :
    @FieldModels D ne np K _ P g bits p edge port
      (BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.changePrivateInstance p.layout programs) values := by
  obtain rfl : g = f := Subsingleton.elim _ _
  exact model

/-- The genuine subdivision field model follows from the current programs' locality,
even if their initial private fibers have many successful guesses. -/
theorem FieldModels.subdivide {nf : ℕ} (route : p.layout.WireRoutes) (next : (p.layout.subdivide route).Edge ↪ Fin nf)
    (model : FieldModels p edge port s values) :
    let out : Pack D P bits K := ⟨p.layout.subdivide route,p.layout.subdivideTables route p.table⟩
    FieldModels out next port (Subdivision.subdividePrivatePrograms p.layout route edge next port s) values := by
  intro out v
  rcases v with v | j
  · exact ⟨(s v).program.local_retain (model v).1 _ _ ((Subdivision.covers p.layout route v edge next port).castOld (s v).size),
      Subdivision.original_models p.layout route v edge next port p.table (s v).program (s v).size (model v).1
        (fieldWeight values) (model v).2⟩
  · exact ⟨Subdivision.relay_local p.layout route next port j,Subdivision.relay_models p.layout route next port j
      (fieldWeight values) (by simp [fieldWeight]) p.table⟩

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem model_same {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type} [Field K]
    {sh : Shape} {np : ℕ} {p q : Pack D P bits K} (h : p = q) (old : Rows sh p.layout) (port : P ↪ Fin np)
    (s : Site.Programs p.layout) (values : ℕ → K) (model : Site.Programs.FieldModels p old.edge port s values) :
    Site.Programs.FieldModels q (RowTrace.sameRows (congrArg Pack.layout h) old).edge port
      (samePrivatePrograms (congrArg Pack.layout h) s) values := by
  subst q
  exact model

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    {oldCap newCap : ℕ} (oldPort : Port (fan S) P t ↪ Fin oldCap)
    (nextPort : Port (fan S) P (t+1) ↪ Fin newCap) (fieldRows : E.FieldRows rows oldPort nextPort)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (values : ℕ → K) (childModels : ∀ j, Site.Programs.FieldModels (c j).val.pack (c j).val.rows.edge oldPort (old j) values)

include childModels in
/-- The actual installed inner leaf programs realize the field-valued routed subdivision. -/
theorem installedPrivatePrograms_models (i : Fin (fan S)) :
    Site.Programs.FieldModels (E.view 0 ((E.run c).flat i)).pack (fieldRows.layout.edges 0 ((E.run c).flat i))
      (rows.ports 0) (E.installedPrivatePrograms rows c old i) values := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let f₀ := portFintype (k := fan S) (P := P) (b := t)
  let f₁ := portFintype (k := S.fanIn) (P := Port (fan S) P t) (b := 0)
  let port₀ : Port (fan S) P t ↪ Fin (rows.nPort 0) := rows.ports 0
  let sub := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0)
    (changePrivateInstance _ prior)
  have base := Site.Programs.FieldModels.renumber (c i).val.pack (c i).val.rows.edge oldPort (old i) values
    (childModels i) (c i).val.rows.edge port₀ rfl fieldRows.inputPortCap (fun _ => rfl) fieldRows.inputPorts
  have ho := model_same (run.originalPack i).symm (c i).val.rows port₀ (old i) values base
  have changed := Site.Programs.FieldModels.changePrivate f₀ f₁ a.pack raw.edge port₀ prior values ho
  have hs := Site.Programs.FieldModels.subdivide a.pack raw.edge (rows.ports 0) (changePrivateInstance _ prior) values
    (a.routes.routes S.radius) new.edge changed
  have saved := model_same (congrArg PlacedPack.pack a.realizes.symm) new (rows.ports 0) sub values hs
  exact Site.Programs.FieldModels.renumber (E.view 0 (run.flat i)).pack (E.installedFieldRows c i).edge
    (rows.ports 0) (E.installedPrivatePrograms rows c old i) values saved _ _ (fieldRows.inputCap c) rfl
    (fieldRows.inputRows c i) (fun _ => rfl)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTagProgramRead.lean
section

/-! # Pointwise reads of original private site programs on parallel and sorted tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening PublicParallel Parallel DirectoryCircuit Diagonal.CellEntries
open scoped Classical

variable {D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}

/-- A local tagged table and the original private checker at this site
agree at each physically ordered input, with its independent original
choices fixed. Later retention adds forced words to the current bank. -/
def TagModel (N : Network D P bits) (rows : N.Edge ↪ Fin M) (ports : P ↪ Fin np) (v : N.Site)
    (p : Site.Lineage (Inherited.incoming N v)) (compatible : (Fin p.birth.work → Bool) → Prop)
    (tags : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ) : Prop :=
  ∀ z x, Nonempty (TagRead p.birth (p.retention.readInput (inputWords N rows ports v z x ∘ Fin.cast p.size))
    compatible (tags v z x) number)

/-- Reading the physically retained work yields the same tags and
occurrences as the birth program, including its forced staging suffixes. -/
theorem TagModel.current {N : Network D P bits} {rows : N.Edge ↪ Fin M} {ports : P ↪ Fin np} {v : N.Site}
    {p : Site.Lineage (Inherited.incoming N v)} {compatible : (Fin p.birth.work → Bool) → Prop}
    {tags : N.Tables (Entry Param Gadget)} {number : Gadget ↪ ℕ}
    (model : TagModel N rows ports v p compatible tags number) (loc : p.birth.Local) (z x) :
    Nonempty (TagRead p.program (inputWords N rows ports v z x ∘ Fin.cast p.size)
      (fun g => compatible (p.retention.original g)) (tags v z x) number) := by
  obtain ⟨h⟩ := model z x
  exact ⟨h.retained p.retention loc _⟩

/-- A child site's private input vector and its true tag agree on each
copy of a disjoint parallel input. The old row and port orders are reused. -/
theorem TagModel.parallel {copies : ℕ} (p : Fin copies → Pack D P bits (Entry Param Gadget))
    (rows : ∀ i, (p i).layout.Edge ↪ Fin M) (ports : P ↪ Fin np) (i : Fin copies) (v : (p i).layout.Site)
    (s : Site.Lineage (Inherited.incoming (p i).layout v)) (compatible : (Fin s.birth.work → Bool) → Prop)
    (number : Gadget ↪ ℕ) (h : TagModel (p i).layout (rows i) ports v s compatible (p i).table number) :
    let L := Packing.parallelPacks p
    TagModel L.layout (parallelName rows) (portRows copies ports) ⟨i,v⟩
      (s.castWidth (incoming_eq (fun j => (p j).layout) i v).symm) compatible L.table number := by
  intro L z x
  have atWord (k : Fin s.program.incoming) := parallel_inputWords (fun j => (p j).layout) rows ports i v z x
    (Fin.cast s.size k)
  exact (congrArg (fun word => Nonempty (TagRead s.birth (s.retention.readInput word) compatible
    (L.table ⟨i,v⟩ z x) number)) (funext atWord)).mpr (h _ _)

/-- Sorting the edge directory preserves the physical incoming words and
the original checker, with its full pointwise fiber. -/
theorem TagModel.dense (p : Pack D P bits (Entry Param Gadget)) (rows : p.layout.Edge ↪ Fin M)
    (ports : P ↪ Fin np) (v : p.layout.Site) (s : Site.Lineage (Inherited.incoming p.layout v))
    (compatible : (Fin s.birth.work → Bool) → Prop) (number : Gadget ↪ ℕ)
    (h : TagModel p.layout rows ports v s compatible p.table number) :
    let L := densePack p rows
    TagModel L.layout (CutCircuit.denseRows p.layout rows) ports v (s.castWidth (dense_incoming p.layout rows v).symm)
      compatible L.table number := by
  intro L z x
  have atWord (k : Fin s.program.incoming) := dense_inputWords p.layout rows ports v z x (Fin.cast s.size k)
  exact (congrArg (fun word => Nonempty (TagRead s.birth (s.retention.readInput word) compatible
    (L.table v z x) number)) (funext atWord)).mpr (h _ _)

end Packing.Inherited.Site.Lineage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTaggedProgramModels.lean
section

/-! # Original work predicates along the actual embeddings of retained sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Diagonal.CellEntries

/-- A birth work vector in common numerical coordinates, zero after
its physical end. This permits the same original predicate to follow
an old site through changes of its incident-word type. -/
def extendWork {n : ℕ} (bits : Fin n → Bool) (j : ℕ) : Bool := if h : j<n then bits ⟨j,h⟩ else false

/-- A retained site checks the predicate of its own original source.
Sites freshly inserted outside the injection have no original private
choice to compare. -/
def carryPred {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) (v : B) (bits : ℕ → Bool) : Prop :=
  ∀ u, host u = v → p u bits

theorem carryPred_old {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) (v : A) (bits : ℕ → Bool) :
    carryPred host p (host v) bits ↔ p v bits :=
  ⟨fun h => h v rfl,fun h _ eq => host.injective eq ▸ h⟩

theorem carryPred_new {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) {v : B}
    (fresh : ∀ u, host u ≠ v) (bits : ℕ → Bool) : carryPred host p v bits := fun u hu => (fresh u hu).elim

/-- Composing two real site injections carries exactly the same
independent birth choices as the two stages in sequence. -/
theorem carryPred_trans {A B C : Type*} (f : A ↪ B) (g : B ↪ C) (p : A → (ℕ → Bool) → Prop) :
    carryPred g (carryPred f p) = carryPred (f.trans g) p := by
  funext c b
  apply propext
  exact ⟨fun h u e => h (f u) e u rfl,fun h v eq u e => h u ((congrArg g e).trans eq)⟩

variable {D M np : ℕ} {P : Type} [Fintype P] {width : P → ℕ} {Param Gadget : Type*}

/-- The program installed at every site models the full tagged fiber at
all local inputs. The supplied predicates fix precisely the original
bottom-grid private bits. -/
def TagModels (N : Network D P width) (rows : N.Edge ↪ Fin M) (ports : P ↪ Fin np)
    (progs : Site.Programs N) (tags : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ)
    (pred : N.Site → (ℕ → Bool) → Prop) : Prop :=
  ∀ v, Site.Lineage.TagModel N rows ports v (progs v) (fun g => pred v (extendWork g)) tags number

end Packing.Inherited.Site.Programs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTagSubdivision.lean
section

/-! # Tagged observations through the true endpoint subdivision and relay programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Diagonal.CellEntries Diagonal.ExternalSew Site.Programs
open scoped Classical

variable {D ne nn np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
  (N : Network D P bits) (route : N.WireRoutes) (oldID : N.Edge ↪ Fin ne)
  (newID : (N.subdivide route).Edge ↪ Fin nn) (portID : P ↪ Fin np) (prior : Site.Programs N)
  (tags : N.Tables (Entry Param Gadget)) (num : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)

local notation "G" => N.subdivide route
local notation "next" => subdividePrivatePrograms N route oldID newID portID prior
local notation "carry" => carryPred (Retains.site (Retains.subdivide N route)) pred

/-- Retained sites read exactly their original source-first incidence inputs.
Every new relay has one possible work word and reports no scalar. Its unique
passing condition compares both physical adjacent hops, including width zero. -/
theorem subdivide_tagModels (h : TagModels N oldID portID prior tags num pred) :
    TagModels G newID portID next (N.subdivideTables route tags) num carry := by
  rintro (v | j) z x
  · have original := h v (oldWires N route v z) (oldPorts N route v x)
    have words := read_inputs N route v oldID newID portID z x
    let p := prior v
    have wordEq := congrArg (fun a => p.retention.readInput (a ∘ Fin.cast p.size)) words
    have condition : (fun g : Fin p.birth.work → Bool => carry (.inl v) (extendWork g)) =
        fun g => pred v (extendWork g) := funext fun g =>
      propext (carryPred_old (Retains.subdivide N route).site pred v (extendWork g))
    rw [original_table N route v z x tags]
    change Nonempty (Site.TagRead p.birth
      (p.retention.readInput ((inputWords G newID portID (.inl v) z x ∘ read N route v oldID newID portID) ∘ Fin.cast p.size))
      (fun g => carry (.inl v) (extendWork g)) _ num)
    rw [wordEq,condition]
    exact original
  · let site := relaySite N route newID portID j
    let input := inputWords G newID portID (.inr j) z x
    let test := z (leftHop N route j) = z (rightHop N route j)
    let tag : Entry Param Gadget := if test then 1 else 0
    change Nonempty (Site.TagRead site input (fun g => carry (.inr j) (extendWork g)) tag num)
    refine ⟨⟨Fin.elim0,[],carryPred_new _ _ (fun u e => by change Sum.inl u = Sum.inr j at e; cases e) _,?_,?_⟩⟩
    · intro g os _
      have uniq : g = (Fin.elim0 : Fin 0 → Bool) := funext fun i => Fin.elim0 i
      rw [relay_observe N route newID portID j]
      change (if (relayRecord N route newID portID j).Valid [] (Inherited.bits g
        (inputWords G newID portID (.inr j) z x)) then some [] else none) = some os ↔ _
      have valid := relay_valid_inputs N route newID portID j z x g
      split
      · rename_i ok
        have pass : test := valid.mp ok
        simp [tag,pass,uniq,eq_comm]
        exact fun _ => rfl
      · rename_i bad
        have fail : ¬test := fun h => bad (valid.mpr h)
        simp [tag,fail]
    · intro _ label
      by_cases pass : test <;> simp only [tag,pass,ite_true,ite_false,List.filterMap_nil,List.count_nil] <;> rfl

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFlattenTagModels.lean
section

/-! # Physical birth-tag predicates on the terminal flattened copy and port order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Shortening Shortening.Adaptive Diagonal.CellEntries Diagonal.ExternalSew
open PackedHistoryCircuit.Normalized
open scoped Classical

variable {k D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type}
    (b : ℕ) [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) (Entry Param Gadget))
    (rows : p.layout.Edge ↪ Fin M) (port : Port k P b ↪ Fin np) (progs : Site.Programs p.layout)
    (number : Gadget ↪ ℕ) (pred : p.layout.Site → (ℕ → Bool) → Prop)

/-- Flattening the labels of a tagged pack preserves every original
private-work predicate and tagged observation, on the exact final
copy-major physical port rows. -/
theorem TagModels.flatten (old : TagModels p.layout rows port progs p.table number pred) :
    let L := flattenPack b p
    TagModels L.layout rows (Flat.portRows b port)
      (fun v => (progs v).castWidth (Flat.incoming_eq b p v).symm) L.table number pred := by
  intro L v z x
  let prog := progs v
  have each (i : Fin prog.program.incoming) := flat_inputWords b p rows port v z x (Fin.cast prog.size i)
  exact (congrArg (fun w => Nonempty (Site.TagRead prog.birth (prog.retention.readInput w)
    (fun g => pred v (extendWork g)) (L.table v z x) number)) (funext each)).mpr (old v _ _)

/-- Reindexing the original predicate by an equivalence is ordinary
function composition with its inverse on the original site. -/
theorem carryPred_equiv {A B : Type*} (e : A ≃ B) (p : B → (ℕ → Bool) → Prop) :
    carryPred e.symm.toEmbedding p = p ∘ e := by
  funext a w
  have h := carryPred_old e.symm.toEmbedding p (e a) w
  exact propext (by simpa only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply,Function.comp_apply] using h)

variable {m steps : ℕ} [NeZero D] {I K : Type} [Fintype I] [Field K]
    {A : ℕ → Type*} {B : Fin steps → Type} [∀ j, Fintype (B j)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (save : DenseReplay.Saved F)
    (flat : Fin (k^steps) → A 0) (q : (F.system.histories steps le_rfl (leavesEquiv k _ steps flat)).Index)

omit [Fintype P] in
/-- The nested carried predicate on a terminal histogram is exactly the
one carried by the genuine retained-site injection from the flat leaf
array. This equality also covers nonoriginal sites. -/
theorem carryPred_normalizedHosts
    (pred : (parallelPacks fun i => (view 0 (flat i)).pack).layout.Site → (ℕ → Bool) → Prop) :
    carryPred (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site
      (pred ∘ originalNames (fun z => (view 0 z).pack) steps flat) =
    carryPred (normalizedHosts F save flat q).site pred := by
  let orig := originalNames (fun z => (view 0 z).pack) steps flat
  let kept := (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site
  change carryPred kept (pred ∘ orig) = carryPred (orig.symm.toEmbedding.trans kept) pred
  rw [←carryPred_equiv orig pred,carryPred_trans]

end Packing.Inherited.Site.Programs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTagReadRetained.lean
section

/-! # Pointwise tagged birth reads through a true retained crossing site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Diagonal.CellEntries MvPolynomial
open private extendWires extendPorts from OAI.Computability.BorderVNP.PackedSewnTileColumnReads
open scoped Classical

variable {D m ne nf np : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {Param Gadget : Type}
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      eval₂Hom (Int.castRingHom E) y f = 0)
    {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (name : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin nf) (ports : P ↪ Fin np)

local notation3 "net" => (output e p bin perm positive first q).layout
local notation3 "cuts" => Layer.orderedCuts p oldID ports v e bin perm name positive first q nextID

/-- The lineage physically retained by the interval allocator, with its
birth checker and the real stable order of clipped cable and port words. -/
noncomputable def orderedLayer (s : Lineage (Inherited.incoming p.layout v)) :
    Lineage (Inherited.incoming net (.inl v)) :=
  ⟨s.birth,s.program.retain (Inherited.incoming net (.inl v)) cuts,
    orderedRetention e p bin perm name positive first q v oldID nextID ports s.retention s.size,rfl⟩

set_option maxHeartbeats 1500000 in
/-- Retaining a site preserves the exact birth work and occurrence counts
on every locally supplied successor cable and port word. The reference-field
layout is used also when the newly inserted factors are specialized to a
different characteristic. -/
theorem TagModel.orderedLayer (s : Lineage (Inherited.incoming p.layout v))
    (compatible : (Fin s.birth.work → Bool) → Prop) (tags : p.layout.Tables (Entry Param Gadget))
    (pos : e.Entry → Gadget) (number : Gadget ↪ ℕ)
    (old : TagModel p.layout oldID ports v s compatible tags number) :
    TagModel net nextID ports (.inl v) (orderedLayer e p bin perm name positive first q v oldID nextID ports s)
      compatible (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table number := by
  intro z x
  let v' : (net).Site := .inl v
  let wires := extendWires net v' z
  let exterior := extendPorts net v' x
  have hz : (fun u : Incident net v' => wires u.val) = z := by
    funext u j
    exact dite_eq_left u.property
  have hx : (fun u : Attached net v' => exterior u.val) = x := by
    funext u j
    exact dite_eq_left u.property
  let source := oldWireWords e p bin perm positive first q wires v
  let outside := oldPortWords p exterior v
  have inputs := layerRead_inputs e p bin perm positive first q v oldID nextID ports wires exterior
  have tag := old_tagged_read e p bin perm positive first q tags pos wires exterior v
  change (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table v'
    (fun u => wires u.val) (fun u => exterior u.val) = tags v source outside at tag
  change inputWords net nextID ports v' (fun u => wires u.val) (fun u => exterior u.val) ∘
    layerRead e p bin perm positive first q v oldID nextID ports = inputWords p.layout oldID ports v source outside at inputs
  rw [hz,hx] at inputs
  have localTag := (congrArg₂ (fun (a : ∀ u : Incident net v', Fin ((net).width u.val) → Bool)
    (b : ∀ u : Attached net v', Fin (bits u.val) → Bool) =>
      (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table v' a b) hz hx).symm.trans tag
  have full := congrArg (fun word => s.retention.readInput (word ∘ Fin.cast s.size)) inputs
  exact (congrArg₂ (fun w t => Nonempty (TagRead s.birth w compatible t number)) full localTag).mpr (old source outside)

end Packing.Inherited.Site.Lineage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedInstalledTags.lean
section

/-! # Birth observations on the actual enriched epoch's installed child directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Diagonal.CellEntries
open PackedHistoryCircuit.Normalized.EnrichedOuter

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
  (N : Network D P bits) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
  (s : Site.Programs N) (tags : N.Tables (Entry Param Gadget))
  (num : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)

/-- Only the occupied numeric addresses determine the private observation fiber. -/
theorem TagModels.renumber {nf nq : ℕ} (model : TagModels N edge port s tags num pred)
    (next : N.Edge ↪ Fin nf) (ports : P ↪ Fin nq) (cap : nf=ne) (pcap : nq=np)
    (hc : ∀ z, (next z).val = (edge z).val) (hp : ∀ z, (ports z).val = (port z).val) :
    TagModels N next ports s tags num pred := by
  subst nf; subst nq
  obtain rfl : next = edge := DFunLike.ext _ _ fun z => Fin.ext (hc z)
  obtain rfl : ports = port := DFunLike.ext _ _ fun z => Fin.ext (hp z)
  exact model

/-- The finite enumeration at the parent and the inner zero-level enumeration
give the same ordered input and private predicate on all birth words. -/
theorem TagModels.changePrivate {D ne np : ℕ} {P : Type} {bits : P → ℕ} {Param Gadget : Type*}
    (f g : Fintype P) (N : Network D P bits) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (progs : @Site.Programs D P f bits N) (tags : N.Tables (Entry Param Gadget))
    (num : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)
    (model : @TagModels D ne np P f bits Param Gadget N edge port progs tags num pred) :
    @TagModels D ne np P g bits Param Gadget N edge port (changePrivateInstance N progs) tags num pred := by
  obtain rfl : g = f := Subsingleton.elim _ _
  exact model

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Programs PublicCapacity
open private sameStorage from OAI.Computability.BorderVNP.CellPrivateProcedure
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem tags_same {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Team Param Gadget : Type}
    [Fintype Team] [Fintype Param] {exp : ℕ} {sh : Shape} {np : ℕ} {N Q : Network D P bits}
    (h : N = Q) (rows : Rows sh N) (port : P ↪ Fin np) (s : Site.Programs N)
    (t : Tracked Team Param Gadget exp N) (num : Gadget ↪ ℕ) (p : N.Site → (ℕ → Bool) → Prop)
    (model : TagModels N rows.edge port s t.tags num p) :
    TagModels Q (RowTrace.sameRows h rows).edge port (samePrivatePrograms h s) ((sameStorage h).tracked t).tags
      num (carryPred (Retains.ofEq h).site p) := by
  subst Q
  have eqn : carryPred (Retains.ofEq (rfl : N=N)).site p = p := by
    funext v b
    exact propext (carryPred_old (Retains.ofEq (rfl : N=N)).site p v b)
  rw [eqn]
  intro v z x
  exact model v _ _

universe u
variable {D m start T exp : ℕ} [NeZero D] {K P Team Param Gadget : Type} [Field K] [Fintype P]
    [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (fieldRows : E.FieldRows rows oldPort nextPort)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (num : Gadget ↪ ℕ) (tag : ∀ j, Tracked Team Param Gadget exp (c j).val.pack.layout)
    (pred : ∀ j, (c j).val.pack.layout.Site → (ℕ → Bool) → Prop)
    (prior : ∀ j, TagModels (c j).val.pack.layout (c j).val.rows.edge oldPort (old j) (tag j).tags num (pred j))

include prior in
/-- Each installed inner leaf has the same conditioned original private fiber at
its retained host, on the exact edge rows and sorted port pins of the attained run. -/
theorem installedPrivatePrograms_tagModels (i : Fin (fan S)) :
    let run := E.run c
    TagModels (E.view 0 (run.flat i)).pack.layout (fieldRows.layout.edges 0 (run.flat i)) (rows.ports 0)
      (E.installedPrivatePrograms rows c old i) (EnrichedSiteReplay.installed run i (tag i)).tags num
      (carryPred (enrichedInstalledHosts run.flat run.initialSites run.originalPack i).site (pred i)) := by
  intro run
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let progs := samePrivatePrograms orig (old i)
  let f₀ := portFintype (k:=fan S) (P:=P) (b:=t)
  let f₁ := portFintype (k:=S.fanIn) (P:=Port (fan S) P t) (b:=0)
  let port₀ : Port (fan S) P t ↪ Fin (rows.nPort 0) := rows.ports 0
  let moved := (sameStorage orig).tracked (tag i)
  let pr := carryPred (Retains.ofEq orig).site (pred i)
  let r := a.routes.routes S.radius
  let sub := Subdivision.subdividePrivatePrograms a.pack.layout r raw.edge new.edge (rows.ports 0)
    (changePrivateInstance _ progs)
  have base := TagModels.renumber (c i).val.pack.layout (c i).val.rows.edge oldPort (old i) (tag i).tags num (pred i)
    (prior i) (c i).val.rows.edge port₀ rfl fieldRows.inputPortCap (fun _ => rfl) fieldRows.inputPorts
  have ho := tags_same orig (c i).val.rows port₀ (old i) (tag i) num (pred i) base
  have changed := TagModels.changePrivate f₀ f₁ a.pack.layout raw.edge port₀ progs moved.tags num pr ho
  have hs := Subdivision.subdivide_tagModels a.pack.layout r raw.edge new.edge (rows.ports 0)
    (changePrivateInstance _ progs) moved.tags num pr changed
  have hsave := tags_same saved new (rows.ports 0) sub (moved.subdivide r) num
    (carryPred (Retains.subdivide a.pack.layout r).site pr) hs
  have names : carryPred (Retains.ofEq saved).site (carryPred (Retains.subdivide a.pack.layout r).site pr) =
      carryPred (enrichedInstalledHosts run.flat run.initialSites run.originalPack i).site (pred i) := by
    let f := (Retains.ofEq orig).site
    let g := (Retains.subdivide a.pack.layout r).site
    let h := (Retains.ofEq saved).site
    exact (carryPred_trans g h (carryPred f (pred i))).trans (carryPred_trans f (g.trans h) (pred i))
  rw [names] at hsave
  exact TagModels.renumber _ (E.installedFieldRows c i).edge (rows.ports 0) (E.installedPrivatePrograms rows c old i)
    (EnrichedSiteReplay.installed run i (tag i)).tags num _ hsave _ _ (fieldRows.inputCap c) rfl
    (fieldRows.inputRows c i) (fun _ => rfl)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySewnTagModels.lean
section

/-! # Tagged observation fibers after exterior sewing

At a retained vertex each old incidence lane has a physical source in the
new edge and port directories, or is clamped to zero. Appending these checks
to its lineage retains the same birth work and complete tagged entry for
every local assignment of the sewn network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- The same vertex and birth program, with the physical sewn incidence
bank appended by the zero and copy interval records. -/
noncomputable def sewnPrograms : Site.Programs out := fun v =>
  let s := progs v
  let read := read₀ v ∘ Fin.cast s.size
  ⟨s.birth,stage s.program (incoming out v) (intervals read),.forced s.retention read,rfl⟩

/-- The complete tag at every sewn input has the predecessor's ordered
observations and scalar-ID multiplicities under the same birth predicate. -/
theorem sewnTagModels {Param Gadget : Type*} (tags : N.Tables (Entry Param Gadget))
    (number : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)
    (model : Site.Programs.TagModels N oldEdge oldPort progs tags number pred) :
    Site.Programs.TagModels out edge port
      (sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs)
      (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane tags))) number pred := by
  intro v z x
  obtain ⟨physical,table⟩ := sewnRead_table N lane B gw freeLane owner aligned oldEdge oldPort edge port tags v z x
  let s := progs v
  let read := read₀ v ∘ Fin.cast s.size
  let input := inputWords out edge port v z x
  change Nonempty (Site.TagRead s.birth (s.retention.readInput (oldInput s.program read input))
    (fun g => pred v (Site.Programs.extendWork g)) _ number)
  rw [table]
  exact (congrArg (fun w => Nonempty (Site.TagRead s.birth (s.retention.readInput w)
    (fun g => pred v (Site.Programs.extendWork g)) _ number))
    (funext fun k => physical (Fin.cast s.size k))).mpr (model v _ _)

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnProgramCharges.lean
section

/-! # Charges of the actual private program after exterior wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Inherited InheritedBank CellSparse Crossing Shortening Diagonal.ExternalSew
open scoped Classical BigOperators

private theorem stage_blocks (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).directory.blocks = s.directory.blocks := by
  change Directory.resolvedRows s.boxes (stage s n runs).rows = Directory.resolvedRows s.boxes s.rows
  have none : Directory.resolvedRows s.boxes (runs.map (Interval.record s)) = [] := by
    apply Directory.resolvedRows_wires
    intro r hr id base count step
    obtain ⟨run,_,rfl⟩ := List.mem_map.mp hr
    cases h : run.source <;> simp [Interval.record,h]
  rw [stage_rows,Directory.resolvedRows_append,none,List.append_nil]

private theorem recordWords (s : Site) (runs : List Interval) :
    ((runs.map (Interval.record s)).flatMap Packet.record).length ≤ 9*runs.length := by
  induction runs with
  | nil => simp
  | cons run tail ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have n : (Packet.record (Interval.record s run)).length ≤ 9 := by
      cases h : run.source with
      | none => rw [Interval.record,h]; exact (by decide : 6 ≤ 9)
      | some j => rw [Interval.record,h]; exact le_rfl
    omega

private theorem recordGuards (s : Site) (runs : List Interval) :
    ((runs.map (Interval.record s)).map Record.guardMassBound).sum = 1024*runs.length := by
  induction runs with
  | nil => rfl
  | cons run tail ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]
    cases h : run.source <;> simp [Interval.record,h,Record.guardMassBound,Nat.add_comm]

/-- Sewing adds only a bounded-size zero or equality guard per actual run;
the repeated tables and the number of factor observations stay on their original site. -/
theorem stage_charges (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).staticNodes ≤ s.staticNodes+1034*runs.length ∧
      (stage s n runs).expandedLoad=s.expandedLoad+s.incoming := by
  constructor
  · have words := recordWords s runs
    simp only [Site.staticNodes,stage_blocks,stage_rows,Directory.recordNodes,Packet.fieldList,
      List.length_cons,List.flatMap_append,List.length_append,List.length_map,List.map_append,List.sum_append,
      recordGuards]
    change _ ≤ _ at words
    change _+_+_+_+_ ≤ _+1034*_
    simp only [stage]
    omega
  · simp only [Site.expandedLoad,Directory.visitCount,stage_blocks]
    change s.work+s.incoming+_=_
    omega

/-- Every emitted original-to-sewn interval owns a distinct final source lane. -/
theorem intervals_count_le {old new : ℕ} (read : Fin old → Option (Fin new)) :
    (intervals read).length ≤ old := by
  unfold intervals
  simp only [List.length_map,Finset.length_sort]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- The private program charges that arrive on this network's real sewn
vertex, including the zero-clamped exterior intervals. -/
theorem sewnPrograms_charges (v : N.Site) :
    let result := sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v
    result.program.staticNodes ≤ (progs v).program.staticNodes+1034*(incoming N v) ∧
      result.program.expandedLoad=(progs v).program.expandedLoad+incoming N v := by
  intro result
  let s := progs v
  let read := read₀ v ∘ Fin.cast s.size
  have bounds := stage_charges s.program (incoming out v) (intervals read)
  have count := intervals_count_le read
  refine ⟨bounds.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (count.trans_eq s.size)) _),?_⟩
  exact bounds.2.trans (congrArg (s.program.expandedLoad+·) s.size)

open Finset


/-- Count all the public row words and the private visits of the full staged
directory in a region, using the predecessor's true incidence widths. -/
theorem sewnPrograms_region (test : N.Site → Prop) :
    let result := sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs
    localRecords out true result.fullFields.prior result.fullFields.payload test ≤
      localRecords out true progs.fullFields.prior progs.fullFields.payload test +
        1035*testedWidth (incoming N) test := by
  intro result
  have hs : testedWidth (fun v => boxCost true (result v).program.staticNodes (result v).program.expandedLoad) test ≤
      testedWidth (fun v => boxCost true (progs v).program.staticNodes (progs v).program.expandedLoad) test +
      1035*testedWidth (incoming N) test := by
    unfold testedWidth
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases hv : test v
    · simp only [ite_eq_left hv,boxCost,recordCost,ite_true]
      have b := sewnPrograms_charges N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v
      change (result v).program.staticNodes ≤ _ ∧ (result v).program.expandedLoad = _ at b
      omega
    · simp [hv]
  unfold localRecords
  rw [show ∀ a b c d extra : ℕ, a+b+c+d+extra = a+extra+b+c+d by intros; omega]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hs _) _) _

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkSchedule.lean
section

/-! # The work kernel on the scheduled successor rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K]
variable (e : PaidIdentity K D m) {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]
variable (seed : A ↪ Fin n) (p : Ports np) (eq : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))

/-- Compile the literal selected stage on its prescribed source-path
rectangle, retaining both site-width words in its output. -/
noncomputable def jointAt : Frame (WidthInput Old A k V e.count w) (WithWidths (SavedPins B V' E w) V' w ⊕ Unit) := by
  subst V'
  exact jointNode (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (p.parallel k V).host (p.parallel k V).width fit geom

variable {d lev : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (s : Stage m Bin lev child) (q : s.Index e) (old : ∀ i, Site.Programs (child i).pack.layout)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V) (pdir : Directory (s.result e q) V' E)
local notation3 "Seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (code : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n) (port : P ↪ Fin np)
variable (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
local notation3 "next" => s.privatePrograms e q old pdir.sites pdir.cables (Parallel.portRows k port) binName position
local notation3 "saved" => ((s.result e q).dense pdir.cables).pack.layout
variable (kernel : Frame ((Fin k × Old) ⊕ (((Cube D → Deck (lev+1)) × Bin) × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))
variable (y : Fin k → WithWidths Old V w → Bool) (room : ∀ t, s.matched t < 2^w)
local notation3 (prettyPrint := false) "guess" => NamedReceipt.word s room q
local notation3 (prettyPrint := false) "x" => Sum.elim (fun z : Fin k × WithWidths Old V w => y z.1 z.2) guess
local notation3 (prettyPrint := false) "prior" => Sum.elim (fun z : Fin k × Old => y z.1 (.inl z.2)) guess
local notation3 (prettyPrint := false) "f" => jointAt (k := k) (V := V) (V' := V') (w := w) (E := E) (B := B) (Old := Old) e code p eq fit kernel

/-- The actual branch in the scheduler's rectangle has the evaluated
geometry and exact numeric fields of its complete installed programs. -/
theorem jointAt_image (site : pdir.sites.trans (finCongr eq).toEmbedding = siteRows e s.input (parallelName names) code)
    (input : ∀ i, Covers (names i) (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy
      (fun z => kernel.eval prior (.inl (.inr (.inr z)))))
    (ports : ∀ i, p.Reads (child i).pack.layout (names i) port)
    (width : ∀ i, p.width i < 2^w) (holes : ∀ i ∉ Set.range port, p.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    ((fun z => (f).eval x (.inl (.inl z))) = kernel.eval prior ∘ Sum.inl) ∧
      ∀ b, Covers pdir.dense.sites (fun v => if b then (next v).program.size else (next v).program.work)
        (assignedColumn b) ((f).eval x ∘ Sum.inl) := by
  subst V'
  exact joint_image e s q old names pdir code p port binName position fit kernel y room site input ready ports width holes
    data hT cert cap charge word

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedNamedWidthRead.lean
section

/-! # The two assigned private widths at a named geometry state

The source word valuation reads the original named geometry and the physical
work and extent of each private program. Its static port header and expanded
record bound are carried at the same state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop}
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
local notation3 "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w

/-- The full assigned geometry, both physical widths, static port addresses
and genuine expanded load at the scheduled inner state. -/
structure WidthRead (bound : ℕ → ℕ) (j : ℕ) (a : At j) (old : Site.Programs a.val.placed.pack.layout)
    (y : (Words j) → Bool) : Prop where
  /-- The geometry subarray is the named state's assigned valuation. -/
  geometry : y ∘ Sum.inl = a.val.words
  /-- Both columns cover every occupied row and give zero on every vacant row. -/
  widths : ∀ b, Covers a.val.names.sites (fun v => if b then (old v).program.size else (old v).program.work)
    (assignedColumn b) y
  /-- The recursively nested port table uses the actual layout and owner names. -/
  ports : (header.nested k V j).Reads a.val.placed.pack.layout a.val.names.sites (Parallel.nestedPorts k leaf j)
  /-- The actual placed programs meet the expanded record bound at this level. -/
  capacity : RecordsWithin a.val.placed old.bankFields true (bound j)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkNamedKernel.lean
section

/-! # The fixed work-augmented inner compiler on the actual named schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

/-- Static seed code chosen before the scheduler's children and guesses. -/
noncomputable abbrev widthSeed (i : Fin b) : (Seeds i) ≃ Fin (Fintype.card (Seeds i)) :=
  r.directorySeed i

/-- Native work kernel before the schedule's histogram coordinate reindexing. -/
noncomputable def widthNode (i : Fin b) : Frame (LocalPins k (Words i.val) ((Seeds i) × Fin e.count × Fin w))
    (Result (Words (i.val+1))) :=
  jointAt (n := Fintype.card (Seeds i)) (A := Seeds i) (Old := src.StatePins last high V E w i.val)
    (B := Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (src.asPath.depth last high (i.val+1)+1) ⊕ ↥(src.catalog (i.val+1)))
    (V := V i.val) (V' := V (i.val+1)) (E := E (i.val+1)) (k := k) (w := w) e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i) (nodes i)

/-- Gate family used by the inner physical tree. Profile wires are reindexed
in precisely the order of the normalized program's own codec. -/
noncomputable def widthSteps : Steps k b (fun j => Words j) Pins :=
  fun j hj => scheduled (r.widthNode header rect fits ⟨j,hj⟩)
    (pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin) (depth := src.asPath.depth last high)
      (e := e) (fun _ => w) ⟨j,hj⟩) id


end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCompilerFields.lean
section

/-! # Shape and scalar bounds of an installed one-copy site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing

/-- Both the fixed template shapes and the two numeric scales of the actual
one-copy tables are present in the final compiler input. -/
def Site.CompilerFields {D m : ℕ} {K : Type*} [Field K] (s : Site) (e : PaidIdentity K D m) (V U : ℕ) : Prop :=
  s.CompilerRows e ∧ s.SplitFields V U

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
