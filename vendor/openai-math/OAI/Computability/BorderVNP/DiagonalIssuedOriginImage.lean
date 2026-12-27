-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedCompleteBoundary
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.PackedDeckMean
import OAI.Computability.BorderVNP.PackedInheritedWorkSeedBank
import OAI.Computability.BorderVNP.PackedBottomGridRowSize
import OAI.Computability.BorderVNP.PackedSewnTileImage
import OAI.Computability.BorderVNP.PackedFinalTieTerminal
import OAI.Computability.BorderVNP.PackedSewnTileFragments
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
import OAI.Computability.BorderVNP.PackedFrozenOldPorts
import OAI.Computability.BorderVNP.PackedNativeDemandDestination

-- OAI/Computability/BorderVNP/PackedFrozenLayerCost.lean
section

/-! # Sparse gate budget of the retained interval tape

The two virtual incidence scans, two shared prefix reads, all interval commands and
the successor-key lookup have linear cost in the sewn rectangle times a cubic polynomial
in the largest word and sorting depth. The shared clip pass is charged separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals CellAddressCircuit CellAddressViews
open PackedHistogram VPVNP.VerifierNetwork
open private sort_poly padded from OAI.Computability.BorderVNP.PackedNativeDemandRows

variable {s old np C d k w R W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s old np C d k w σ)

private theorem addressBound_cubic (rows : 1+CellAddressCircuit.count s old np C ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    2+gateBound s old np C d k w+labelBound s old np d k+Fintype.card (View s old np C)*w*(60*k+16) ≤
      3200*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  let unit := R*(W+1)^3
  have ar : 1+((old+C)+(s+C))+(((old+old)+np)+C) ≤ R := by simpa [CellAddressCircuit.count,Nat.add_assoc] using rows
  have hr : 0 < R := by omega
  have hu : 0 < unit := Nat.mul_pos hr (by positivity)
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans hl
  have label : labelBound s old np d k ≤ 1000*unit := by
    change lookupCost s (old+old+np) d k ≤ _
    apply (lookupCost_cubic _ _ _ _ W (logBound _ (by omega)) hd hk).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 (by omega : s+(old+old+np)+1 ≤ R))).trans_eq (by ring)
  have cap : CellAddressCircuit.count s old np C ≤ R := by omega
  have part := Nat.mul_le_mul (padded cap hr) (sort_poly hk hw (logBound _ cap))
  rw [show 2*R*(500*(W+1)^3) = 1000*unit by dsimp [unit]; ring] at part
  have gate : gateBound s old np C d k w ≤ 2001*unit := by dsimp only [gateBound]; omega
  have per : w*(60*k+16) ≤ 100*(W+1)^3 := by
    calc _ ≤ W*(60*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have tail := Nat.mul_le_mul (show old+old+np+(s+3*C) ≤ R by omega) per
  rw [show R*(100*(W+1)^3) = 100*unit by dsimp [unit]; ring] at tail
  simp only [View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_assoc (old+old+np+(s+3*C)),Nat.mul_assoc 3200 R]
  omega

private theorem view_cubic (rows : 1+CellAddressCircuit.count s old np s ≤ R) (widths : d ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (Views.frame F).size ≤ 3200*R*(W+1)^3 :=
  (Views.frame_size F).trans (addressBound_cubic rows ⟨widths.1,widths.1,widths.2⟩)

/-- A physical cell allocation scan fits the same cubic word budget as a virtual-site scan. -/
theorem cellView_cubic (rows : 1+CellAddressCircuit.count s old np C ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (CellAddressViews.frame F).size ≤ 3200*R*(W+1)^3 := by
  have bound := addressBound_cubic rows widths
  exact (CellAddressViews.frame_size F).trans (by omega)

private theorem prefix_size (col : Fin s → Fin w → σ) :
    (Layer.prefixFrame F col).size ≤ lookupCost s (old+old+np) d w := by
  have h := queries_size (layout (Fin s) (End old np)) (fun i => fixed (σ := σ) (F.sites i))
    (fun i j => .input (col i j)) (fun r j => .input (F.ptr r j))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [Layer.prefixFrame,PackedLookup.lookup,lookupCost,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one] using h

variable {D m seeds C' d' k' : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (newF : Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (work extent : Fin s → Fin w → σ)
local notation3 "V" => siteCapacity e s seeds
local notation3 "E" => edgeCapacity e old seeds
local notation3 "Q" => Fintype.card (Layer.Row old D np)

/-- Each of the sorting and lookup rectangles is bounded by the actual sewn sparse dimensions.
This includes every clipped interval row and every port even when its word width is zero. -/
theorem volume (ports : np ≤ s) :
    1+CellAddressCircuit.count s old np s+CellAddressCircuit.count V E np V+Q ≤ 12*(V+E+1) := by
  have hs : s ≤ V := Nat.le_add_right _ _
  have he : old ≤ E := by
    rw [edgeCapacity_eq]
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3*(2*D+1))).trans (Nat.le_add_right _ _)
  have band : 2*(2*D+1)*old ≤ E := by
    rw [edgeCapacity_eq]
    nlinarith only [Nat.zero_le ((2*D+1)*old),Nat.zero_le (Fintype.card (TemplateEdge e)*seeds)]
  have q : Q ≤ E+s := by
    simp only [Layer.Row,Band,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,Fintype.card_fin]
    nlinarith only [band,ports]
  unfold CellAddressCircuit.count
  omega

/-- Complete gate bound for the physical retained commands, including translation to the
successor's actual keys, linear in the sparse sewn site and edge dimensions. -/
theorem budget_cubic (ports : np ≤ s)
    (widths : d ≤ W ∧ d' ≤ W ∧ w ≤ W ∧ Nat.clog 2 (12*(V+E+1)) ≤ W) :
    budget e F newF cut work extent + lookupCost s Q d d' ≤ cut.size + 20000*(12*(V+E+1))*(W+1)^3 := by
  let R := 12*(V+E+1)
  let unit := R*(W+1)^3
  have hr : 0 < R := by unfold R; positivity
  have hu : 0 < unit := Nat.mul_pos hr (by positivity)
  obtain ⟨hd,hd',hw,hl⟩ := widths
  have vol := volume (old := old) (seeds := seeds) e ports
  change 1+CellAddressCircuit.count s old np s+CellAddressCircuit.count V E np V+Q ≤ R at vol
  have vo := view_cubic F (by omega : 1+CellAddressCircuit.count s old np s ≤ R) ⟨hd,hw,hl⟩
  have vn := view_cubic newF (by omega : 1+CellAddressCircuit.count V E np V ≤ R) ⟨hd',hw,hl⟩
  have big : 1+((old+s)+(s+s))+(((old+old)+np)+s)+CellAddressCircuit.count V E np V+Q ≤ R := by
    simpa only [CellAddressCircuit.count,Nat.add_assoc] using vol
  have bound (a z : ℕ) (cap : s+a+1 ≤ R) (fit : z ≤ W) : lookupCost s a d z ≤ 1000*unit := by
    apply (lookupCost_cubic _ _ _ _ W ((Nat.clog_mono_right 2 (by omega : s+a ≤ R)).trans hl) hd fit).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)).trans_eq (by dsimp [unit]; ring)
  have work' := (prefix_size F work).trans (bound _ _ (by omega) hw)
  have extent' := (prefix_size F extent).trans (bound _ _ (by omega) hw)
  have keys := bound Q d' (by omega) hd'
  have cost (a c : ℕ) (cap : a ≤ c*(W+1)^3) : Q*a ≤ c*unit :=
    (Nat.mul_le_mul (by omega : Q ≤ R) cap).trans_eq (by dsimp [unit]; ring)
  have coord : (1+d+6*w)*(30*d+16) ≤ 500*(W+1)^3 := by
    calc _ ≤ (1+W+6*W)*(30*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have words : 4500*(w+1)^2 ≤ 4500*(W+1)^3 := by
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have hc := cost _ _ coord
  have hw' := cost _ _ words
  unfold budget
  rw [Layer.table_size,Nat.mul_assoc Q (1+d+6*w)]
  change _ ≤ cut.size+20000*R*(W+1)^3
  simp only [Nat.mul_assoc 3200 R] at vo vn
  rw [Nat.mul_assoc 20000 R,←show unit = R*(W+1)^3 from rfl]
  omega

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenFreshCost.lean
section

/-! # Gate bound of all fresh frozen sections of one physical combining node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals CellAddressCircuit
open InheritedProfile BankJoint VPVNP.VerifierNetwork PackedDeckScore
open OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows (view_cubic)
open private padded from OAI.Computability.BorderVNP.PackedNativeDemandRows
open scoped Classical

variable {D m s old np n C C' d d' k k' w W : ℕ} [NeZero D] {K : Type*} [Field K]
  (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
  {A : Type} [Fintype A] (seed : A ↪ Fin n)
  {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (carried : Frame σ (Pins R B d'))
  (F : Fields s old np C d k w σ) (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
  (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (counts : Frame σ (A × Option (Fin e.count) × Fin w))
  (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
  (successor : Fin (edgeCapacity e old n) → σ)

local notation3 "V" => siteCapacity e s n
local notation3 "E" => edgeCapacity e old n
local notation3 "hooks" => InheritedHook.Row old D
local notation3 "targets" => A × (Fin D × Bool)
local notation3 "ops" => adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first

omit [NeZero D] in
/-- The fixed coefficient of the fresh gate cost, independent of the
geometric arrays and the supplied histogram. -/
noncomputable def freshCoefficient := 400000+mainRows e first+100*(ops+InheritedHook.nodes e)

include seed in
/-- Both seed emitters, with every immutable owner bit, physical incidence scan and
terminal query. Their cost is linear in the true sewn row count times a cubic word cost. -/
theorem fresh_cubic (hp : np ≤ s)
    (widths : d' ≤ W ∧ w ≤ W ∧ Nat.clog 2 (12*(V+E+1)) ≤ W) :
    (Fintype.card (Birth.Row e first A)*(1+d') + (counts.size+(Views.frame newF).size+6+
      Fintype.card A*(ops*(100*(w+1)^2)))) +
      (counts.size+queryCost (batchBits targets hooks) d' w+
        cut.size+(Views.frame newF).size+1+Fintype.card hooks*(InheritedHook.nodes e*(100*(w+1)^2))) ≤
    2*counts.size+cut.size+freshCoefficient e first*(V+E+1)*(W+1)^3 := by
  let vol := V+E+1
  let unit := vol*(W+1)^3
  have uv : 0 < vol := Nat.succ_pos _
  have uu : 0 < unit := Nat.mul_pos uv (by positivity)
  have geom := LayerRows.volume (s := s) (old := old) (np := np) (seeds := n) e hp
  have view := view_cubic (R := 12*vol) (W := W) newF (by omega) ⟨widths.1,widths.2.1,widths.2.2⟩
  have nA : Fintype.card A ≤ n := by simpa using Fintype.card_le_of_injective seed seed.injective
  have nt : 1 ≤ Fintype.card (TemplateSite e) := Fintype.card_pos
  have ts : D*2 ≤ Fintype.card (TemplateSite e) := by simp only [TemplateSite,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega
  have seeds : Fintype.card A ≤ vol := nA.trans ((Nat.le_mul_of_pos_right n nt).trans (by dsimp [vol,siteCapacity]; omega))
  have target : Fintype.card targets ≤ V := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact (Nat.mul_le_mul nA ts).trans (Nat.le_add_left _ _)
  have hook : Fintype.card hooks ≤ E := by
    simp only [InheritedHook.Row,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,edgeCapacity_eq]
    nlinarith only [Nat.zero_le (D*old),Nat.zero_le old,Nat.zero_le (Fintype.card (TemplateEdge e)*n)]
  have qsum : Fintype.card targets + Fintype.card hooks ≤ vol := by dsimp [vol]; omega
  let b := batchBits targets hooks
  have hb : b ≤ W := (Nat.clog_mono_right 2 (qsum.trans (by omega : vol ≤ 12*vol))).trans widths.2.2
  have pow : 2^b ≤ 2*vol := padded qsum uv
  have range : b+d'+w+1 ≤ 3*(W+1) := by omega
  have query : queryCost b d' w ≤ 8100*unit := by
    apply (queryCost_le b d' w).trans
    exact (Nat.mul_le_mul pow (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left range 3))).trans_eq (by dsimp [unit]; ring)
  have cube : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ widths.2.1) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have codeword : 1+d' ≤ (W+1)^3 :=
    (show 1+d' ≤ W+1 by omega).trans (by exact Nat.le_self_pow (by decide) _)
  have cap (N c : ℕ) (hN : N ≤ vol) : N*(c*(100*(w+1)^2)) ≤ (100*c)*unit := by
    exact (Nat.mul_le_mul hN (Nat.mul_le_mul_left c (Nat.mul_le_mul_left 100 cube))).trans_eq (by dsimp [unit]; ring)
  have owner : Fintype.card (Birth.Row e first A)*(1+d') ≤ mainRows e first*unit := by
    rw [main_card]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ seeds) codeword).trans_eq (by dsimp [unit]; ring)
  have hookCost := cap _ (InheritedHook.nodes e) (hook.trans (by dsimp [vol]; omega))
  have mainCost := cap _ ops seeds
  have hview : (Views.frame newF).size ≤ 38400*unit := view.trans_eq (by dsimp [unit]; ring)
  have scaled : freshCoefficient e first*vol*(W+1)^3 =
      400000*unit+mainRows e first*unit+(100*ops)*unit+(100*InheritedHook.nodes e)*unit := by
    unfold freshCoefficient
    dsimp only [unit]
    ring
  change _ ≤ 2*counts.size+cut.size+freshCoefficient e first*vol*(W+1)^3
  rw [scaled]
  change queryCost (batchBits targets hooks) d' w ≤ 8100*unit at query
  omega

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNodeCost.lean
section

/-! # Gate bound for the four physical row writers of a shortening node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit VPVNP.VerifierNetwork

variable {D m s old np n C C' d d' k k' w W : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (carried : Frame σ (Pins R B d'))
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))
variable (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
variable (successor : Fin (edgeCapacity e old n) → σ)

local notation3 "V" => siteCapacity e s n
local notation3 "E" => edgeCapacity e old n

/-- Coefficient for all newly written immutable commands, fixed by the paid identity and terminal. -/
noncomputable def nodeCoefficient := 240000+freshCoefficient e first

/-- The actual node writer charges the carried block once, two instances of each shared clip
and count circuit, and a cubic word factor for every sparse sewn site and cable slot. -/
theorem frame_cubic (portSlots : np ≤ s)
    (widths : d ≤ W ∧ d' ≤ W ∧ w ≤ W ∧ Nat.clog 2 (12*(V+E+1)) ≤ W) :
    (frame e first hm seed carried oldF newF cut counts work extent occupied ports successor).size ≤
      carried.size+2*cut.size+2*counts.size+nodeCoefficient e first*(V+E+1)*(W+1)^3 := by
  have inherited := LayerRows.budget_cubic oldF e newF cut work extent portSlots widths
  have born := fresh_cubic e first seed newF cut counts portSlots widths.2
  exact (frame_size e first hm seed carried oldF newF cut counts work extent occupied ports successor).trans
    ((Nat.add_le_add_left (Nat.add_le_add inherited born) _).trans_eq (by unfold nodeCoefficient; ring))

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnWireCost.lean
section

/-! # Retained-wire fragment cost on the sparse pre-sewing and final rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open CellAddressCircuit Inherited Inherited.FrozenTape Diagonal.ExternalSew.FieldExport
open OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows (view_cubic)
open scoped Classical

variable {s m n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)

/-- The two site-local scans and one fixed gate row per candidate endpoint
consume a linear number of rectangles times a cubic in the public word width. -/
theorem frame_cubic {R W : ℕ} (before : 1+count s m n s ≤ R) (after : 1+count s M N s ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (frame F B old present retained).size ≤ 6800*R*(W+1)^3 := by
  have a := view_cubic F before ⟨width,width,depth⟩
  have b := view_cubic B after ⟨width,width,depth⟩
  have rows : 2*m ≤ R := by unfold count at before; omega
  have per : (2+4*w)*(60*w+20) ≤ 400*(W+1)^3 := by
    calc _ ≤ (2+4*W)*(60*W+20) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le W,Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have total := frame_size F B old present retained
  have tail : (2*m)*(2+4*w)*(60*w+20) ≤ 400*R*(W+1)^3 :=
    ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul rows per)).trans_eq (by ring)
  calc _ ≤ _ := total
       _ ≤ (3200*R*(W+1)^3)+(3200*R*(W+1)^3)+(400*R*(W+1)^3) :=
         Nat.add_le_add (Nat.add_le_add a b) tail
       _ = _ := by ring

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnTileCost.lean
section

/-! # The physical tile-fragment frame fits the sparse public circuit budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open CellAddressCircuit Inherited.FrozenTape
open OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows (view_cubic)

variable {σ τ γ : Type} [Fintype σ] [Fintype τ] [Fintype γ]
variable {s m p m' p' C C' d d' k k' w slots R W : ℕ}
variable (F : Fields s m p C d k w σ) (B : Fields s m' p' C' d' k' w τ)
    (oldPin : σ → γ) (newPin : τ → γ) (hd : d≤w) (zero : γ)
    (rows : Fin slots → Option (Item p m' p'))

/-- Both true endpoint scans and every reserved probe fit a single linear
row factor times a cubic in the public binary word bound. -/
theorem physicalFrame_cubic (oldCount : 1+count s m p s ≤ R) (newCount : 1+count s m' p' s ≤ R)
    (slotCount : slots≤R) (width : w≤W) (newWidth : d'≤W) (depth : Nat.clog 2 R ≤ W) :
    (physicalFrame F B oldPin newPin hd zero rows).size ≤ 6500*R*(W+1)^3 := by
  have before := view_cubic F oldCount ⟨hd.trans width,width,depth⟩
  have after := view_cubic B newCount ⟨newWidth,width,depth⟩
  have per : (2+4*w)*(16*w+22) ≤ 100*(W+1)^3 := by
    calc _ ≤ (2+4*W)*(16*W+22) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le W,Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have tail : slots*(2+4*w)*(16*w+22) ≤ 100*R*(W+1)^3 :=
    ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul slotCount per)).trans_eq (by ring)
  calc _ ≤ _ := physicalFrame_size F B oldPin newPin hd zero rows
       _ ≤ 3200*R*(W+1)^3 + 3200*R*(W+1)^3 + 100*R*(W+1)^3 :=
         Nat.add_le_add (Nat.add_le_add before after) tail
       _ = _ := by ring

/-- The six genuine probes per team and tile already fit in the true final
endpoint-directory capacity. -/
theorem physical_slot_capacity {teams tiles old n : ℕ}
    (newCount : 1+count s (old+4*teams*tiles) n s ≤ R) : 6*teams*tiles ≤ R := by
  unfold count at newCount
  rw [Nat.mul_assoc 4] at newCount
  rw [Nat.mul_assoc 6]
  omega

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalTieCost.lean
section

/-! # Sparse cost of the final physical binding tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddressCircuit PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open FrozenTape
open OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows (view_cubic prefix_size)

variable {s m np C d k w R W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m np C d k w σ)

private theorem sitePrefixes_size :
    (sitePrefixes F).size ≤ lookupCost s (m+m+np) d w := by
  let payload := fun (v : Fin s) (j : Fin w) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (.inr (.inr (.inl (.inr (.inl v),j)))) : Expr (Front σ s m np C w))
  let request := fun (u : End m np) (j : Fin d) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (.inl (F.ptr u j)) : Expr (Front σ s m np C w))
  have h := queries_size (layout (Fin s) (End m np)) (fun i => fixed (σ := Front σ s m np C w) (F.sites i))
    payload request 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [sitePrefixes,PackedLookup.lookup,lookupCost,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one,
    payload,request] using h

private theorem keyBudget (rows : 1+CellAddressCircuit.count s m np C+CellAddressCircuit.count s m np s ≤ R)
    (index : Nat.clog 2 R ≤ W) {u v : ℕ} (hu : u ≤ W) (hv : v ≤ W) :
    lookupCost s (m+m+np) u v ≤ 1000*R*(W+1)^3 := by
  have h : s+(m+m+np)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  apply (lookupCost_cubic _ _ _ _ W ((Nat.clog_mono_right 2 (by omega : s+(m+m+np) ≤ R)).trans index) hu hv).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 h)

/-- Both allocation scans, the two batched site reads and all physical endpoint selectors
fit a cubic word bound per sparse row. No individual cable lanes are enumerated. -/
theorem inputs_cubic (work : Fin s → Fin w → σ) (occupied : Fin m → σ) (ports : Fin np → Bool)
    (rows : 1+CellAddressCircuit.count s m np C+CellAddressCircuit.count s m np s ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (inputs F work occupied ports).size ≤ 9000*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have ha := view_cubic F (by omega : 1+CellAddressCircuit.count s m np s ≤ R) ⟨hd,hw,hl⟩
  have hb := LayerRows.cellView_cubic F (by omega : 1+CellAddressCircuit.count s m np C ≤ R) ⟨hd,hk,hw,hl⟩
  have hc := (prefix_size F work).trans (keyBudget rows hl hd hw)
  have he := (sitePrefixes_size F).trans (keyBudget rows hl hd hw)
  have n : 2*m+np ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have per : (1+d+6*w)*(30*d+8) ≤ 500*(W+1)^3 := by
    calc _ ≤ (1+W+6*W)*(30*W+8) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have cost := Nat.mul_le_mul n per
  rw [show R*(500*(W+1)^3) = 500*(R*(W+1)^3) by ring] at cost
  have h := inputs_size F work occupied ports
  rw [Nat.mul_assoc (2*m+np)] at h
  simp only [Nat.mul_assoc 3200 R,Nat.mul_assoc 1000 R,Nat.mul_assoc 9000 R] at *
  omega

variable {shape : Shape} (F' : Fields shape.sites shape.edges np C d k w σ)
variable (occupied : Fin shape.edges → σ) (ports : Fin np → Bool)
local notation3 "S" => shape.sites
local notation3 "M" => shape.edges

/-- The full terminal encoder and optional translation to ordinal site keys fit the same
sparse rectangle times a cubic polynomial in word width and sorting depth. -/
theorem terminal_budget_cubic
    (rows : 1+CellAddressCircuit.count S M np C+CellAddressCircuit.count S M np S ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (Views.frame F').size + 1 + S*3*(100*(w+1)^2) +
      ((inputs (retained F') recoveredPins (Sum.inl ∘ occupied) ports).size + 1 + (2*M+np)*(4500*(w+1)^2)) +
      lookupCost S (Fintype.card (Row M np)) d d ≤ 18500*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have source := inputs_cubic (retained F') recoveredPins (Sum.inl ∘ occupied) ports rows ⟨hd,hk,hw,hl⟩
  have view := view_cubic F' (by omega : 1+CellAddressCircuit.count S M np S ≤ R) ⟨hd,hw,hl⟩
  have lookup := keyBudget rows hl hd hd
  have card : Fintype.card (Row M np) = M+M+np := by
    simp only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  rw [card]
  have site : S ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have edge : 2*M+np ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have scale : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 3))
  have recovery := Nat.mul_le_mul site scale
  have ties := Nat.mul_le_mul edge scale
  have one : 0 < R*(W+1)^3 := Nat.mul_pos (by omega) (by positivity)
  simp only [Nat.mul_assoc 9000 R,Nat.mul_assoc 3200 R,Nat.mul_assoc 1000 R,Nat.mul_assoc 18500 R] at *
  rw [show S*3*(100*(w+1)^2) = 300*(S*(w+1)^2) by ring,
    show (2*M+np)*(4500*(w+1)^2) = 4500*((2*M+np)*(w+1)^2) by ring]
  omega

/-- Gate count of the actual source-key terminal tape. -/
theorem terminalTape_cubic
    (rows : 1+CellAddressCircuit.count S M np C+CellAddressCircuit.count S M np S ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (terminalTape F' occupied ports).size ≤ 18500*R*(W+1)^3 :=
  (terminalTape_size F' occupied ports).trans ((Nat.le_add_right _ _).trans (terminal_budget_cubic F' occupied ports rows widths))

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNodeSchedule.lean
section

/-! # Immutable record writers on the selected physical history

Each writer is the same carry, clipped-band, histogram, birth and hook frame
used by the public history semantics. Its inputs are aliases for the selected
source operands, the histogram digits, the saved cable directory and the
child's immutable records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Shortening.StaticRows
open Shortening.PublicDenseReceipt PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Local gate bound for the immutable writer at a particular scheduled node.
The carry uses its physical child and joined site addresses. The compiled
operand passes are shared by all counts, saved programs and valuations. -/
def NodeWork (hm : 0 < m) (start t : ℕ) (i : Fin S.rounds) (base L C p : ℕ) : Prop :=
  let shape := before S start t i
  let old := shape.parallel S.fanIn
  let V := CoverScale.sites (Cube D) start
  let nSeeds := seedCount S start t i
  let lev := stageLevel S start t (i.val+1)
  let np := portSlots S start t (i.val+1)
  let w := 60*L
  ∀ (I A σ : Type) [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
    O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
    ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
    let pass := selectedPass e O selectPin guess hm
    ∀ (R B : Type) [Fintype R] [Fintype B], Fintype.card R ≤ priorSlots S start base t i →
      ∀ (oldRoom : shape.sites ≤ 2^w) (joinRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins R B w → σ) (seed : A ≃ Fin nSeeds)
        {cells cells' cellWidth cellWidth' : ℕ} (oldF : Fields old.sites old.edges np cells w cellWidth w σ)
        (newF : Fields (siteCapacity e old.sites nSeeds) (edgeCapacity e old.edges nSeeds) np cells' w cellWidth' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ)
        (ports : Fin np → Bool) (successor : Fin (edgeCapacity e old.edges nSeeds) → σ),
        (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom joinRoom childPin)
          oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤ rowWork C V L p old

/-- All immutable record writers satisfy the same rectangle estimate. The
constant and degree precede every input length, processor count and chosen
stage. Earlier row slots include both subdivision and all inner rounds. -/
theorem eventually_frozen_node_work {a x : ℕ} (hm : 0 < m) (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ i : Fin S.rounds, NodeWork S hm start t i base (logWidth r n) C p := by
  let G := passCoefficient e hm
  let p := passDegree e hm
  obtain ⟨H,carry⟩ := eventually_carry_cost S s C₀
  let z := writerWidth S
  let bank := Node.nodeCoefficient e (0,false)
  let factor := sewFactor e (bins S)
  let C := H+2*((bins S+2)*G*z^p)+bank*factor*(z+1)^3
  let exp := max 4 p
  refine ⟨C,exp,?_⟩
  filter_upwards [carry,eventually_ranges S s (fun _ => 0) (fun _ => 0),eventually_ge_atTop 1] with n bound ranges hn
  intro r hr start base hb t ht i
  let shape := before S start t i
  let old := shape.parallel S.fanIn
  let V := CoverScale.sites (Cube D) start
  let nSeeds := seedCount S start t i
  let lev := stageLevel S start t (i.val+1)
  let np := portSlots S start t (i.val+1)
  let L := logWidth r n
  let w := 60*L
  intro I A σ _ _ _ O key selectPin guess pass R B _ _ cardR oldRoom joinRoom childPin seed cells cells' cw cw' oldF newF work extent occupied ports successor
  have rdy := (ranges r hr).2 t ht i
  obtain ⟨hZ,word,sort,terms,after⟩ := writer_ranges S rdy hn hr
  have seedCard : Fintype.card A = nSeeds := (Fintype.card_congr seed).trans (Fintype.card_fin _)
  have source : pass.cut.size+pass.counts.size ≤ (old.edges+nSeeds+1)*G*(z*L)^p := by
    rw [←seedCard]
    exact selectedPass_size e O selectPin guess hm hZ (by rw [key,seedCard]; exact sort) terms
  have carryCost := (carryFrame_size oldRoom joinRoom childPin).trans (bound r hr base hb t ht i _ cardR)
  have portsFit : np ≤ old.sites := by
    change S.fanIn^(i.val+1)*_ ≤ S.fanIn*shape.sites
    rw [pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t i)
  let next := old.sew e nSeeds
  have after' : Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ z*L := by
    rw [before_next] at after
    exact after
  have raw := Node.frame_cubic e (0,false) hm seed.toEmbedding (carryFrame oldRoom joinRoom childPin)
    oldF newF pass.cut pass.counts work extent occupied ports successor portsFit ⟨word,word,word,after'⟩
  have hL : 1≤L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have seedSize := (ranges r hr).1 t i
  change nSeeds ≤ V*bins S at seedSize
  have rows : old.edges+nSeeds+1 ≤ (bins S+2)*old.volume V := by
    unfold Shape.volume
    nlinarith only [seedSize,Nat.zero_le ((bins S)*(old.sites+old.edges+1))]
  have sewn : next.sites+next.edges+1 ≤ factor*old.volume V :=
    (show next.sites+next.edges+1 ≤ next.volume V by unfold Shape.volume; omega).trans (Shape.sew_volume e old _ _ _ seedSize)
  have wl : z*L+1 ≤ (z+1)*L := by nlinarith only [hL]
  have scale (j : ℕ) (hj : j ≤ exp) := Nat.pow_le_pow_right hL hj
  have cuts := source.trans (Nat.mul_le_mul_right ((z*L)^p) (Nat.mul_le_mul_right G rows))
  have twice : 2*pass.cut.size+2*pass.counts.size ≤ 2*((bins S+2)*old.volume V*G*(z*L)^p) := by omega
  apply raw.trans
  change _ ≤ C*old.volume V*L^exp
  calc
    _ ≤ H*old.volume V*L^4 + 2*((bins S+2)*old.volume V*G*(z*L)^p) + bank*(factor*old.volume V)*((z+1)*L)^3 := by
      rw [Nat.add_assoc (carryFrame oldRoom joinRoom childPin).size]
      exact Nat.add_le_add (Nat.add_le_add carryCost twice) (Nat.mul_le_mul (Nat.mul_le_mul_left bank sewn) (Nat.pow_le_pow_left wl _))
    _ = H*old.volume V*L^4 + 2*((bins S+2)*G*z^p)*old.volume V*L^p + bank*factor*(z+1)^3*old.volume V*L^3 := by rw [mul_pow]; ring
    _ ≤ H*old.volume V*L^exp + 2*((bins S+2)*G*z^p)*old.volume V*L^exp + bank*factor*(z+1)^3*old.volume V*L^exp := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (scale 4 (le_max_left ..))) (Nat.mul_le_mul_left _ (scale p (le_max_right ..)))) (Nat.mul_le_mul_left _ (scale 3 (by dsimp only [exp]; omega)))
    _ = _ := by dsimp only [C]; ring

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenPrepFreshCost.lean
section

/-! # Gate count for freshly frozen subdivision records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints PackedHistoryCircuit WorkWords
open CellAddressCircuit Subdivision VPVNP.VerifierNetwork ParseBatchSort
open OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows (view_cubic prefix_size)

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
    (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np)
    (fit : (s.subdivide extra).sites ≤ 2^w)

private theorem dimensions (s m np extra : ℕ) :
    let R := 8*(extra+1)*(s+m+np+1)
    1+CellAddressCircuit.count s m np s ≤ R ∧
      1+CellAddressCircuit.count (s+extra*m) ((extra+1)*m) np (s+extra*m) ≤ R ∧
      s+(m+m+np)+1 ≤ R ∧ Fintype.card (Gates.Row m np extra) ≤ R := by
  simp only [Gates.Row,Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,CellAddressCircuit.count]
  constructor
  · nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]
  constructor
  · nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]
  constructor <;> nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]

set_option maxHeartbeats 1500000 in
/-- The two site-address scans, both prefix lookups and every newly frozen
record cost a cubic word factor per allocated site, cable or port. The old
owner-key queries retain their separate charge. -/
theorem leafCharge_cubic (i : Fin k) (W : ℕ) (hw : w ≤ W)
    (hlog : Nat.clog 2 (8*(extra+1)*(s.sites+s.edges+np+1)) ≤ W) :
    leafCharge (B := B) T prior ports fit i ≤
      lookupCost s.sites (Fintype.card T.Rows) w w + 15000*(8*(extra+1)*(s.sites+s.edges+np+1))*(W+1)^3 := by
  let R := 8*(extra+1)*(s.sites+s.edges+np+1)
  let unit := R*(W+1)^3
  let old := oldFields (B := B) T prior ports fit i
  let new := newFields (B := B) (Old := Old) T ports fit i
  let col := siteWord (s := s) (w := w) (B := B) (Old := Old) (extra := extra) T i
  let present := hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i
  obtain ⟨rows₀,rows₁,prefixRows,rows⟩ := dimensions s.sites s.edges np extra
  have oldSize : (Views.frame old).size ≤ 3200*unit := (view_cubic old rows₀ ⟨hw,hw,hlog⟩).trans_eq (by ring)
  have newSize : (Views.frame new).size ≤ 3200*unit := (view_cubic new rows₁ ⟨hw,hw,hlog⟩).trans_eq (by ring)
  have prefixes (b : Bool) : (Layer.prefixFrame old (col b)).size ≤ 1000*unit := by
    have log := (Nat.clog_mono_right 2 ((Nat.le_succ _).trans prefixRows)).trans hlog
    exact (prefix_size old (col b)).trans ((lookupCost_cubic s.sites (s.edges+s.edges+np) w w W log hw hw).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 prefixRows)).trans_eq (by ring)))
  let Q := Fintype.card (Gates.Row s.edges np extra)
  have command : Q*(1+w+6*w)*(30*(w+w)+18) ≤ 500*unit := by
    rw [Nat.mul_assoc]
    have factor : (1+w+6*w)*(30*(w+w)+18) ≤ 500*(W+1)^3 := by
      calc _ ≤ (1+W+6*W)*(30*(W+W)+18) := by gcongr
           _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
    exact (Nat.mul_le_mul rows factor).trans_eq (by ring)
  have emission : Q*(4500*(w+1)^2) ≤ 4500*unit := by
    have factor : (w+1)^2 ≤ (W+1)^3 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 3))
    exact (Nat.mul_le_mul rows (Nat.mul_le_mul_left 4500 factor)).trans_eq (by ring)
  have scan := Gates.inputs_size old new (col false) (col true) present
  change (Gates.inputs old new (col false) (col true) present).size ≤
    (Views.frame old).size + ((Views.frame new).size +
      ((Layer.prefixFrame old (col false)).size + (Layer.prefixFrame old (col true)).size)) +
    Q*(1+w+6*w)*(30*(w+w)+18) at scan
  have p₀ := prefixes false
  have p₁ := prefixes true
  have pos : 0 < unit := by dsimp [unit,R]; positivity
  unfold leafCharge
  apply Nat.add_le_add_left
  change (Gates.inputs old new (col false) (col true) present).size + 1 + Q*(4500*(w+1)^2) ≤ 15000*R*(W+1)^3
  rw [Nat.mul_assoc 15000 R]
  change _ ≤ 15000*unit
  have sum := Nat.add_le_add (Nat.add_le_add oldSize (Nat.add_le_add newSize (Nat.add_le_add p₀ p₁))) command
  refine (Nat.add_le_add (Nat.add_le_add_right (scan.trans sum) 1) emission).trans ?_
  omega

/-- Closed near-linear bound at the true subdivision widths. Its sorting
depth depends logarithmically on the incoming rectangle and the hop count. -/
theorem leafCharge_polynomial (i : Fin k) :
    leafCharge (B := B) T prior ports fit i ≤
      lookupCost s.sites (Fintype.card T.Rows) w w + 15000*(8*(extra+1)*(s.sites+s.edges+np+1))*
        (w + Nat.clog 2 (s.sites+2*s.edges+np+2) + Nat.clog 2 (8*(extra+1)) + 1)^3 := by
  apply leafCharge_cubic T prior ports fit i _ (by omega)
  have base : s.sites+s.edges+np+1 ≤ s.sites+2*s.edges+np+2 := by omega
  apply Nat.clog_le_of_le_pow
  rw [pow_add,pow_add]
  have a := Nat.le_pow_clog (by decide : 1<2) (8*(extra+1))
  have b := base.trans (Nat.le_pow_clog (by decide : 1<2) (s.sites+2*s.edges+np+2))
  exact (Nat.mul_le_mul a b).trans (by
    rw [Nat.mul_comm (2^Nat.clog 2 (8*(extra+1))) _]
    gcongr
    exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) w))

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedOriginalDescriptionRows.lean
section

/-! # Row-major original description entries and their final physical payload

A private description has one public row for every pair of a bottom bundle
and an original tile. Euclidean quotient and remainder identify that pair.
Its terminal vertex is the actual retained host of the named execution.
Consequently the full padded description length is paid at this very vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

/-- The row-major description numbering of the original bundle/site array. -/
def descriptionOrder {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (bottom : Pack D P bits K)
    (bundles sites entries : ℕ) (count : entries = bundles*sites) (order : Fin sites ≃ bottom.layout.Site) :
    Fin entries ≃ (parallelPacks fun _ : Fin bundles => bottom).layout.Site :=
  (finCongr count).trans (finProdFinEquiv.symm.trans
    (((Equiv.refl (Fin bundles)).prodCongr order).trans (Equiv.sigmaEquivProd (Fin bundles) bottom.layout.Site).symm))

/-- Quotient selects the bottom bundle; remainder selects its actual public
site number. -/
theorem descriptionOrder_coordinates {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (bottom : Pack D P bits K)
    {bundles sites entries : ℕ} (count : entries = bundles*sites) (order : Fin sites ≃ bottom.layout.Site)
    (j : Fin entries) :
    let a := descriptionOrder bottom bundles sites entries count order j
    (a.1.val,(order.symm a.2).val) = (j.val/sites,j.val%sites) := by
  let a : Fin bundles × Fin sites := finProdFinEquiv.symm ((finCongr count) j)
  change (a.1.val,(order.symm (order a.2)).val) = _
  rw [order.symm_apply_apply]
  rfl

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{_,u} deep good V w) (bottom : Admissible good 0)
    (q : (packHistory bottom M.epoch T).Index)

/-- The physical receiving vertex of every real private description in the
native delivery directory. Distinct rows have distinct retained vertices. -/
noncomputable def originalDescriptionRows (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site) :
    Fin dir.entries ↪ (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site :=
  (descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order).toEmbedding.trans
    (enrichedOuterHosts M bottom q).site

/-- The description-size hypothesis needed by the physical incoming-lane
bound, for the real row-major directory on this selected named history. -/
theorem originalDescriptionRows_payload (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site) (base : RecordData bottom.val.pack.layout)
    (startBound : ∀ v, dir.description ≤ base.payload v) (j : Fin dir.entries) :
    dir.description ≤ (M.historyFields bottom base T q).payload
      (originalDescriptionRows M bottom q dir count order j) := by
  let a := descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j
  have h := congrArg Prod.snd (enrichedOriginal_fields M bottom base q a.1 a.2)
  exact (startBound a.2).trans h.ge

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalDescriptionPayload.lean
section

/-! # Compiled private selectors charge the payload of the actual retained box

The row used by the delivery directory and the original-site injection
used by the physical record bound agree on each complete packing history.
Its original description length is consequently paid at the same receiving
vertex that the native placement program reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Shortening Shortening.Adaptive Shortening.PublicCapacity Packing
open BorderVNP.Epoch BorderVNP.Epoch.Round Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Normalized EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
    {start T w : ℕ} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    (dir : Directory.Layout) {pw : Fin dir.sites → ℕ}
    (compiled : SelectedSchedule.Compiled pw deep budget cap w)
    (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=SelectedSchedule.boundaryShape S start)
      (w:=w) (bits:=pw) budget) 0)
    (count : dir.entries=(fan S)^T*dir.sites) (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)
    (initial : ∀ i, bottom.val.pack.layout.attach i = order i)
    (named : ∀ i, (bottom.val.rows.site (order i)).val = i.val)
    (q : (packHistory bottom compiled.machine.epoch T).Index)

local notation "sh" => SelectedSchedule.boundaryShape S start T
local notation "off" => flatOffset (compiledOffset S start) T

include initial named in
/-- The checked public slot for each original private description equals
the true stable site number of the physical retained-box injection. -/
theorem originalDescription_selector (positive : 0<(sh).sites) (j : Fin dir.entries) :
    let s := ((packHistory bottom compiled.machine.epoch T).term q).val
    let old := originalDescriptionRows compiled.machine bottom q dir count order
    originalPins positive off ((finCongr count) j) = s.rows.site (old j) := by
  intro s old
  let z : Fin ((fan S)^T) × Fin dir.sites := finProdFinEquiv.symm ((finCongr count) j)
  let h := enrichedOuterHosts compiled.machine bottom q
  have id : s.rows.site ((flattenPack T s.pack).layout.attach z) = s.rows.site (old j) :=
    congrArg s.rows.site ((h.attach z).trans (congrArg (fun v => h.site ⟨z.1,v⟩) (initial z.2)))
  have row := compiledPack_gridRow compiled bottom (fun i => (congrArg (fun v => (bottom.val.rows.site v).val) (initial i)).trans (named i))
    T le_rfl q z
  have oi := originalPin_value positive off z _ row.symm
  rw [show finProdFinEquiv z = (finCongr count) j from finProdFinEquiv.apply_symm_apply _] at oi
  exact oi.trans id

include initial named in
/-- The native selector's identified receiver carries the charged original
description. This combines the schedule's true numeric lookup with the
preserved scalar fields of the same physical packing history. -/
theorem originalDescription_charged (positive : 0<(sh).sites) (base : RecordData bottom.val.pack.layout)
    (room : ∀ v, dir.description ≤ base.payload v) :
    let s := ((packHistory bottom compiled.machine.epoch T).term q).val
    let old := originalDescriptionRows compiled.machine bottom q dir count order
    (∀ j, originalPins positive off ((finCongr count) j) = s.rows.site (old j)) ∧
    ∀ j, dir.description ≤ (compiled.machine.historyFields bottom base T q).payload (old j) :=
  ⟨originalDescription_selector dir compiled bottom count order initial named q positive,
   originalDescriptionRows_payload compiled.machine bottom q dir count order base room⟩

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedOriginalBoxResolution.lean
section

/-! # Resolving opaque original boxes at their retained terminal sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited

/-- Resolving the original transmission at each retained site and keeping the public
table elsewhere gives the exact padded site array, including empty slots. -/
theorem originalBoxes_resolved {X : Type} {s n : ℕ} (old : Fin n ↪ X) (siteID : X ↪ Fin s)
    (known full : Fin s → List (List Factor)) (body : X → List (List Factor))
    (fs : Fin n → List Factor) (realizes : BoxRoster.Realizes siteID body full)
    (outside : ∀ i, i ∉ Set.range (old.trans siteID) → known i = full i)
    (singleton : ∀ j, body (old j) = [fs j]) (i : Fin s) :
    (originalBoxes (old.trans siteID) known i).map (Source.factors fs) =
      FinalCell.slots siteID body i := by
  rw [realizes.slots_eq]
  cases hi : Function.partialInv (old.trans siteID) i with
  | none =>
    have absent : i ∉ Set.range (old.trans siteID) := by
      rintro ⟨j,rfl⟩
      rw [Function.partialInv_left (old.trans siteID).injective] at hi
      contradiction
    rw [originalBoxes,hi,Option.elim_none,List.map_map]
    change (known i).map id = full i
    simpa only [List.map_id_fun,id_eq] using outside i absent
  | some j =>
    obtain rfl := ((old.trans siteID).injective.isPartialInv j i).mp hi
    rw [originalBoxes_at,show (old.trans siteID) j = siteID (old j) from rfl,realizes.live,singleton]
    rfl

end CellPacketGeometry.History

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellSparse Packet CellPacketGeometry.History Inherited
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)
    (rows : ∀ t ht, (M t ht).F.SiteRows) (number : e.Entry → ℕ) (bottom : Admissible good 0)
    (base : Site.Programs bottom.val.pack.layout) (q : (packHistory bottom M.epoch T).Index)
    (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)

local notation3 "leaf(" j ")" => descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j
local notation "old" => originalDescriptionRows M bottom q dir count order
local notation3 "siteID" => ((packHistory bottom M.epoch T).term q).val.rows.site
local notation "program" => M.terminalPrivatePrograms rows number bottom base q

/-- A terminal site's original transmission row contains exactly the one-copy
factor tables of the corresponding bottom program. -/
theorem originalDescription_boxes (j : Fin dir.entries) :
    ((program) ((old) j)).program.boxes = (base (leaf(j)).2).program.boxes := by
  rw [Site.Lineage.boxes_eq_birth,Site.Lineage.boxes_eq_birth]
  exact congrArg Site.boxes (M.terminalPrivatePrograms_birth rows number bottom base q (leaf(j)).1 (leaf(j)).2)

/-- In a selected outer history the opaque entries resolve to their original bottom
boxes. The remaining physical rows contain the public factor tables of that history. -/
theorem originalDescription_resolved
    (known full : Fin (shape T).sites → List (List Factor)) (fs : Fin dir.entries → List Factor)
    (realizes : BoxRoster.Realizes (siteID) (fun v => ((program) v).program.boxes) full)
    (outside : ∀ i, i ∉ Set.range ((old).trans (siteID)) → known i = full i)
    (single : ∀ j, (base (leaf(j)).2).program.boxes = [fs j]) (i : Fin (shape T).sites) :
    (originalBoxes ((old).trans (siteID)) known i).map (Source.factors fs) =
      FinalCell.slots (siteID) (fun v => ((program) v).program.boxes) i :=
  originalBoxes_resolved (old) (siteID) known full _ fs realizes outside
    (fun j => (originalDescription_boxes M rows number bottom base q dir count order j).trans (single j)) i

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryOriginalDelivery.lean
section

/-! # Authentic input-entry addresses for the real cells of the history geometry

Every opaque box occurrence in a real cell has its own original transmission
index. Its destination is the final cell of the retained original host. Both the
injection and this destination equality follow from the selected box roster.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords

variable {a C cap d t entries : ℕ} {R B U V E : Type}
variable (S : Schema R B) (L : Schema U V) (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "G₀" => directory S L (originalBoxes entry known) sh lh priv rep args x y cells off box

/-- Real cell/opaque-box positions, omitting the extra slot used for inactive history rows. -/
abbrev RealOccurrence {n C entries : ℕ} (G : Directory (Fin n) (Fin entries) (C+1)) :=
  Σ c : Fin C, Fin ((G.cellBoxes c.castSucc).filterMap Sum.getRight?).length

/-- Recover the original input row directly from the stable ordinal of the cell's
opaque box. Distinct positions of all real cells have distinct input rows. -/
noncomputable def originalDelivery : RealOccurrence (G₀) ↪ Fin entries :=
  (Fin.castSuccEmb.sigmaMap (fun c => Function.Embedding.refl
    (Fin (((G₀).cellBoxes c.castSucc).filterMap Sum.getRight?).length))).trans
      ((G₀).deliveryEmbedding (original_once S L entry known sh lh priv rep args x y cells off box))

local notation3 "sendRow" => originalDelivery S L entry known sh lh priv rep args x y cells off box

/-- The delivered row number is the private original name at this exact local
position of the actual native box table. -/
theorem originalDelivery_get (z : RealOccurrence (G₀)) :
    sendRow z = (((G₀).cellBoxes z.1.castSucc).filterMap Sum.getRight?).get z.2 :=
  congrArg Prod.snd ((G₀).originalIndex_get ⟨z.1.castSucc,z.2⟩)

/-- Exactly the original entries hosted by this real cell are selected from its
typed box table, including when its other sites carry arbitrary known boxes. -/
theorem originalDelivery_mem (c : Fin C) (j : Fin entries) :
    j ∈ (((G₀).cellBoxes c.castSucc).filterMap Sum.getRight?) ↔ cells (entry j)=c := by
  rw [cell_boxes S L (originalBoxes entry known) sh lh priv rep args x y cells off box c,List.filterMap_flatMap]
  simp only [List.mem_flatMap,originalBoxes_private,Option.mem_toList,owned,List.mem_filter,
    List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨host,selected,source⟩
    exact ((entry.injective.isPartialInv j host).mp source) ▸ selected
  · intro selected
    exact ⟨entry j,selected,Function.partialInv_left entry.injective j⟩

/-- The opaque transmission row's genuine retained host is in its receiver cell. -/
theorem originalDelivery_receiver (z : RealOccurrence (G₀)) : cells (entry (sendRow z)) = z.1 := by
  rw [originalDelivery_get]
  exact (originalDelivery_mem S L entry known sh lh priv rep args x y cells off box z.1 _).mp (List.get_mem ..)

/-- Every original input entry occurs at one of the real receiving cells. -/
theorem originalDelivery_surjective : Function.Surjective sendRow := by
  intro j
  let c := cells (entry j)
  have mem := (originalDelivery_mem S L entry known sh lh priv rep args x y cells off box c j).mpr rfl
  obtain ⟨n,hn,hj⟩ := List.getElem_of_mem mem
  exact ⟨⟨c,⟨n,hn⟩⟩,(originalDelivery_get S L entry known sh lh priv rep args x y cells off box _).trans hj⟩

end CellPacketGeometry.History

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellSparse CellPacketGeometry.History
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{_,u} deep good V w) (bottom : Admissible good 0)
    (q : (packHistory bottom M.epoch T).Index) (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)

local notation3 "lastState" => ((packHistory bottom M.epoch T).term q).val
local notation3 "original" => originalDescriptionRows M bottom q dir count order

/-- The specific chronological real-cell injection uses the row-major original
bundle/tile directory and the final sparse site numbering of the named execution.
The receiver and the description-payload charge refer to the same retained vertex. -/
theorem originalDescription_delivery {C cap d t : ℕ} {R B U J E : Type}
    (F : Inherited.FrozenTape.Schema R B) (L : Inherited.FrozenTape.Schema U J)
    (known : Fin (shape T).sites → List (List Factor))
    (sh : ∀ r, (F.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Inherited.FrozenTape.Pins R B d → Bool) (y : Inherited.FrozenTape.Pins U J t → Bool)
    (cells : Fin (shape T).sites → Fin C) (off box : Fin (shape T).sites → ℕ)
    (base : RecordData bottom.val.pack.layout) (room : ∀ v, dir.description ≤ base.payload v) :
    let entry := (original).trans (lastState).rows.site
    let G := directory F L (originalBoxes entry known) sh lh priv rep args x y cells off box
    let rows := originalDelivery F L entry known sh lh priv rep args x y cells off box
    ∀ z : RealOccurrence G, cells ((lastState).rows.site (original (rows z))) = z.1 ∧
      dir.description ≤ (M.historyFields bottom base T q).payload (original (rows z)) := by
  intro entry G rows z
  exact ⟨originalDelivery_receiver F L entry known sh lh priv rep args x y cells off box z,
    originalDescriptionRows_payload M bottom q dir count order base room (rows z)⟩

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryBoxErasure.lean
section

/-! # Exact support of original-factor erasure in the selected physical history

The public roster starts with empty bodies at the bottom. Its differences from
the full mathematical roster can only occur at the terminal retained row of a
genuine original transmission entry. New paid templates and subdivision holes
are independent of this erasure.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse EnrichedOuter Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace Shortening.StaticRows
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m) (S : SiteSchedule e) (start : ℕ)
variable (number : e.Entry → ℕ)

/-- Any changed terminal row has one specific bottom slot and row-major copy
index. Their chronological displacement is the public compiled port offset. -/
theorem historyRoster_difference
    (full erased : Fin (boundaryShape S start 0).sites → List (List Factor))
    (t : ℕ) (r : Fin (boundaryShape S start t).sites)
    (change : historyRoster S start number full t r ≠ historyRoster S start number erased t r) :
    ∃ (child : Fin ((fan S)^t)) (bottom : Fin (boundaryShape S start 0).sites),
      r.val=flatOffset (compiledOffset S start) t child + bottom.val ∧ full bottom≠erased bottom := by
  induction t with
  | zero => exact ⟨0,r,by simp [flatOffset],change⟩
  | succ t ih =>
    let V := fun j => (before S start t j).sites
    let seeds := fun i : Fin S.rounds => seedCount S start t i.val
    let rect := fun i : Fin S.rounds => (rfl : V (i.val+1) = siteCapacity e (S.fanIn*V i.val) (seeds i))
    let fa := BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
      (historyRoster S start number full t)
    let fb := BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
      (historyRoster S start number erased t)
    have diff : BoxRoster.steps e number seeds rect fa S.rounds r ≠ BoxRoster.steps e number seeds rect fb S.rounds r := change
    obtain ⟨inner,subrow,atInner,changed⟩ :=
      BoxRoster.steps_difference e number seeds rect fa fb S.rounds le_rfl r diff
    obtain ⟨prev,subval,hdiff⟩ := BoxRoster.subdivided_difference (interiors S)
      (historyRoster S start number full t) (historyRoster S start number erased t) subrow changed
    obtain ⟨old,first,atOld,baseChange⟩ := ih prev hdiff
    refine ⟨copyIndex (fan S) t (inner,old),first,?_,baseChange⟩
    rw [flatOffset_succ,atInner,subval,atOld,Nat.add_assoc]
    rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal.ExternalSew

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.EnrichedOuter RowTrace
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable {start T w : ℕ} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
variable (dir : Directory.Layout) {pw : Fin dir.sites → ℕ}
variable (compiled : SelectedSchedule.Compiled pw deep budget cap w)
variable (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=SelectedSchedule.boundaryShape S start)
  (w:=w) (bits:=pw) budget) 0)
variable (count : dir.entries=(fan S)^T*dir.sites) (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)
variable (initial : ∀ i, bottom.val.pack.layout.attach i=order i)
variable (named : ∀ i, (bottom.val.rows.site (order i)).val=i.val)
variable (q : (packHistory bottom compiled.machine.epoch T).Index)

local notation3 "rootState" => ((packHistory bottom compiled.machine.epoch T).term q).val
local notation3 "entry₀" => (originalDescriptionRows compiled.machine bottom q dir count order).trans (rootState).rows.site

include initial named in
/-- The branch-independent roster with all bottom factor bodies erased agrees
with the full roster at every site outside the authentic original-entry injection. -/
theorem erasedRoster_outside (number : e.Entry → ℕ)
    (initialRoster : Fin (SelectedSchedule.boundaryShape S start 0).sites → List (List Factor))
    (bodies : bottom.val.pack.layout.Site → List (List Factor))
    (base : BoxRoster.Realizes bottom.val.rows.site bodies initialRoster)
    (r : Fin (SelectedSchedule.boundaryShape S start T).sites) (notOriginal : r ∉ Set.range (entry₀)) :
    SelectedSchedule.historyRoster S start number (fun _ => []) T r =
      SelectedSchedule.historyRoster S start number initialRoster T r := by
  by_contra neq
  obtain ⟨bundle,bottomRow,located,changed⟩ := SelectedSchedule.historyRoster_difference e S start number
    initialRoster (fun _ => []) T r (Ne.symm neq)
  have live : bottomRow ∈ Set.range bottom.val.rows.site := by
    by_contra absent
    exact changed (base.hole bottomRow absent)
  obtain ⟨v,atV⟩ := live
  let tile := order.symm v
  let j := (finCongr count).symm (finProdFinEquiv (bundle,tile))
  have tileVal : bottomRow.val=tile.val := by
    rw [←atV]
    simpa only [tile,Equiv.apply_symm_apply] using named tile
  have address : flatOffset (compiledOffset S start) T bundle+tile.val = r.val := by rw [tileVal] at located; exact located.symm
  have pos : 0<(SelectedSchedule.boundaryShape S start T).sites := Nat.zero_lt_of_lt r.isLt
  have eqn := PackedHistoryCircuit.TerminalCells.originalDescription_selector dir compiled bottom count order
    initial named q pos j
  have read := PackedHistoryCircuit.TerminalCells.originalPin_value pos (flatOffset (compiledOffset S start) T)
    (bundle,tile) r address
  refine notOriginal ⟨j,?_⟩
  change (rootState).rows.site (originalDescriptionRows compiled.machine bottom q dir count order j) = r
  rw [←eqn]
  simpa only [j,Equiv.apply_symm_apply] using read

/-- Public box directory selected before any private input, histogram, or final
network placement. Each bottom tile gets an opaque delivery key at its static
compiled site number. Every other row carries only its known paid-template bodies. -/
noncomputable def scheduledBoxes (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)
    (i : Fin (SelectedSchedule.boundaryShape S start T).sites) : List (CellSparse.Packet.Source.Box (Fin dir.entries)) :=
  let fixedRow := fun j : Fin dir.entries => PackedHistoryCircuit.TerminalCells.originalPins pos
    (flatOffset (compiledOffset S start) T) ((finCongr count) j)
  let known := SelectedSchedule.historyRoster S start number (fun _ => []) T
  (Function.partialInv fixedRow i).elim ((known i).map Sum.inl) fun j => [.inr j]

include initial named in
/-- For every selected branch the static opaque box directory is exactly the
typed schedule identified by its authentic retained-original embedding. -/
theorem scheduledBoxes_eq (number : e.Entry → ℕ) (pos : 0<(SelectedSchedule.boundaryShape S start T).sites) :
    scheduledBoxes dir count number pos = CellPacketGeometry.History.originalBoxes (entry₀)
      (SelectedSchedule.historyRoster S start number (fun _ => []) T) := by
  have key : (fun j : Fin dir.entries => PackedHistoryCircuit.TerminalCells.originalPins pos
      (flatOffset (compiledOffset S start) T) ((finCongr count) j)) = (entry₀) := by
    funext j
    exact PackedHistoryCircuit.TerminalCells.originalDescription_selector dir compiled bottom count order
      initial named q pos j
  funext i
  unfold scheduledBoxes CellPacketGeometry.History.originalBoxes
  rw [key]

include initial named in
/-- Resolution of every original input key and public paid table of the actual
terminal machine, using its bottom realization and single original factor table.
The resulting schedule is fixed before its branch index and private factor values. -/
theorem scheduledBoxes_resolved (rows : ∀ t ht, (compiled.machine t ht).F.SiteRows)
    (number : e.Entry → ℕ) (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)
    (base : Site.Programs bottom.val.pack.layout)
    (initialRoster : Fin (SelectedSchedule.boundaryShape S start 0).sites → List (List Factor))
    (real : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) initialRoster)
    (fs : Fin dir.entries → List Factor)
    (single : ∀ j, (base ((descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j).2)).program.boxes = [fs j])
    (i : Fin (SelectedSchedule.boundaryShape S start T).sites) :
    (scheduledBoxes dir count number pos i).map (CellSparse.Packet.Source.factors fs) =
      FinalCell.slots (rootState).rows.site
        (fun v => (compiled.machine.terminalPrivatePrograms rows number bottom base q v).program.boxes) i := by
  rw [scheduledBoxes_eq dir compiled bottom count order initial named q number pos]
  apply originalDescription_resolved compiled.machine rows number bottom base q dir count order _
    (SelectedSchedule.historyRoster S start number initialRoster T) fs _ _ single i
  · exact compiled.historyBoxRoster rows number bottom base initialRoster real T le_rfl q
  · exact erasedRoster_outside dir compiled bottom count order initial named q number initialRoster
      (fun v => (base v).program.boxes) real

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryPaidBoxShape.lean
section

/-! # At most one known paid template per static history row

An empty initial roster passes unchanged through subdivisions and parallel
copies. Each newly installed seed site has either an empty roster or the one
public table of its designated paid site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing CellSparse Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- Exact two possible shapes of an erased public slot. -/
def Known (tables : List (List Factor)) : Prop :=
  tables=[] ∨ ∃ (a : Fin e.count) (v : (e.net a).Site), tables=[[PaidBox.tableFactor e number a v]]

private theorem template_known (t : TemplateSite e) : Known e number (template e number t) := by
  rcases t with _ | u | ⟨a,v⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨a,v,rfl⟩

private theorem sewn_known {s n : ℕ} (base : Fin s → List (List Factor)) (h : ∀ i, Known e number (base i))
    (i : Fin (siteCapacity e s n)) : Known e number (sewn e number base i) := by
  unfold sewn
  split
  · exact h _
  · exact template_known e number _

/-- A fixed inner sequence preserves the zero-or-one-paid-table classification. -/
theorem steps_known {b k : ℕ} {V : ℕ → ℕ} (seeds : Fin b → ℕ)
    (rect : ∀ i : Fin b, V (i.val+1)=siteCapacity e (k*V i.val) (seeds i))
    (base : Fin (V 0) → List (List Factor)) (h : ∀ i, Known e number (base i)) (j : ℕ) (r : Fin (V j)) :
    Known e number (steps e number seeds rect base j r) := by
  induction j with
  | zero => exact h r
  | succ j ih =>
    rw [steps]
    split
    · exact sewn_known e number _ (fun _ => ih _) _
    · exact Or.inl rfl

end Packing.Inherited.BoxRoster

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse EnrichedOuter Diagonal.ExternalSew
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    (start : ℕ) (number : e.Entry → ℕ)

/-- Every slot of the canonical erased outer history is either empty or the
genuine one-copy body of a specific paid template of the fixed identity. -/
theorem historyRoster_known (t : ℕ) (i : Fin (boundaryShape S start t).sites) :
    BoxRoster.Known e number (historyRoster S start number (fun _ => []) t i) := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [historyRoster]
    apply BoxRoster.steps_known
    intro j
    unfold BoxRoster.subdivided
    split
    · exact ih _
    · exact Or.inl rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {start T : ℕ} (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

/-- The actual immutable box list is empty, one paid table, or one opaque
original delivery key. It never contains a copy-expanded payload. -/
theorem scheduledBoxes_cases (i : Fin (SelectedSchedule.boundaryShape S start T).sites) :
    let bs := scheduledBoxes dir count number pos i
    bs=[] ∨ (∃ a v, bs=[.inl [PaidBox.tableFactor e number a v]]) ∨ ∃ j, bs=[.inr j] := by
  intro bs
  dsimp only [bs,scheduledBoxes]
  cases Function.partialInv _ i with
  | some j => exact Or.inr (Or.inr ⟨j,rfl⟩)
  | none =>
    rcases SelectedSchedule.historyRoster_known S start number T i with hx | ⟨a,v,hx⟩
    · exact Or.inl (by rw [hx]; rfl)
    · exact Or.inr (Or.inl ⟨a,v,by rw [hx]; rfl⟩)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSignedBoxResolution.lean
section

/-! # Resolution of original signed verification boxes in the frozen packet

The static slot ownership uses the row numbers of the selected seed before
the profile is known. The single protected box at each such original slot
is exactly the ordered factor list printed in that seed's private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation3 (prettyPrint := false) "geometry" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "original" v => W.seedStored position tag sites edges ports channels groups v

/-- Every scheduled paid entry and every original pointer, including pointers
with the same bytes on different leaves, resolves to its own ordered boxes
on a genuine public history. All unused destination rows resolve to empty. -/
theorem frozen_signed_boxes_resolved
    (rows : ∀ t ht, (plan.compiled.machine t ht).F.SiteRows) (number : e.Entry → ℕ)
    (q : (packHistory leaf plan.compiled.machine.epoch T).Index) (dir : Directory.Layout)
    (room : 0 < (boundaryShape S (d+1) T).sites) (i : Fin (boundaryShape S (d+1) T).sites) :
    let publicDir := { dir with sites := tiles, entries := (fan S)^T * tiles }
    let bodies := fun j : Fin ((fan S)^T * tiles) => original (order (finProdFinEquiv.symm j).2)
    let final := ((packHistory leaf plan.compiled.machine.epoch T).term q).val
    (scheduledBoxes publicDir rfl number room i).map (CellSparse.Packet.Source.factors bodies) =
      FinalCell.slots final.rows.site (fun v => (plan.compiled.machine.terminalPrivatePrograms rows number leaf seed q v).program.boxes) i := by
  intro publicDir bodies final
  let fine := fun v => (seed v).program.boxes
  let initial := FinalCell.slots (leaf).val.rows.site fine
  have real : BoxRoster.Realizes (leaf).val.rows.site fine initial := by
    constructor
    · intro v
      simp only [initial,FinalCell.slots,Function.partialInv_left (leaf).val.rows.site.injective,Option.elim_some]
    · intro i hole
      have none : Function.partialInv (leaf).val.rows.site i = none := by
        cases h : Function.partialInv (leaf).val.rows.site i with
        | none => rfl
        | some v => exact (hole ⟨v,((leaf).val.rows.site.injective.isPartialInv v i).mp h⟩).elim
      simp only [initial,FinalCell.slots,none,Option.elim_none]
  have named : ∀ j, ((leaf).val.rows.site (order j)).val = j.val := fun j =>
    (Boundary.seedState_rows S G d order position copies table geometry).1 j
  exact scheduledBoxes_resolved publicDir plan.compiled leaf rfl order (fun _ => rfl) named q rows number room seed initial real
    bodies (fun _ => rfl) i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedOriginImage.lean
section

/-! # The routing image at the issued directory's destination -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit

/-- Use the attained routing image at the issued destination after identifying
it with the report directory's destination. All rows, bits and RAM are retained. -/
theorem Image.atIssuedOrigin {s m n C d k w J A issued report : ℕ}
    {σ : Type*} [Fintype σ] {fields : Fields s m n C d k w σ}
    {old : Fin J → Fin s} {ports : Fin A → Fin n} {bits : σ → Bool} {ram : ℕ → ℕ}
    (image : Image fields old ports bits report ram) (same : issued = report) :
    Image fields old ports bits issued ram := by
  subst issued
  exact image

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end
