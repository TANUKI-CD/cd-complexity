-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.PackedGridWidthBudget
import OAI.Computability.BorderVNP.PackedGridRoutedUse
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.PackedBottomScalarWiring
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.PackedSeedBirthMass
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.CellScanCost
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.CellPacketEncodeRecord

-- OAI/Computability/BorderVNP/PackedGroupedEpochs.lean
section

/-! # Feeding the grouped public bottom grid to the physical epochs

The topology and cable width of this grid are the ones used by the public
slot placement. Each interval port serves all bottom copies. The potential
bound charges the copies in their actual widths while leaving their literal
and exterior bit assignments available individually through the grouping.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Shortening Cover Epoch GridPlacement DeckGrid TeamScales
open scoped Classical

variable {D q d p : ℕ} {P A : Type} (width : A → ℕ)
variable (position : (Fin q → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin p) (order : Fin (Fintype.card (Fin q → Deck (d+2))) ≃ (Fin q → Deck (d+2)))
variable {r n : ℕ} (fit : p ≤ r*n) (s b : ℕ) (owner : A → (Fin q → Deck (d+2)))

/-- The precise grouped bottom topology of Proposition 7.2. -/
noncomputable abbrev groupedGrid := (publicGridSlots position (step q (d+2)) input order (fun _ => 1)
  (r*n) fit s (q*(1+3*d^3))).groupedRepeat width owner b

/-- The same site and channel identifiers still describe the grid after the
private computation is repeated and its live external bits are grouped. -/
def groupedShape : GridShape (groupedGrid width position input order fit s b owner) q (d+1) where
  vertex := Equiv.refl _
  channel := Equiv.refl _
  source _ := rfl
  target _ := rfl

variable {K : Type*} [Field K] (F : Factory D K) (ord : Cube D ≃ Fin q)

/-- The true routed bottom state, including the grouped free ports and its
actual local field tables, in the representation used by the outer history. -/
noncomputable def groupedBottom (table : (groupedGrid width position input order fit s b owner).Tables K) :
    F.State (fun a => b*width a) (d+1) 0 :=
  ⟨⟨_,table⟩,(groupedShape width position input order fit s b owner).routes ord F table⟩

set_option maxHeartbeats 1500000 in
/-- The real initial cost per copy is within the cubic-logarithmic routing
budget, uniformly in the topology of the private box factors. -/
theorem grouped_initial_cost_with_factor {τ C : ℝ} (hC : 1 ≤ C) (hn : 1 ≤ n) (hr : 1 ≤ r) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hsite : (CoverScale.sites (Cube D) (d+1) : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ))
    (hs : (s : ℝ) ≤ C * volume τ r n) (table : (groupedGrid width position input order fit s b owner).Tables K) :
    (groupedBottom width position input order fit s b owner F ord table).route.potential F.weight / b ≤
      ((1+2*F.weight) * Fintype.card (Direction q) * (96*(4*q+1)+1)) *
        (C * volume τ r n) * (logWidth r n : ℝ)^3 := by
  let G := Fin q → Deck (d+2)
  let _ : Nonempty (Fin q) := ord.symm.nonempty
  let V := CoverScale.sites (Cube D) (d+1)
  let H := cableWidth G (endpointBudget (r*n) s (Fintype.card G)) (q*(1+3*d^3))
  let J := Fintype.card (Direction q)
  let S := groupedShape width position input order fit s b owner
  have vq : CoverScale.sites (Fin q) (d+1) = V := by
    rw [← card_eq_sites (Fin q) (d+1) (inferInstance : Fintype G)]
    exact (Fintype.card_congr (GridShape.coordinate (d := d+1) ord)).trans (card_eq_sites (Cube D) (d+1) _)
  have hp := S.potential_le ord F table (W := b*H) (fun _ => le_rfl)
  have hv : (CoverScale.sites (Fin q) (d+1) : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ) := by rw [vq]; exact hsite
  have hh := grid_width_budget_with_factor (q := q) (Fin q) hC hn hr hτ hv hs
  have hh' : (V : ℝ)*H ≤ (96*(4*q+1)+1 : ℝ)*(C * volume τ r n)*(logWidth r n : ℝ)^3 := by
    rw [← vq]
    simpa only [H,G,CoverScale.sites,cableWidth,← Nat.card_eq_fintype_card] using hh
  apply (div_le_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).mpr
  apply hp.trans
  rw [Nat.cast_mul]
  have hw : 0 ≤ 1+2*F.weight := by linarith [F.weight_pos]
  have hz := mul_le_mul_of_nonneg_left hh' (mul_nonneg (mul_nonneg hw (Nat.cast_nonneg J)) (Nat.cast_nonneg b))
  change (1+2*F.weight) * V * J * (b*H) ≤ ((1+2*F.weight) * J * _) * _ * _ * b
  linarith only [hz]


/-- The per-copy routing cost when the private site budget fits one volume. -/
theorem grouped_initial_cost {τ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hsite : (CoverScale.sites (Cube D) (d+1) : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ))
    (hs : (s : ℝ) ≤ volume τ r n) (table : (groupedGrid width position input order fit s b owner).Tables K) :
    (groupedBottom width position input order fit s b owner F ord table).route.potential F.weight / b ≤
      ((1+2*F.weight) * Fintype.card (Direction q) * (96*(4*q+1)+1)) *
        volume τ r n * (logWidth r n : ℝ)^3 := by
  simpa only [one_mul] using
    (grouped_initial_cost_with_factor width position input order fit s b owner F ord
      (C := 1) le_rfl hn hr hb hτ hsite (by simpa only [one_mul] using hs) table)

section Final

open Filter

/-- On the cover chosen from the actual batch and processor length, run all
epochs on the grouped public grid. Uniformly over all valid histories, the
normalized nonlocal bits are little-o of the exterior allowance. The same
histories sum to the independent bottom tensors on every external assignment. -/
theorem eventually_grouped_histories {τ α : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/2)
    (hgrowth : τ*Real.logb 2 ((CoverScale.factor (Cube D) : ℝ)^F.drop) ≤ α/10)
    (hα : α/10 < 9/10) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ 2 ^ ((n : ℝ)^ω) →
    let d := CoverScale.initialDepth (Cube D) r n - 1
    ∃ deep : F.floor+1+F.drop*epochs τ n ≤ d+1,
    ∀ {p s b : ℕ} {P A : Type} [Fintype A] (width : A → ℕ)
      (position : (Fin q → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
      (input : P ≃ Fin p) (order : Fin (Fintype.card (Fin q → Deck (d+2))) ≃ (Fin q → Deck (d+2)))
      (fit : p ≤ r*n) (owner : A → Fin q → Deck (d+2))
      (table : (groupedGrid width position input order fit s b owner).Tables K),
      0 < b → (s : ℝ) ≤ volume τ r n →
      let bottom := groupedBottom width position input order fit s b owner F ord table
      let T := epochs τ n
      let H := F.histories deep bottom T
      (∀ x, (F.copies bottom.pack T).tensor x = ∑ j, (H.term j).pack.tensor x) ∧
      ∀ j, (H.term j).route.nonlocalWidth / ((b : ℝ)*F.fan^T) ≤ ε*exterior (τ/5) r n := by
  let C := (1+2*F.weight) * (Fintype.card (Direction q) : ℝ) * (96*(4*(q:ℝ)+1)+1)
  have hw : 0 ≤ 1+2*F.weight := by linarith [F.weight_pos]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨ω,hω,decay⟩ := F.eventually_nonlocal_width hτ hτ' 3
  refine ⟨ω,hω,?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop 1,decay C ε hC hε,
    CoverScale.eventually_depths (Cube D) F.drop F.floor hτ.le hgrowth hα] with n hn hd hc
  intro r hr hbatch d
  obtain ⟨hfloor,heq,_,hsite,_⟩ := hc r hr
  have hs : d+1 = CoverScale.initialDepth (Cube D) r n := by
    dsimp only [d,CoverScale.initialDepth]
    omega
  have deep : F.floor+1+F.drop*epochs τ n ≤ d+1 := by rw [hs]; omega
  refine ⟨deep,?_⟩
  intro p s b P A _ width position input order fit owner table hb hsize bottom T H
  have hv : (CoverScale.sites (Cube D) (d+1) : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ) := by rw [hs]; exact hsite
  have hstart := grouped_initial_cost width position input order fit s b owner F ord hn hr hb hτ.le hv hsize table
  exact ⟨F.histories_tensor (P := A) (bits := fun a => b*width a) deep bottom.pack bottom rfl T le_rfl,hd r hr hbatch hb deep hv bottom hstart⟩

end Final

end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedCellRecords.lean
section

/-!
# Physical local records on each original wired grid tile

The regular directed neighbor layout has one source and one destination per
direction at every tile. The repeated bottom bundle has one grouped input
port at that tile, with one copy-sliced word shared by all repeated teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement
open Shortening Finset Diagonal.ExternalSew Inherited InheritedBank
open scoped Classical

variable {R r t pins link inner n D : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (q depth : ℕ)
    (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The actual repeated, grouped input network on which the bottom private
box and all subsequent physical bounds are installed. -/
noncomputable abbrev seedBundle (copies : ℕ) :=
  (wiredGrid G q depth order position).groupedRepeat
    (fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth) order copies

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedCellDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
variable (copies : ℕ)
local notation "N" => seedBundle G q depth order position copies
local notation "H" => seedChannelWidth n r q depth
local notation "g" => GridHosts.inputBlockWidth r n q depth
local notation "J" => Direction q

private theorem src_sum (c : Fin q → Deck (depth+2)) (z : ℕ) :
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1 = c then z else 0) = Fintype.card J*z := by
  rw [Fintype.sum_prod_type_right]; simp

private theorem dst_sum (c : Fin q → Deck (depth+2)) (z : ℕ) :
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1*step q (depth+2) e.2 = c then z else 0) =
      Fintype.card J*z := by
  have one (j : J) : (∑ x : Fin q → Deck (depth+2), if x*step q (depth+2) j = c then z else 0) = z := by
    calc
      _ = ∑ x : Fin q → Deck (depth+2), if x = c then z else 0 := Equiv.sum_comp (Equiv.mulRight _) _
      _ = z := by simp
  rw [Fintype.sum_prod_type_right]; simp [one]

private theorem attach_sum (c : Fin q → Deck (depth+2)) (z : ℕ) :
    (∑ i : Fin (GridHosts.tileCount q depth), if order i = c then z else 0) = z := by
  calc
    _ = ∑ v : Fin q → Deck (depth+2), if v=c then z else 0 := Equiv.sum_comp order _
    _ = _ := by simp

/-- Exact source, target, port and box charges, including self-loops and all
zero-filled unused public channels. -/
theorem seed_localRecords (ex : Bool) (prior payload : (N).Site → ℕ) (c : Fin q → Deck (depth+2)) :
    localRecords N ex prior payload (fun v => v=c) =
      boxCost ex (prior c) (payload c) + 2*Fintype.card J*recordCost ex (copies*H) + recordCost ex (copies*g) := by
  let W := recordCost ex (copies*H)
  let Z := recordCost ex (copies*g)
  unfold localRecords testedWidth
  change (∑ v : Fin q → Deck (depth+2), if v=c then boxCost ex (prior v) (payload v) else 0) +
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1=c then W else 0) +
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1*step q (depth+2) e.2 = c then W else 0) +
    (∑ i : Fin (GridHosts.tileCount q depth), if order i = c then Z else 0) = _
  rw [src_sum,dst_sum,attach_sum]
  simp only [sum_ite_eq',mem_univ,ite_true,W,Z]
  ring

/-- There are at most two distinct channel records per direction and one
external group. This includes all live records of a one-copy birth box. -/
theorem seed_row_count (c : Fin q → Deck (depth+2)) : Fintype.card (BottomRepeat.Row N c) ≤ 2*Fintype.card J+1 := by
  have hi : Fintype.card (Incident N c) ≤ 2*Fintype.card J := by
    let f (e : (N).Edge) := if (N).src e = c ∨ (N).dst e = c then 1 else 0
    have he : Fintype.card (Incident N c) = ∑ e, f e := by
      rw [← Finset.sum_filter]
      simp [Fintype.card_subtype]
    rw [he]
    have h (e : (N).Edge) : f e ≤ (if (N).src e=c then 1 else 0)+(if (N).dst e=c then 1 else 0) := by
      have split_or (a b : Prop) [Decidable a] [Decidable b] :
          (if a ∨ b then 1 else 0) ≤ (if a then 1 else 0)+(if b then 1 else 0) := by
        by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb]
      exact split_or _ _
    have hs := sum_le_sum (s := univ) (fun e _ => h e)
    rw [sum_add_distrib] at hs
    change _ ≤ (∑ e : (Fin q → Deck (depth+2)) × J, if e.1=c then 1 else 0) +
      (∑ e : (Fin q → Deck (depth+2)) × J, if e.1*step q (depth+2) e.2=c then 1 else 0) at hs
    rw [src_sum q depth c 1,dst_sum q depth c 1] at hs; omega
  have ha : Fintype.card (Attached N c) = 1 := by
    let eqv : Attached N c ≃ Unit := Equiv.ofBijective (fun _ => ()) ⟨by
      intro x y _
      apply Subtype.ext
      exact order.injective (x.property.trans y.property.symm), fun _ => ⟨⟨order.symm c,order.apply_symm_apply _⟩,rfl⟩⟩
    exact (Fintype.card_congr eqv).trans Fintype.card_unique
  rw [show Fintype.card (BottomRepeat.Row N c) = Fintype.card (Incident N c)+Fintype.card (Attached N c) from Fintype.card_sum,ha]
  omega

/-- The true one-copy bank's incoming bits, with a self-loop counted once.
The same bound multiplied by the copy count applies to any repeated grid. -/
theorem seed_incoming (c : Fin q → Deck (depth+2)) :
    incoming N c ≤ copies*(2*Fintype.card J*H+g) := by
  have hr := seed_row_count G q depth order position copies c
  let t := order.symm c
  have ha : Fintype.card (Attached N c) = 1 := by
    let eqv : Attached N c ≃ Unit := Equiv.ofBijective (fun _ => ()) ⟨by
      intro x y _
      apply Subtype.ext
      exact order.injective (x.property.trans y.property.symm), fun _ => ⟨⟨t,order.apply_symm_apply _⟩,rfl⟩⟩
    exact (Fintype.card_congr eqv).trans Fintype.card_unique
  rw [show Fintype.card (BottomRepeat.Row N c) = Fintype.card (Incident N c)+Fintype.card (Attached N c) from Fintype.card_sum,ha] at hr
  have hi : Fintype.card (Incident N c) ≤ 2*Fintype.card J := by omega
  apply (incoming_eq_widths (N) c).le.trans
  change (∑ _ : Incident N c, copies*H) + (∑ _ : Attached N c, copies*g) ≤ _
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,ha,one_mul]
  calc
    _ ≤ 2*Fintype.card J*(copies*H) + copies*g := Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _
    _ = _ := by ring

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedBaseCaps.lean
section

/-!
# Initial public and expanded site caps of the actual wired verifier

The original site has one public box name and a fixed number of grouped ties.
Its private descriptor, single stored factor sweep, replicated work slab and
replicated visits are all charged to the expanded account on the same tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement TeamScales Diagonal.ExternalSew

/-- Uniform bound on one plus the original public local record count. -/
def seedPublicBase (degree : ℕ) := 1036*(2*degree+2)+2*degree+4

/-- Uniform bound on one plus the original expanded local record count,
including the full private delivery charged once per repeated copy. -/
def baseMass (degree cap H copies dB : ℕ) :=
  seedPublicBase degree + 12 + 810487*cap + copies*(2*cap+dB+(2*degree+1)*H)

/-- The fixed geometric direction catalog determines one coefficient for both
initial caps, independently of the amount of private verifier data. -/
theorem baseMass_scale (n r q depth degree copies dB : ℕ) (hc : 0 < copies) :
    let A := seedPublicBase degree + 12 + 810489*(11+2*degree) + (2*degree+1) + 1
    let H := seedChannelWidth n r q depth
    seedPublicBase degree ≤ A*copies ∧
    baseMass degree (seedBoxCapacity n r q depth degree) H copies dB ≤ A*copies*(1+H+dB) := by
  intro A H
  have hk : seedBoxCapacity n r q depth degree ≤ (11+2*degree)*H := seedBoxCapacity_le ..
  let B := seedPublicBase degree+12
  have hB : B ≤ B*copies := Nat.le_mul_of_pos_right _ hc
  have hK : 810487*seedBoxCapacity n r q depth degree ≤ copies*(810487*((11+2*degree)*H)) :=
    (Nat.mul_le_mul_left 810487 hk).trans (Nat.le_mul_of_pos_left _ hc)
  have hw := Nat.mul_le_mul_left copies (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk) dB) ((2*degree+1)*H))
  have hA : seedPublicBase degree ≤ A := by dsimp only [A]; omega
  refine ⟨hA.trans (Nat.le_mul_of_pos_right _ hc),?_⟩
  change B+810487*seedBoxCapacity n r q depth degree+copies*(2*seedBoxCapacity n r q depth degree+dB+(2*degree+1)*H) ≤ _
  apply (Nat.add_le_add (Nat.add_le_add hB hK) hw).trans
  let D := 810489*(11+2*degree)+(2*degree+1)
  have hBD : B ≤ A := by dsimp only [A,B]; omega
  have hDA : D ≤ A := by dsimp only [D,A]; omega
  have h1 : 1 ≤ A := by dsimp only [A]; omega
  calc
    _ = copies*(B+D*H+1*dB) := by dsimp only [D]; ring
    _ ≤ copies*(A+A*H+A*dB) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hBD
      (Nat.mul_le_mul_right _ hDA)) (Nat.mul_le_mul_right _ h1))
    _ = A*copies*(1+H+dB) := by ring

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
open private seedDegree from OAI.Computability.BorderVNP.PackedBottomSelectedReports

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedBaseDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "S₀" => seedSiteCapacity n r q depth
local notation "H₀" => seedChannelWidth n r q depth
local notation "deg" => Fintype.card (Direction q)
local notation "K₀" => seedBoxCapacity n r q depth deg

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)

local notation "site" => W.seedBorn position code siteID edgeID portID channelID groupID

set_option maxHeartbeats 1800000 in
/-- The genuine private birth program pays the fixed public row count and
the complete one-copy static and repeated dynamic cost on its original tile. -/
theorem seedBirth_metrics (c : Fin q → Deck (depth+2)) (copies : ℕ) :
    (site c copies).publicNodes ≤ 1036*(2*deg+2) ∧
    (site c copies).staticNodes ≤ 1036*(2*deg+2)+12+810487*K₀ ∧
    (site c copies).expandedLoad ≤ copies*(2*K₀) := by
  let fine := W.routedFine position
  let b := W.seedStored position code siteID edgeID portID channelID groupID c
  let stride := bottomStride (3*S₀+incoming (W.seedGrouped position) c) S₀
  let N := W.seedGrouped position
  let factors := fun v : {v : fine.Site // cell position W.route v=c} => W.routedRules position (sidecarReport code) v.val
  have hroom := W.seedBorn_room position c
  have hcount : Fintype.card (BottomRepeat.Row N c) ≤ 2*deg+1 := by
    have hinc : Fintype.card (Incident N c) ≤ 2*deg := GridPadding.cayley_ends (step q (depth+2)) c
    let eqv : Attached N c ≃ Unit := Equiv.ofBijective (fun _ => ()) ⟨by
      intro x y _
      apply Subtype.ext
      exact order.injective (x.property.trans y.property.symm),fun _ => ⟨⟨order.symm c,order.apply_symm_apply _⟩,rfl⟩⟩
    have hport : Fintype.card (Attached N c) = 1 := (Fintype.card_congr eqv).trans Fintype.card_unique
    change Fintype.card (Incident N c ⊕ Attached N c) ≤ _
    rw [Fintype.card_sum,hport]
    exact Nat.add_le_add_right hinc 1
  have hlen : b.length ≤ K₀ := (stored_length_le fine (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c factors (3*S₀) S₀
    (W.seed_stride_le position c)).trans hroom
  have hh := born_charges fine (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c factors (3*S₀) S₀ copies
    (W.seed_stride_le position c) (seedDegree W position)
  have hm := hh.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hroom) 1)
  have hs := hh.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hroom) 5)
  have bound := BottomRepeat.bornWith_static_charge N channelID groupID c copies (3*S₀) stride b K₀ hm hs
  have pub := BottomRepeat.bornWith_publicNodes N channelID groupID c copies (3*S₀) stride b
  have row : 1+Fintype.card (BottomRepeat.Row N c) ≤ 2*deg+2 := by omega
  refine ⟨pub.trans (Nat.mul_le_mul_left _ row),bound.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ row) _) _),?_⟩
  exact BottomRepeat.bornWith_expandedLoad N channelID groupID c copies (3*S₀) stride b K₀
    ((Nat.le_add_left _ _).trans hroom) hlen

variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

/-- The two physical accounting modes share the true birth program. The
sparse account omits delivered private tables, while the expanded one
charges every factor, sweep, work lane, visit and padded private bit. -/
noncomputable def seedFields (expanded : Bool) : RecordData N₀ :=
  ⟨fun v => if expanded then (site v copies).staticNodes else (site v copies).publicNodes,
    fun v => (site v copies).expandedLoad + copies*dB⟩

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

/-- Both local bounds at the original physical tile of each verifier birth
program. All unused channel positions have their true declared widths. -/
theorem seedFields_cell (c : Fin q → Deck (depth+2)) :
    1+localRecords N₀ false (fields false).prior (fields false).payload (fun v => v=c) ≤ seedPublicBase deg ∧
    1+localRecords N₀ true (fields true).prior (fields true).payload (fun v => v=c) ≤ baseMass deg K₀ H₀ copies dB := by
  have hm := W.seedBirth_metrics position code siteID edgeID portID channelID groupID c copies
  rw [seed_localRecords G q depth order position copies false,seed_localRecords G q depth order position copies true]
  simp only [seedFields,boxCost,recordCost,Bool.false_eq_true,ite_false,ite_true,add_zero]
  refine ⟨?_,?_⟩
  · dsimp only [seedPublicBase]
    omega
  · have hg := Nat.mul_le_mul_left copies (seed_capacity_le n r q depth).1
    have bound := Nat.add_le_add hm.2.1 hm.2.2
    dsimp only [baseMass,seedPublicBase]
    nlinarith only [bound,hg]

/-- The original route bank, using any integral lifts of the same numbered
tiles, satisfies the exact sparse and expanded geometric input caps. -/
theorem seedFields_siteCap {K : Type*} (table : (N₀).Tables K) {I : Type} [Fintype I] {L : ℝ}
    (route : SiteRoutes (Pack.mk N₀ table) I (depth+1) L)
    (coord : (Fin q → Deck (depth+2)) ≃ (I → Deck (depth+2)))
    (origins : ∀ v, reduceMove (depth+1) (route.origin v) = coord v) :
    SiteCap route (fields false) false (seedPublicBase deg) ∧
      SiteCap route (fields true) true (baseMass deg K₀ H₀ copies dB) := by
  have test (c : I → Deck (depth+2)) : (fun v => reduceMove (depth+1) (route.origin v) = c) =
      (fun v => v=coord.symm c) := by
    funext v; rw [origins]; exact propext coord.eq_symm_apply.symm
  constructor
  · intro c; rw [test c]
    exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).1
  · intro c; rw [test c]
    exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).2

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedSelectedCaps.lean
section

/-!
# The two final cell thresholds for the actual initialized grid

The numeric bounds already include the full native birth table and the
length of its opaque bit payload. They apply simultaneously to every
processor count in the allowed range and every chosen initial cover level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter

/-- Both final thresholds and the input threshold with the published base
budgets substituted. The integral one-plus local-record counts are what
the geometric record recurrence propagates. -/
theorem eventually_seed_actual_caps {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) {fan C : ℕ} (hfan : 1 ≤ fan) (hc : 1 ≤ C)
    (fanGrowth : τ*Real.logb 2 fan ≤ α) (growth : τ*Real.logb 2 C ≤ α/10)
    (q headerFactor : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ depth, depth+1 = initialDepth (Fin q) r n →
      let degree := Fintype.card (Direction q)
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let B := baseMass degree cap H b dB
      5*b*(C^T*seedPublicBase degree) ≤ TeamScales.width n (1/100) ∧
        7*(C^T*B) ≤ TeamScales.width n (1/5) ∧ B ≤ TeamScales.width n (1/5) := by
  let deg := Fintype.card (Direction q)
  let A := seedPublicBase deg + 12 + 810489*(11+2*deg)+(2*deg+1)+1
  obtain ⟨ω,hω,h⟩ := eventually_seed_sewn_caps hα hα' hτ ht hfan hc fanGrowth growth q deg headerFactor A
  refine ⟨ω,hω,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn1
  intro r hr hm depth hd degree H cap dB b T B
  have hpos : 0 < b := by
    change 1 ≤ ⌊(n:ℝ)^α⌋₊
    exact Nat.le_floor (by simpa using (Real.one_le_rpow (by exact_mod_cast hn1) hα.le))
  obtain ⟨hp,he⟩ := baseMass_scale n r q depth degree b dB hpos
  exact hn r hr hm depth hd _ _ hp he

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedInstalledCaps.lean
section

/-! # Transport of the real birth fields to an installed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedInstallDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "H₀" => seedChannelWidth n r q depth
local notation "deg" => Fintype.card (Direction q)
local notation "K₀" => seedBoxCapacity n r q depth deg

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)


variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

variable {K : Type*} {p : Pack D (Fin (GridHosts.tileCount q depth)) (fun _ => copies*GridHosts.inputBlockWidth r n q depth) K}

/-- The true initialized fields on a pack whose installed physical layout is
the published grouped wired grid. -/
noncomputable def installedSeedFields (installed : p.layout = N₀) (expanded : Bool) : RecordData p.layout :=
  cast (congrArg RecordData installed.symm) (fields expanded)

/-- A stored input may use any equivalent numbering of the chosen deck
coordinates. Transport the real private birth fields to this physical
layout before propagating the geometric caps. -/
theorem installedSeed_cap {I : Type} [Fintype I] {lev : ℕ} {L : ℝ}
    (installed : p.layout = N₀) (route : SiteRoutes p I lev L)
    (coord : (Fin q → Deck (depth+2)) ≃ (I → Deck (lev+1)))
    (origins : ∀ v, reduceMove lev (route.origin v) = coord (cast (congrArg Crossing.Network.Site installed) v)) :
    SiteCap route (W.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed false)
      false (seedPublicBase deg) ∧
    SiteCap route (W.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed true)
      true (baseMass deg K₀ H₀ copies dB) := by
  cases p with
  | mk layout table =>
    change layout = N₀ at installed
    subst layout
    have test (c : I → Deck (lev+1)) :
        (fun v => reduceMove lev (route.origin v) = c) = (fun v => v=coord.symm c) := by
      funext v; rw [origins]; exact propext coord.eq_symm_apply.symm
    constructor
    · intro c; rw [test c]
      exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).1
    · intro c; rw [test c]
      exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).2

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedGridRoutes.lean
section

/-! # Physical routes of the grouped initial deck grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew TeamContraction Shortening.PreparedBins Shortening.PublicCapacity
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (d : ℕ)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (copies : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies

/-- Each grouped seed tile and directed channel retains its numbered deck-grid coordinates. -/
noncomputable def seedGeometry : GridShape N axes (d+1) :=
  ⟨Equiv.refl _,Equiv.refl _,fun _ => rfl,fun _ => rfl⟩

local notation "geom" => seedGeometry G d order position copies

/-- The integral lifts of the numbered tiles and the schedule's allowed generator on each
nonlocal directed channel. Grouping the external word retains this physical placement. -/
noncomputable def seedRoutes (table : (N).Tables K) : SiteRoutes (Pack.mk N table) (Cube D) (d+1) S.budget where
  origin := (geom).origin (factorEnum D).symm
  active a := decide ((geom).vertex ((N).src a) ≠ (geom).vertex ((N).dst a))
  step a ha := by
    refine ⟨liftDirection (factorEnum D) a.2,S.generators _ ?_ ?_⟩
    · intro one
      have reduced : DeckGrid.step axes (d+2) a.2 = 1 := by
        funext j
        have h := liftDirection_reduce (factorEnum D) a.2 (d+2) ((factorEnum D) j)
        simpa [one] using h.symm
      have h := of_decide_eq_true ha
      change a.1 ≠ a.1 * DeckGrid.step axes (d+2) a.2 at h
      exact h (by rw [reduced,mul_one])
    · intro i
      by_cases hi : (factorEnum D).symm i = a.2.1
      · right; simpa only [liftDirection,ite_eq_left hi] using a.2.2.property
      · left; simp only [liftDirection,ite_eq_right hi]
  aligned a _ := by
    rw [(geom).origin_reduction,(geom).origin_reduction]
    funext i
    change a.1 ((factorEnum D).symm i) * DeckGrid.step axes (d+2) a.2 ((factorEnum D).symm i) =
      a.1 ((factorEnum D).symm i) * (liftDirection (factorEnum D) a.2 i : Deck (d+2))
    rw [liftDirection_reduce]

/-- The reduced site on every stored route is the original grouped tile in the cube's factor order. -/
theorem seed_origin (table : (N).Tables K) (v : (N).Site) :
    reduceMove (d+1) ((seedRoutes S G d order position copies table).origin v) = GridShape.coordinate (factorEnum D).symm v :=
  (geom).origin_reduction (factorEnum D).symm v

/-- The actual seed has the same nonlocal widths and incidence potential as the physical grid
used by the decay estimates. The weight is independent of the choice of representation. -/
theorem seed_potential (F : Factory D K) (table : (N).Tables K) (weight : ℝ) :
    (seedRoutes S G d order position copies table).potential weight = ((geom).routes (factorEnum D).symm F table).potential weight := rfl

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewSeedBounds.lean
section

/-!
# Exterior sewing with the true verifier birth metadata

The complete enriched history carries the initialized public or expanded
fields of the wired witness. Its physical exterior records are charged at
their actual final grid tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open BorderVNP.Epoch.Round Packing.PhysicalEpochs
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)


variable {grammarStates : ℕ} {parseRoot : Fin n} {parseState : Fin grammarStates}
    (witness : WiredWitness G parseRoot D axes gridDepth order parseState)
    (code : VPVNP.GrammarLabel (Fin n × Bool) (Fin grammarStates) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (witness.routedFine position).Site ↪ Fin ns)
    (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (Prewire.publicWidth G)) ↪ Fin np)
    (channelID : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount axes gridDepth) ↪ Fin qa)
    (dB : ℕ)
    (coord : (Fin axes → Deck (gridDepth+2)) ≃ (Epoch.Cube D → Deck (depth S start 0+1)))
    (origins : ∀ v, reduceMove (depth S start 0) (bottom.val.route.origin v) =
      coord (cast (congrArg Network.Site installed) v))

local notation "seedData" => witness.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed
local notation "degree₀" => Fintype.card (Direction axes)
local notation "expanded₀" => baseMass degree₀ (seedBoxCapacity n r axes gridDepth degree₀)
  (seedChannelWidth n r axes gridDepth) copies dB

include origins in
set_option maxHeartbeats 1600000 in
/-- Exact bounds for every reachable enriched output histogram after adding
all physical exterior wires. Both modes track fields of the same real
birth boxes and of the same chosen sequence of shortening terms. -/
theorem enrichedSewn_seedBounds (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link) (i : (packHistory bottom M.epoch T).Index)
    (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term i).val
    let records := fun ex => M.historyFields bottom (seedData ex) T i
    let load :=  fun ex => localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed i)
      ex (records ex).prior (records ex).payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile)
    load false ≤ 5*copies*(S.recordFactor^T*seedPublicBase degree₀) ∧
      load true ≤ 7*(S.recordFactor^T*expanded₀) := by
  intro state records cost
  obtain ⟨hpub,hex⟩ := witness.installedSeed_cap position code siteID edgeID portID channelID groupID copies dB
    installed bottom.val.route coord origins
  let original := Fin (GridHosts.tileCount axes gridDepth)
  let localCap (ex : Bool) (B : ℕ) (f : Fintype original) :=
    @SiteCap D K original (Epoch.Cube D) f _ _ _ _ bottom.val.pack bottom.val.route (seedData ex) ex B
  have transfer (ex : Bool) (B : ℕ) (h : localCap ex B (Fin.fintype _)) :
      localCap ex B (portFintype (P := original) (k := fan S) (b := 0)) :=
    (congrArg (localCap ex B) (Subsingleton.elim _ _)).mpr h
  exact ⟨enrichedSewn_historyRecords G axes gridDepth order position count M bottom installed (seedData false) false
    (seedPublicBase degree₀) (transfer _ _ hpub) hg small i tile,
    enrichedSewn_historyRecords G axes gridDepth order position count M bottom installed (seedData true) true
      expanded₀ (transfer _ _ hex) hg small i tile⟩

include origins in
/-- The integral per-cell thresholds of Proposition 7.2 on this very same
sewn pack. The two numerical premises are supplied simultaneously by
`DeckGrid.eventually_seed_actual_caps` at the schedule's selected depth. -/
theorem enrichedSewn_seedThresholds (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link)
    (sparse : 5*copies*(S.recordFactor^T*seedPublicBase degree₀) ≤ TeamScales.width n (1/100))
    (expanded : 7*(S.recordFactor^T*expanded₀) ≤ TeamScales.width n (1/5))
    (i : (packHistory bottom M.epoch T).Index) (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term i).val
    let records := fun ex => M.historyFields bottom (seedData ex) T i
    let load :=  fun ex => localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed i)
      ex (records ex).prior (records ex).payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile)
    load false ≤ TeamScales.width n (1/100) ∧ load true ≤ TeamScales.width n (1/5) := by
  intro state records cost
  obtain ⟨hp,hm⟩ := enrichedSewn_seedBounds G axes gridDepth order position count M bottom installed witness
    code siteID edgeID portID channelID groupID dB coord origins hg small i tile
  exact ⟨hp.trans sparse,hm.trans expanded⟩

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankSelectedWordRoom.lean
section

/-! # Word room for the actual subdivided and stored banks at selected epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Packing.CoverScale Packing.DeckGrid Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The genuine full-program epoch multiplier is included in the common selected
scale by the published extra-factor budget. -/
theorem publicProgramFactor_rate {a x : ℕ} (s : EpochScales S a x) (reserved : S.publicProgramFactor ≤ x) :
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ (s.α : ℝ)/10 := by
  have hpos : 0 < S.publicProgramFactor := by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  exact s.rate hpos (reserved.trans (epochGrowth_bounds S x).2.2.2.2.2)

private theorem room_of_exponent {a x : ℕ} (s : EpochScales S a x) (β : ℝ) (ha : (s.α : ℝ) ≤ β) (small : β < 1/1000)
    (growth : (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ β/10)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      let q := Fintype.card (Cube D)
      let deg := Fintype.card (Direction q)
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d deg
      let dB := seedDescriptionWidth n r q d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n (s.α : ℝ)
      let T := epochs (s.τ : ℝ) n
      let M := S.publicProgramFactor^T*baseMass deg cap H b dB
      5*b*(S.publicProgramFactor^T*seedPublicBase deg) ≤ TeamScales.width n (1/100) ∧
        7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have hα : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have hc : 0 < S.publicProgramFactor := by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  have fanRate := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  obtain ⟨ω,hω,actual⟩ := eventually_seed_actual_caps (hα.trans_le ha) small hτ (s.tau_small.trans_le (by linarith)) (epochCopies_pos S)
    hc (fanRate.trans (by linarith)) growth q headerFactor
  refine ⟨ω,hω,?_⟩
  filter_upwards [actual,eventually_ge_atTop 1] with n caps hn
  intro r hr maxR d hd q' deg H cap dB b T M
  obtain ⟨hp,he,_⟩ := caps r hr maxR d hd
  have copies : b ≤ width n β := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha)
  have mass : baseMass deg cap H b dB ≤ baseMass deg cap H (width n β) dB := Nat.add_le_add_left (Nat.mul_le_mul_right _ copies) _
  have smaller := (Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left (S.publicProgramFactor^T) mass)).trans he
  refine ⟨(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 copies)).trans hp,smaller,smaller.trans_lt ?_⟩
  have rounded : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))
  have bits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  exact rounded.trans_lt (bits.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

/-- The actual propagated expanded bank fits the native word, simultaneously
at every processor count and every selected cover level. The bound covers
twice any intermediate cap and three times the terminal directory cap. -/
theorem eventually_bank_word_room {a x : ℕ} (s : EpochScales S a x) (reserved : S.publicProgramFactor ≤ x)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      let q := Fintype.card (Cube D)
      let deg := Fintype.card (Direction q)
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d deg
      let dB := seedDescriptionWidth n r q d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n (s.α : ℝ)
      let T := epochs (s.τ : ℝ) n
      let M := S.publicProgramFactor^T*baseMass deg cap H b dB
      5*b*(S.publicProgramFactor^T*seedPublicBase deg) ≤ TeamScales.width n (1/100) ∧
        7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) :=
  room_of_exponent S s _ le_rfl s.alpha_small (publicProgramFactor_rate S s reserved) headerFactor

/-- The complete per-epoch stored-program multiplier obeys the selected
growth bound, including the subdivision surcharge. -/
theorem calibrated_program_rate {a x : ℕ} (s : EpochScales S a x) :
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ 3*(s.α : ℝ)/10 := by
  have hτ : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have hb : 0 < S.bankRecordFactor := by unfold SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  have bankLe := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (show (0 : ℝ) < S.bankRecordFactor by exact_mod_cast hb)
    (show (S.bankRecordFactor : ℝ) ≤ (S.bankRecordFactor+1 : ℕ) by exact_mod_cast Nat.le_succ S.bankRecordFactor)
  have bank := (mul_le_mul_of_nonneg_left bankLe hτ.le).trans s.bank_rate
  have c : Real.logb 2 1040 ≤ 11 := calc
    _ ≤ Real.logb 2 ((2 : ℝ)^11) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    _ = 11 := by rw [Real.logb_pow]; norm_num
  calc
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor =
        (s.τ : ℝ)*(Real.logb 2 1040+Real.logb 2 S.bankRecordFactor) := by
      rw [SiteSchedule.publicProgramFactor,Nat.cast_mul,Real.logb_mul (by norm_num) (by exact_mod_cast hb.ne')]
      norm_num
    _ ≤ (s.τ : ℝ)*11+(s.α : ℝ)/10 := by rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left c hτ.le) bank
    _ ≤ 3*(s.α : ℝ)/10 := by linarith [s.tau_small]


/-- For every positive cube dimension the fixed subdivision multiplier contributes
less than eleven binary digits per epoch. An enlarged auxiliary exponent absorbs this term while preserving the
original seed multiplicity and the prescribed public and private thresholds. -/
theorem eventually_calibrated_bank_word_room {a x : ℕ} (s : EpochScales S a x) (dim : 1 ≤ a)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      let q := Fintype.card (Cube D)
      let deg := Fintype.card (Direction q)
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d deg
      let dB := seedDescriptionWidth n r q d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n (s.α : ℝ)
      let T := epochs (s.τ : ℝ) n
      let M := S.publicProgramFactor^T*baseMass deg cap H b dB
      5*b*(S.publicProgramFactor^T*seedPublicBase deg) ≤ TeamScales.width n (1/100) ∧
        7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := by
  have hα : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have αcube := s.alpha_cube
  have adim := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ a by exact_mod_cast dim) hα.le
  exact room_of_exponent S s (3*(s.α : ℝ)) (by linarith) (by linarith) (calibrated_program_rate S s) headerFactor

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySeedWord.lean
section

/-! # Word fits for the actual grouped bottom grid and its full birth payload -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal Diagonal.ExternalSew
open TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (DeckGrid.Direction axes)

/-- The actual per-tile initial record budget, including the one-copy
factor table, repeated evaluation slab and every private delivery. -/
noncomputable def initialMass (n r d copies headerFactor : ℕ) : ℕ :=
  let cap := DeckGrid.seedBoxCapacity n r axes d degree
  let dB := DeckGrid.seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
  DeckGrid.baseMass degree cap (DeckGrid.seedChannelWidth n r axes d) copies dB

set_option maxHeartbeats 800000 in
/-- The chosen one-copy descriptor, repeated width and all tile addresses fit
before the verifier's private witness is supplied. -/
theorem eventually_initial_words {a x : ℕ} (scales : EpochScales S a x) (headerFactor : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := TeamScales.width n scales.α
      1+initialMass (D:=D) n r d copies headerFactor ≤ TeamScales.width n (1/2:ℝ) ∧
      GridHosts.tileCount axes d ≤ 2^(60*logWidth r n) ∧
      copies*DeckGrid.seedChannelWidth n r axes d < 2^(60*logWidth r n) := by
  let A := DeckGrid.seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  obtain ⟨v,hv,record⟩ := eventually_seed_record_words S scales headerFactor A
  refine ⟨v,hv,?_⟩
  filter_upwards [record,eventually_offsets S scales,eventually_ge_atTop 1] with n haveBase offset hn
  intro r hr room gridDepth count
  let start := CoverScale.initialDepth (Cube D) r n
  let d := start-1
  let copies := TeamScales.width n scales.α
  let base := initialMass (D:=D) n r d copies headerFactor
  let H := DeckGrid.seedChannelWidth n r axes d
  let cap := DeckGrid.seedBoxCapacity n r axes d degree
  let dB := DeckGrid.seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have copies_pos : 1≤copies := Nat.le_floor (by simpa using Real.one_le_rpow hn' (by exact_mod_cast scales.alpha_pos.le))
  have depth_eq : d+1=start := by
    have hs : 1 ≤ start := Nat.succ_pos _
    dsimp only [d]; omega
  have hmass : base ≤ A*copies*(1+H+dB) := (DeckGrid.baseMass_scale n r axes d degree copies dB copies_pos).2
  have hbase := (haveBase r hr room base hmass).1
  have ufit : 2*n*r ≤ 2^(60*logWidth r n) :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (by rw [←public_logWidth]; omega))
  have vtiles : GridHosts.tileCount axes d = CoverScale.sites (Cube D) start := by
    rw [←depth_eq]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have vr := (offset r hr).2
  have nn : (n:ℝ)^(9/10:ℝ) ≤ n := by simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ)≤1)
  have vn : CoverScale.sites (Cube D) start ≤ r*n := by exact_mod_cast vr.trans (mul_le_mul_of_nonneg_left nn (by positivity))
  have hwidth : TeamScales.width n (1/2:ℝ) ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2:ℝ)≤1))
  have hH : copies*H ≤ base := by
    have vH := Nat.le_mul_of_pos_left H (show 1 ≤ 2*degree+1 by omega)
    change copies*H ≤ DeckGrid.baseMass degree cap H copies dB
    unfold DeckGrid.baseMass
    exact (Nat.mul_le_mul_left copies (vH.trans (Nat.le_add_left ..))).trans (Nat.le_add_left ..)
  have nfit : n≤2*n*r := by nlinarith only [Nat.mul_le_mul_left n hr]
  exact ⟨hbase,vtiles.le.trans (vn.trans ((show r*n≤2*n*r by nlinarith only [Nat.zero_le (r*n)]).trans ufit)),
    (Nat.lt_of_le_of_lt hH (by omega : base<1+base)).trans_le (hbase.trans (hwidth.trans (nfit.trans ufit)))⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedGrid.lean
section

/-! # The assigned grouped grid at the base of the normalized site history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction Shortening.PreparedBins
open Shortening.PublicCapacity Shortening.Adaptive
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge) (d : ℕ)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ) {w : ℕ}

local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies
local notation "B" => SelectedSchedule.boundary S (d+1)
local notation "tileWidth" => GridHosts.inputBlockWidth r n axes d
local notation "O" => Pins S (d+1) B w

/-- The assigned bottom pack carries the exact public grid routes, tile and direction
numbers, arbitrary private field tables, and the words computed by the initializer. -/
noncomputable def seedState (table : (N).Tables K) (words : O 0 → Bool) :
    State S (d+1) (Fin (GridHosts.tileCount axes d)) (fun _ => copies*tileWidth) B O 0 :=
  ⟨⟨N,table⟩,seedRoutes S G d order position copies table,
    returnedRows (p := Pack.mk N table) (gridShape_zero S d) (groupedGridRows G axes d order position copies),
    fun _ => (1 : Fin axes → Deck (d+2)),words⟩

private theorem rowNumbers {D : ℕ} {P : Type} {K : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {s s' : Shape} (hs : s' = s) (rows : Rows s p.layout) :
    (∀ v, ((returnedRows (p := p) hs rows).site v).val = (rows.site v).val) ∧
    (∀ a, ((returnedRows (p := p) hs rows).edge a).val = (rows.edge a).val) := by
  subst s'; exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- The row of an exterior block is its original tile ordinal. The cable row is the
row-major pair of its source tile ordinal and its physical Cayley direction. -/
theorem seedState_rows (table : (N).Tables K) (words : O 0 → Bool) :
    let a := seedState S G d order position copies table words
    (∀ i, (a.rows.site (a.pack.layout.attach i)).val = i.val) ∧
    (∀ z : (N).Edge, (a.rows.edge z).val =
      (finProdFinEquiv (order.symm z.1,Fintype.equivFin (Direction axes) z.2)).val) := by
  intro a
  have ids := rowNumbers (Pack.mk N table) (gridShape_zero S d) (groupedGridRows G axes d order position copies)
  refine ⟨fun i => (ids.1 (order i)).trans ?_,ids.2⟩
  exact congrArg Fin.val (order.symm_apply_apply i)

set_option maxHeartbeats 1200000 in
/-- A single two-gate initializer supplies every physical row on all private tables of
the grouped seed. Its expanded budget is the measured box, cable, and external cost on
each original tile, with the supplied retained descriptor and payload fields. -/
theorem exists_seed_frame (σ : Type) [Fintype σ] (fit : GridHosts.tileCount axes d ≤ 2^w)
    (small : copies * seedChannelWidth n r axes d < 2^w) :
    ∃ base : Frame σ (O 0), base.size ≤ 2 ∧
    ∀ (table : (N).Tables K) (x : σ → Bool) (budget : ℕ → ℕ) (prior payload : (N).Site → ℕ),
      (∀ v, boxCost true (prior v) (payload v) +
        2*Fintype.card (Direction axes)*recordCost true (copies*seedChannelWidth n r axes d) +
        recordCost true (copies*tileWidth) ≤ budget 0) →
      Good budget 0 (seedState S G d order position copies table (base.eval x)) := by
  let zero : (N).Tables K := fun _ _ _ => 0
  let p := Pack.mk N zero
  let row := returnedRows (p := p) (gridShape_zero S d) (groupedGridRows G axes d order position copies)
  let route := seedRoutes S G d order position copies zero
  have fit' : (B 0).sites ≤ 2^w := by rw [gridShape_zero]; exact fit
  obtain ⟨base,cost,ready⟩ := RouteRows.ready_constant_frames (factorEnum D) p route row (fun _ => (1 : Fin axes → Deck (d+2))) σ fit' (fun _ => small)
  refine ⟨base,cost,?_⟩
  intro table x budget prior payload within
  constructor
  · obtain ⟨names,origins,present,active,hole,move⟩ := ready x
    exact ⟨names,origins,present,active,hole,move⟩
  · refine ⟨⟨prior,payload⟩,?_⟩
    intro tile
    let orderCube := GridShape.coordinate (d := d+1) (factorEnum D).symm
    let v := orderCube.symm tile
    have same : (fun y : (N).Site => reduceMove (d+1) ((seedRoutes S G d order position copies table).origin y) = tile)
        = (· = v) := by
      funext y
      rw [seed_origin]
      exact propext orderCube.eq_symm_apply.symm
    change @localRecords D _ (portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0)) _
      N true prior payload (fun y => reduceMove (d+1) ((seedRoutes S G d order position copies table).origin y) = tile) ≤ budget 0
    rw [same,show portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0) =
        Fin.fintype (GridHosts.tileCount axes d) from Subsingleton.elim _ _]
    exact (seed_localRecords G axes d order position copies true prior payload v).trans_le (within v)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedGridBirth.lean
section

/-! # The wired verifier's physical birth records at the compiled grid boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (copies dB : ℕ) {w : ℕ}

local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies
local notation "O" => Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w
local notation "degree" => Fintype.card (Direction axes)
local notation "H" => seedChannelWidth n r axes d
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "expanded" => baseMass degree cap H copies dB

/-- The actual birth fields, with the grouped grid's channel row numbers and block ordinals. -/
noncomputable def seedBirthFields : Bool → RecordData N :=
  W.seedFields position code siteID edgeID portID (groupedGridRows G axes d order position copies).edge
    (Equiv.refl _).toEmbedding copies dB

set_option maxHeartbeats 1500000 in
/-- Install the true wired verifier's grouped seed and its sparse and expanded physical
birth fields. The same two-gate frame works for every private witness, descriptor
code, fine row numbering, factor table and input. -/
theorem exists_seed_birth_frame (σ : Type) [Fintype σ] (fit : GridHosts.tileCount axes d ≤ 2^w)
    (small : copies*H < 2^w) (budget : ℕ → ℕ) (mass : expanded ≤ 1+budget 0) :
    ∃ base : Frame σ (O 0), base.size ≤ 2 ∧
    ∀ {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D axes d order state)
      (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
      {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
      (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
      (table : (N).Tables K) (x : σ → Bool),
      let fields := seedBirthFields W position code siteID edgeID portID copies dB
      let bottom := seedState S G d order position copies table (base.eval x)
      Good budget 0 bottom ∧ SiteCap bottom.route (fields false) false (seedPublicBase degree) ∧
        SiteCap bottom.route (fields true) true expanded := by
  let channels := (groupedGridRows G axes d order position copies).edge
  let groups := (Equiv.refl (Fin (GridHosts.tileCount axes d))).toEmbedding
  obtain ⟨base,cost,ready⟩ := exists_seed_frame S G d order position copies σ fit small
  refine ⟨base,cost,?_⟩
  intro g len state W code ns ne np siteID edgeID portID table x fields bottom
  constructor
  · apply ready table x budget (fields true).prior (fields true).payload
    intro v
    have h := (W.seedFields_cell position code siteID edgeID portID channels groups copies dB v).2.trans mass
    exact (seed_localRecords G axes d order position copies true (fields true).prior (fields true).payload v).ge.trans
      (Nat.le_of_add_le_add_left h)
  · let native := seedRoutes S G d order position copies table
    let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
    let ht := W.seedFields_siteCap position code siteID edgeID portID channels groups copies dB table native coord
      (seed_origin S G d order position copies table)
    let tested (f : Fintype (Fin (GridHosts.tileCount axes d))) :=
      @SiteCap D K _ _ f _ _ _ _ bottom.pack bottom.route (fields false) false (seedPublicBase degree) ∧
      @SiteCap D K _ _ f _ _ _ _ bottom.pack bottom.route (fields true) true expanded
    exact (congrArg tested (Subsingleton.elim (portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0))
      (Fin.fintype (GridHosts.tileCount axes d)))).mpr ht

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySeedPlan.lean
section

/-! # The complete geometric history on the actual repeated private grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal Diagonal.ExternalSew
open TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (DeckGrid.Direction axes)

/-- The realized geometry circuit uses the actual grouped seed port type,
real channel width and immutable tape length on the chosen bottom cover. -/
structure SeedPlan (n r d T copies headerFactor Q : ℕ) where
  /-- Every selected epoch is above the preparation cutoff. -/
  deep : S.floor+1+S.drop*T ≤ d+1
  /-- Concrete compiled sparse histories for the repeated physical grouped grid. -/
  compiled : Compiled (fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d) deep
    (boundaryBudget S (initialMass (D:=D) n r d copies headerFactor))
    (innerCap S (initialMass (D:=D) n r d copies headerFactor)) (60*logWidth r n)
  /-- Exact initial grid identifiers fit in the common processor word. -/
  fits : GridHosts.tileCount axes d ≤ 2^(60*logWidth r n)
  /-- Every repeated channel width fits in that word. -/
  small : copies*DeckGrid.seedChannelWidth n r axes d < 2^(60*logWidth r n)
  /-- The complete concrete gate list and literal profile bits fit the execution budget. -/
  within : WithinHistoryBudget S (r:=r) (n:=n) _ deep (initialMass (D:=D) n r d copies headerFactor) Q compiled

/-- All geometry programs and their word fits are realized on the true bottom
grid at the selected cover depth. The global seed budget follows from the
publicly padded one-copy tape and physical channel lengths on that grid. -/
theorem eventually_measured_seed (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∃ plan : SeedPlan S n r (CoverScale.initialDepth (Cube D) r n-1) (epochs scales.τ n)
        (TeamScales.width n scales.α) headerFactor Q,
          Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine := by
  obtain ⟨A,a₀,B,b,J,j,u,hu,realized⟩ := eventually_realized_sizes S hm scales physical Q
  obtain ⟨v,hv,words⟩ := eventually_initial_words S scales headerFactor
  refine ⟨A,a₀,B,b,J,j,min u v,lt_min hu hv,?_⟩
  filter_upwards [realized,words,eventually_ge_atTop 1] with n haveR fit hn
  intro r hr room
  let start := CoverScale.initialDepth (Cube D) r n
  let d := start-1
  let T := epochs scales.τ n
  let copies := TeamScales.width n scales.α
  let base := initialMass (D:=D) n r d copies headerFactor
  have depth_eq : d+1=start := by
    have hs : 1 ≤ start := Nat.succ_pos _
    dsimp only [d]; omega
  have stretch (i : ℝ) (hi : min u v ≤ i) : (r:ℝ)≤2^((n:ℝ)^i) :=
    room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) hi))
  obtain ⟨hbase,tiles,edges⟩ := fit r hr (stretch v (min_le_right ..))
  let bits := fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d
  obtain ⟨deep,R,localSize,budget⟩ := haveR r hr (stretch u (min_le_left ..)) base hbase _ bits
  have machine : ∃ h : S.floor+1+S.drop*T ≤ d+1,
      ∃ C : Compiled bits h (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j C.machine ∧ WithinHistoryBudget S (r:=r) (n:=n) bits h base Q C := by
    rw [depth_eq]
    exact ⟨deep,R,localSize,budget⟩
  obtain ⟨h,C,localC,hC⟩ := machine
  exact ⟨⟨h,C,tiles,edges,hC⟩,localC⟩

/-- All geometry programs and their word fits are realized on the true bottom
grid at the selected cover depth. The global seed budget follows from the
publicly padded one-copy tape and physical channel lengths on that grid. -/
theorem eventually_seed_plan (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d)
    (headerFactor Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      Nonempty (SeedPlan S n r (CoverScale.initialDepth (Cube D) r n-1) (epochs scales.τ n)
        (TeamScales.width n scales.α) headerFactor Q) := by
  obtain ⟨A,a₀,B,b,J,j,ω,hω,run⟩ := eventually_measured_seed S hm scales physical headerFactor Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [run] with n h
  intro r hr room
  obtain ⟨plan,_⟩ := h r hr room
  exact ⟨plan⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySeedExecution.lean
section

/-! # Accepted physical histories of the actual repeated verifier grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Packing.PhysicalEpochs
open Packing.DeckGrid Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams t pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r t pins link inner n Edge)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (Direction axes)
local notation "W" => 60*logWidth r n
local notation "tileWidth" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "budget" => boundaryBudget S mass
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation "outerPins" => Boundary.Pins S (d+1) (boundaryShape S (d+1)) W
local notation "proc" => Compiled.machine (SeedPlan.compiled plan)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ]

set_option maxHeartbeats 1200000 in
/-- A single seed initializer and a single sparse history circuit work
simultaneously for every private verifier, row assignment and coefficient
table. Their accepted profile words are in bijection with the genuine
physical branches, with exactly the assigned terminal words and tensor sum. -/
theorem execute :
    ∃ f : Frame σ (outerPins 0), f.size≤2 ∧
      ((Q*(compile (proc).steps T le_rfl (repeatLeaf (fan S) f T)).size+
        Fintype.card (Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => W)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) ∧
      ∀ {g : ℕ} {len : Fin n} {state : Fin g} (privateInput : WiredWitness G len D axes d order state)
        (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
        (siteID : (privateInput.routedFine position).Site ↪ Fin ns)
        (edgeID : (privateInput.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
        (table : (seedBundle G axes d order position copies).Tables K) (x : σ → Bool),
        let a := Boundary.seedState S G d order position copies table (f.eval x)
        let fields := Boundary.seedBirthFields privateInput position tag siteID edgeID portID copies dB
        ∃ h : Boundary.Good budget 0 a,
          let leaf : Admissible (Boundary.Good (S:=S) (start:=d+1) (w:=W) (shape:=boundaryShape S (d+1))
              (bits:=fun _ : Fin (GridHosts.tileCount axes d) => copies*tileWidth) budget) 0 := ⟨a,h⟩
          let history := packHistory leaf (proc).epoch T
          SiteCap a.route (fields false) false (seedPublicBase degree) ∧ SiteCap a.route (fields true) true mass ∧
          (∃ code : history.Index ≃ {y : Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => W)) T → Bool //
              flag (proc).steps T le_rfl (repeatLeaf (fan S) f T) x y = true},
            ∀ q, output (proc).steps T le_rfl (repeatLeaf (fan S) f T) x (code q).val = (history.term q).val.words) ∧
          ∀ y, (parallelPacks (fun _ : Fin ((fan S)^T) => a.pack)).tensor y =
            ∑ q, (flattenPack T (history.term q).val.pack).tensor y := by
  have hmass : mass ≤ 1+budget 0 := by rw [boundary_zero]; omega
  obtain ⟨f,cost,prepare⟩ := Boundary.exists_seed_birth_frame (d:=d) (G:=G) (order:=order) (w:=W)
    S position copies dB σ plan.fits plan.small budget hmass
  refine ⟨f,cost,plan.within f cost,?_⟩
  intro g len state privateInput tag ns ne np siteID edgeID portID table x a fields
  obtain ⟨ready,sparse,expanded⟩ := prepare privateInput tag siteID edgeID portID table x
  refine ⟨ready,?_⟩
  intro leaf history
  have initial : f.eval x = leaf.val.words := rfl
  let rep := Machine.represents (good := Boundary.Good (S:=S) (start:=d+1) (w:=W) (shape:=boundaryShape S (d+1))
    (bits:=fun _ : Fin (GridHosts.tileCount axes d) => copies*tileWidth) budget)
  let code := acceptedOuterBounded (proc).epoch (fun _ _ => True) (proc).closed ⟨leaf,trivial⟩ (proc).profileCodec
    rep (proc).steps (proc).profileCorrect f x initial
  refine ⟨sparse,expanded,⟨code,?_⟩,fun y => (proc).repeated_tensor leaf T le_rfl y⟩
  intro q
  exact acceptedOuterBounded_state (proc).epoch (fun _ _ => True) (proc).closed ⟨leaf,trivial⟩ (proc).profileCodec
    rep (proc).steps (proc).profileCorrect f x initial q

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFieldBoundSites.lean
section

/-! # Independent local address and global identifier bounds after placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

omit [NeZero D] in
/-- A paid table's actual key addresses are bounded by the fixed paid identity.
Only the binary global directory positions use the separate identifier bound. -/
theorem paid_splitFields (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) {V U : ℕ}
    (localCap : tableLimit e ≤ V) (ids : ∀ z, position z ≤ U) :
    (PaidBox.tableFactor e position a v).FieldBound V ∧ (PaidBox.tableFactor e position a v).IDBound U := by
  have tab := factor_mono (paid_tableBound e position a v) localCap
  simp only [Factor.TableBound,PaidBox.tableFactor,CellBox.factor,CellBox.rows,List.length_ofFn] at tab
  simp only [Factor.FieldBound,Factor.TableBound,Factor.IDBound,PaidBox.tableFactor,CellBox.factor,CellBox.rows,
    List.length_ofFn,List.forall_mem_ofFn_iff]
  exact ⟨⟨tab,fun i => i.isLt.le.trans tab.1⟩,fun _ => ids _⟩

variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- Transport the independent bounds through all actual constructors of a geometric
shortening stage. Record relocation and copy count affect neither stored field. -/
theorem roundSites_splitFields {V U : ℕ} (localCap : tableLimit e ≤ V) (ids : ∀ z, position z ≤ U)
    (prior : ∀ v, (old v).SplitFields V U) (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).SplitFields V U := by
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact prior v
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.FieldBound _ ∧ f.IDBound _
    simp
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.FieldBound _ ∧ f.IDBound _
    simp
  · change ∀ fs ∈ [[PaidBox.tableFactor e position i v]], ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound U
    simpa only [List.forall_mem_singleton] using paid_splitFields e position i v localCap ids

/-- The final true compiler directory preserves both relative fields and the original
global paid-table identifiers through its stable table merge. -/
theorem sortedDirectory_splitFields {dim ns₁ ne₁ np₁ V U : ℕ} {P₁ : Type*} [Fintype P₁] {widths : P₁ → ℕ}
    (N : Network dim P₁ widths) (cell : N.Site → ℕ) (sites : N.Site ↪ Fin ns₁) (edges : N.Edge ↪ Fin ne₁)
    (ports : P₁ ↪ Fin np₁) (owner : Fin ns₁ → ℕ) (state : N.Site → Site) (c : ℕ) (reports : List (List ℕ))
    (bounds : ∀ v, (state v).SplitFields V U) :
    ∀ fs ∈ (FinalCell.directory owner N cell sites edges ports state c reports).boxes,
      ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound U := by
  intro fs h
  change fs ∈ (FinalCell.sites sites owner c).flatMap (fun v => (state v).boxes) at h
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp h
  exact bounds v fs hv

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
