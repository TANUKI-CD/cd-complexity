-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
import OAI.Computability.BorderVNP.PackedBottomScalarWiring
import OAI.Computability.BorderVNP.CellScanCost
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.VPVNP.LinearNormalizationDimension
import OAI.Computability.BorderVNP.PackedSelectedRecordRanges
import OAI.Computability.BorderVNP.PackedDeckEnergyRun
import OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection

-- OAI/Computability/BorderVNP/PackedSeedBoxRate.lean
section

/-! # Fixed common header and immutable body lengths for the original private tapes

The scalar field count of the body is linear in the initial fine-site and channel capacities.
Every wire operand is relative to this site. Its binary length therefore fits the ordinary
machine width uniformly in the number of processors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
open private batch_mono from OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover

/-- Capacity of the private one-copy tape's relative addresses and its stored fine factors.
The incoming bank counts both ends of each possible directed channel and the single grouped port. -/
noncomputable def seedBoxCapacity (n r q depth degree : ℕ) :=
  5*seedSiteCapacity n r q depth + GridHosts.inputBlockWidth r n q depth +
    2*degree*seedChannelWidth n r q depth

/-- The actual padded route budget controls all relative indices in the one-copy body. -/
theorem seedBoxCapacity_le (n r q depth degree : ℕ) :
    seedBoxCapacity n r q depth degree ≤ (11+2*degree)*seedChannelWidth n r q depth := by
  have h := seed_capacity_le n r q depth
  unfold seedBoxCapacity
  nlinarith only [Nat.mul_le_mul_left 5 h.2,h.1]

private theorem box_bounds {n r q depth degree : ℕ} (hn : 8 ≤ n) (hr : 1 ≤ r)
    (cap : seedBoxCapacity n r q depth degree ≤ n) :
    BottomGridBank.bodyBudget (seedBoxCapacity n r q depth degree) ≤
      (4*(1+19*(11+2*degree)))*(seedChannelWidth n r q depth+1)*logWidth r n := by
  let C := seedChannelWidth n r q depth
  let K := seedBoxCapacity n r q depth degree
  let L := logWidth r n
  have bits := (Nat.size_le_size (max_le hn cap)).trans (CellMacro.Generator.size_le_logWidth n r hr)
  have length : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hcap := seedBoxCapacity_le n r q depth degree
  change K ≤ (11+2*degree)*C at hcap
  have hbase : 1+19*K ≤ (1+19*(11+2*degree))*(C+1) := by nlinarith only [hcap]
  have hbits : 2*(max 8 K).size+2 ≤ 4*L := by change (max 8 K).size ≤ L at bits; omega
  exact (Nat.mul_le_mul hbase hbits).trans_eq (by ring)

/-- Instantiate the original tape rate with the actual length formula for the stored
one-copy Boolean factors and the three-field weighted-occurrence sidecar. Both the
individual two-processor delivery and the simultaneous storage of every original site
hold for one common width fixed solely by the dimensions. -/
theorem eventually_padded_seed_description {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q degree headerFactor : ℕ) [NeZero q] :
    ∃ ω B : ℝ, 0 < ω ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      let H := headerFactor*logWidth r n
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth H (BottomGridBank.bodyBudget cap)
      let V := GridHosts.tileCount q depth
      cap ≤ n ∧ (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^4 ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^4 ∧ dB ≤ literal α n/2 ∧
        ∀ K, K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,tapes⟩ := eventually_seed_tapes hα hα' hτ hτ' q 1
  let A := max headerFactor (4*(1+19*(11+2*degree)))
  obtain ⟨B,hB,rates⟩ := tapes A
  obtain ⟨v,hv,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget 3 (show (0:ℝ)<1/10 by norm_num)
  let ω := min (min u v) w
  let C : ℝ := (11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))
  have hg := eventually_rpow_gap (show 1/10+τ/20+1/10 < (1:ℝ) by linarith) C
  refine ⟨ω,B,lt_min (lt_min hu hv) hw,hB,?_⟩
  filter_upwards [rates,seed,poly,hg,eventually_ge_atTop 8] with n rateN seedN polyN absorb hn
  intro r hr rmax depth hd H cap dB V
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sm := (seedN r hr (batch_mono hn1 ((min_le_left _ _).trans (min_le_right _ _)) rmax) depth hd).1
  have log := polyN r hr (batch_mono hn1 (min_le_right _ _) rmax)
  have capBound : cap ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    calc
      (cap:ℝ) ≤ (11+2*(degree:ℝ))*seedChannelWidth n r q depth := by exact_mod_cast seedBoxCapacity_le n r q depth degree
      _ ≤ C*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(1/10:ℝ) := by
        apply (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ 11+2*(degree:ℝ))).trans
        dsimp only [C]
        calc
          _ = ((11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20))*(logWidth r n:ℝ)^3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left log (by positivity)
      _ = C*(n:ℝ)^(1/10+τ/20+1/10) := by rw [Real.rpow_add hn0 (1/10+τ/20) (1/10)]; ring
      _ ≤ _ := by simpa only [Real.rpow_one] using absorb
  have head : H ≤ A*(logWidth r n)^1 := by
    rw [pow_one]
    exact Nat.mul_le_mul_right _ (le_max_left ..)
  have body : BottomGridBank.bodyBudget cap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^1 := by
    rw [pow_one]
    exact (box_bounds hn hr capBound).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have run := rateN r hr (batch_mono hn1 ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd H
    (BottomGridBank.bodyBudget cap)
  have one := run 1 head body
  exact ⟨capBound,one.1,one.2.1,one.2.2.1,fun K => (run K head body).2.2.2⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedSewnCaps.lean
section

/-!
# Sewn record budgets at the actual seed description and channel widths

The private one-copy payload includes the whole opaque padded description.
The sparse initial count uses only public names. One admissible processor
exponent controls both charges and all outer histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- Specializing the two sewn resource estimates to the true finite-cover
width and complete one-copy private descriptor, with integral copy, epoch and
cell thresholds. The fixed bound A may include the direction catalog and
the native per-record constants. -/
theorem eventually_seed_sewn_caps {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) {fan C : ℕ} (hfan : 1 ≤ fan) (hc : 1 ≤ C)
    (fanGrowth : τ*Real.logb 2 fan ≤ α) (growth : τ*Real.logb 2 C ≤ α/10)
    (q degree headerFactor A : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ depth, depth+1 = initialDepth (Fin q) r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      ∀ BP BE : ℕ, BP ≤ A*b → BE ≤ A*b*(1+H+dB) →
        5*b*(C^T*BP) ≤ width n (1/100) ∧ 7*(C^T*BE) ≤ width n (1/5) ∧ BE ≤ width n (1/5) := by
  obtain ⟨u,hu,hw⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,B,hv,hB,htape⟩ := eventually_padded_seed_description hα hα' hτ ht q degree headerFactor
  have hcr : 1 ≤ (C:ℝ) := by exact_mod_cast hc
  obtain ⟨z,hz,hbud⟩ := eventually_sewn_resources hα' hτ ht hfan fanGrowth hcr growth 4
  let A₁ := (96*(4*(q:ℝ)+1)+1)*factor (Fin q)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  let A₂ := (A:ℝ)*(1+A₁+B)
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  refine ⟨min u (min v z),lt_min hu (lt_min hv hz),?_⟩
  filter_upwards [hw,htape,hbud A₂ hA₂,eventually_ge_atTop 1] with n hW hT hS hn
  intro r hr room depth level H cap dB b T BP BE hp he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have mono (γ : ℝ) (hγ : min u (min v z) ≤ γ) : (r:ℝ) ≤ 2^((n:ℝ)^γ) :=
    room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le hn' hγ))
  have hH := (hW r hr (mono u (min_le_left ..)) depth level).1
  have hdB := (hT r hr (mono v ((min_le_right ..).trans (min_le_left ..))) depth level).2.1
  let L := (logWidth r n:ℝ)
  let N := (n:ℝ)^(1/10+τ/20)
  have hL : 1 ≤ L := by
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    change 1 ≤ (logWidth r n:ℝ)
    rw [Shortening.PublicCapacity.public_logWidth n r]
    exact_mod_cast ((by decide : 1 ≤ Nat.clog 2 2).trans h)
  have hN : 1 ≤ N := Real.one_le_rpow hn' (by linarith)
  have hH' : (H:ℝ) ≤ A₁*N*L^4 := hH.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3 ≤ 4)) (by positivity))
  have hdB' : (dB:ℝ) ≤ B*N*L^4 := hdB
  have hsum : (1+H+dB:ℝ) ≤ (1+A₁+B)*(N*L^4) := by
    have h₁ : 1 ≤ N*L^4 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL)
    nlinarith only [hH',hdB',h₁]
  have hA : (A:ℝ) ≤ A₂ := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have pub : ((C^T*BP:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b := by
    push_cast
    have hp' : (BP:ℝ) ≤ A*b := by exact_mod_cast hp
    calc
      _ ≤ (C:ℝ)^T*(A₂*b) := mul_le_mul_of_nonneg_left (hp'.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) (by positivity)
      _ = _ := by ring
  have mass : ((C^T*BE:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b*N*L^4 := by
    have he' : (BE:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast he
    push_cast
    calc
      _ ≤ (C:ℝ)^T*((A:ℝ)*b*((1+A₁+B)*(N*L^4))) := by gcongr; exact he'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = _ := by dsimp [A₂]; ring
  have h := hS r hr (mono z ((min_le_right ..).trans (min_le_right ..))) (C^T*BP) (C^T*BE) pub mass
  refine ⟨h.1,h.2,?_⟩
  have hpow : 0 < C^T := pow_pos (by omega) _
  exact ((Nat.le_mul_of_pos_left BE hpow).trans (Nat.le_mul_of_pos_left _ (by decide : 0<7))).trans h.2

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridSeedTape.lean
section

/-! # Exact fixed-length literal tapes for the actual prewired seed-grid boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited InheritedBank Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance seedTapeDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "S₀" => seedSiteCapacity n r q depth
local notation "H₀" => seedChannelWidth n r q depth
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation "body₀" => bodyBudget K₀

/-- Each true grouped external lane belongs to the same cell as the physically
routed original attached leaf. -/
theorem seedLane_aligned (p : Fin r × Fin (publicWidth G)) :
    order (lane₀ p).1 = cell position W.route ((W.routedFine position).attach p) := by
  exact ((wiredFine G d D W.trees).slotPlace_attach finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves order (r*n) _ p).symm

/-- The true public one-copy grid seen by the sparse-bank initializer, with one
common-width external word at each tile. -/
noncomputable abbrev seedGrouped :=
  grouped (H := H₀) (src := fun e : (Fin q → Deck (depth+2)) × Direction q => e.1)
    (dst := fun e => e.1 * step q (depth+2) e.2) (W.routedFine position) (cell position W.route) position width₀ order

/-- A public group contributes exactly one input word, and the wire bits come
from at most two cable endpoints per Cayley direction. -/
theorem seedIncoming_le (c : Fin q → Deck (depth+2)) :
    incoming (W.seedGrouped position) c ≤ 2*Fintype.card (Direction q)*H₀ + GridHosts.inputBlockWidth r n q depth := by
  rw [incoming_eq_widths]
  have hi : incidentWidth (W.seedGrouped position) c ≤ 2*Fintype.card (Direction q)*H₀ := by
    change (∑ _ : {e : (Fin q → Deck (depth+2)) × Direction q // e.1 = c ∨ e.1*step q (depth+2) e.2 = c}, H₀) ≤ _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (GridPadding.cayley_ends (step q (depth+2)) c)
  have hp : portWidth (W.seedGrouped position) c = GridHosts.inputBlockWidth r n q depth := by
    change (∑ _ : {i : Fin V₀ // order i = c}, GridHosts.inputBlockWidth r n q depth) = _
    have ht : Fintype.card {i : Fin V₀ // order i = c} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨order.symm c,order.apply_symm_apply _⟩,fun j => Subtype.ext (order.injective (j.property.trans (order.apply_symm_apply c).symm))⟩
    simp [ht]
  rw [hp]
  exact Nat.add_le_add_right hi _

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The complete private factor tape, including the staged source rows, actual
public-boundary ties, every zero constraint, and report suffix padding. -/
noncomputable abbrev seedStored : List Factor :=
  BottomGridBank.stored (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀ (W.seedLane_aligned position)
    siteID edgeID portID channelID groupID c (fun v => W.routedRules position (sidecarReport code) v.val) (3*S₀) S₀

/-- The initial physical site record repeats the same complete stored box in
each copy and ties its live external words to the one grouped tile input. -/
noncomputable abbrev seedBorn (copies : ℕ) : Inherited.Site :=
  BottomGridBank.born (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c
    (fun v => W.routedRules position (sidecarReport code) v.val) copies (3*S₀) S₀

/-- The actual compact report suffix, immediately after the true fine and public
incoming banks of one copy. -/
noncomputable abbrev seedPositions :=
  W.sidecarPositions position code siteID edgeID portID c (3*S₀+incoming (W.seedGrouped position) c)

private theorem seedDegree (v : (W.routedFine position).Site) : Fintype.card (CellBox.Lane (W.routedFine position) v) ≤ 3 :=
  let tri := (wiredFine G d D W.trees).trivalent_subdivide
    (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)) (wireRoutes position W.route)
  ((W.routedFine position).lane_count_le tri.1 v).trans (tri.2 v)

/-- Cardinality of the true immutable report positions fits the published common cap. -/
theorem seedPositions_length :
    (W.seedPositions position code siteID edgeID portID c).length ≤ S₀ := by
  rw [seedPositions,sidecarPositions,positions_length]
  apply (count_le_length _).trans
  simpa only [factors,List.length_map,siteList_length] using W.seed_sites_le position c

/-- Number of true fine-site records and full staged one-copy bank fit the published uniform capacity. -/
theorem seedBorn_room :
    Fintype.card {v : (W.routedFine position).Site // cell position W.route v = c} +
      bottomStride (3*S₀+incoming (W.seedGrouped position) c) S₀ ≤ K₀ := by
  have hs : Fintype.card {v : (W.routedFine position).Site // cell position W.route v = c} ≤ S₀ := W.seed_sites_le position c
  have hi := W.seedIncoming_le position c
  unfold bottomStride seedBoxCapacity
  omega

/-- Byte-for-byte encoded body of the actual box fits the reserved body region,
uniformly in the routes, field data and chosen physical row names. -/
theorem seedBody_room :
    (Packet.Source.boxBody (W.seedStored position code siteID edgeID portID channelID groupID c)).length ≤ body₀ := by
  apply stored_body_bits (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c
    (fun v => W.routedRules position (sidecarReport code) v.val) (3*S₀) S₀ (W.seed_stride_le position c)
    _ (W.seedDegree position) K₀ (W.seedBorn_room position c)
  simpa only [seedPositions,sidecarPositions,positions_length] using W.seedPositions_length position code siteID edgeID portID c

/-- A private literal of exactly the common published length, containing the
entire staged original box and its actual fixed-width report-position fields. -/
noncomputable def seedTape (header : ℕ) : Fin (seedDescriptionWidth n r q depth header body₀) → Bool :=
  Packet.Source.siteWithTally header body₀ (W.seedStored position code siteID edgeID portID channelID groupID c)
    (TallySidecar.bits header (W.seedPositions position code siteID edgeID portID c))

/-- Once the fixed literal is delivered, the opaque reader sees the full private
factor body and the tally reader sees the exact position words in its separate suffix. -/
theorem seedTape_delivered {w : ℕ} (mem : BurstRAM.Memory w) (header slot : ℕ)
    (received : ∀ j : Fin (seedDescriptionWidth n r q depth header body₀), (mem (slot+j.val)).val =
      (W.seedTape position code siteID edgeID portID channelID groupID c header j).toNat) :
    Packet.Source.Delivered (description := seedDescriptionWidth n r q depth header body₀)
        (fun a => (mem a).val) slot header (W.seedStored position code siteID edgeID portID channelID groupID c) ∧
      DiagonalTallyBits.WordsAt mem (slot+header+body₀) (TallySidecar.words header (W.seedPositions position code siteID edgeID portID c)) := by
  have hb := W.seedBody_room position code siteID edgeID portID channelID groupID c
  have hs := sidecar_room header body₀ _ (W.seedPositions_length position code siteID edgeID portID c)
  exact ⟨(Packet.Source.siteWithTally_read (fun a => (mem a).val) slot header body₀ _ _ hb hs received).1,
    TallySidecar.delivered_words mem slot header body₀ _ _ hb hs received⟩

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridSeedWordsFit.lean
section

/-! # Exact integer decoding of the prewired seed's padded body and sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

/-- The finite parameter number actually written to a canonical seed sidecar. -/
noncomputable def seedLabelCode (n g : ℕ) : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ :=
  (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding

/-- The canonical enumeration takes values strictly inside its public parameter count. -/
theorem seedLabelCode_lt (n g : ℕ) (p : GrammarLabel (Fin n × Bool) (Fin g) n) :
    seedLabelCode n g p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) :=
  (Fintype.equivFin _ p).isLt

/-- The actual state count of the parse circuit fits the parameter header estimate
under the processor hypothesis used to construct the prewired witness. -/
theorem seed_states_le (n s r : ℕ) (hr : (n+s+2)^24 ≤ r) :
    Fintype.card (ParseTable.State (Fin n × Bool) s) ≤ r := by
  simp only [ParseTable.State,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
  apply le_trans (b := (n+s+2)^2) (by nlinarith)
  exact (Nat.pow_le_pow_right (by omega : 0 < n+s+2) (by decide : 2 ≤ 24)).trans hr

/-- Grammar labels and exponent places fit in the common fixed binary header.
The parameter numbering can be any enumeration of the actual finite labels. -/
theorem label_header_room {n g r factor : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) :
    Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) ≤ 2^(factor*logWidth r n) := by
  let B := 2*n*r
  have hnB : n ≤ B := by dsimp [B]; nlinarith
  have hrB : r ≤ B := by dsimp [B]; nlinarith
  have hB : 2 ≤ B := by dsimp [B]; nlinarith
  have ht : g*(n*2) ≤ B := by dsimp [B]; nlinarith [Nat.mul_le_mul_right (2*n) hg]
  have hq : n^2*g^3 ≤ B^5 := by
    calc
      _ ≤ B^2*B^3 := Nat.mul_le_mul (Nat.pow_le_pow_left hnB _) (Nat.pow_le_pow_left (hg.trans hrB) _)
      _ = _ := by ring
  have hcount : Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) ≤ g*(n*2)+n^2*g^3 := by
    simpa using card_grammarLabel_le (Fin n × Bool) (Fin g) n
  have hB5 : B ≤ B^5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 1 ≤ 5)
  have hpower : B ≤ 2^(logWidth r n) := by
    rw [Shortening.PublicCapacity.public_logWidth]
    exact Nat.le_pow_clog (by decide) _
  calc
    _ ≤ B+B^5 := hcount.trans (Nat.add_le_add ht hq)
    _ ≤ B*B^5 := by nlinarith [Nat.mul_le_mul_right (B^5) hB]
    _ = B^6 := by ring
    _ ≤ (2^(logWidth r n))^6 := Nat.pow_le_pow_left hpower _
    _ = 2^(6*logWidth r n) := by rw [Nat.mul_comm 6,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation "body₀" => bodyBudget K₀
local notation "ps₀" => W.seedPositions position code siteID edgeID portID c
local notation "orig₀" => 3*seedSiteCapacity n r q depth + incoming (W.seedGrouped position) c

private theorem n_header {factor : ℕ} (hr : 1 ≤ r) (hf : 8 ≤ factor) : n < 2^(factor*logWidth r n) := by
  apply (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).trans_le
  apply Nat.pow_le_pow_right (by decide)
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (logWidth r n) (show 1 ≤ factor by omega)

/-- The true source tape's count, parameter, bit place and staged relative address
all fit before encoding in the fixed header words. -/
theorem seedPositions_fit {factor : ℕ} (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (room : K₀ ≤ n)
    (bounded : ∀ p, code p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n)) :
    TallySidecar.Fits (factor*logWidth r n) ps₀ := by
  have hn : 1 ≤ n := by have := d.isLt; omega
  have capS : seedSiteCapacity n r q depth ≤ K₀ := by unfold seedBoxCapacity; omega
  have hnH := n_header (n := n) hr hf
  have len := W.seedPositions_length position code siteID edgeID portID c
  have capRoom := W.seedBorn_room position c
  intro k hk
  rcases List.mem_cons.mp hk with he | hk
  · exact he ▸ (len.trans (capS.trans room)).trans_lt hnH
  obtain ⟨p,hp,hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  let j := W.sidecarEquiv position code siteID edgeID portID c orig₀ i
  have h := W.sidecarEquiv_fields position code siteID edgeID portID c orig₀ i
  change _ = code j.val.1 ∧ _ = j.val.2.val ∧ _ = orig₀+i.val at h
  rcases List.mem_cons.mp hk with h₁ | hk
  · exact h₁ ▸ h.1.symm ▸ (bounded j.val.1).trans_le (label_header_room hn hr hg hf)
  rcases List.mem_cons.mp hk with h₂ | hk
  · rw [h₂,h.2.1]
    have hArg : r*(2*d.val+1)+1 ≤ 2*n*r := by
      have hd : 2*d.val+2 ≤ 2*n := by have := d.isLt; omega
      nlinarith [Nat.mul_le_mul_left r hd]
    have hL : Nat.clog 2 (r*(2*d.val+1)+1) ≤ logWidth r n := by
      rw [Shortening.PublicCapacity.public_logWidth]
      exact Nat.clog_mono_right _ hArg
    apply (j.val.2.isLt.trans_le hL).trans_le (Nat.lt_two_pow_self.le.trans _)
    exact Nat.pow_le_pow_right (by decide) (by simpa using Nat.mul_le_mul_right (logWidth r n) (show 1 ≤ factor by omega))
  have he : k = _ := List.mem_singleton.mp hk
  rw [he,h.2.2]
  have hi := i.isLt.trans_le len
  unfold bottomStride at capRoom
  exact (show orig₀+i.val ≤ K₀ by omega).trans_lt (room.trans_lt hnH)

/-- Any received seed tape satisfying the paper's public common-size bounds
supplies the actual opaque body length and every named metadata integer exactly. -/
theorem seedTape_decoded {w factor : ℕ} (mem : BurstRAM.Memory w) (slot : ℕ)
    (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (room : K₀ ≤ n)
    (lengthRoom : seedDescriptionWidth n r q depth (factor*logWidth r n) body₀ ≤ n)
    (bounded : ∀ p, code p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n))
    (received : ∀ j : Fin (seedDescriptionWidth n r q depth (factor*logWidth r n) body₀), (mem (slot+j.val)).val =
      (W.seedTape position code siteID edgeID portID channelID groupID c (factor*logWidth r n) j).toNat) :
    let H := factor*logWidth r n
    let fs := W.seedStored position code siteID edgeID portID channelID groupID c
    (RoutingISA.CellPacket.Chunk.box slot H (Packet.Source.boxBody fs)).Stored (fun a => (mem a).val) ∧
      DiagonalTallyBits.WordsAt mem (slot+H+body₀) (TallySidecar.words H ps₀) ∧
      (TallySidecar.words H ps₀).map TapeWord.value = TallySidecar.fields ps₀ := by
  intro H fs
  have sent := W.seedTape_delivered position code siteID edgeID portID channelID groupID c mem H slot received
  have hb := W.seedBody_room position code siteID edgeID portID channelID groupID c
  have hs := sidecar_room H body₀ _ (W.seedPositions_length position code siteID edgeID portID c)
  have hlen : H + (Packet.Source.boxBody fs).length ≤ seedDescriptionWidth n r q depth H body₀ :=
    (Nat.add_le_add_left hb H).trans (Nat.le_add_right _ _)
  exact ⟨Packet.Source.box_stored _ slot H fs sent.1 hlen ((Nat.le_add_left _ _).trans hlen |>.trans_lt (lengthRoom.trans_lt (n_header hr hf))),
    sent.2,TallySidecar.words_values H _ (W.seedPositions_fit position code siteID edgeID portID c hr hg hf room bounded)⟩

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedLiteralMatrix.lean
section

/-! # Original private descriptions on the row-major signed directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open VPVNP

/-- The label printed on a real private sidecar is its coordinate in the
numbered coefficient table of the live reader. -/
noncomputable def signedLiteralCode {k s : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) :
    GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1) ↪ ℕ :=
  (numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding

theorem signedLiteralCode_bound {k s : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (p : GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1)) :
    signedLiteralCode ord p < Fintype.card (GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1)) := by
  rw [Fintype.card_congr (numberedLabelEquiv ord k s),Fintype.card_fin]
  exact (numberedLabelEquiv ord k s p).isLt

end ParseTable

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "body" => BottomGridBank.bodyBudget cap
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d ord pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

/-- A private entry is indexed by the original outer batch and tile, each of
which contains a bundle of copies of the same immutable factor description. -/
noncomputable def seedLiteralMatrix (bundles H : ℕ) :
    Fin (bundles*tiles) → Fin (seedDescriptionWidth n r axes d H body) → Bool :=
  fun j => W.seedTape pos code sites edges ports channels groups (ord (finProdFinEquiv.symm j).2) H

/-- The live private factor list addressed by each original directory entry. -/
noncomputable def seedLiteralFactors (bundles : ℕ) (j : Fin (bundles*tiles)) :=
  W.seedStored pos code sites edges ports channels groups (ord (finProdFinEquiv.symm j).2)

variable {bundles factor hw : ℕ} (j : Fin (bundles*GridHosts.tileCount axes d)) (mem : BurstRAM.Memory hw) (slot : ℕ)

/-- Reading the reserved slot of this matrix returns the true factor body
and the exact ordered report labels, bit places and local addresses of the
original tile. The proof applies to every copy of the tile and every reader. -/
theorem seedLiteralMatrix_decoded (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (small : cap ≤ n)
    (lengthRoom : seedDescriptionWidth n r axes d (factor*logWidth r n) body ≤ n)
    (bounded : ∀ z, code z < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n))
    (received : ∀ u : Fin (seedDescriptionWidth n r axes d (factor*logWidth r n) body),
      (mem (slot+u.val)).val = (W.seedLiteralMatrix pos code sites edges ports copies bundles (factor*logWidth r n) j u).toNat) :
    let H := factor*logWidth r n
    let c := ord (finProdFinEquiv.symm j).2
    let fs := W.seedLiteralFactors pos code sites edges ports copies bundles j
    let ps := W.seedPositions pos code sites edges ports c
    (RoutingISA.CellPacket.Chunk.box slot H (Packet.Source.boxBody fs)).Stored (fun a => (mem a).val) ∧
      DiagonalTallyBits.WordsAt mem (slot+H+body) (TallySidecar.words H ps) ∧
      (TallySidecar.words H ps).map TapeWord.value = TallySidecar.fields ps :=
  W.seedTape_decoded pos code sites edges ports channels groups _ mem slot hr hg hf small lengthRoom bounded received

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSelectedSeedRanges.lean
section

/-! # The true repeated seed payload supplies the calibrated selector word

The seed uses the actual finite-cover channel width, grouped verifier input
and padded private descriptor. Its expanded-record allowance propagates
through each physical named combining stage at the processor word scale.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

omit [NeZero D] in
/-- The coordinate enumeration used by the seed's wired grid chooses exactly the
same rounded starting level as the physical cube-valued program. -/
theorem initialDepth_fin (n r : ℕ) :
    CoverScale.initialDepth (Fin (Fintype.card (Cube D))) r n = CoverScale.initialDepth (Cube D) r n := by
  simp only [CoverScale.initialDepth,CoverScale.sites,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]

/-- A one-unit shift in the expanded seed budget fits within the larger
square-root allowance of the selector recurrence. -/
theorem eventually_shifted_fifth :
    ∀ᶠ n : ℕ in atTop, ∀ base : ℕ, base ≤ width n (1/5:ℝ) → 1+base ≤ width n (1/2:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,eventually_rpow_gap (by norm_num : (1/5:ℝ)<1/2) 2] with n hn gap
  intro base hbase
  apply Nat.le_floor
  have one := Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num : (0:ℝ)≤1/5)
  have small : (base:ℝ) ≤ (n:ℝ)^(1/5:ℝ) :=
    (by exact_mod_cast hbase : (base:ℝ) ≤ (width n (1/5:ℝ):ℝ)).trans (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  push_cast
  linarith

/-- All calibrated count words fit starting from the concrete one-copy
channel and immutable padded descriptor. The fixed coefficient covers the
finite-direction catalog and the source's native record counts. -/
theorem eventually_seed_record_words {a x : ℕ} (s : EpochScales S a x) (headerFactor A : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let q := Fintype.card (Cube D)
      let degree := Fintype.card (DeckGrid.Direction q)
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let H := DeckGrid.seedChannelWidth n r q depth
      let dB := DeckGrid.seedDescriptionWidth n r q depth (headerFactor*logWidth r n)
        (BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r q depth degree))
      ∀ base : ℕ, base ≤ A*width n (s.α:ℝ)*(1+H+dB) →
        1+base ≤ width n (1/2:ℝ) ∧
        ∀ t < epochs s.τ n, ∀ j ≤ S.rounds, Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) j+1)) *
          innerCap S base t j ≤ (2*n*r)^2 := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α : 0<(s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ : 0<(s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have copies := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have one : (s.τ:ℝ)*Real.logb 2 (1:ℕ) ≤ (s.α:ℝ)/10 := by simp; positivity
  obtain ⟨ω,hω,seed⟩ := DeckGrid.eventually_seed_sewn_caps α s.alpha_small τ s.tau_small
    (epochCopies_pos S) (C := 1) (by decide) (copies.trans (by linarith)) one q
    (Fintype.card (DeckGrid.Direction q)) headerFactor A
  refine ⟨ω,hω,?_⟩
  filter_upwards [seed,eventually_shifted_fifth,eventually_record_words S s] with n caps room words
  intro r hr hrmax q' degree start depth H dB base hbase
  have hstart : 1 ≤ start := Nat.succ_pos _
  have level : depth+1 = CoverScale.initialDepth (Fin q) r n := by
    rw [initialDepth_fin (D := D)]
    change start-1+1=start
    omega
  have baseFit := (caps r hr hrmax depth level 0 base (Nat.zero_le _) hbase).2.2
  exact ⟨room base baseFit,words r hr base (room base baseFit)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedLiteralReportRoom.lean
section

/-! # Native report arithmetic on a delivered original signed descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "body" => BottomGridBank.bodyBudget cap
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d ord pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

open DiagonalTallyCellReports Inherited
local notation "oneCopy" => seedSiteCapacity n r axes d

/-- All original body bytes, report fields and staged lanes fit at their
physical origin. Only the assigned header and its retained absolute end
address are needed from placement. The choice of report uses is arbitrary. -/
theorem seedLiteralReport_siteRoom {bundles factor hw : ℕ} (j : Fin (bundles*tiles))
    (b : ReportBundle) (layout : ReportLayout)
    (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (small : cap ≤ n)
    (bounded : ∀ z, code z < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n))
    (fieldWidth : layout.fieldWidth=factor*logWidth r n) (bodyWidth : layout.bodyCap=body)
    (bodyEq : b.factors=W.seedLiteralFactors pos code sites edges ports copies bundles j)
    (sidecar : b.positions=W.seedPositions pos code sites edges ports (ord (finProdFinEquiv.symm j).2))
    (capRoom : oneCopy ≤ b.header.cap)
    (origin : b.header.orig = 3*oneCopy+incoming (W.seedGrouped pos) (ord (finProdFinEquiv.symm j).2))
    (endAddr : b.header.boxBase+(b.header.orig+b.header.cap)<2^hw) :
    b.SiteRoom layout hw (seedDescriptionWidth n r axes d (factor*logWidth r n) body) := by
  let c := ord (finProdFinEquiv.symm j).2
  let start := 3*oneCopy+incoming (W.seedGrouped pos) c
  let ps := W.seedPositions pos code sites edges ports c
  have length : ps.length ≤ oneCopy := W.seedPositions_length pos code sites edges ports c
  have marked : b.positions.length ≤ b.header.cap := sidecar ▸ length.trans capRoom
  refine ⟨?_,?_,?_,marked,?_,?_⟩
  · rw [bodyEq,bodyWidth]
    exact W.seedBody_room pos code sites edges ports channels groups c
  · rw [fieldWidth,bodyWidth,sidecar]
    exact sidecar_room _ _ ps length
  · rw [fieldWidth,sidecar]
    exact W.seedPositions_fit pos code sites edges ports c hr hg hf small bounded
  · omega
  · intro i hi
    have hj : i < ps.length := by
      simpa only [sidecar] using hi
    have rel : (ps[i]).stagedReportRel=start+i :=
      (W.sidecarEquiv_fields pos code sites edges ports c start ⟨i,hj⟩).2.2
    have val : b.relative i=start+i := by
      unfold ReportBundle.relative
      rw [sidecar]
      change ((ps[i]?).map TallySidecar.Position.stagedReportRel).getD 0 = _
      rw [List.getElem?_eq_getElem hj]
      exact rel
    rw [val,← show b.header.orig = start from origin]
    omega

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNativeReportMarkBounds.lean
section

/-! # Actual parameter and exponent indices on every original report sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)


/-- Genuine original sidecars name finite exponent places. A place fits in the
bit *index* of a machine word, as required for the dynamic decoder shift. -/
theorem seedReport_marks {w : ℕ} (c : Fin axes → Deck (d+2))
    (hr : 0<r) (word : logWidth r n ≤ w) (label : ∀ s, code s<2^w) :
    ∀ p∈W.seedPositions pos code sites edges ports c, p.parameter<2^w ∧ p.place<w := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  let start := 3*seedSiteCapacity n r axes d+Inherited.incoming (W.seedGrouped pos) c
  let j := W.sidecarEquiv pos code sites edges ports c start i
  obtain ⟨param,place,_⟩ := W.sidecarEquiv_fields pos code sites edges ports c start i
  have room : r*(2*len.val+1)+1 ≤ 2*n*r := by
    have slots : 2*len.val+2 ≤ 2*n := by have := len.isLt; omega
    nlinarith [Nat.mul_le_mul_left r slots]
  have limited : Nat.clog 2 (r*(2*len.val+1)+1) ≤ logWidth r n := by
    rw [public_logWidth]
    exact Nat.clog_mono_right _ room
  exact ⟨param.symm ▸ label j.val.1,place.symm ▸ j.val.2.isLt.trans_le (limited.trans word)⟩

end Packing.DeckGrid.WiredWitness

namespace DiagonalTallyCellReports.ReportDirectory

/-- The native filtering and stable grouping preserve the concrete bounds on
all parameter names and shift amounts, including empty source and cell rows. -/
theorem sourceCells_marks {J C w : ℕ} (l : ReportLayout) (home : Fin J → Fin C) (payload : Fin J → ReportBundle)
    (team : ℕ) (owner bank supplied wire : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (fields : ∀ j, ∀ p∈(payload j).positions, p.parameter<2^w ∧ p.place<w) :
    ∀ c∈sourceCells l home payload team owner bank supplied wire digits,
    ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w := by
  intro c hc b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  change b ∈ (Packing.BundleDirectory.sourceRows home i).map payload at hb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact fields j

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTableBoundSites.lean
section

/-! # A fixed table bound across actual paid rounds and final merged cell directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Only the finitely many site types of the fixed paid identity enter this bound.
The constant eight includes the original degree-three gates and all staged unary rows. -/
noncomputable def tableLimit : ℕ := max 8 (Finset.univ.sup fun a : Fin e.count =>
  Finset.univ.sup fun v : (e.net a).Site => max (PaidBox.arity e a v) (2^PaidBox.arity e a v))

omit [NeZero D] in
/-- Every paid box stores exactly one copy of its fixed table, independently of its
repetition count, numeric position IDs and later cell placement. -/
theorem paid_tableBound (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidBox.tableFactor e position a v).TableBound (tableLimit e) := by
  apply factor_mono (CellBox.factor_tableBound (e.net a) (PaidBox.ids e position a) v (PaidBox.laneOrder (e.net a) v) Fin.val)
  apply le_trans _ (le_max_right ..)
  exact (Finset.le_sup (s := Finset.univ) (f := fun z : (e.net a).Site => max (PaidBox.arity e a z) (2^PaidBox.arity e a z)) (Finset.mem_univ v)).trans
    (Finset.le_sup (s := Finset.univ) (f := fun b : Fin e.count => Finset.univ.sup fun z : (e.net b).Site =>
      max (PaidBox.arity e b z) (2^PaidBox.arity e b z)) (Finset.mem_univ a))

omit [NeZero D] in
/-- The same fixed template bound covers the initial routed grid. -/
theorem Site.TableBound.of_eight {s : Site} (h : s.TableBound 8) : s.TableBound (tableLimit e) :=
  fun fs hs f hf => factor_mono (h fs hs f hf) (le_max_left ..)

variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- One real shortening step transports all prior tables and inserts only the fixed
paid boxes. Origin and terminal histogram, shuffle and hook data are public records. -/
theorem roundSites_tableBound (prior : ∀ v, (old v).TableBound (tableLimit e)) (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).TableBound (tableLimit e) := by
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact prior v
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.TableBound _
    simp
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.TableBound _
    simp
  · change ∀ fs ∈ [[PaidBox.tableFactor e position i v]], ∀ f ∈ fs, f.TableBound _
    simpa only [List.forall_mem_singleton] using paid_tableBound e position i v

end Packing.Inherited

namespace Packing.Inherited

open Crossing CellSparse
open scoped Classical

/-- The final stable per-cell merge preserves the table dimensions of all resident
sites. The actual relocated sparse records and report links do not alter the boxes. -/
theorem sortedDirectory_tableBound {D ns ne np M : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (owner : Fin ns → ℕ) (state : N.Site → Site) (c : ℕ) (reports : List (List ℕ))
    (localBounds : ∀ v, (state v).TableBound M) :
    ∀ fs ∈ (FinalCell.directory owner N cell siteID edgeID portID state c reports).boxes, ∀ f ∈ fs, f.TableBound M := by
  intro fs h
  change fs ∈ (FinalCell.sites siteID owner c).flatMap (fun v => (state v).boxes) at h
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp h
  exact localBounds v fs hv

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomBoxScalars.lean
section

/-! # Frozen public scalar fields at the original repeated grid

The public reference carries its real stride even for zero copies. Each
equality carries the full original word width even when its repeated word is
empty. Inclusive ends, together with the copy capacity, bound these fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical
open private rowEnd wideEnd from OAI.Computability.BorderVNP.PackedBottomScalarWiring

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s₀" => bornWith N edges ports v copies capFine stride box

/-- Every native frozen integer is controlled by the total bank size, the
one-copy stride, the number of copies and the fixed box opcode tag. -/
theorem bornWith_scalarBound (fits : capFine+incoming N v ≤ stride) :
    (s₀).ScalarBound (max 2 (max copies (max stride (s₀).size))) := by
  intro a ha
  obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
  simp only [Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.singleton_append,List.mem_cons] at hr
  change a.2 ≤ max 2 (max copies (max stride (copies*stride+incoming (wide N copies) v)))
  rcases hr with rfl | hr
  · change a ∈ [(.plain,2),(.boxID,0),(.bitAddress,0),(.plain,copies),(.plain,stride)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    have he := rowEnd N edges ports v z
    have hw := wideEnd N edges ports v copies z
    change a ∈ [(.plain,1),(.plain,copies),(.plain,rowWidth N v z),
      (.bitAddress,capFine+oneStart N edges ports v z),(.plain,stride),(.plain,1),
      (.bitAddress,copies*stride+wideStart N edges ports v copies z),(.plain,rowWidth N v z),(.plain,1)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenBottomSeed.lean
section

/-! # The actual public frozen directory at the routed seed

The repeated box and its public incidence ties have the same static integers
for every hidden route choice and one-copy factor list. Their site and wire
names come solely from the finite directed deck grid. A loop contributes a
single incident cable row, and each tile has one attached grouped port.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Seed

open Crossing Cover DeckGrid CellSparse BottomRepeat BottomReports InheritedBank Diagonal.ExternalSew
open scoped Classical
variable {D q depth : ℕ} (n r : ℕ)
local notation "V₀" => Fin q → Deck (depth+2)
local notation "T₀" => GridHosts.tileCount q depth
/-- The same equality used to enumerate the deck-grid incidence subtypes. -/
noncomputable local instance publicDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
variable (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
variable (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The public padded Cayley grid with its unique grouped port on each tile.
Its definition does not take a verifier witness or a stored private table. -/
noncomputable abbrev layout : Network D (Fin T₀) (fun _ => GridHosts.inputBlockWidth r n q depth) where
  Site := V₀
  Edge := V₀ × Direction q
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Prod.fst
  dst e := e.1 * step q (depth+2) e.2
  width _ := seedChannelWidth n r q depth
  attach := order
  position v := (position v).val
  in_ball v := (position v).property

variable {qe qa : ℕ} (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies : ℕ)
local notation "G₀" => layout n r order position
local notation "S₀" => seedSiteCapacity n r q depth
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))

/-- True one-copy work stride of the public tile, including both padding areas. -/
noncomputable def stride (c : V₀) := bottomStride (3*S₀+incoming G₀ c) S₀

/-- The actual public birth directory, containing one five-field reference
and all nine-field ties in the evaluator's order. -/
noncomputable def rows (c : V₀) : List Record :=
  .box 0 0 copies (stride n r order position c) :: ties G₀ channels groups c copies (3*S₀) (stride n r order position c)

private theorem attached_card (c : V₀) : Fintype.card (Attached G₀ c) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨order.symm c,order.apply_symm_apply _⟩,fun j => Subtype.ext
    (order.injective (j.property.trans (order.apply_symm_apply c).symm))⟩

/-- Exactly one record for the box, one for the grouped port, and one per
distinct incident directed channel. -/
theorem rows_length (c : V₀) :
    (rows n r order position channels groups copies c).length = 2+Fintype.card (Incident G₀ c) := by
  have ha := attached_card n r order position c
  simp only [rows,List.length_cons,ties_length,Row,Fintype.card_sum,ha]
  omega

/-- At most two incident records per direction; coincident endpoints share
one row of the real grid. -/
theorem rows_length_le (c : V₀) :
    (rows n r order position channels groups copies c).length ≤ 2+2*Fintype.card (Direction q) := by
  rw [rows_length]
  exact Nat.add_le_add_left (GridPadding.cayley_ends (step q (depth+2)) c) 2

/-- Exact scalar field count of an arbitrary stored birth row, including its opcode. -/
theorem row_fields (c : V₀) (u : Record) (hu : u ∈ rows n r order position channels groups copies c) :
    (marked u).length = 5 ∨ (marked u).length = 9 := by
  rcases List.mem_cons.mp hu with rfl | h
  · exact Or.inl rfl
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact Or.inr rfl

/-- Repetition scales the entire canonical incoming slab by the number of
copies, including local loops and zero-width inputs. -/
theorem incoming_wide (c : V₀) : incoming (wide G₀ copies) c = copies*incoming G₀ c := by
  rw [incoming_eq_widths,incoming_eq_widths,Nat.mul_add]
  unfold incidentWidth portWidth
  rw [Finset.mul_sum,Finset.mul_sum]

/-- The public stride fits the same cap paid by the real private site. -/
theorem stride_le (c : V₀) : stride n r order position c ≤ K₀ := by
  have ha := attached_card n r order position c
  have hi : Fintype.card (Incident G₀ c) ≤ 2*Fintype.card (Direction q) := GridPadding.cayley_ends _ c
  have inc : incoming G₀ c = Fintype.card (Incident G₀ c)*seedChannelWidth n r q depth+
      GridHosts.inputBlockWidth r n q depth := by
    rw [incoming_eq_widths]
    change (∑ _ : Incident G₀ c, seedChannelWidth n r q depth) +
      (∑ _ : Attached G₀ c,GridHosts.inputBlockWidth r n q depth) = _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ha,one_mul]
  have he := Nat.mul_le_mul_right (seedChannelWidth n r q depth) hi
  unfold stride bottomStride seedBoxCapacity
  rw [inc]
  omega

/-- Uniform largest stored scalar. It covers the single-copy stride and copy
multiplicity even when the expanded area of an empty bundle is zero. -/
noncomputable def scalarCap (n r q depth copies : ℕ) :=
  let K := seedBoxCapacity n r q depth (Fintype.card (Direction q))
  max 2 (max copies (max K (2*copies*K)))

/-- Every scalar actually present in this site's public frozen tape fits the
published uniform bound, including all bases of empty incidence rows. -/
theorem scalar_le (c : V₀) (u : Record) (hu : u ∈ rows n r order position channels groups copies c)
    (z : Kind × ℕ) (hz : z ∈ marked u) : z.2 ≤ scalarCap n r q depth copies := by
  let d := stride n r order position c
  let s := bornWith G₀ channels groups c copies (3*S₀) d []
  have h := bornWith_scalarBound G₀ channels groups c copies (3*S₀) d [] (Nat.le_add_right _ _)
  have hm : z ∈ s.markedWords := List.mem_flatMap.mpr ⟨u,by simpa [s,bornWith,Site.rows,rows,d] using hu,hz⟩
  have bound := h z hm
  change z.2 ≤ max 2 (max copies (max d (copies*d+incoming (wide G₀ copies) c))) at bound
  have hd := stride_le n r order position c
  have hinc : incoming G₀ c ≤ d := by unfold d stride bottomStride; omega
  rw [incoming_wide] at bound
  have h1 := Nat.mul_le_mul_left copies hd
  have h2 := Nat.mul_le_mul_left copies (hinc.trans hd)
  change z.2 ≤ max 2 (max copies (max K₀ (2*copies*K₀)))
  rw [Nat.mul_assoc]
  change d ≤ K₀ at hd
  change copies*d ≤ copies*K₀ at h1
  omega

local notation "rs₀" => rows n r order position channels groups copies
local notation "C₀" => scalarCap n r q depth copies

/-- A wider common production word can be used by the complete history frame. -/
theorem fits_of_width {width : ℕ} (room : C₀ < 2^width) : Bottom.Fits rs₀ width :=
  fun c u hu z hz => (scalar_le n r order position channels groups copies c u hu z hz).trans_lt room

/-- The binary size of the uniform scalar cap is a sufficient actual producer width. -/
theorem fits : Bottom.Fits rs₀ (C₀).size :=
  fits_of_width n r order position channels groups copies (Nat.lt_size_self _)

/-- Total number of real frozen birth records across the grid, including any
explicit disabled reservations supplied by the caller. -/
theorem row_slots (holes : ℕ) : Fintype.card (Bottom.Row rs₀ holes) ≤
    T₀*(2+2*Fintype.card (Direction q))+holes := by
  rw [Bottom.card_rows]
  apply Nat.add_le_add_right
  apply (Finset.sum_le_sum (fun c _ => rows_length_le n r order position channels groups copies c)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

/-- The frozen scalar-bit directory stores at most nine words per real row.
Disabled reservations contribute no payload bits, for any width. -/
theorem payload_slots (holes width : ℕ) : Fintype.card (Bottom.Payload rs₀ holes width) ≤
    T₀*(2+2*Fintype.card (Direction q))*9*width := by
  rw [Bottom.card_payload]
  apply Nat.mul_le_mul_right
  rw [Fintype.sum_sum_type]
  simp only [Bottom.fields, List.length_nil,Finset.sum_const_zero,Nat.add_zero]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun (a : Σ c, Fin (rs₀ c).length) _ => show (marked (rs₀ a.1)[a.2.val]).length ≤ 9 from by
      have h := row_fields n r order position channels groups copies a.1 _ (List.getElem_mem a.2.isLt)
      omega)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hh
  apply hh.trans
  apply Nat.mul_le_mul_right
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simpa only [Bottom.card_rows,Nat.add_zero] using row_slots n r order position channels groups copies 0

/-- All emitted output pins of the real leaf frame, counting every live bit,
owner field, disabled slot, and immutable scalar bit. -/
theorem pin_count (holes width ownerWidth : ℕ) :
    Fintype.card (Pins (Bottom.Row rs₀ holes) (Bottom.Payload rs₀ holes width) ownerWidth) ≤
      (T₀*(2+2*Fintype.card (Direction q))+holes)*(1+ownerWidth)+
        T₀*(2+2*Fintype.card (Direction q))*9*width := by
  have eq : Fintype.card (Pins (Bottom.Row rs₀ holes) (Bottom.Payload rs₀ holes width) ownerWidth) =
      Fintype.card (Bottom.Row rs₀ holes)*(1+ownerWidth)+Fintype.card (Bottom.Payload rs₀ holes width) := by
    simp only [Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin]
  rw [eq]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (row_slots n r order position channels groups copies holes))
    (payload_slots n r order position channels groups copies holes width)

/-- Two shared constant gates suffice to produce all owners, active bits and
frozen scalar bits for the published bottom grid. -/
theorem frame_size {σ : Type*} [Fintype σ] (holes width : ℕ) {d : ℕ} (id : V₀ ↪ Fin (2^d)) :
    (Bottom.frame (σ := σ) rs₀ holes width id).size ≤ 2 := Bottom.frame_size ..

end Packing.Inherited.FrozenTape.Seed

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover GridPlacement BottomReports BottomGridBank Inherited Inherited.FrozenTape
open Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire TeamContraction VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies : ℕ)

local notation "site₀" => fun c => W.seedBorn position code sites edges ports channels groups c copies
local notation "rs₀" => Seed.rows n r order position channels groups copies
local notation "w₀" => Nat.size (Seed.scalarCap n r q depth copies)

/-- The native site's public history consists exactly of the static deck-grid
rows, with no dependence on its opaque one-copy description. -/
theorem seedBorn_frozen_rows (c : Fin q → Deck (depth+2)) :
    ((site₀) c).rows = rs₀ c := by
  simp only [seedBorn,born,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append]
  rfl

/-- The bottom leaf frame fits directly into a caller's wider common word
format and satisfies the complete frozen-directory image on that format. -/
theorem seedBorn_frozen_image_at_width {σ : Type*} [Fintype σ] {ownerWidth width : ℕ}
    (id : (Fin q → Deck (depth+2)) ↪ Fin (2^ownerWidth)) (holes : ℕ) (x : σ → Bool)
    (room : Seed.scalarCap n r q depth copies < 2^width) :
    (Bottom.schema rs₀ holes width).Image ((Bottom.frame rs₀ holes width id).eval x)
      (id.trans Fin.valEmbedding) (site₀) :=
  Bottom.image rs₀ holes width id (Seed.fits_of_width n r order position channels groups copies room)
    x (site₀) (W.seedBorn_frozen_rows position code sites edges ports channels groups copies)

/-- The shared Boolean constant frame emits the actual marked field words
and site owners of every physical bottom birth. -/
theorem seedBorn_frozen_image {σ : Type*} [Fintype σ] {ownerWidth : ℕ}
    (id : (Fin q → Deck (depth+2)) ↪ Fin (2^ownerWidth)) (holes : ℕ) (x : σ → Bool) :
    (Bottom.schema rs₀ holes w₀).Image ((Bottom.frame rs₀ holes w₀ id).eval x)
      (id.trans Fin.valEmbedding) (site₀) :=
  W.seedBorn_frozen_image_at_width position code sites edges ports channels groups copies id holes x
    (Nat.lt_size_self _)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFieldBoundGrid.lean
section

/-! # Relative fields and global IDs of actual routed bottom-grid private boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- All private key addresses and sizes are local; global identifiers of paid
gadget rows use their separate binary bound. -/
def Site.SplitFields (s : Site) (V U : ℕ) : Prop :=
  ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound U

/-- Retaining earlier stages transports their complete relative fields and global IDs. -/
theorem Site.SplitFields.retain {s : Site} {V U : ℕ} (h : s.SplitFields V U) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).SplitFields V U := h

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

private def unstaged (V U : ℕ) (f : Factor) : Prop :=
  match f with
  | .unary wire _ => wire ≤ V
  | f => f.FieldBound V ∧ f.IDBound U

private theorem compareFields {a b V U : ℕ} (four : 4 ≤ V) (ha : a ≤ V) (hb : b ≤ V) :
    (compareUse a b).FieldBound V ∧ (compareUse a b).IDBound U := by
  simp [compareUse,Factor.IDBound,Factor.FieldBound,Factor.TableBound,ha,hb]
  omega

private theorem zeroFields {a V U : ℕ} (two : 2 ≤ V) (ha : a ≤ V) :
    (GridPadding.zeroFactor a).FieldBound V ∧ (GridPadding.zeroFactor a).IDBound U := by
  simp [GridPadding.zeroFactor,Factor.IDBound,Factor.FieldBound,Factor.TableBound,ha]
  omega

private theorem stageFields (rows : List Factor) (next V U : ℕ) (four : 4 ≤ V)
    (room : next+count rows ≤ V) (fields : ∀ f ∈ rows, unstaged V U f) :
    ∀ f ∈ stage next rows, f.FieldBound V ∧ f.IDBound U := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,ht⟩ := List.forall_mem_cons.mp fields
    cases f with
    | unary wire report =>
      change next+(count fs+1) ≤ V at room
      simp only [stage,List.forall_mem_cons]
      exact ⟨compareFields four hf (by omega),ih _ (by omega) ht⟩
    | truth | sign | gadget =>
      simp only [stage,List.forall_mem_cons]
      exact ⟨hf,ih _ room ht⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules

/-- Only the true one-copy slab and its optional staged use bits enter the numeric
private bound, even for a zero copy count. A source unary's original reported
address is replaced by a local two-input equality. Bottom cells have no gadget IDs. -/
theorem born_splitFields (copies capFine capReport V U : ℕ) (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    (eight : 8 ≤ V) (fine : GridBoxes.stride N cell v ≤ capFine)
    (report : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (extent : capFine+incoming G v+capReport ≤ V) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).SplitFields V U := by
  change ∀ boxes ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    ∀ f ∈ boxes, Factor.FieldBound f V ∧ Factor.IDBound f U
  rw [List.forall_mem_singleton]
  simp only [stored,wiring,List.forall_mem_append]
  have countCap : count fs ≤ capReport := (count_le_length fs).trans (by
    simpa only [GridBoxes.factors,List.length_map,GridBoxes.siteList_length] using report)
  refine ⟨⟨stageFields _ _ _ _ (by omega) (by omega) ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases hr : rules u with
    | unary wire port =>
      change (GridBoxes.lane N cell v edgeID portID u wire).val ≤ V
      exact (GridBoxes.lane N cell v edgeID portID u wire).isLt.le.trans (by omega)
    | truth tab =>
      have pass := GridBoxes.rule_factorFields N cell v edgeID portID u (Fintype.equivFin _) (degree u.val)
        eight (show GridBoxes.stride N cell v ≤ V by omega) (.truth tab) trivial
      exact Packet.factorFields_iff _ _ |>.mp pass
  · intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    apply compareFields (by omega)
    · have hj := j.isLt; unfold GridBoxes.stride at fine; omega
    · have hj := (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v j).isLt
      omega
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    have := List.mem_range.mp hj
    exact zeroFields (by omega) (by omega)
  · intro f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    apply zeroFields (by omega)
    unfold channelAddress
    have h := (sourceOrder G channelID groupID v (.inl ⟨j.1,j.2⟩)).isLt
    omega
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    have := List.mem_range.mp hj
    exact zeroFields (by omega) (by omega)

/-- The public scalar words of the true routed bottom birth obey the verified
repeat-box bound at their actual copy count, one-copy stride and full site size. -/
theorem born_scalarBound (copies capFine capReport : ℕ) :
    let stride := bottomStride (capFine+incoming G v) capReport
    let s := born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport
    s.ScalarBound (max 2 (max copies (max stride s.size))) := by
  intro stride s
  exact BottomRepeat.bornWith_scalarBound G channelID groupID v copies capFine stride
    (stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport)
    (Nat.le_add_right ..)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomSelectedReports.lean
section

/-! # Forced use choices before the external use links are added

The private one-copy staging compares each original selected wire with its
private report lane. Consequently the staged uses already have one value for
a fixed fine assignment. This local fact is independent of later placement
or the addresses chosen for external tally operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- The original relative wire selected by each listed weighted source. -/
def selectedWires : List Factor → List ℕ
  | [] => []
  | .unary wire _ :: fs => wire :: selectedWires fs
  | _ :: fs => selectedWires fs

/-- Every actual source contributes exactly one selected wire address. -/
@[simp] theorem selectedWires_length (fs : List Factor) : (selectedWires fs).length = count fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [selectedWires,count,ih]

/-- All original factors other than the weighted report comparisons succeed. -/
def ordinaryReads (bank : ℕ → Bool) (off copy : ℕ) : List Factor → Prop
  | [] => True
  | .unary _ _ :: fs => ordinaryReads bank off copy fs
  | f :: fs => (f.observe bank off copy).isSome = true ∧ ordinaryReads bank off copy fs

/-- The original-box pass fixes every private staged use to the corresponding
selected fine wire. Each unmarked factor retains its own pass condition. -/
theorem stage_pass (bank : ℕ → Bool) (off copy next : ℕ) (fs : List Factor) :
    (∀ f ∈ stage next fs, (f.observe bank off copy).isSome = true) ↔
      ordinaryReads bank off copy fs ∧ ∀ t : Fin (count fs),
        bank (off+next+t.val) = bank (off+(selectedWires fs)[t.val]'(by simp)) := by
  induction fs generalizing next with
  | nil => simp [stage,ordinaryReads,count]
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp only [stage,List.forall_mem_cons,ordinaryReads,count,selectedWires,ih,and_assoc]
    | unary wire tag =>
      simp only [stage,List.forall_mem_cons,compareUse_observe,ih,ordinaryReads,count,selectedWires]
      constructor
      · rintro ⟨h,ho,ht⟩
        refine ⟨ho,?_⟩
        intro t
        refine Fin.cases ?_ (fun j => ?_) t
        · by_cases he : bank (off+wire) = bank (off+next)
          · simpa using he.symm
          · simp [he] at h
        · simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht j
      · rintro ⟨ho,ht⟩
        have h := ht 0
        simp only [Fin.val_zero,List.getElem_cons_zero,Nat.add_zero] at h
        refine ⟨by simp [h],ho,?_⟩
        intro j
        simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht j.succ

private theorem selected_mem (fs : List Factor) (w : ℕ) (h : w ∈ selectedWires fs) :
    ∃ p, Factor.unary w p ∈ fs := by
  induction fs with
  | nil => simp [selectedWires] at h
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget =>
      obtain ⟨p,hp⟩ := ih h
      exact ⟨p,List.mem_cons_of_mem _ hp⟩
    | unary wire tag =>
      rcases List.mem_cons.mp h with e | h
      · exact ⟨tag,e ▸ List.mem_cons_self⟩
      · obtain ⟨p,hp⟩ := ih h
        exact ⟨p,List.mem_cons_of_mem _ hp⟩

/-- The actual selected one-copy wire for the sidecar's named source rank. -/
noncomputable def selectedWire {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (v : C) {ns ne np : ℕ} (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne)
    (ports : P ↪ Fin np) (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
    (i : Fin (count (factors N cell v sites edges ports rules))) : Fin (GridBoxes.stride N cell v) := by
  let fs := factors N cell v sites edges ports rules
  let j : Fin (selectedWires fs).length := ⟨i,by simpa only [selectedWires_length] using i.isLt⟩
  refine ⟨(selectedWires fs)[j.val],?_⟩
  obtain ⟨p,hp⟩ := selected_mem fs _ (List.getElem_mem j.isLt)
  obtain ⟨u,_,hu⟩ := List.mem_map.mp hp
  cases hr : rules u with
  | truth t => simp only [hr,ruleFactor,reduceCtorEq] at hu
  | unary l a =>
    simp only [hr,ruleFactor,Factor.unary.injEq] at hu
    exact hu.1 ▸ (lane N cell v edges ports u l).isLt

private def ordinary (f : Factor) (bank : ℕ → Bool) (off copy : ℕ) : Prop :=
  match f with
  | .unary _ _ => True
  | _ => (f.observe bank off copy).isSome = true

private theorem ordinary_iff (fs : List Factor) (bank : ℕ → Bool) (off copy : ℕ) :
    ordinaryReads bank off copy fs ↔ ∀ f ∈ fs, ordinary f bank off copy := by
  induction fs with
  | nil => simp [ordinaryReads]
  | cons f fs ih => cases f <;> simp [ordinaryReads,ordinary,ih]

/-- For genuine fine-site boxes the ordinary part consists of the source paper's
Boolean gate checks. Weighted vertices impose only the selected-use comparison. -/
theorem ordinary_grid {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {ne np ns : ℕ} (sites : N.Site ↪ Fin ns)
    (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np) (rules : ∀ w : {u : N.Site // cell u = c}, Rule N w.val)
    (bank : ℕ → Bool) (off copy : ℕ) :
    ordinaryReads bank off copy (factors N cell c sites edges ports rules) ↔
      ∀ w, (rules w).base (fun l => bank (off+(lane N cell c edges ports w l).val)) = true := by
  rw [ordinary_iff]
  simp only [factors,List.forall_mem_map,mem_siteList,forall_true_left]
  apply forall_congr'
  intro w
  cases h : rules w with
  | truth t =>
    change ((ruleFactor N cell c edges ports w (Fintype.equivFin _) (.truth t)).observe bank off copy).isSome = true ↔ _
    rw [observe_rule,accepts_passes]
    cases ht : t (fun l => bank (off+(lane N cell c edges ports w l).val)) <;> simp [Rule.base,Rule.passes,ht]
  | unary => simp [ruleFactor,ordinary,Rule.base]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end
