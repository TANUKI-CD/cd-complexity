-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedFieldBoundSites
import OAI.Computability.BorderVNP.PackedCompleteBoundary
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.PackedSubdivisionCompilerRows
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.CoverFrameProducts
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
import OAI.Computability.BorderVNP.PackedNativeDemandRows

-- OAI/Computability/BorderVNP/PackedSignedSeedDecay.lean
section

/-! # Decay of the actual signed verifier grid at the selected batch length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing PhysicalEpochs DeckGrid GridPlacement
open Diagonal.ExternalSew TeamContraction PreparedBins TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n d : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order pos copies

/-- The signed seed's active directions are precisely the channels between distinct cells. -/
theorem seed_exactCrossings (table : (N).Tables K) : (seedRoutes S G d order pos copies table).ExactCrossings := by
  intro c
  rw [seed_origin,seed_origin]
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  constructor
  · intro h eq
    exact (of_decide_eq_true h) (coord.injective eq)
  · intro h
    exact decide_eq_true fun eq => h (congrArg coord eq)

/-- Initial potential per verifier copy, computed on the signed seed's own stored route. -/
theorem seed_initialPotential {τ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hc : 0 < copies) (hτ : 0 ≤ τ)
    (site : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*(n:ℝ)^(9/10:ℝ))
    (parse : (batchVolume n r:ℝ) ≤ volume τ r n) (table : (N).Tables K) :
    (seedRoutes S G d order pos copies table).potential S.weight / copies ≤
      ((1+2*S.weight)*Fintype.card (Direction axes)*(96*(4*axes+1)+1):ℝ) *
        volume τ r n*(logWidth r n:ℝ)^3 := by
  let V := CoverScale.sites (Cube D) (d+1)
  let H := seedChannelWidth n r axes d
  let J := Fintype.card (Direction axes)
  have h := (seedGeometry G d order pos copies).potential_le_of_reduction (factorEnum D).symm table
    (seedRoutes S G d order pos copies table) (seed_origin S G d order pos copies table) S.weight_pos.le
    (W := copies*H) (fun _ => le_rfl)
  have vq : CoverScale.sites (Fin axes) (d+1) = V := by
    simp only [V,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have site' : (CoverScale.sites (Fin axes) (d+1):ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by rw [vq]; exact site
  have raw := grid_width_budget (q := axes) (Fin axes) hn hr hτ site' parse
  have width : (V:ℝ)*H ≤ (96*(4*axes+1)+1:ℝ)*volume τ r n*(logWidth r n:ℝ)^3 := by
    rw [← vq]
    simpa only [H,seedChannelWidth,GridHosts.tileCount,CoverScale.sites,GridPlacement.cableWidth,← Nat.card_eq_fintype_card] using raw
  apply (div_le_iff₀ (by exact_mod_cast hc : 0 < (copies:ℝ))).mpr
  apply h.trans
  rw [Nat.cast_mul]
  have hw : 0 ≤ 1+2*S.weight := by linarith [S.weight_pos]
  have total := mul_le_mul_of_nonneg_left width (mul_nonneg (mul_nonneg hw (Nat.cast_nonneg J)) (Nat.cast_nonneg copies))
  change (1+2*S.weight)*V*J*(copies*H) ≤ ((1+2*S.weight)*J*_) * _ * _ * copies
  linarith only [total]

private theorem log_cube_le {τ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (parse : (batchVolume n r:ℝ) ≤ volume τ r n) : (logWidth r n:ℝ)^3 ≤ (n:ℝ)^(τ/20) := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have rpos : 0 < (r:ℝ) := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ (mul_pos rpos npos)
  calc
    (r:ℝ)*n*(logWidth r n:ℝ)^3 ≤ (batchVolume n r:ℝ) := by
      have budget : r*n*logWidth r n^3 ≤ batchVolume n r := by
        rw [PublicCapacity.public_logWidth]
        unfold batchVolume
        rw [Nat.mul_comm r n]
        exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
      exact_mod_cast budget
    _ ≤ (r:ℝ)*n*(n:ℝ)^(τ/20) := by simpa only [volume,Real.rpow_add npos,Real.rpow_one,mul_assoc] using parse

/-- The original parse-volume fit already controls the cubic logarithm from the grid routing.
Thus every batch with that fit shares the signed width threshold, including a previously chosen
stretched sequence of batches. -/
theorem eventually_seed_decay {τ : ℝ} (hτ : 0 < τ) (small : τ < 1/2) (A B δ : ℝ)
    (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (batchVolume n r:ℝ) ≤ volume τ r n →
      A*volume τ r n*(logWidth r n:ℝ)^3 / 2^epochs τ n + 2*B*r*(n:ℝ)^(9/10:ℝ) ≤
        δ*exterior (τ/5) r n := by
  have hex : 0 < 1-τ/5 := by linarith
  have part := eventually_le_rounded_width (show (1+τ/20+τ/20)+(-τ) < 1-τ/5 by linarith)
    hex (show 0 < δ/2 by positivity) (2*A)
  have sites := eventually_le_rounded_width (show 9/10 < 1-τ/5 by linarith)
    hex (show 0 < δ/2 by positivity) (2*B)
  filter_upwards [part,sites,eventually_ge_atTop 1] with n first second hn
  intro r hr parse
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have charged : A*volume τ r n*(logWidth r n:ℝ)^3 / 2^epochs τ n ≤ (r:ℝ)*(δ/2*width n (1-τ/5)) := by
    calc
      _ = (A*volume τ r n*(logWidth r n:ℝ)^3)*(1/2^epochs τ n) := by ring
      _ ≤ (A*((r:ℝ)*(n:ℝ)^(1+τ/20))*(n:ℝ)^(τ/20))*(2*(n:ℝ)^(-τ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (log_cube_le hn hr parse) (by unfold volume; positivity))
          (VPVNP.Compression.inv_two_pow_blockCount τ hn) (by positivity) (by positivity)
      _ = (r:ℝ)*((2*A)*(n:ℝ)^((1+τ/20+τ/20)+(-τ))) := by
        rw [Real.rpow_add npos (1+τ/20+τ/20) (-τ),Real.rpow_add npos (1+τ/20) (τ/20)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left first (Nat.cast_nonneg _)
  have rest := mul_le_mul_of_nonneg_left second (Nat.cast_nonneg r : 0 ≤ (r:ℝ))
  simp only [exterior,Nat.cast_mul]
  linarith only [charged,rest]

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedParseTapes.lean
section

/-! # Actual padded original tapes on any batch meeting the parse volume

The private description bound follows directly from the given one-copy
verifier volume and the rounded initial cover. Thus it applies on a joint
schedule whose processor count has already been selected.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
open private seedTape_le from OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
open private box_bounds from OAI.Computability.BorderVNP.PackedBottomSelectedReports
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary (log_cube_le)

/-- Pay both the routed channel and its complete fixed-width private tape
on the real cover at every batch with the stated verifier-volume bound. -/
theorem eventually_seed_stored_of_parse {τ : ℝ} (ht : 0 < τ) (hs : τ < 1/100)
    (q degree head : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ (r d : ℕ), 1 ≤ r →
      (GridHosts.tileCount q d:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) →
      (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q d →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d degree
      let dB := seedDescriptionWidth n r q d (head*logWidth r n) (BottomGridBank.bodyBudget cap)
      cap ≤ n ∧ (1+H+dB:ℝ) ≤ (n:ℝ)^(1/10+τ/5) := by
  let A : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := max head (4*(1+19*(11+2*degree)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have capRoom := eventually_rpow_gap (by linarith : 1/10+τ/10 < 1) ((11+2*degree:ℝ)*A)
  have pay := eventually_rpow_gap (by linarith : 1/10+τ/10+τ/20 < 1/10+τ/5) ((1+9*B:ℝ)*(A+1))
  filter_upwards [capRoom,pay,eventually_ge_atTop 8] with n hc hp hn
  intro r d hr small large parse H cap dB
  have hn1 : 1 ≤ n := by omega
  have realn : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have pos := zero_lt_one.trans_le realn
  let L := logWidth r n
  have hlog : (L:ℝ)^3 ≤ (n:ℝ)^(τ/20) := log_cube_le hn1 hr parse
  have hL : (L:ℝ) ≤ (n:ℝ)^(τ/20) := by
    have one : 1 ≤ L := by
      dsimp only [L]; rw [Shortening.PublicCapacity.public_logWidth]
      exact (show 1=Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
    have cmp : (L:ℝ) ≤ (L:ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast one : 1 ≤ (L:ℝ)) (by decide : 1 ≤ 3)
    exact cmp.trans hlog
  have hH : (H:ℝ) ≤ A*(n:ℝ)^(1/10+τ/10) := by
    have g := seedChannelWidth_le (q := q) hn1 hr ht.le small large parse
    calc
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(L:ℝ)^3 := g
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(τ/20) := by gcongr
      _ = _ := by rw [mul_assoc,←Real.rpow_add pos]; congr 2; ring
  have capN : cap ≤ n := by
    have capH : (cap:ℝ) ≤ (11+2*degree:ℝ)*H := by exact_mod_cast seedBoxCapacity_le n r q d degree
    have h := capH.trans (mul_le_mul_of_nonneg_left hH (by positivity))
    rw [Real.rpow_one] at hc
    have bound : (cap:ℝ) ≤ n := h.trans (by simpa only [mul_assoc] using hc)
    exact_mod_cast bound
  have body : BottomGridBank.bodyBudget cap ≤ B*(H+1)*L^1 := by
    rw [pow_one]
    exact (box_bounds hn hr capN).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have hhead : head*L ≤ B*L^1 := by rw [pow_one]; exact Nat.mul_le_mul_right _ (le_max_left ..)
  have tape : (dB:ℝ) ≤ 9*B*(H+1)*(L:ℝ) := by
    have h := seedTape_le n r q d (head*L) (BottomGridBank.bodyBudget cap) B L 1 hhead body
    rw [pow_one] at h
    exact_mod_cast h
  have h1 := Real.one_le_rpow realn (show 0 ≤ 1/10+τ/10 by linarith)
  have L1 := Real.one_le_rpow realn (show 0 ≤ τ/20 by linarith)
  have hplus : (H:ℝ)+1 ≤ (A+1)*(n:ℝ)^(1/10+τ/10) := by linarith only [hH,h1]
  have exactSum : 1+H+dB ≤ (1+9*B:ℝ)*((A+1)*(n:ℝ)^(1/10+τ/10))*(n:ℝ)^(τ/20) := by
    have t := tape.trans (mul_le_mul (mul_le_mul_of_nonneg_left hplus (by positivity)) hL (by positivity) (by positivity))
    have u := hplus.trans (le_mul_of_one_le_right (by positivity) L1)
    linarith only [t,u]
  refine ⟨capN,exactSum.trans ?_⟩
  calc
    _ = ((1+9*B:ℝ)*(A+1))*(n:ℝ)^(1/10+τ/10+τ/20) := by rw [Real.rpow_add pos (1/10+τ/10) (τ/20)]; ring
    _ ≤ _ := hp

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedParseCaps.lean
section

/-! # Sewn cell thresholds and original-tape capacity at the prescribed batch length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

set_option maxHeartbeats 1500000 in
/-- All original metadata and every chosen terminal charge fit at the same
batch as the prewired verifier, using its true cover bounds and input volume. -/
theorem eventually_seed_actual_caps_of_parse {α τ : ℝ} (ha : 0<α) (small : α<1/1000)
    (ht : 0<τ) (tiny : τ<α/100) {C : ℕ} (factorPos : 1≤C) (growth : τ*Real.logb 2 C ≤ 2*α)
    (q degree headerFactor : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ r depth : ℕ, 1≤r →
      let V := GridHosts.tileCount q depth
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q)<V →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let M := C^T*baseMass degree cap H b dB
      5*b*(C^T*seedPublicBase degree) ≤ TeamScales.width n (1/100) ∧ 7*M ≤ TeamScales.width n (1/5) ∧
        dB ≤ literal α n/2 ∧ ∀ fan, fan^T*V*dB ≤ teams α τ fan n*r*(literal α n/2) := by
  let β := 1/10+τ/5
  let A := seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  have sizes := eventually_seed_stored_of_parse ht (by linarith) q degree headerFactor
  have pub := eventually_le_rounded_width (show α+2*α < 1/100 by linarith) (by norm_num)
    (by norm_num : (0:ℝ)<1) (5*seedPublicBase degree:ℝ)
  have mass := eventually_le_rounded_width (show 2*α+α+β < 1/5 by dsimp [β]; linarith)
    (by norm_num) (by norm_num : (0:ℝ)<1) (7*A:ℝ)
  have lit : 0<1-α/3 := by linarith
  have single := eventually_le_rounded_width (show β<1-α/3 by dsimp [β]; linarith) lit
    (by norm_num : (0:ℝ)<1/2) 1
  have copies := eventually_le_rounded_width (show α/2<α by linarith) ha (by norm_num : (0:ℝ)<1) 1
  have half := eventually_le_rounded_width (show 9/10+β-α/2<1-α/3 by dsimp [β]; linarith) lit
    (by norm_num : (0:ℝ)<1/4) 1
  have two := eventually_le_rounded_width (show 0<1-α/3 by linarith) lit (by norm_num : (0:ℝ)<1) 2
  filter_upwards [sizes,pub,mass,single,copies,half,two,eventually_ge_atTop 1] with n nsize np nm ns nb nh nt hn
  intro r d hr V hv large parse H cap dB b T M
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hC : 1≤(C:ℝ) := by exact_mod_cast factorPos
  have hfactor : ((C^T:ℕ):ℝ) ≤ (n:ℝ)^(2*α) := by exact_mod_cast epoch_growth_le hC hn ht.le growth
  have hb : (b:ℝ)≤(n:ℝ)^α := Nat.floor_le (by positivity)
  have one : 0<b := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have store : 1+H+dB ≤ (n:ℝ)^β := (nsize r d hr hv large parse).2
  have tape : (dB:ℝ)≤(n:ℝ)^β := by linarith only [store,Nat.cast_nonneg (α:=ℝ) H]
  have raw := (baseMass_scale n r q d degree b dB one).2
  have data : (baseMass degree cap H b dB:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast raw
  have htwoR : (2:ℝ)≤literal α n := by simpa only [literal,Real.rpow_zero,mul_one,one_mul] using nt
  have htwo : 2≤literal α n := by exact_mod_cast htwoR
  have hhalf : (literal α n:ℝ)/4 ≤ ((literal α n/2:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num)).mpr
    exact_mod_cast (show literal α n ≤ literal α n/2*4 by omega)
  have factor' : (C:ℝ)^T ≤ (n:ℝ)^(2*α) := by exact_mod_cast hfactor
  refine ⟨?_,?_,?_,?_⟩
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    calc
      _ ≤ 5*(n:ℝ)^α*((n:ℝ)^(2*α)*seedPublicBase degree) := by gcongr
      _ = (5*seedPublicBase degree:ℝ)*(n:ℝ)^(α+2*α) := by rw [Real.rpow_add hn0]; ring
      _ ≤ _ := by simpa only [one_mul] using np
  · apply (Nat.cast_le (α:=ℝ)).mp
    dsimp only [M]
    push_cast
    calc
      _ ≤ 7*((n:ℝ)^(2*α)*((A:ℝ)*(n:ℝ)^α*(n:ℝ)^β)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul factor' (data.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) store (by positivity) (by positivity))) (by positivity) (by positivity)
      _ = (7*A:ℝ)*(n:ℝ)^(2*α+α+β) := by rw [Real.rpow_add hn0 (2*α+α) β,Real.rpow_add hn0 (2*α) α]; ring
      _ ≤ _ := by simpa only [one_mul] using nm
  · apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have fit : (n:ℝ)^β ≤ (1/2:ℝ)*literal α n := by simpa only [literal,one_mul] using ns
    exact_mod_cast (show (dB:ℝ)*2 ≤ literal α n by linarith only [tape,fit])
  · intro fan
    have ncopy : (n:ℝ)^(α/2) ≤ b := by simpa only [one_mul] using nb
    have ntail : (n:ℝ)^(9/10+β-α/2) ≤ ((literal α n/2:ℕ):ℝ) :=
      (show (n:ℝ)^(9/10+β-α/2) ≤ (literal α n:ℝ)/4 by unfold literal; linarith only [nh]).trans hhalf
    have bound : V*dB ≤ r*(b*(literal α n/2)) := by
      apply (Nat.cast_le (α:=ℝ)).mp
      push_cast
      calc
        _ ≤ ((r:ℝ)*(n:ℝ)^(9/10:ℝ))*(n:ℝ)^β := by gcongr
        _ = (r:ℝ)*((n:ℝ)^(α/2)*(n:ℝ)^(9/10+β-α/2)) := by
          rw [←Real.rpow_add hn0 (α/2) (9/10+β-α/2),show α/2+(9/10+β-α/2)=9/10+β by ring,Real.rpow_add hn0 (9/10) β]; ring
        _ ≤ _ := by gcongr
    simpa only [teams,mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul_left (fan^T) bound

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointSeedStorage.lean
section

/-! # Original tape and per-cell budgets on the already selected processor sequence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
open private record_pos from OAI.Computability.BorderVNP.PackedSelectedRecordRanges

universe u
variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The numerical charges of the complete initialized original bank, throughout
the propagated public/expanded history and its final description deliveries. -/
def SeedStorage (q n r d copies T fan factor header : ℕ) (α : ℝ) : Prop :=
  let degree := Fintype.card (Direction q)
  let H := seedChannelWidth n r q d
  let cap := seedBoxCapacity n r q d degree
  let dB := seedDescriptionWidth n r q d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
  let mass := factor^T*baseMass degree cap H copies dB
  5*copies*(factor^T*seedPublicBase degree) ≤ TeamScales.width n (1/100) ∧
    7*mass ≤ TeamScales.width n (1/5) ∧ 7*mass < 2^(60*logWidth r n) ∧
    dB ≤ literal α n/2 ∧ fan^T*GridHosts.tileCount q d*dB ≤ copies*fan^T*r*(literal α n/2)

/-- This works on the common chosen stretched sequence itself. The threshold
does not request a further restriction on the stretch exponent. -/
theorem JointSchedule.eventually_seedStorage (b : JointSchedule.{u} s E deg Q A B j) (factor header : ℕ)
    (positive : 1 ≤ factor) (rate : (s.τ:ℝ)*Real.logb 2 factor ≤ 2*(s.α:ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) factor header s.α := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have caps := eventually_seed_actual_caps_of_parse α0 s.alpha_small τ0 s.tau_small positive rate
    q (Fintype.card (Direction q)) header
  filter_upwards [b.eventually_lengths 0,caps,eventually_ge_atTop 1] with n h room hn
  intro r d
  have hr : 1 ≤ r := stretch_one ..
  let start := CoverScale.initialDepth (Cube D) r n
  have hstart : 1 ≤ start := Nat.succ_pos _
  have hd : d+1=start := by dsimp only [d,start] at *; omega
  have tile : GridHosts.tileCount q d = CoverScale.sites (Cube D) start := by
    rw [←hd]
    simp only [q,GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fac : CoverScale.factor (Fin q) = CoverScale.factor (Cube D) := by
    simp only [q,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]
  have raw := room r d hr
  obtain ⟨sparse,expanded,individual,total⟩ := raw (tile ▸ h.cover.2.2.2.1)
    (by rw [fac,tile]; exact h.cover.2.2.1) h.parse
  have small : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have bits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  refine ⟨sparse,expanded,expanded.trans_lt (small.trans_lt (bits.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))),
    individual,total _⟩

/-- The geometric record propagation in every genuine terminal of the chosen plan. -/
theorem JointSchedule.eventually_geometricSeedStorage (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) S.recordFactor header s.α := by
  have pos := record_pos S
  have h : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  exact b.eventually_seedStorage _ _ pos ((s.rate pos (epochGrowth_bounds S extra).2.2.2.1).trans (by linarith))

/-- The genuine propagated stored-program mass fits the physical selector
and final cell addressing width on that very same processor sequence. -/
theorem JointSchedule.eventually_programSeedStorage {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e} {s : EpochScales S a extra}
    (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) S.publicProgramFactor header s.α := by
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have alpha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  exact b.eventually_seedStorage _ _ pos ((calibrated_program_rate S s).trans (by linarith))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedProgramMass.lean
section

/-! # The scaled immutable program mass in the chosen diagonal schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Any fixed charge per physical node is absorbed by the strict exponent gap of the original parse bound. -/
theorem eventually_scaled_seed_mass {α τ : ℝ} (ha : 0<α) (small : α<1/1000)
    (ht : 0<τ) (tiny : τ<α/100) {C : ℕ} (factorPos : 1≤C) (growth : τ*Real.logb 2 C ≤ 2*α)
    (q degree headerFactor c : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ r depth : ℕ, 1≤r →
      let V := GridHosts.tileCount q depth
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q)<V →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let M := C^T*baseMass degree cap H b dB
      c*M ≤ TeamScales.width n (1/5) := by
  let β := 1/10+τ/5
  let A := seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  have sizes := eventually_seed_stored_of_parse ht (by linarith) q degree headerFactor
  have mass := eventually_le_rounded_width (show 2*α+α+β < 1/5 by dsimp [β]; linarith)
    (by norm_num) (by norm_num : (0:ℝ)<1) ((c:ℝ)*A)
  filter_upwards [sizes,mass,eventually_ge_atTop 1] with n nsize nm hn
  intro r d hr V hv large parse H cap dB b T M
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hC : 1≤(C:ℝ) := by exact_mod_cast factorPos
  have hfactor : ((C^T:ℕ):ℝ) ≤ (n:ℝ)^(2*α) := by exact_mod_cast epoch_growth_le hC hn ht.le growth
  have hb : (b:ℝ)≤(n:ℝ)^α := Nat.floor_le (by positivity)
  have one : 0<b := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have store : 1+H+dB ≤ (n:ℝ)^β := (nsize r d hr hv large parse).2
  have raw := (baseMass_scale n r q d degree b dB one).2
  have data : (baseMass degree cap H b dB:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast raw
  have factor' : (C:ℝ)^T ≤ (n:ℝ)^(2*α) := by exact_mod_cast hfactor
  apply (Nat.cast_le (α:=ℝ)).mp
  dsimp only [M]
  push_cast
  calc
    _ ≤ (c:ℝ)*((n:ℝ)^(2*α)*((A:ℝ)*(n:ℝ)^α*(n:ℝ)^β)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul factor' (data.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) store (by positivity) (by positivity))) (by positivity) (by positivity)
    _ = ((c:ℝ)*A:ℝ)*(n:ℝ)^(2*α+α+β) := by rw [Real.rpow_add hn0 (2*α+α) β,Real.rpow_add hn0 (2*α) α]; ring
    _ ≤ _ := by simpa only [one_mul] using nm

end Packing.DeckGrid

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
open PackedHistoryCircuit.Normalized.SelectedSchedule

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- One common length threshold pays all staged rows and their guards at the actual
cover level, for the prescribed replication count and true privately stored seed. -/
theorem JointSchedule.eventually_signed_program_mass (b : JointSchedule.{u} s E deg Q A B j) (header c : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      c*(S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d (TeamScales.width n s.α) header) ≤
        TeamScales.width n (1/5) := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have rate : (s.τ:ℝ)*Real.logb 2 S.publicProgramFactor ≤ 2*(s.α:ℝ) := (calibrated_program_rate S s).trans (by linarith)
  have caps := eventually_scaled_seed_mass α0 s.alpha_small τ0 s.tau_small positive rate q (Fintype.card (Direction q)) header c
  filter_upwards [b.eventually_lengths 0,caps,eventually_ge_atTop 1] with n h room hn
  intro r d
  have hr : 1 ≤ r := stretch_one ..
  let start := CoverScale.initialDepth (Cube D) r n
  have hstart : 1 ≤ start := Nat.succ_pos _
  have hd : d+1=start := by dsimp only [d,start] at *; omega
  have tile : GridHosts.tileCount q d = CoverScale.sites (Cube D) start := by
    rw [←hd]
    simp only [q,GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fac : CoverScale.factor (Fin q) = CoverScale.factor (Cube D) := by
    simp only [q,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]
  have raw := room r d hr
  exact raw (tile ▸ h.cover.2.2.2.1)
    (by rw [fac,tile]; exact h.cover.2.2.1) h.parse

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReportRoom.lean
section

/-! # Numeric report words and private call bounds on the selected processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing TeamScales Filter
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

set_option maxHeartbeats 1000000 in
/-- On the common diagonal schedule the cell uses its whole physical word
for each reported multiplicity. The genuine aggregated local storage and the
wide gadget digits fit together in the quarter-power private input. -/
theorem JointSchedule.eventually_signed_report_room (b : JointSchedule s (E+1) deg Q A B j)
    (gadgets coefficient : ℕ) (degree : E+2 ≤ deg) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let M := TeamScales.width n (1/5)
      let ext := TeamScales.width n (1/4)
      0<w ∧ w≤M ∧ M<2^w ∧ gadgets≤M+1 ∧ 3*M+gadgets*w≤ext ∧
        w≤(logWidth r n+1)^(E+2) ∧
        ∀ mass seed Z : ℕ, mass≤M → seed≤M →
          Z ≤ max seed (max (coefficient*(mass+1)) (max 1 (15*mass))) →
          3*M+Z≤4*(M+ext+1)^3 := by
  have big := eventually_le_rounded_width (show (0:ℝ)<1/5 by norm_num) (by norm_num)
    (by norm_num : (0:ℝ)<1) ((max gadgets (max coefficient 15) : ℕ):ℝ)
  have quarter := eventually_le_rounded_width (show (1:ℝ)/5<1/4 by norm_num) (by norm_num) (by norm_num : (0:ℝ)<1) (3+(gadgets:ℝ))
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 1 1,big,quarter,eventually_ge_atTop 1] with n h space large extent hn
  intro r w M ext
  let L := logWidth r n
  have hr : 1 ≤ r := stretch_one ..
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    exact (Nat.size_pos.mpr hn).trans_le (CellMacro.Generator.size_le_logWidth n r hr)
  have total : max gadgets (max coefficient 15) ≤ M := by
    exact_mod_cast (by simpa only [Real.rpow_zero,mul_one,one_mul] using large :
      ((max gadgets (max coefficient 15):ℕ):ℝ) ≤ (TeamScales.width n (1/5):ℝ))
  have formula : w=L^(E+2) := (b.sizes hn).2.2.1
  have power : w≤M := by
    apply Nat.le_floor
    calc
      (w:ℝ) = (L:ℝ)^(E+2) := by exact_mod_cast formula
      _ ≤ (L:ℝ)^deg := pow_le_pow_right₀ (by exact_mod_cast hL) degree
      _ ≤ (n:ℝ)^((s.τ:ℝ)/2000) := h.logs
      _ ≤ (n:ℝ)^(1/5:ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith [s.tau_small,s.alpha_small])
  have Mle : M ≤ n := Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le hn'
    (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have wide : M < 2^w :=
    (Mle.trans (Nat.le_succ_of_le (Nat.le_mul_of_pos_left n hr))).trans_lt (by simpa only [one_mul,pow_one] using space.2.2.1)
  have positive : 0<w := by rw [formula]; exact Nat.pow_pos hL
  refine ⟨positive,power,wide,by omega,?_,?_,?_⟩
  · have limit : (3+gadgets)*M ≤ ext := by
      exact_mod_cast (calc
        (3+(gadgets:ℝ))*(M:ℝ) ≤ (3+gadgets)*(n:ℝ)^(1/5:ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg (by positivity) _)) (by positivity)
        _ ≤ (ext:ℝ) := by simpa only [one_mul] using extent)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left gadgets power) _).trans ((by ring : 3*M+gadgets*M=(3+gadgets)*M).le.trans limit)
  · rw [formula]; exact Nat.pow_le_pow_left (Nat.le_succ L) _
  · intro mass seed Z hm hs hz
    have cf : coefficient ≤ M := by omega
    have above : 15 ≤ M := by omega
    have product := Nat.mul_le_mul cf (Nat.succ_le_succ hm)
    have fifteen := Nat.mul_le_mul above hm
    have one : 1 ≤ M*(M+1) := by nlinarith
    have sum : Z≤M*(M+1) := hz.trans (max_le (by nlinarith) (max_le product (max_le one (by nlinarith))))
    nlinarith [Nat.zero_le ext, Nat.zero_le M, Nat.zero_le (M^2*ext), Nat.zero_le (ext^2*M)]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSeedLiteralRange.lean
section

/-! # Physical source capacity of the actual private signed descriptions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete private source matrix fits the shared original literal tails.
These bounds include the true header, padded factor body and report suffix.
Their threshold is uniform over all later private witness and chart choices. -/
theorem JointSchedule.eventually_seedLiteralRanges (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
      let entries := (epochCopies S)^epochs s.τ n*GridHosts.tileCount axes d
      let tail := literal s.α n/2
      0 < tail ∧ cap ≤ n ∧ desc ≤ n ∧ desc ≤ tail ∧ entries*desc ≤ (b.physical.teamsPred n+1)*r*tail := by
  filter_upwards [b.eventually_geometricSeedStorage header,eventually_ge_atTop 1] with n storage hn
  intro r d axes cap desc entries tail
  have small : desc ≤ tail := storage.2.2.2.1
  have capBody : cap < BottomGridBank.bodyBudget cap := by
    unfold BottomGridBank.bodyBudget
    exact (show cap < 1+19*cap by omega).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have capDesc : BottomGridBank.bodyBudget cap ≤ desc := by
    dsimp only [desc,seedDescriptionWidth]
    omega
  have αpos : 0 ≤ (s.α : ℝ) := by exact_mod_cast s.alpha_pos.le
  have lit : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show (1:ℝ)-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have bound := small.trans ((Nat.div_le_self _ _).trans lit)
  refine ⟨(Nat.zero_le _).trans_lt ((capBody.trans_le capDesc).trans_le small),
    (capBody.le.trans capDesc).trans bound,bound,small,?_⟩
  rw [(b.sizes hn).1]
  exact storage.2.2.2.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedDescriptionFits.lean
section

/-! # Length and representability of each opaque body at its signed descriptor pointer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited InheritedBank Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

open TeamScales
open private n_header from OAI.Computability.BorderVNP.PackedBottomSelectedReports

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- Each original factor body fits the physical description section after
its published length header. That length is itself representable in the
header, even if the encoded original uses none of the reserved payload. -/
theorem seed_body_source_fits (factor : ℕ) (hr : 1≤r) (hf : 8≤factor) :
    let H := factor*logWidth r n
    let budget := bodyBudget (seedBoxCapacity n r q depth (Fintype.card (Direction q)))
    let description := seedDescriptionWidth n r q depth H budget
    let bytes := Packet.Source.boxBody (W.seedStored position code siteID edgeID portID channelID groupID c)
    description ≤ n → H+bytes.length ≤ description ∧ bytes.length < 2^H := by
  intro H budget description bytes small
  have body := W.seedBody_room position code siteID edgeID portID channelID groupID c
  have full : H+bytes.length ≤ description := (Nat.add_le_add_left body H).trans (Nat.le_add_right _ _)
  exact ⟨full,((Nat.le_add_left _ _).trans (full.trans small)).trans_lt (n_header hr hf)⟩

end Packing.DeckGrid.WiredWitness

namespace Diagonal

open Filter Cover Epoch Crossing Packing Inherited DeckGrid TeamScales Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The very seed description used in the reserved packet satisfies the
bound needed by the header decoder at every later field and layout. -/
theorem JointSchedule.eventually_signed_description_fit (b : JointSchedule s E deg Q A B j) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      seedDescriptionWidth n r axes d (factor*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes)))) ≤ n := by
  filter_upwards [b.eventually_programSeedStorage factor,eventually_ge_atTop 1] with n store hn
  have alpha : 0 ≤ (s.α : ℝ) := by exact_mod_cast s.alpha_pos.le
  have fits : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by linarith : 1-(s.α:ℝ)/3≤1)).trans_eq (Real.rpow_one _))
  exact store.2.2.2.1.trans ((Nat.div_le_self _ _).trans fits)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedOriginalBankCapacity.lean
section

/-! # The complete original-description interval inside an actually selected signed cell bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual stride pays for the supplied lanes, the signed report gap and
all one-copy original descriptions. The estimate is uniform over the later
choice of owner map, so also applies to the specific reached cells. -/
theorem JointSchedule.eventually_signed_original_bank (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let axes := Fintype.card (Cube D)
      let tiles := GridHosts.tileCount axes d
      let J := (epochCopies S)^T*tiles
      let B₀ := initialMass (D:=D) n r d (width n s.α) header
      let cap := 15*(S.publicProgramFactor^T*B₀)
      let bytes := seedDescriptionWidth n r axes d (header*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
      ∀ {C : ℕ} (owner : Fin J → Fin C) (c : Fin C) (gap supplied : ℕ),
        gap ≤ n^2 → supplied ≤ cap →
          supplied+gap+(∑ j, if owner j=c then bytes else 0) ≤ 3*(r*n)^2+1 := by
  filter_upwards [b.eventually_programSeedStorage header,b.eventually_lengths 0,eventually_ge_atTop 15] with n stored geom hn
  intro r d T axes tiles J B₀ cap bytes C owner c gap supplied hg hsup
  have pos : 1≤n := by omega
  have hr : 1≤r := stretch_one ..
  have rn : n≤r*n := Nat.le_mul_of_pos_left n hr
  have exponent : 2*(s.α:ℝ)≤1 := by linarith [s.alpha_small]
  have num : b.physical.teamsPred n+1 ≤ n := by
    exact_mod_cast geom.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) exponent).trans_eq (Real.rpow_one _))
  have teams : width n s.α * (epochCopies S)^T ≤ n := by
    rw [(b.sizes pos).1] at num
    exact num
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast pos
  have one : width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have alpha : 0≤(s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have ls : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1-(s.α:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _))
  have paid : J*bytes ≤ width n s.α*(epochCopies S)^T*r*(literal s.α n/2) := stored.2.2.2.2
  have tot : J*bytes ≤ (r*n)^2 := by
    calc
      _ ≤ n*r*n := paid.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r teams) ((Nat.div_le_self _ _).trans ls))
      _ ≤ _ := by rw [Nat.mul_comm n r,pow_two]; exact Nat.mul_le_mul_left _ rn
  have upto : (∑ j, if owner j=c then bytes else 0) ≤ J*bytes := by
    calc
      _ ≤ ∑ _ : Fin J, bytes := Finset.sum_le_sum fun i _ => by split <;> simp
      _ = J*bytes := by simp
  have measured : 7*(S.publicProgramFactor^T*B₀) ≤ width n (1/5:ℝ) := stored.2.1
  have bb : S.publicProgramFactor^T*B₀ ≤ n := by omega
  have leak : supplied ≤ (r*n)^2 := hsup.trans <| (Nat.mul_le_mul (hn.trans rn) (bb.trans rn)).trans_eq (pow_two _).symm
  exact (Nat.add_le_add (Nat.add_le_add leak (hg.trans (Nat.pow_le_pow_left rn 2))) (upto.trans tot)).trans (by omega)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSewnCellLoads.lean
section

/-! # The two per-cell record thresholds on the selected signed seed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {n r d T copies headerFactor Q R : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "g₀" => GridHosts.inputBlockWidth r n axes d
local notation "seedBits" => fun _ : Fin tiles => copies*g₀
local notation "admit" => Boundary.Good (S := S) (start := d+1) (bits := seedBits)
  (shape := boundaryShape S (d+1)) (w := 60*logWidth r n) (boundaryBudget S (initialMass (D := D) n r d copies headerFactor))
local notation "degree" => Fintype.card (DeckGrid.Direction axes)
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- On every reachable signed branch, the public records and expanded work of its wired
birth metadata meet the two prescribed thresholds on each final reduced tile after sewing. -/
def SewnCellLoads (count : (fan S)^T*copies = R+1) (ell : ℕ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins ell inner n Edge)
    (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D axes d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admit 0 (Boundary.seedState S G d order pos copies table words)),
    let bottom : Admissible admit 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ q : (packHistory bottom M.epoch T).Index, ∀ tile : Cube D → Deck (depth S (d+1) T+1),
    let output := ((packHistory bottom M.epoch T).term q).val
    let data := Boundary.seedBirthFields W pos tag sites edges ports copies dB
    let records := fun ex => M.historyFields bottom (data ex) T q
    let sewn := enrichedSewnLayout G axes d order pos count M bottom rfl q
    let load := fun ex => localRecords sewn ex (records ex).prior (records ex).payload
      (fun v => reduceMove (depth S (d+1) T) (output.route.origin v) = tile)
    load false ≤ TeamScales.width n (1/100) ∧ load true ≤ TeamScales.width n (1/5)

/-- The two numerical bounds on the common batch apply to the actual initialized wired
program, its own private descriptors and the terminal obtained from that same word assignment. -/
theorem sewnCellLoads_of_seedStorage {α : ℝ} (count : (fan S)^T*copies = R+1) (ell : ℕ)
    (positive : 0 < g₀) (small : g₀ ≤ ell)
    (storage : SeedStorage axes n r d copies T (fan S) S.recordFactor headerFactor α) :
    plan.SewnCellLoads count ell := by
  intro t pins inner Edge finite G order pos g len state W tag ns ne np sites edges ports table words ready
    bottom M q tile output data records sewn load
  let channels := (groupedGridRows G axes d order pos copies).edge
  let groups := (Equiv.refl (Fin tiles)).toEmbedding
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  exact enrichedSewn_seedThresholds G axes d order pos count M bottom rfl W tag sites edges ports
    channels groups dB coord (Boundary.seed_origin S G d order pos copies table) positive small
    storage.1 storage.2.1 q tile

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Shortening Packing DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The row-major team enumeration and the occupied exterior blocks of the
selected grid fit the very same physical link for every later wiring. -/
theorem JointSchedule.eventually_signed_grid (b : JointSchedule.{u} s E deg Q A B j) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs s.τ n
    let copies := TeamScales.width n s.α
    let R := b.physical.teamsPred n
    (fan S)^T*copies = R+1 ∧ 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ∧
      GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ b.physical.link n := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have fields := eventually_block_fields (Cube D) hα s.alpha_small hτ.le s.tau_small (epochCopies_pos S) s.copy_rate
  filter_upwards [fields,eventually_ge_atTop 1] with n bounds hn
  intro r d T copies R
  have hr : 1 ≤ r := stretch_one ..
  have count : (fan S)^T*copies = R+1 := (Nat.mul_comm ..).trans (b.sizes hn).1.symm
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have pos : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]
    omega
  have tile : GridHosts.tileCount (Fintype.card (Cube D)) d = CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n) := by
    rw [←hd]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fit := bounds r hr (r*n) (Nat.mul_pos hr hn) le_rfl
  rw [←tile] at fit
  exact ⟨count,fit.1,fit.2.2.2⟩

/-- On the same stretched processor sequence and selected depth, the word-block bounds
and both sewn record thresholds hold before the private witness or branch is chosen. -/
theorem JointSchedule.eventually_signedSewnCellLoads (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs s.τ n
    let copies := TeamScales.width n s.α
    let R := b.physical.teamsPred n
    ∀ work : ℕ, ∀ plan : SeedPlan S n r d T copies header work,
      ∃ count : (fan S)^T*copies = R+1, plan.SewnCellLoads count (b.physical.link n) := by
  filter_upwards [b.eventually_geometricSeedStorage header,b.eventually_signed_grid] with n store grid
  intro r d T copies R work plan
  exact ⟨grid.1,plan.sewnCellLoads_of_seedStorage grid.1 _ grid.2.1 grid.2.2 store⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSewnWidth.lean
section

/-! # The signed shortening processor fits the cube's full crossing budget

Each paired interval is one cable. Counting its two incidences gives twice its width,
so the complete exterior adds at most half the total per-team exterior allowance.
The reduced-cell crossings of the internal network are exactly the active terminal
width measured along the same compiled history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Shortening Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {n r d T copies headerFactor Q R ell : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "seedBits" => fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d
local notation "admit" => Boundary.Good (S := S) (start := d+1) (bits := seedBits)
  (shape := boundaryShape S (d+1)) (w := 60*logWidth r n) (boundaryBudget S (initialMass (D := D) n r d copies headerFactor))

namespace SeedPlan

variable (plan : SeedPlan S n r d T copies headerFactor Q)

/-- Widths of both the actual flattened and the sewn terminal at the exact signed seed state.
The public words, factor tables, admissibility witness and selected history may all vary. -/
def SewnWidths (count : (fan S)^T*copies = R+1) (ell X : ℕ) (δ : ℝ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} (G : Wiring R r t pins ell inner n Edge)
    (order : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admit 0 (Boundary.seedState S G d order pos copies table words)),
    let bottom : Admissible admit 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ q : (packHistory bottom M.epoch T).Index,
    let state := ((packHistory bottom M.epoch T).term q).val
    let cell (v : state.pack.layout.Site) := reduceMove (depth S (d+1) T) (state.route.origin v)
    let sewn := enrichedSewnLayout G axes d order pos count M bottom rfl q
    (intercellWidth (flattenPack T state.pack).layout cell : ℝ) ≤ δ*(R+1:ℕ)*X ∧
      (intercellWidth sewn cell : ℝ) ≤ (δ+1/2)*(R+1:ℕ)*X ∧
      (δ ≤ 1/2 → intercellWidth sewn cell ≤ (R+1)*X)

/-- The total prewiring bound, the true initial cover and the scalar decay estimate pay
for all crossing widths on every history of this signed plan. -/
theorem sewnWidths_of_decay {τ δ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hc : 0 < copies) (hτ : 0 ≤ τ)
    (count : (fan S)^T*copies = R+1) (X : ℕ) (linkFit : r*R*ell ≤ X)
    (parse : (batchVolume n r:ℝ) ≤ volume τ r n)
    (site : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*(n:ℝ)^(9/10:ℝ))
    (decay : let A := ((1+2*S.weight)*Fintype.card (Direction axes)*(96*(4*axes+1)+1):ℝ)
      A*volume τ r n*(logWidth r n:ℝ)^3/2^T + 2*S.error*r*(n:ℝ)^(9/10:ℝ) ≤ δ*X) :
    plan.SewnWidths count ell X δ := by
  intro t pins inner Edge G order pos table words ready bottom M q state cell sewn
  let L := (flattenPack T state.pack).layout
  have seed := Boundary.seed_exactCrossings S G order pos copies table
  have raw := plan.compiled.history_intercellWidth bottom seed T q
  have start := Boundary.seed_initialPotential S G order pos copies hn hr hc hτ site parse table
  have cap := M.normalizedPotential bottom hc T q
  have measured : state.route.nonlocalWidth ≤ state.route.potential S.weight :=
    le_add_of_nonneg_right (mul_nonneg S.weight_pos.le state.route.nonneg_width_concentration.2)
  have inside : state.route.nonlocalWidth / ((copies:ℝ)*(fan S:ℝ)^T) ≤ δ*X := by
    apply (div_le_div_of_nonneg_right measured (by positivity)).trans (cap.trans _)
    apply le_trans _ decay
    refine add_le_add (div_le_div_of_nonneg_right start (by positivity)) ?_
    have h := mul_le_mul_of_nonneg_left site (show 0 ≤ 2*S.error by linarith [S.error_pos])
    simpa only [mul_assoc] using h
  have denom : (copies:ℝ)*(fan S:ℝ)^T = (R+1:ℕ) := by exact_mod_cast (Nat.mul_comm copies ((fan S)^T)).trans count
  rw [denom] at inside
  have before : (intercellWidth L cell : ℝ) ≤ δ*(R+1:ℕ)*X := by
    calc
      _ = state.route.nonlocalWidth := raw
      _ ≤ δ*X*(R+1:ℕ) := (div_le_iff₀ (by positivity)).mp inside
      _ = _ := by ring
  let hosts := enrichedBlockHosts G axes d order pos count M bottom rfl q
  let w := G.program.length+t
  let g := GridHosts.inputBlockWidth r n axes d
  have total : 2*(∑ c : Cables R r w ell g, cableWidth c) = (R+1)*(r*R*ell) :=
    twice_physical_width (R := R) (r := r) w (2*w+R*ell) ell g
  have twice : 2*intercellWidth sewn cell ≤ 2*intercellWidth L cell+(R+1)*X := by
    have physical : intercellWidth sewn cell ≤ intercellWidth L cell+∑ c : Cables R r w ell g, cableWidth c :=
      hosts.bundle.intercell_le cell
    have ext := Nat.mul_le_mul_left (R+1) linkFit
    omega
  have final : (intercellWidth sewn cell:ℝ) ≤ (δ+1/2)*(R+1:ℕ)*X := by
    have cap' := (Nat.cast_le (α := ℝ)).mpr twice
    push_cast at cap' before ⊢
    linarith only [cap',before]
  refine ⟨before,final,fun hd => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact final.trans (by
    calc
      _ ≤ (1:ℝ)*(R+1:ℕ)*X := by gcongr; linarith
      _ = _ := by rw [one_mul])

end SeedPlan
end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Shortening Packing DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {scales : EpochScales S a extra}

/-- Every signed processor plan at the joint schedule's already chosen length has the full
cube crossing budget. The threshold precedes the private verifier, its table, and the native
histogram. Taking δ at most one half gives the integral allowance without an additional factor. -/
theorem JointSchedule.eventually_signedSewnWidths (b : JointSchedule.{u} scales E deg Q A B j) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs scales.τ n
    let copies := TeamScales.width n scales.α
    let R := b.physical.teamsPred n
    ∀ header work : ℕ, ∀ plan : SeedPlan S n r d T copies header work,
      ∃ count : (fan S)^T*copies = R+1,
        plan.SewnWidths count (b.physical.link n) (exterior ((scales.τ:ℝ)/5) r n) δ := by
  have tau : 0 < (scales.τ:ℝ) := by exact_mod_cast scales.tau_pos
  let axes := Fintype.card (Cube D)
  let C := ((1+2*S.weight)*Fintype.card (Direction axes)*(96*(4*axes+1)+1):ℝ)
  have hC : 0 ≤ C := by
    have hw : 0 ≤ 1+2*S.weight := by linarith [S.weight_pos]
    dsimp only [C]
    positivity
  have ht : (scales.τ:ℝ) < 1/2 := by linarith [scales.alpha_small,scales.tau_small]
  filter_upwards [b.eventually_lengths 0,Boundary.eventually_seed_decay tau ht C S.error δ hC hδ,
    eventually_ge_atTop 1] with n length decay hn
  intro r d T copies R header work plan
  have hr : 1 ≤ r := stretch_one ..
  have count : (fan S)^T*copies = R+1 := (Nat.mul_comm ..).trans (b.sizes hn).1.symm
  have linkFit : r*R*b.physical.link n ≤ exterior ((scales.τ:ℝ)/5) r n := by
    rw [(b.sizes hn).2.1,← (b.sizes hn).1]
    exact physical_exterior_le _ R r n
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have pos : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]
    omega
  have copies_pos : 0 < copies := by
    by_contra! hc
    simp [Nat.eq_zero_of_le_zero hc] at count
  refine ⟨count,plan.sewnWidths_of_decay hn hr copies_pos tau.le count _ linkFit length.parse ?_
    (decay r hr length.parse)⟩
  rw [hd]
  exact length.cover.2.2.2.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkJointRange.lean
section

/-! # Word and rectangle inputs to the width compiler at the chosen processor exponent -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual processor exponent selected for the diagonal argument provides the
public rectangle fits and the horizon-wide word bound for the inherited-width gates. -/
theorem JointSchedule.eventually_inheritedWidthInputs (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := TeamScales.width n s.α
      let T := epochs s.τ n
      let w := 60*logWidth r n
      WidthRanges S (d+1) T w ∧ 2*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies header) < 2^w := by
  filter_upwards [b.eventually_programSeedStorage header,
    eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n stored ranges
  intro r d copies T w
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have h : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]; omega
  constructor
  · rw [hd]
    exact WidthRanges.of_ranges S ((ranges r (stretch_one ..)).2)
  · have h : 7*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies header) < 2^w := stored.2.2.1
    omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedDemandCapacity.lean
section

/-! # The signed history's actual receiving cells and native label budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {n r d T copies header work R ell X : ℕ}
    (plan : SeedPlan S n r d T copies header work)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "block" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D := D) n r d copies header
local notation "admit" => Boundary.Good (S:=S) (start:=d+1)
  (bits:= fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) => copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
  (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n) (boundaryBudget S mass)
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)

variable (count : (fan S)^T*copies = R+1)
    {time pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins ell inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
local notation "initialState" => Boundary.seedState S G d order pos copies table words
variable (ready : Boundary.Good (S:=S) (start:=d+1)
    (bits:=fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n)
    (boundaryBudget S (initialMass (D:=D) n r d copies header)) 0
    (Boundary.seedState S G d order pos copies table words))
local notation "bottom" => (Subtype.mk initialState ready : Admissible admit 0)
local notation "M" => plan.compiled.machine
local notation "dir" => freeDirectory R r (G.program.length+time) ell tiles block ((fan S)^T*tiles) desc
local notation "data" => Boundary.seedBirthFields (G:=G) (D:=D) (d:=d) (order:=order) (len:=len) (state:=st) W pos tag sites edges ports copies desc

/-- Both the actual delivery weights and each descriptor's receiving site are
charged on the same attained history of the signed evaluator. -/
theorem signed_directory_resources (widths : plan.SewnWidths count ell X (1/2)) (loads : plan.SewnCellLoads count ell)
    {cells : ℕ} (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (q : (packHistory bottom (M).epoch T).Index) :
    let state := ((packHistory bottom (M).epoch T).term q).val
    let N := enrichedSewnLayout G axes d order pos count M bottom rfl q
    let base := data
    let fields := (M).historyFields bottom (base true) T q
    let cell (v : N.Site) := number (reduceMove (depth S (d+1) T) (state.route.origin v))
    let old := originalDescriptionRows M bottom q dir rfl order
    (∀ j, desc ≤ fields.payload (old j)) ∧ intercellWidth N cell ≤ 2*(R+1)*X ∧
      ∀ c, localRecords N true fields.prior fields.payload (fun v => cell v=c) ≤ TeamScales.width n (1/5) := by
  intro state N base fields cell old
  let tile := fun v : N.Site => reduceMove (depth S (d+1) T) (state.route.origin v)
  have ren : intercellWidth N cell = intercellWidth N tile := by
    unfold intercellWidth
    congr 1
    funext edge
    exact propext (not_congr number.injective.eq_iff)
  have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun hz => by rw [hz,Nat.mul_zero] at count; omega)
  have bound (v) : desc ≤ (base true).payload v := (Nat.le_mul_of_pos_left _ copiesPos).trans (Nat.le_add_left _ _)
  have measured := (widths G order pos table words ready q).2.2 le_rfl
  refine ⟨originalDescriptionRows_payload M bottom q dir rfl order (base true) bound,?_,?_⟩
  · rw [ren]
    exact measured.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<2)))
  · intro c
    have measured := (loads G order pos W tag sites edges ports table words ready q (number.symm c)).2
    have test : (fun v : N.Site => cell v=c) = (fun v : N.Site => tile v=number.symm c) :=
      funext fun _ => propext number.eq_symm_apply.symm
    rw [test]
    exact measured

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReceivedScale.lean
section

/-! # Joint size of signed reports, compact compiler operands and actual sewn rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales Filter
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The scalar cap for the full signed directory, after adding its actual
zero and equality intervals to the complete named history. -/
def signedMarkedLimit (copies initialCap coefficient mass : ℕ) :=
  max (max 2 (max copies initialCap)) (max (coefficient*(mass+1)) (max 1 (15*mass)))

/-- The joint source range used by the physically prepared report array. -/
structure SignedReceivedScale (M ext w gadgets mass low Z digitBound : ℕ) : Prop where
  program : 1042*mass ≤ M
  publicWord : 0 < w
  wordFit : w ≤ M
  digitFit : M < 2^w
  gadgetsFit : gadgets ≤ M+1
  space : 3*M+gadgets*w ≤ ext
  digits : w ≤ digitBound
  marked : 3*M+Z ≤ 4*(M+ext+1)^3
  relative : low ≤ 4*(M+ext+1)^3

set_option maxHeartbeats 1000000 in
/-- The physical word width, private checker, actual tilted grid and shared
subtotal layout work at one length threshold before any chart or wire assignment. -/
theorem JointSchedule.eventually_signed_received_scale (b : JointSchedule s (E+1) deg Q A B j)
    (header gadgets : ℕ) (large : E+2 ≤ deg) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let K₀ := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let copies := TeamScales.width n s.α
      let mass := S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d copies header
      let C₀ := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) (b.physical.word n) gadgets
        mass (max (tableLimit e) (max 8 K₀)) (signedMarkedLimit copies K₀ C₀ mass) ((logWidth r n+1)^(E+2)) := by
  let C₀ := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
  let g := max gadgets (max 8 (tableLimit e))
  filter_upwards [b.eventually_signed_program_mass header 1042,b.eventually_signed_report_room g C₀ large] with n charge room
  intro r d axes K₀ copies mass C
  let M := TeamScales.width n (1/5)
  let ext := TeamScales.width n (1/4)
  let w := b.physical.word n
  have hm : mass≤M := (Nat.le_mul_of_pos_left _ (by decide : 0<1042)).trans charge
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have init : initialMass (D:=D) n r d copies header ≤ mass := Nat.le_mul_of_pos_left _ (Nat.pow_pos positive)
  have seed := SeedPlan.seedScalar_le_mass (D:=D) (n:=n) (r:=r) (d:=d) (copies:=copies) (headerFactor:=header)
  change max 2 (max copies (max K₀ (2*copies*K₀))) ≤ _ at seed
  have src : max 2 (max copies K₀) ≤ M :=
    (max_le_max_left _ (max_le_max_left _ (le_max_left ..))).trans (seed.trans (init.trans hm))
  obtain ⟨hw,word,digit,fit,space,digits,marked⟩ := room
  have gadgetsFit : gadgets≤g := le_max_left ..
  have columns : max 8 (tableLimit e) ≤ g := le_max_right ..
  refine ⟨charge,hw,word,digit,gadgetsFit.trans fit,?_,digits,?_,?_⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right w gadgetsFit) _).trans space
  · exact marked mass (max 2 (max copies K₀)) (signedMarkedLimit copies K₀ C mass) hm src le_rfl
  · change max (tableLimit e) (max 8 K₀) ≤ 4*(M+ext+1)^3
    have basis : M+1 ≤ 4*(M+ext+1)^3 := by nlinarith [Nat.zero_le (M^2*ext),Nat.zero_le (M*ext^2)]
    omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalGridReportRoom.lean
section

/-! # Length bounds for every marked report on the chosen signed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Diagonal

open Filter Crossing Branch TeamScales PackedHistoryCircuit.Normalized
open scoped Classical

universe u

section
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- One cutoff fits all numbered grammar marks and all their binary places.
It depends only on the chosen schedule, before the chart, its reader or a route
has been selected. -/
theorem JointSchedule.eventually_gridMarkWidths (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      pairedTableParameters n (stretch b.σ n) ≤ 2^w ∧ 1 ≤ r ∧ logWidth r n ≤ w := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 288 7,eventually_ge_atTop 1] with n lengths words hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let r := stretch b.ρ (k+1)
  let size := stretch b.σ (k+1)
  let h := pairedTableParameters (k+1) size
  have hr : 1 ≤ r := stretch_one ..
  have sizeLe : size ≤ r := by
    have power := Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) (k+1+size+2)
    exact (show size ≤ k+1+size+2 by omega).trans (power.trans lengths.replication)
  have degree := assigned_degree_polynomial 1 r k size hr (by omega)
    (sizeLe.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans (Nat.le_succ _)))
  have bits : 0 < 2^Nat.clog 2 (r*(2*k+1)+1)-1 := by
    have cap := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*k+1)+1)
    have pos : 0 < r*(2*k+1) := Nat.mul_pos hr (Nat.succ_pos (2*k))
    omega
  have capped : h ≤ batchDegree 1 h r k := by
    simpa only [batchDegree,one_mul] using Nat.le_mul_of_pos_right h bits
  exact ⟨(capped.trans (degree.trans_lt words.2.2.1).le),hr,words.1⟩

end

open Cover Epoch Packing Packing.DeckGrid Packing.Inherited
open PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E d Q A B j : ℕ}
    (cube : FixedCube K) {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) d Q A B j) (header n : ℕ)

/-- Space and digit widths of the actual receipt directory on the selected
batch, with its original deck depth, copies and chronological compiler mass. -/
abbrev GridReportScaleAt : Prop :=
  let r := stretch b.ρ n
  let depth := CoverScale.initialDepth (Epoch.Cube D) r n-1
  let axes := Fintype.card (Epoch.Cube D)
  let capacity := seedBoxCapacity n r axes depth (Fintype.card (Direction axes))
  let copies := TeamScales.width n scales.α
  let mass := S.publicProgramFactor^epochs scales.τ n*initialMass (D:=D) n r depth copies header
  let coefficient := (birthWordCoefficient G+8)*(BankCharges.bound G+1)*(S.populationFactor+2)
  let gadgets := Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) (b.physical.word n) gadgets mass
    (max (tableLimit G) (max 8 capacity)) (signedMarkedLimit copies capacity coefficient mass)
    ((logWidth r n+1)^(E+2))

/-- On the same scheduled lengths, the enlarged phase degree bounds the true
received reports before any reader, table, route or assignment is chosen. -/
theorem JointSchedule.eventually_gridReportScale :
    ∀ᶠ n : ℕ in atTop, E+2 ≤ d → GridReportScaleAt cube b header n := by
  by_cases h : E+2 ≤ d
  · filter_upwards [b.eventually_signed_received_scale header
      (Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)) h] with n fits
    exact fun _ => fits
  · exact Filter.Eventually.of_forall (fun _ good => (h good).elim)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutingHeaderOperands.lean
section

/-! # Matching a returned header to the operands of a native call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Packing.RoutingOutputs

private theorem onRegisteredWords {h₀ o₀ e₀ c₀ n₀ : ℕ} {m₀ : ℕ → ℕ}
    {h₁ o₁ e₁ c₁ n₁ : ℕ} {m₁ : ℕ → ℕ}
    (head : h₀=h₁) (origin : o₀=o₁) (edges : e₀=e₁) (cells : c₀=c₁)
    (entries : n₀=n₁) (memory : m₀=m₁) (observed : Header h₀ o₀ e₀ c₀ n₀ m₀) :
    Header h₁ o₁ e₁ c₁ n₁ m₁ := by
  cases head; cases origin; cases edges; cases cells; cases entries; cases memory
  exact observed

/-- Use a returned routing header at the six operands requested by its caller.
The frame address, directory origin, two geometry sizes, entry count and memory
are checked separately so the selected calendar remains folded. -/
def routingHeaderOnOperands (receipt requested : Expr) : MetaM Expr := do
  let some returned ← whnfUntil (← inferType receipt) ``Header
    | throwError "expected a routing header from the actual return"
  let some required ← whnfUntil requested ``Header
    | throwError "expected the routing header of the native call"
  let stored := returned.getAppArgs
  let given := required.getAppArgs
  let mut same := #[]
  for left in stored, right in given, index in [:stored.size] do
    unless ← isDefEq left right do
      throwError "the returned routing header differs from its native call at operand {index}"
    same := same.push (← mkEqRefl left)
  return mkAppN (mkConst ``onRegisteredWords) (stored ++ given ++ same ++ #[receipt])

end Diagonal

end BorderVNP
end Computability
end OAI

end
