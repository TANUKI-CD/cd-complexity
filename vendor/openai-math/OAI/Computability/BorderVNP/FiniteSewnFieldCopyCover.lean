-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ShortenPublicEndpointDense
import OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.DiagonalTallySidecarDecode
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.PackedGridRoutedUse
import OAI.Computability.VPVNP.VerifierMachineSelector
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.PackedBankProfiles
import OAI.Computability.BorderVNP.PackedDeckMean
import OAI.Computability.BorderVNP.ShortenDenseFitted
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.TransmissionStartupRate

-- OAI/Computability/BorderVNP/DiagonalNumberedTape.lean
section

/-! # Complete numbered parse-row expansion on the actual physical tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape


open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance numberedBatchFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j) :=
  Replay.batchFinite (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))


/-- Original exponent-word teams in the row-major order of the physical machine. -/
def teamNumber (fan T copies R : ℕ) (count : fan^T*copies = R+1) :
    Port fan (Fin copies × Unit) T ≃ Fin (R+1) :=
  (portEquiv fan (Fin copies × Unit) T).trans
    (((Equiv.refl (Fin (fan^T))).prodCongr (Equiv.prodUnique (Fin copies) Unit)).trans
      (teamBlocks (fan^T) copies count).symm)

variable {cn cd cb ch cK cs : ℕ} {Pin : Type} [Fintype Gadget]
    (packet : ∀ q, PacketPlacement (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) T)
      cn cd cb ch cK (network U p fit position free deep count bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (encode : Pin → Fin pins → Bool)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- Each physical path has one public geometry history, one original private
route assignment per batch copy, then one passing packed cube assignment.
The scalar and length declaration choices are attached to that same path. -/
noncomputable abbrev assignedPath (i : Pin) :=
  Assigned.Path (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos i

/-- All scalar positions, including selected zero positions, and all real
parameter occurrences on this assignment, in the reader's native order. -/
noncomputable def assigned (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (i : Pin) (v : assignedPath U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank i) :=
  Assigned.numbered (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos ord (teamNumber _ T copies R count) i v

/-- Equation (11.2) on the original wired parse table. The same named
fine verifier is used on every substituted pin, on all subsequent choices
of literal tails and at every finite scalar specialization. -/
theorem numbered_expansion (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (cube : ValidTables (values ∘ cubePos)) (i : Pin)
    (delivered : ∀ z, let a := freeLane hg (gridRoom (wiring p fit free pins) Fintype.card_pos) z
      bank i a.1 a.2 = freeBits (wiring p fit free pins) (encode i) z) :
    numberedSubstituted E k s ord (wiring p fit free pins).slot (encode i) =
      ∑ v : assignedPath U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank i,
        monomial (assigned U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank ord i v).exponents
          ((assigned U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank ord i v).coefficient values) :=
by
  have row := Assigned.numbered_row (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg) (fun i _ => bank i) cubePos
    ord (teamNumber _ T copies R count) (wiring p fit free pins).slot encode values cube i
  have sewn := substituted_eq U p fit W position free deep count bottom installed y hy pos hg
    values lookup (encode i) (bank i) delivered
  refine Eq.trans ?_ (Eq.trans (row (sewn.trans ?_)) ?_)
  · unfold numberedSubstituted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
    intro q _
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNumberedReportUses.lean
section

/-! # Numbering the original unary occurrences in a processor's assigned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.Adaptive DiagonalTallyCellReports
open BorderVNP.Cube.Physical
open scoped Classical

/-- Row-major original leaf and copy labels name precisely one of the
recursive mathematical slots for each grammar parameter and exponent bit. -/
def originalReportSlots {Param : Type} (fan depth copies B : ℕ) :
    Fin copies × (Fin (fan^depth) × (Param × Fin B)) ≃ PowerSlot (Port fan (Fin copies × Unit) depth) Param B where
  toFun z := ((portEquiv fan (Fin copies × Unit) depth).symm (z.2.1,z.1,()),z.2.2)
  invFun i := let old := portEquiv fan (Fin copies × Unit) depth i.1; (old.2.1,old.1,i.2)
  left_inv z := by simp
  right_inv i := by
    rcases i with ⟨t,w⟩
    let index := portEquiv fan (Fin copies × Unit) depth
    change (index.symm ((index t).1,(index t).2.1,()),w) = (t,w)
    have eta : ((index t).1,(index t).2.1,()) = index t := by
      rcases index t with ⟨j,i,⟨⟩⟩
      rfl
    rw [eta,index.symm_apply_apply]

/-- Restrict an enumeration by the current owner while retaining the
independent original copy index. The target owner is checked on every slot. -/
def numberedOwnedSlots {C U V Team : Type*} (slots : C × U ≃ V) (owner : U → Team)
    (current : Team) (readOwner : V → Team) (same : ∀ c u, readOwner (slots (c,u)) = owner u) :
    C × {u // owner u=current} ≃ {i // readOwner i=current} where
  toFun a := ⟨slots (a.1,a.2.val),(same a.1 a.2.val).trans a.2.property⟩
  invFun i := let p := slots.symm i.val; (p.1,⟨p.2,(same p.1 p.2).symm.trans
    ((congrArg readOwner (slots.apply_symm_apply i.val)).trans i.property)⟩)
  left_inv a := by apply Prod.ext <;> simp
  right_inv i := Subtype.ext (slots.apply_symm_apply i.val)

variable {fan T copies R B H U : ℕ} {Param Gadget : Type} [Fintype Param]
    (count : fan^T*copies=R+1) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

local notation "batch" => SewnTape.teamNumber fan T copies R count
local notation "source" => originalReportSlots (Param := Param) fan T copies B
local notation "nums" => numberSlot (b := B) batch param

/-- The actual three-axis numerical encoding used by the residue reader. -/
def numberedOriginalReportSlots :
    Fin copies × (Fin (fan^T) × (Param × Fin B)) ≃ PowerSlot (Fin (R+1)) (Fin H) B :=
  (source).trans nums

/-- Finite enumeration of the native row-major nested batch labels. -/
noncomputable local instance numberedInputTeams {f n c : ℕ} : Fintype (Port f (Fin c × Unit) n) :=
  Replay.batchFinite f (Fin c × Unit) n

variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} {tags : N.Tables (Entry Param Gadget)}
  (words : PowerWords (Port fan (Fin copies × Unit) T) Param Gadget B N tags)
  (z : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N)
  {l : ReportLayout} (reports : List (ReportCell l))
  (owner : (Fin (fan^T) × (Param × Fin B)) → Fin (R+1)) (current : Fin (R+1))
  (readOwner : PowerSlot (Fin (R+1)) (Fin H) B → Fin (R+1))
  (sourceRows : UseOccurrence reports ≃ Fin copies × {u // owner u=current})
  (same : ∀ c u, readOwner (numberedOriginalReportSlots count param (c,u)) = owner u)

local notation "encoded" => numberedOriginalReportSlots (B := B) count param
local notation "numbered" => words.number batch param scalar

/-- Chronological physical uses, with their processing-team filter, in the
same slot coordinates as the genuinely numbered power tally. -/
noncomputable def numberedReportSource :
    UseOccurrence reports ≃ {i // readOwner i = current} :=
  sourceRows.trans (numberedOwnedSlots encoded owner current readOwner same)

/-- The integer descriptor of each true native use has the numbered grammar
coordinate and exactly the weight of its own physical path bit. -/
theorem numberedReportSource_pair
    (agree : ∀ u : UseOccurrence reports, let a := sourceRows u
      let s := source (a.1,a.2.val)
      occurrencePair reports u = ((param a.2.val.2.1).val,if words.localUse z x s.1 s.2.1 s.2.2 then 2^s.2.2.val else 0))
    (u : UseOccurrence reports) :
    let i := (numberedReportSource count param reports owner current readOwner sourceRows same u).val
    occurrencePair reports u = (i.2.1.val,if (numbered).localUse z x i.1 i.2.1 i.2.2 then 2^i.2.2.val else 0) := by
  let a := sourceRows u
  let w := source (a.1,a.2.val)
  change occurrencePair reports u = ((param w.2.1).val,if (numbered).localUse z x (batch w.1) (param w.2.1) w.2.2 then 2^w.2.2.val else 0)
  rw [PowerWords.number_localUse,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact agree u

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedTapeRate.lean
section

/-! # Literal space for the full original private site tape

One string carries the length header, the padded one-copy box body, and one three-word
sidecar record per possible weighted occurrence. The zero-count sidecar still carries
its own header. All bottom copies at the same site share this string.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Common one-copy tape width, independent of the verifier and its private routes. -/
noncomputable def seedDescriptionWidth (n r q depth H bodyCap : ℕ) :=
  H + bodyCap + H*(1 + 3*seedSiteCapacity n r q depth)

/-- Every actual sidecar fits the published site tape. -/
theorem sidecar_room {n r q depth : ℕ} (H bodyCap : ℕ) (ps : List TallySidecar.Position)
    (fits : ps.length ≤ seedSiteCapacity n r q depth) :
    H+bodyCap+(TallySidecar.bits H ps).length ≤ seedDescriptionWidth n r q depth H bodyCap := by
  rw [TallySidecar.bits_length]
  unfold seedDescriptionWidth
  gcongr

private theorem seedTape_le (n r q depth H bodyCap A L D : ℕ) (head : H ≤ A*L^D)
    (body : bodyCap ≤ A*(seedChannelWidth n r q depth+1)*L^D) :
    seedDescriptionWidth n r q depth H bodyCap ≤ 9*A*(seedChannelWidth n r q depth+1)*L^D := by
  let C := seedChannelWidth n r q depth
  have cap := (seed_capacity_le n r q depth).2
  change seedSiteCapacity n r q depth ≤ 2*C at cap
  change bodyCap ≤ A*(C+1)*L^D at body
  change H+bodyCap+H*(1+3*seedSiteCapacity n r q depth) ≤ 9*A*(C+1)*L^D
  nlinarith only [head,body,Nat.mul_le_mul_left H (Nat.mul_le_mul_left 3 cap),
    Nat.mul_le_mul_right (6*C) head,Nat.zero_le (A*L^D),Nat.zero_le (A*L^D*C)]

private theorem batch_mono {r n : ℕ} (hn : 1 ≤ n) {v w : ℝ} (small : v ≤ w)
    (rmax : (r:ℝ) ≤ 2^((n:ℝ)^v)) : (r:ℝ) ≤ 2^((n:ℝ)^w) :=
  rmax.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn) small))

/-- At the actual selected cover level a padded box with a bounded number of word fields
per incident fine factor fits in one processor half-literal. All original bundles'
full strings, including their sidecars, simultaneously fit in the reserved tails.
The same bound supplies the per-site payload used by the expanded record accounting. -/
theorem eventually_seed_tapes {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q D : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      ∀ H bodyCap K : ℕ, H ≤ A*(logWidth r n)^D →
        bodyCap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^D →
        let V := GridHosts.tileCount q depth
        let dB := seedDescriptionWidth n r q depth H bodyCap
        (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^(D+3) ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^(D+3) ∧
        dB ≤ literal α n/2 ∧ K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,hv,tails⟩ := eventually_private_directory_fits hα hα' hτ hτ' (D+3)
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget (D+3) (show 0 < τ/2000 by positivity)
  let ω := min (min u v) w
  refine ⟨ω,lt_min (lt_min hu hv) hw,fun A => ?_⟩
  let C : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := (9*A:ℝ)*(C+1)
  have hB : 0 ≤ B := by dsimp [B,C]; positivity
  refine ⟨B,hB,?_⟩
  have short := eventually_le_rounded_width
    (show 1/10+τ/20+τ/2000 < 1-α/3 by linarith) (show 0 < 1-α/3 by linarith)
    (show (0:ℝ) < 1/2 by norm_num) B
  filter_upwards [seed,tails B hB,poly,short,eventually_ge_atTop 1,
    eventually_rpow_gap (show (0:ℝ) < 9/10 by norm_num) (sites (Fin q) 1)] with n seedN tailN polyN shortN hn coverN
  intro r hr rmax depth hd H bodyCap K head body V dB
  let L := logWidth r n
  let θ := (1/10+τ/20:ℝ)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hLN : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hLN
  have hθ : 1 ≤ (n:ℝ)^θ := Real.one_le_rpow hn1 (by dsimp [θ]; positivity)
  have hc := (seedN r hr (batch_mono hn ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd).1
  have hc1 : (seedChannelWidth n r q depth:ℝ)+1 ≤ (C+1)*(n:ℝ)^θ*L^3 := by
    have one := one_le_mul_of_one_le_of_one_le hθ (one_le_pow₀ hl (n:=3))
    change (seedChannelWidth n r q depth:ℝ) ≤ C*(n:ℝ)^θ*L^3 at hc
    linarith
  have raw := seedTape_le n r q depth H bodyCap A L D head body
  have sized : (dB:ℝ) ≤ B*(n:ℝ)^θ*L^(D+3) := calc
    _ ≤ (9*A:ℝ)*((seedChannelWidth n r q depth:ℝ)+1)*L^D := by exact_mod_cast raw
    _ ≤ (9*A:ℝ)*((C+1)*(n:ℝ)^θ*L^3)*L^D := by gcongr
    _ = _ := by rw [pow_add]; dsimp [B]; ring
  have cover : (sites (Fin q) 1:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using coverN : (sites (Fin q) 1:ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (by positivity) hr1)
  have hV := (initial_sites (Fin q) cover).2
  rw [←hd] at hV
  have siteEq : sites (Fin q) (depth+1) = V := by
    dsimp only [V,sites,GridHosts.tileCount]
    simp only [← Nat.card_eq_fintype_card]
  rw [siteEq] at hV
  have total : ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(L:ℝ)^(D+3) := calc
    _ ≤ (r*(n:ℝ)^(9/10:ℝ))*(B*(n:ℝ)^θ*L^(D+3)) := by push_cast; gcongr
    _ = _ := by
      rw [volume, show (1+τ/20:ℝ) = 9/10+θ by dsimp [θ]; ring,Real.rpow_add hn0 (9/10) θ]; ring
  have small := polyN r hr (batch_mono hn (min_le_right _ _) rmax)
  have smallTape : (dB:ℝ) ≤ (1/2:ℝ)*literal α n := calc
    _ ≤ B*(n:ℝ)^θ*(n:ℝ)^(τ/2000) := sized.trans (mul_le_mul_of_nonneg_left small (by positivity))
    _ = B*(n:ℝ)^(θ+τ/2000) := by rw [Real.rpow_add hn0 θ (τ/2000)]; ring
    _ ≤ _ := shortN
  have fit : dB ≤ literal α n/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    exact_mod_cast (show (dB:ℝ)*2 ≤ literal α n by linarith)
  exact ⟨sized,total,fit,tailN r K V dB hr (batch_mono hn ((min_le_left _ _).trans (min_le_right _ _)) rmax) total⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewFieldImage.lean
section

/-! # Physical field representation after exterior sewing and free-port grouping -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort RoutingISA
open scoped Classical

/-- Site and internal-cable columns of a sparse pack, independent of how its
external slots are grouped or subsequently sewn. -/
structure CoreColumns {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    {σ : Type*} (F : Fields s m n C d k w σ) (x : σ → Bool) : Prop where
  /-- Original site placement words. -/
  owner : ∀ v, value (x ∘ F.owner (siteID v)) = (F.cells (cell v)).val
  /-- Old source pointers. -/
  src : ∀ e, value (x ∘ F.ptr (.inl (.inl (edgeID e)))) = (F.sites (siteID (N.src e))).val
  /-- Old destination pointers. -/
  dst : ∀ e, value (x ∘ F.ptr (.inl (.inr (edgeID e)))) = (F.sites (siteID (N.dst e))).val
  /-- Cable width register in each occupied row. -/
  edge : ∀ e, value (x ∘ F.edgeWidth (edgeID e)) = N.width e
  /-- Staging width at each site. -/
  stage : ∀ v, value (x ∘ F.auxWidth (siteID v)) = aux v
  /-- No cable lanes in a vacant old row. -/
  edgeHole : ∀ i ∉ Set.range edgeID, value (x ∘ F.edgeWidth i) = 0
  /-- No staging words in an absent site row. -/
  stageHole : ∀ i ∉ Set.range siteID, value (x ∘ F.auxWidth i) = 0

/-- A previously verified placement supplies all the surviving sparse columns. -/
theorem CoreColumns.of_represents {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {aux : N.Site → ℕ} {siteID : N.Site ↪ Fin s}
    {edgeID : N.Edge ↪ Fin m} {portID : P ↪ Fin n} {σ : Type*} {F : Fields s m n C d k w σ}
    {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x) :
    CoreColumns N cell aux siteID edgeID F x :=
  ⟨h.owner,h.src,h.dst,h.edge,h.stage,h.edgeHole,h.stageHole⟩

/-- The actual layout underlying `BlockHosts.grouped`, with one free block per
team and site and the union of old and true exterior cables. -/
noncomputable abbrev finalLayout {D : ℕ} (p : Params) {P : Type} {N : Network D P (fun _ => 1)}
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P} (h : BlockHosts N phys p.g) :=
  h.bundle.layout.packExternal (fun _ : FreeBlock p.R p.sites => p.g) h.groupOwner

private theorem input_value {σ : Type*} [Fintype σ] (x : σ → Bool) {b : ℕ} (pins : Fin b → σ) :
    value ((constants σ).eval x ∘ (fun j => .inl (pins j))) = value (x ∘ pins) := by
  rw [constants_eval]; rfl

/-- Exact sparse field representation of the sewn terminal pack. Old branch-dependent
columns are read from the incoming frame. The exterior row names depend only on the
retained original block hosts; the same site and edge ordinal maps can feed the prefix
scan, the cable triples and the cell evaluator. -/
theorem sewn_represents {D s old n C d k w : ℕ} (p : Params) (hp : p.Valid)
    {P : Type} {N : Network D P (fun _ => 1)} {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts N phys p.g) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin old)
    {σ : Type*} [Fintype σ] (F : Fields s old n C d k w σ) (x : σ → Bool)
    (core : CoreColumns N cell aux siteID edgeID F x) (name : ℕ → ℕ → ℕ)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (siteID (h.host (u,i)))).val)
    (word : p.g < 2^w) :
    Packing.CellAddressPhysical.Represents (finalLayout p h) cell aux siteID (mergedEdges p hp edgeID)
      finProdFinEquiv.toEmbedding (fields F p name) ((constants σ).eval x) := by
  have bound (c : p.Wires) (side : Bool) :=
    fieldBlock_lt p.literal (2*p.literal+p.R*p.link) p.link p.g p.sites hp.block
      (show p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link by omega) hp.room c side
  have keyLow (c : p.Wires) : name c.1.1.val.1.val c.2.val.1 =
      (F.sites (siteID (h.bundle.endpoint c false))).val :=
    host c.1.1.val.1 c.2.val.1 (bound c false)
  have keyHigh (c : p.Wires) : name c.1.1.val.2.val c.2.val.2 =
      (F.sites (siteID (h.bundle.endpoint c true))).val :=
    host c.1.1.val.2 c.2.val.2 (bound c true)
  constructor
  · intro v; exact (input_value x _).trans (core.owner v)
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inl (finSumFinEquiv (.inl (edgeID e)))))) = (F.sites (siteID (N.src e))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.src e)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inl (finSumFinEquiv (.inr (p.ordinal hp c)))))) = (F.sites (siteID (h.bundle.endpoint c false))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).1,keyLow]
      exact constPins_value x d _ (F.sites _).isLt
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inr (finSumFinEquiv (.inl (edgeID e)))))) = (F.sites (siteID (N.dst e))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.dst e)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inr (finSumFinEquiv (.inr (p.ordinal hp c)))))) = (F.sites (siteID (h.bundle.endpoint c true))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).2.1,keyHigh]
      exact constPins_value x d _ (F.sites _).isLt
  · intro a
    change value ((constants σ).eval x ∘ (fields F p name).ptr (.inr (finProdFinEquiv a))) =
      (F.sites (siteID (h.groupOwner a))).val
    simp only [fields,Equiv.symm_apply_apply,host a.1 a.2.val a.2.isLt]
    exact constPins_value x d _ (F.sites _).isLt
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).edgeWidth (finSumFinEquiv (.inl (edgeID e)))) = N.width e
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.edge e)
    · change value ((constants σ).eval x ∘ (fields F p name).edgeWidth (finSumFinEquiv (.inr (p.ordinal hp c)))) = cableWidth c
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).2.2]
      exact constPins_value x w _ ((pieceWidth_le _ _ hp.block c).trans_lt word)
  · intro v; exact (input_value x _).trans (core.stage v)
  · intro _; exact constPins_value x _ _ word
  · intro i hole
    have inactive := merged_hole p hp edgeID i hole
    rcases key : (finSumFinEquiv.symm i : Fin old ⊕ Fin p.slots) with j|j
    · simp only [key] at inactive
      simp only [fields,key,Sum.elim_inl,input_value]
      exact core.edgeHole j inactive
    · simp only [key] at inactive
      simp only [fields,key,Sum.elim_inr,p.width_unused hp j inactive]
      exact constPins_value x _ _ (Nat.two_pow_pos _)
  · intro i hole; exact (input_value x _).trans (core.stageHole i hole)
  · intro i hole; exact (hole ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewStoredRow.lean
section

/-! # Stored endpoint rows of the sewn and grouped layout

Each occupied exterior interval has the same global ordinal in the appended
arithmetic directory and in the exported Boolean field table. The decoded
team and block are the low endpoint, and the live row's partner and remote
block are the high endpoint of that very cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing
open scoped Classical

variable (p : Params) (hp : p.Valid) {E : Type*} {old : ℕ} (previous : E ↪ Fin old)

/-- The new cable ID in the physical scan is the same global ordinal used
by the arithmetic four-slot reader after the old reserved rectangle. -/
theorem merged_pieceOrdinal (c : p.Wires) :
    mergedEdges p hp previous (.inr c) =
      FourSlot.pieceOrdinal old p.sites hp.block hp.small
        (show p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link by omega) hp.room c := rfl

/-- Splitting the global physical ID selects the appended field at the
real cable's local directory ordinal. -/
theorem merged_pieceSlot (c : p.Wires) :
    finSumFinEquiv.symm (mergedEdges p hp previous (.inr c)) = Sum.inr (p.ordinal hp c) :=
  finSumFinEquiv.symm_apply_apply (Sum.inr (p.ordinal hp c) : Fin old ⊕ Fin p.slots)

/-- Arithmetic decoding of the global ID agrees with the physical low team,
its site block, and the two selected probes. -/
theorem merged_pieceDecode (c : p.Wires) :
    let idx := (mergedEdges p hp previous (.inr c)).val-old
    idx/4/p.sites = c.1.1.val.1.val ∧ idx/4%p.sites = c.2.val.1 ∧
      idx%4/2 = (FourSlot.rightProbe c).toNat ∧ idx%4%2 = (FourSlot.nextBlock c).toNat :=
  FourSlot.appendedSlot_decode old _ _ _ _

/-- The Boolean row at the cable's true ID, including the decoded remote
partner block and the physical first offset inside the shared field. -/
theorem Params.record_ordinal (c : p.Wires) :
    p.record (p.ordinal hp c) =
      ⟨true,c.1.2.val,(fieldRank c.1.1 false).val,c.1.1.val.2.val,c.2.val.2,
        (pieceBounds _ _ c).1,cableWidth c⟩ := by
  have key : p.key (p.ordinal hp c) = FourSlot.index p.sites hp.block (by omega) hp.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  unfold Params.record
  rw [key]
  exact FourSlot.row_index c hp.block hp.small (by omega)

/-- Every unoccupied exterior directory row has canonical zero pointers and
width, even if its arithmetic probe computes nonzero candidate fields. -/
theorem Params.empty_fields (name : ℕ → ℕ → ℕ) (j : Fin p.slots)
    (unused : j ∉ Set.range (p.ordinal hp)) :
    (p.record j).live = false ∧ p.pointer name j false = 0 ∧
      p.pointer name j true = 0 ∧ p.width j = 0 := by
  have live : (p.record j).live = false := by
    cases h : (p.record j).live with
    | false => rfl
    | true =>
      obtain ⟨c,hc⟩ := (FourSlot.row_live_iff hp.block hp.small (by omega) hp.room (p.key j)).mp h
      exact False.elim (unused ⟨c,(FourSlot.slotOrdinal _ _).symm.injective
        (((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans hc)⟩)
  simp [live,Params.pointer,Params.width]

variable {D : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P} (h : BlockHosts N phys p.g)

/-- The decoded source and destination addresses name the two actual retained
hosts in the grouped network, and the stored width is its physical cable width. -/
theorem endpoint_fields (c : p.Wires) :
    let j := p.ordinal hp c
    let row := p.record j
    ∃ partner : Fin (p.R+1), partner.val = row.partner ∧
      (finalLayout p h).src (.inr c) = h.host ((p.key j).1,(p.key j).2.1.val) ∧
      (finalLayout p h).dst (.inr c) = h.host (partner,row.remote) ∧
      (finalLayout p h).width (.inr c) = p.width j := by
  let j := p.ordinal hp c
  have key : p.key j = FourSlot.index p.sites hp.block (by omega) hp.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  dsimp only
  refine ⟨c.1.1.val.2,?_,?_,?_,?_⟩
  · exact (congrArg FourSlot.Row.partner (p.record_ordinal hp c)).symm
  · rw [show p.key (p.ordinal hp c) = _ from key]
    rfl
  · exact congrArg (fun row : FourSlot.Row => h.host (c.1.1.val.2,row.remote)) (p.record_ordinal hp c).symm
  · exact (p.ordinal_fields hp (fun _ _ => 0) c).2.2.symm

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewFieldFrame.lean
section

/-! # Composition of the public sewn fields with the retained-history Boolean frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical VPVNP.VerifierNetwork

/-- Exposing fine lanes for the contraction retains every *internal* sparse field.
No fine-lane directory is created or read. -/
theorem CoreColumns.fine {D s old n C d k w : ℕ} {A P : Type} {width : A → ℕ}
    {L : Network D A width} (lane : P ↪ Σ a, Fin (width a)) {cell : L.Site → Fin C} {aux : L.Site → ℕ}
    {siteID : L.Site ↪ Fin s} {edgeID : L.Edge ↪ Fin old} {σ : Type*} {F : Fields s old n C d k w σ}
    {x : σ → Bool} (h : CoreColumns L cell aux siteID edgeID F x) :
    CoreColumns (FineView.layout L lane) cell aux siteID edgeID F x :=
  ⟨h.owner,h.src,h.dst,h.edge,h.stage,h.edgeHole,h.stageHole⟩

/-- Add the sewn-field pins to a true public history frame. The dynamic internal
data is shared, and only two additional constant Boolean gates are needed. -/
noncomputable def withSewnFields {σ γ : Type*} [Fintype σ] [Fintype γ]
    (source : Frame γ σ) : Frame γ (σ ⊕ Bool) := (constants σ).subst source

/-- The composed gate count charges the entire prior public history. -/
theorem withSewnFields_size {σ γ : Type*} [Fintype σ] [Fintype γ] (source : Frame γ σ) :
    (withSewnFields source).size ≤ source.size+2 := by
  rw [withSewnFields,Frame.subst_size]
  exact Nat.add_le_add_left (constants_size _) _

/-- From the original compressed pack's already checked sparse field representation,
the composite public Boolean frame represents the actual physically sewn and
grouped network, with the exact same internal gate sharing and physical slot order. -/
theorem frame_represents {D s old n C d k w : ℕ} (p : Params) (hp : p.Valid)
    {A P : Type} {bits : A → ℕ} (L : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts (FineView.layout L lane) phys p.g) (cell : L.Site → Fin C) (aux : L.Site → ℕ)
    (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin old) (portID : A ↪ Fin n)
    {σ γ : Type*} [Fintype σ] [Fintype γ] (F : Fields s old n C d k w σ) (source : Frame γ σ) (y : γ → Bool)
    (checked : Represents L cell aux siteID edgeID portID F (source.eval y)) (name : ℕ → ℕ → ℕ)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (siteID (h.host (u,i)))).val)
    (word : p.g < 2^w) :
    Represents (finalLayout p h) cell aux siteID (mergedEdges p hp edgeID)
      finProdFinEquiv.toEmbedding (fields F p name) ((withSewnFields source).eval y) := by
  have vals : (withSewnFields source).eval y = (constants σ).eval (source.eval y) :=
    funext fun i => Frame.subst_eval _ _ y i
  rw [vals]
  exact sewn_represents p hp h cell aux siteID edgeID F _ ((CoreColumns.of_represents checked).fine lane)
    name host word

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalEndpointFields.lean
section

/-! # Physical endpoint fields at an intermediate stored history node

The incidence scan reads cable names and widths directly from the current
assigned rows. Port attachment numbers and widths are fixed by the public
tree rectangle. No staging widths or physical cell labels are inputs to
the scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.Inherited.Views
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open private storedSite_occupied from OAI.Computability.BorderVNP.ShortenPublicEndpointDense
open scoped Classical

variable {D V E n k w : ℕ} {P B σ : Type*} {bits : P → ℕ} [Fintype σ]
variable (vf : V ≤ 2^k) (read : Inputs B V E k w → σ) (host width : Fin n → ℕ)

/-- Aliases to the emitted cable rows, with constant bits for the stable
external attachment pointers. Singleton-site incidence ignores the owner
and staging-width selectors. -/
def endpointFields : Fields V E n 1 k 0 w (σ ⊕ Bool) where
  sites := Fin.castLEEmb vf
  cells := Fin.castLEEmb (by decide)
  owner _ _ := .inr false
  ptr
    | .inl (.inl i),j => .inl (read (.inr (i,.inr (true,j))))
    | .inl (.inr i),j => .inl (read (.inr (i,.inr (false,j))))
    | .inr i,j => .inr ((host i).testBit (k-1-j.val))
  edgeWidth i j := .inl (read (.inr (i,.inl j)))
  auxWidth _ _ := .inr false
  portWidth i j := .inr ((width i).testBit (w-1-j.val))

/-- Endpoint readiness is inherited from the true public rows, independently
of any auxiliary-width invariant. -/
theorem named_endpoints (N : Network D P bits) (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E)
    (dummy : Fin E → N.Site) (port : P ↪ Fin n) (x : σ → Bool)
    (names : Shortening.PublicEndpoints.Represents N site edge dummy (x ∘ read))
    (addr : ∀ p, host (port p) = (site (N.attach p)).val)
    (sizes : ∀ p, width (port p) = bits p) (fits : ∀ i, width i < 2^w)
    (holes : ∀ i ∉ Set.range port, width i = 0) :
    EndpointData N (endpointFields vf read host width) site edge port ((constants σ).eval x) := by
  have location (e : N.Edge) (side : Bool) :
      value (fun j => x (read (.inr (edge e,.inr (side,j))))) =
        (site (if side then N.src e else N.dst e)).val :=
    (names.addresses _ _).trans (congrArg Fin.val (storedSite_occupied ..))
  constructor
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e true
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e false
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,
      ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [addr,Nat.mod_eq_of_lt ((site (N.attach p)).isLt.trans_le vf)]
  · intro e
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths (edge e)).trans (Packing.Names.width_slot N edge dummy e)
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),sizes]
  · intro i hi
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths i).trans (Packing.Names.unused_row N edge dummy i hi).2.2
  · intro i hi
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits i),holes i hi]

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingWideFields.lean
section

/-! # Publishing narrow history widths alongside wider geometry controls

The original route and private-program widths remain on the history's own
word wires. The geometry emitter can use a larger word for cell addresses,
task controls and packet offsets by connecting high-order bits to its
already available false input. Cell and site IDs keep their original keys.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open Crossing CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew.FieldExport
open private extend extend_value extend_map from OAI.Computability.BorderVNP.PackedBankProfiles

variable {σ : Type*} {s m n C d k w b : ℕ} (F : Fields s m n C d k w σ)

/-- Zero-extend an unsigned MSB-first word by connecting existing pins. -/
def widthPins (h : w≤b) (zero : σ) (a : Fin w → σ) (j : Fin b) : σ :=
  extend zero a (b-w) (Fin.cast (by omega) j)

/-- The integer on the extended pins equals the original integer. -/
theorem widthPins_value (h : w≤b) (zero : σ) (a : Fin w → σ) (x : σ → Bool) (hz : x zero=false) :
    value (x ∘ widthPins h zero a) = value (x ∘ a) := by
  have atWidth (v : ℕ) (eq : b=w+v) :
      value (x ∘ fun j : Fin b => extend zero a v (Fin.cast eq j)) = value (x ∘ a) := by
    subst b
    change value (x ∘ extend zero a v) = _
    rw [extend_map,hz,extend_value]
  exact atWidth (b-w) (by omega)

/-- Width extension does not add gates to the public source. Site and cell
keys, pointers, and all attachment maps are forwarded directly. -/
def Fields.widenWidths (h : w≤b) (zero : σ) : Fields s m n C d k b σ :=
  { F with edgeWidth := fun e => widthPins h zero (F.edgeWidth e)
           auxWidth := fun v => widthPins h zero (F.auxWidth v)
           portWidth := fun p => widthPins h zero (F.portWidth p) }

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    [Fintype σ]

omit [Fintype σ] in
/-- The same true network, staging sizes and sparse holes are represented
at the chosen external geometry width, including every unused pointer row. -/
theorem widened_represents (h : w≤b) (zero : σ) (x : σ → Bool) (hz : x zero=false)
    (rep : Represents N cell aux site edge port F x) :
    Represents N cell aux site edge port (F.widenWidths h zero) x := by
  refine ⟨rep.owner,rep.src,rep.dst,rep.attach,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Fields.widenWidths,widthPins_value h zero _ x hz]
  exacts [rep.edge,rep.stage,rep.port,rep.edgeHole,rep.stageHole,rep.portHole]

/-- The shared sewn source supplies the required false input automatically. -/
theorem sewn_widened_represents {γ : Type*} [Fintype γ] (B : Fields s m n C d k w (σ ⊕ Bool))
    (source : Frame γ σ) (y : γ → Bool) (h : w≤b)
    (rep : Represents N cell aux site edge port B ((withSewnFields source).eval y)) :
    Represents N cell aux site edge port (B.widenWidths h (.inr false)) ((withSewnFields source).eval y) := by
  apply widened_represents B N cell aux site edge port h (.inr false) _ _ rep
  simp only [withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inr,id_eq]

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedLayerInputs.lean
section

/-! # Reading old and successor incidence data for a shortening epoch

Two address scans and two batched site lookups are shared by every inherited
endpoint row. The band table is the public clipped-interval circuit. No query
inspects any one-copy private factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit
open ParseBatchSort VPVNP.VerifierNetwork PackedHistogram
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]

/-- All previously computed incidence and extent columns shared in this sparse pass. -/
abbrev Table (σ : Type*) (s old np seeds w : ℕ) :=
  σ ⊕ ((CellAddressViews.View s old np s × Fin w) ⊕
    ((CellAddressViews.View (siteCapacity e s seeds) (edgeCapacity e old seeds) np (siteCapacity e s seeds) × Fin w) ⊕
     (((Fin old × Band D) × CutCircuit.Result × Fin w) ⊕ ((End old np × Fin w) ⊕ (End old np × Fin w)))))

variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)

/-- One batched lookup for all cable ends and ports, using the stable old site-name table. -/
noncomputable def prefixFrame (field : Fin s → Fin w → σ) : Frame σ (End old np × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (End old np)) oldF.sites (fun v j => .input (field v j))
    (fun u j => .input (oldF.ptr u j))

/-- Exact extent or private width of the site named by a real endpoint. -/
theorem prefix_value (field : Fin s → Fin w → σ) (x : σ → Bool) (v : Fin s) (u : End old np)
    (h : value (x ∘ oldF.ptr u) = (oldF.sites v).val) :
    value (fun j => (prefixFrame oldF field).eval x (u,j)) = value (x ∘ field v) :=
  PackedLookup.lookup_value _ _ _ _ x u v h

/-- Preserve the upstream raw pins, and compute the singleton-cell starts and both site prefixes. -/
noncomputable def table : Frame σ (Table e σ s old np seeds w) :=
  (parallelFrame (Views.frame oldF) (parallelFrame (Views.frame newF)
    (parallelFrame cut (parallelFrame (prefixFrame oldF work) (prefixFrame oldF extent))))).withInput

/-- Size is additive in the actual two scans, two lookups and the one clip pass. -/
theorem table_size : (table e oldF newF cut work extent).size =
    (Views.frame oldF).size + ((Views.frame newF).size + (cut.size + ((prefixFrame oldF work).size +
      (prefixFrame oldF extent).size))) := by simp [table]

variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)

/-- Concrete wire names in the joined old/new address and clipped-interval table. -/
def tableFields : Fields (old := old) (np := np) (seeds := seeds) (d := d) (w := w) e (Table e σ s old np seeds w) where
  occupied i := .inl (occupied i)
  portUsed := portUsed
  successor i := .inl (successor i)
  pointer u j := .inl (oldF.ptr u j)
  oldView u j := .inr (.inl (.inl u,j))
  newView u j := .inr (.inr (.inl (.inl u,j)))
  cut r a j := .inr (.inr (.inr (.inl (r,a,j))))
  portWidth p j := .inl (oldF.portWidth p j)
  work u j := .inr (.inr (.inr (.inr (.inl (u,j)))))
  extent u j := .inr (.inr (.inr (.inr (.inr (u,j)))))

/-- Executable inherited operand frame assembled on the same branch's old and sewn directories. -/
noncomputable def inputs : Frame σ (Row old D np × Column d w) :=
  (source e (tableFields e oldF occupied portUsed successor)).subst (table e oldF newF cut work extent)

/-- The public two-epoch reader charges every shared lookup and scan once. -/
theorem inputs_size : (inputs e oldF newF cut work extent occupied portUsed successor).size ≤
    (table e oldF newF cut work extent).size + Fintype.card (Row old D np)*(1+d+6*w)*(30*d+16) := by
  simpa only [inputs,Frame.subst_size] using Nat.add_le_add_left
    (source_size e (tableFields e oldF occupied portUsed successor)) (table e oldF newF cut work extent).size

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedLayerEndpoints.lean
section

/-! # Physical endpoint chosen for each inherited interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open private cut from OAI.Computability.BorderVNP.PackedBankInheritedRead
open scoped Classical

variable {D m old np seeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (oldID : p.layout.Edge ↪ Fin old) (seed : A ↪ Fin seeds)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "nextID" => outputRows e p bin perm positive first q oldID seed

/-- Occupancy of the source hook candidate distinguishes selected and retained old bands. -/
theorem candidate_zero (z : p.layout.Edge) (b : Band D) :
    bandCandidate e seeds 0 (oldID z) b ∈ Set.range nextID ↔
      (z,b) ∈ (partition p.layout bin perm m).selected := by
  change bandCandidate e seeds 0 (oldID z) b ∈ Set.range (edgeRows e p bin perm oldID seed) ↔ _
  rw [bandCandidate_mem_iff e p bin perm oldID seed]
  constructor
  · rintro ⟨u,hu,ht⟩
    obtain rfl := oldID.injective hu
    exact ht.mpr (by decide)
  · intro h
    exact ⟨z,rfl,iff_of_true h (by decide)⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The dynamic hook mux selects the canonical endpoint of the actual sewn cable,
also at source-first self-loops and retained destination ends. -/
theorem chosen_end (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    let side := decide (p.layout.src z.val = v)
    let new := oldBandWire e p bin perm positive first q v z b
    (if (z.val,b) ∈ (partition p.layout bin perm m).selected then
      edgeEnd (n := np) (bandCandidate e seeds (if side then 0 else 1) (oldID z.val) b) true
    else edgeEnd (bandCandidate e seeds 2 (oldID z.val) b) side) =
      edgeEnd (nextID new.val) (decide ((G).src new.val = .inl v)) := by
  intro side new
  by_cases h : (z.val,b) ∈ (partition p.layout bin perm m).selected
  · let c : ↥((partition p.layout bin perm m).selected) := ⟨(z.val,b),h⟩
    by_cases hs : p.layout.src z.val = v
    · have hz : new.val = .inl (.inl c) := by simp only [new,oldBandWire,cut,h,hs,dite_true]; rfl
      have ends : (G).src new.val = .inl v := by rw [hz]; exact congrArg Sum.inl hs
      rw [ite_eq_left h,decide_eq_true ends,hz]
      rw [show side = true from decide_eq_true hs]
      change edgeEnd (n := np) (bandCandidate e seeds 0 (oldID c.val.1) c.val.2) true =
        edgeEnd ((edgeRows e p bin perm oldID seed) (.inl (.inl c))) true
      exact congrArg (fun n => edgeEnd (n := np) n true)
        (hook_candidate e p bin perm oldID seed c).1.symm
    · have hz : new.val = .inl (.inr c) := by simp only [new,oldBandWire,cut,h,hs,dite_true,dite_false]; rfl
      have ends : (G).src new.val = .inl v := by rw [hz]; exact congrArg Sum.inl (z.property.resolve_left hs)
      rw [ite_eq_left h,decide_eq_true ends,hz]
      rw [show side = false from decide_eq_false hs]
      change edgeEnd (n := np) (bandCandidate e seeds 1 (oldID c.val.1) c.val.2) true =
        edgeEnd ((edgeRows e p bin perm oldID seed) (.inl (.inr c))) true
      exact congrArg (fun n => edgeEnd (n := np) n true)
        (hook_candidate e p bin perm oldID seed c).2.symm
  · let c : {u : (SeedIntervals.layout p.layout bin perm m).Edge // u ∉ (partition p.layout bin perm m).selected} :=
      ⟨(z.val,b),h⟩
    have hz : new.val = .inr (.inl c) := by simp only [new,oldBandWire,cut,h,dite_false]; rfl
    have ends : (G).src new.val = .inl (p.layout.src z.val) := by rw [hz]; rfl
    have sideEq : decide ((G).src new.val = .inl v) = side := by
      rw [ends]
      simp [side]
      exact ⟨Sum.inl.inj,congrArg Sum.inl⟩
    rw [ite_eq_right h,sideEq,hz]
    change edgeEnd (n := np) (bandCandidate e seeds 2 (oldID c.val.1) c.val.2) side =
      edgeEnd ((edgeRows e p bin perm oldID seed) (.inr (.inl c))) side
    exact congrArg (fun n => edgeEnd (n := np) n side) (retained_candidate e p bin perm oldID seed c).symm

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedLayerCuts.lean
section

/-! # Genuine source of the old interval lengths and starts

The physical cut pass runs on the old sparse names and uses their dense order.
Its start and span columns are exactly those of the saved presentation consumed
by the subsequent combining operation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals CutCircuit DirectoryCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D M m : ℕ} [NeZero D] {K P : Type*} {A : Type} {bits : P → ℕ} (pack : Pack D P bits K)
variable (slot : pack.layout.Edge ↪ Fin M) (bin : pack.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A)

/-- Renaming a bin changes neither the clipped start, the span, nor the selected ordinal. -/
theorem live_prior (sourceName name : A → ℕ) (z : pack.layout.Edge) (b : Band D) (r : CutCircuit.Result) :
    r.read (liveDescriptor pack.layout slot bin perm m sourceName z b) =
    r.read (priorDescriptor (m := m) (densePack pack slot) (denseBin pack.layout slot bin) perm name
      (Names.denseSlot pack.layout slot z) b) := by
  have label : denseBin pack.layout slot bin (Names.denseSlot pack.layout slot z) = bin z := by simp [denseBin]
  cases hz : bin z with
  | none =>
    rw [live_frozen _ _ _ _ _ _ z hz b]
    unfold priorDescriptor
    split
    · rfl
    · rename_i a h
      cases h.symm.trans (label.trans hz)
  | some a =>
    rw [live_charged _ _ _ _ _ _ z a hz b]
    unfold priorDescriptor
    split
    · rename_i h
      cases h.symm.trans (label.trans hz)
    · rename_i c h
      obtain rfl := Option.some.inj (h.symm.trans (label.trans hz))
      cases r <;> rfl

/-- The clipped public operand frame for all dense-save sites is fixed before the
old layout, private tables, placement and branch are supplied. -/
theorem exists_priorFrame (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ ((Fin M × Band D) × CutCircuit.Result × Fin w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C E k w +
          M*Fintype.card (Band D)*(48*w)+1+M*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ∀ {K P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (slot : pack.layout.Edge ↪ Fin M)
          (bin : pack.layout.Edge → Option A) (name : A → ℕ) (x : σ → Bool),
          PublicPopulation.Represents p pack.layout bin slot code x →
          (∀ a, count pack.layout bin a < 2^w) → (∀ z, value (x ∘ p.width (slot z)) = pack.layout.width z) →
          ∀ z b r, value (fun j => f.eval x ((denseRows pack.layout slot z,b),r,j)) =
            r.read (priorDescriptor (m := m) (densePack pack slot) (denseBin pack.layout slot bin) perm name z b) := by
  obtain ⟨C,E,frames⟩ := live_cut_frames D m hm
  refine ⟨C,E,?_⟩
  intro M k w A σ _ _ p code perm
  obtain ⟨f,hf,he⟩ := frames M k w p code perm
  refine ⟨f,hf,?_⟩
  intro K P bits pack slot bin name x rep cap widths z b r
  obtain ⟨u,rfl⟩ := (Names.denseSlot pack.layout slot).surjective z
  have h := (he pack.layout bin slot x rep cap widths u b r).trans
    (live_prior (m := m) pack slot bin perm (fun a => (code a).val) name u b r)
  simpa [denseRows] using h

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedLayerPhysical.lean
section

/-! # Reading a retained site's actual clipped command from the two public directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "nextSite" => siteRows e p siteID seed
local notation3 "nextID" => outputRows e p bin perm positive first q oldID seed
local notation3 "src" => inputs e oldF newF cut work extent occupied portUsed successor
local notation3 "F" => tableFields e oldF occupied portUsed successor
variable {x : σ → Bool} (oldData : Views.EndpointData p.layout oldF siteID oldID portID x)
variable (newData : Views.EndpointData (output e p bin perm positive first q).layout newF
  (siteRows e p siteID seed) (outputRows e p bin perm positive first q oldID seed) portID x)
variable (oldFits : ∀ v, incoming p.layout v < 2^w) (newFits : ∀ v, incoming (output e p bin perm positive first q).layout v < 2^w)
variable (states : p.layout.Site → Site)
variable (workRead : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
variable (extentRead : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
variable (cuts : ∀ z b a, value (fun j => cut.eval x ((oldID z,b),a,j)) =
  a.read (priorDescriptor (m := m) p bin perm binName z b))
variable (success : ∀ i, x (successor i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q oldID seed))

local notation3 "st" => (table e oldF newF cut work extent).eval x

omit [NeZero D] [Field K] [Fintype P] [Fintype σ] in
include oldData in
/-- The source-first name of a real local interval points to its actual owner. -/
theorem named_pointer (v : p.layout.Site) (r : LayerRow p v) :
    value (x ∘ oldF.ptr (endpoint (name p oldID portID v r))) = (oldF.sites (siteID v)).val := by
  rcases r with ⟨z,b⟩ | u
  · change value (x ∘ oldF.ptr (edgeEnd (oldID z.val) (decide (p.layout.src z.val = v)))) = _
    by_cases h : p.layout.src z.val = v
    · simpa [edgeEnd,h] using oldData.src z.val
    · have hd := z.property.resolve_left h
      simpa [edgeEnd,h,hd] using oldData.dst z.val
  · change value (x ∘ oldF.ptr (.inr (portID u.val))) = _
    simpa only [u.property] using oldData.attach u.val

/-- Numeric values emitted at a fixed rectangle slot by the assembled sparse reader. -/
noncomputable def readArgs (r : Row old D np) (a : Arg) := value (fun j => (src).eval x (r,.inr (.inr (a,j))))

omit [NeZero D] in
private theorem readArgs_eq (r : Row old D np) (a : Arg) :
    readArgs e oldF newF cut work extent occupied portUsed successor (x := x) r a = argValue e F st r a := by
  simp only [readArgs,inputs,Frame.subst_eval,source_value]

local notation3 "args" => readArgs e oldF newF cut work extent occupied portUsed successor (x := x)
local notation3 "sl" => layerSlice e p bin perm binName positive first q

omit [NeZero D] [Fintype P] in
include oldData workRead extentRead in
private theorem site_prefixes (v : p.layout.Site) (r : LayerRow p v) :
    args (name p oldID portID v r) .work = (states v).work ∧
    args (name p oldID portID v r) .extent = (states v).size := by
  let u := endpoint (name p oldID portID v r)
  have hu := named_pointer oldF p siteID oldID portID oldData v r
  have hw := prefix_value oldF work x (siteID v) u hu
  have ht := prefix_value oldF extent x (siteID v) u hu
  simp only [readArgs_eq,argValue,tableFields,Function.comp_def,table,Frame.withInput_eval_inr,parallelFrame_eval_inr,
    parallelFrame_eval_inl]
  exact ⟨hw.trans (workRead v),ht.trans (extentRead v)⟩

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
include oldData newData oldFits newFits cuts success in
private theorem slice_args (v : p.layout.Site) (r : LayerRow p v) :
    let nr := name p oldID portID v r
    let slice := sl v oldID nextID portID r
    args nr .oldBase + args nr .clip = slice.oldStart ∧
      args nr .newBase = slice.newStart ∧ args nr .width = slice.width := by
  intro nr slice
  rcases r with ⟨z,b⟩ | u
  · let side := decide (p.layout.src z.val = v)
    let new := oldBandWire e p bin perm positive first q v z b
    let desc := priorDescriptor (m := m) p bin perm binName z.val b
    let sel := (z.val,b) ∈ (partition p.layout bin perm m).selected
    have hs : x (successor (bandCandidate e seeds 0 (oldID z.val) b)) = true ↔ sel :=
      (success _).trans (candidate_zero e p bin perm positive first q oldID seed z.val b)
    let address : End (edgeCapacity e old seeds) np :=
      if sel then edgeEnd (bandCandidate e seeds (if side then 0 else 1) (oldID z.val) b) true
      else edgeEnd (bandCandidate e seeds 2 (oldID z.val) b) side
    have addr : address = edgeEnd (nextID new.val) (decide ((G).src new.val = .inl v)) :=
      chosen_end e p bin perm positive first q oldID seed v z b
    have hn : value (fun j => (Views.frame newF).eval x (.inl address,j)) = wireStart G nextID portID (.inl v) new := by
      rw [addr]
      exact Views.incident_value G newF nextSite nextID portID newData newFits (.inl v) new
    have ho := Views.incident_value p.layout oldF siteID oldID portID oldData oldFits v z
    have hc : value (fun j => cut.eval x ((oldID z.val,b),.start,j)) = desc.localStart := cuts z.val b .start
    have hw : value (fun j => cut.eval x ((oldID z.val,b),.span,j)) = desc.span := cuts z.val b .span
    simp only [nr,slice,layerSlice,readArgs_eq,name,Function.Embedding.coeFn_mk,argValue,endpoint,tableFields,
      table,Function.comp_def,Frame.withInput_eval_inr,Frame.withInput_eval_inl,parallelFrame_eval_inr,parallelFrame_eval_inl,
      Sum.elim_inl,hs]
    refine ⟨congrArg₂ (· + ·) ho hc,?_,hw⟩
    by_cases hsel : sel <;> simpa only [address,hsel,ite_true,ite_false,side,new] using hn
  · have ho := Views.attached_value p.layout oldF siteID oldID portID oldData oldFits v u
    have hn := Views.attached_value G newF nextSite nextID portID newData newFits (.inl v)
      (portOfOld e p bin perm positive first q v u)
    simp only [nr,slice,layerSlice,readArgs_eq,name,Function.Embedding.coeFn_mk,argValue,endpoint,tableFields,
      table,Function.comp_def,Frame.withInput_eval_inr,Frame.withInput_eval_inl,parallelFrame_eval_inr,parallelFrame_eval_inl,
      Sum.elim_inr,Nat.add_zero]
    exact ⟨ho,hn,oldData.port u.val⟩

include oldData newData oldFits newFits workRead extentRead cuts success in
/-- The emitted command is precisely the site's genuine retained clipped record, in
its immutable local coordinates. -/
theorem input_command (v : p.layout.Site) (r : LayerRow p v) :
    command (args (name p oldID portID v r)) =
    (sl v oldID nextID portID r).record (states v) := by
  have hh := site_prefixes e oldF newF cut work extent occupied portUsed successor p siteID oldID portID oldData states
    workRead extentRead v r
  have hv := slice_args e oldF newF cut work extent occupied portUsed successor p bin perm binName positive first q
    siteID oldID portID seed oldData newData oldFits newFits cuts success v r
  dsimp only at hv
  simp only [command,Slice.record,hh.1,hh.2,hv.1,hv.2.1,hv.2.2]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedLayerActive.lean
section

/-! # Exact enable and owner bits of inherited sparse rows

The physical flags exclude unoccupied edges and ports. A present loop uses only its
source column. For every retained site the remaining columns with its pointer key
are exactly its incident cable bands and attached external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 "src" => inputs e oldF newF cut work extent occupied portUsed successor

variable {x : σ → Bool}

/-- Boolean predicate applied to the actual enable wire and owner word of a rectangular slot. -/
noncomputable def selectedAt (key : ℕ) (r : Row old D np) : Bool :=
  (src).eval x (r,.inl ()) && decide (value (fun j => (src).eval x (r,.inr (.inl j))) = key)

private theorem owner (r : Row old D np) :
    value (fun j => (src).eval x (r,.inr (.inl j))) = value (x ∘ oldF.ptr (endpoint r)) := by
  simp only [inputs,Frame.subst_eval,source_owner,tableFields,table,Frame.withInput_eval_inl,Function.comp_def]

private theorem edge_live (i : Fin old) (b : Band D) (side : Bool) :
    (src).eval x (.inl ((i,b),side),.inl ()) = true ↔ x (occupied i) = true ∧
      (side = true ∨ value (x ∘ oldF.ptr (.inl (.inl i))) ≠ value (x ∘ oldF.ptr (.inl (.inr i)))) := by
  simp only [inputs,Frame.subst_eval,source_live,tableFields,table,Frame.withInput_eval_inl,Function.comp_def]

private theorem port_live (i : Fin np) : (src).eval x (.inr i,.inl ()) = portUsed i := by
  simp only [inputs,Frame.subst_eval,source_port_live,tableFields]

variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (data : Views.EndpointData p.layout oldF siteID oldID portID x)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID)
variable (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID)

omit [Fintype P] in
include data used ports in
/-- A physical source is enabled for a retained site exactly when it is one of that
site's canonical names. The criterion handles all inactive holes and both ends of loops. -/
theorem selectedAt_iff (v : p.layout.Site) (r : Row old D np) :
    selectedAt e oldF newF cut work extent occupied portUsed successor (x:=x) (oldF.sites (siteID v)).val r = true ↔
      ∃ a, name p oldID portID v a = r := by
  simp only [selectedAt,Bool.and_eq_true,decide_eq_true_eq,owner]
  have eqSite (a b : p.layout.Site) :
      (oldF.sites (siteID a)).val = (oldF.sites (siteID b)).val ↔ a=b := by
    simp only [Fin.val_inj,oldF.sites.injective.eq_iff,siteID.injective.eq_iff]
  rcases r with ⟨⟨i,b⟩,side⟩ | i
  · rw [edge_live]
    constructor
    · rintro ⟨⟨alive,nonloop⟩,key⟩
      obtain ⟨z,rfl⟩ := (used _).mp alive
      rw [data.src,data.dst] at nonloop
      cases side
      · have hd := (eqSite _ _).mp ((data.dst z).symm.trans key)
        have hs : p.layout.src z ≠ v := by
          intro h; rcases nonloop with bad | diff
          · cases bad
          · exact diff ((eqSite _ _).mpr (h.trans hd.symm))
        refine ⟨.inl (⟨z,.inr hd⟩,b),?_⟩
        change Sum.inl ((oldID z,b),decide (p.layout.src z = v)) = _
        rw [decide_eq_false hs]
      · have hs := (eqSite _ _).mp ((data.src z).symm.trans key)
        refine ⟨.inl (⟨z,.inl hs⟩,b),?_⟩
        change Sum.inl ((oldID z,b),decide (p.layout.src z = v)) = _
        rw [decide_eq_true hs]
    · rintro ⟨⟨z,b'⟩ | u,eqn⟩
      · change Sum.inl ((oldID z.val,b'),decide (p.layout.src z.val = v)) = Sum.inl ((i,b),side) at eqn
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Prod.mk.inj (Sum.inl.inj eqn)
        have alive := (used _).mpr ⟨z.val,rfl⟩
        by_cases hs : p.layout.src z.val = v
        · exact ⟨⟨alive,.inl (decide_eq_true hs)⟩,by simpa [endpoint,edgeEnd,hs] using data.src z.val⟩
        · have hd := z.property.resolve_left hs
          have hn : value (x ∘ oldF.ptr (.inl (.inl (oldID z.val)))) ≠
              value (x ∘ oldF.ptr (.inl (.inr (oldID z.val)))) := by
            rw [data.src,data.dst]; exact fun h => hs (((eqSite _ _).mp h).trans hd)
          exact ⟨⟨alive,.inr hn⟩,by simpa [endpoint,edgeEnd,hs,hd] using data.dst z.val⟩
      · cases eqn
  · rw [port_live]
    constructor
    · rintro ⟨alive,key⟩
      obtain ⟨a,rfl⟩ := (ports _).mp alive
      have h := (eqSite _ _).mp ((data.attach a).symm.trans key)
      exact ⟨.inr ⟨a,h⟩,rfl⟩
    · rintro ⟨⟨z,b'⟩ | u,eqn⟩
      · cases eqn
      · change Sum.inr (portID u.val) = Sum.inr i at eqn
        obtain rfl := Sum.inr.inj eqn
        exact ⟨(ports _).mpr ⟨u.val,rfl⟩,by simpa [endpoint,u.property] using data.attach u.val⟩

include data used ports in
/-- Stable filtering of the actual circuit's flags and pointer keys returns the exact
local ordered rectangle names, with each eligible slot once. -/
theorem selectedAt_names (v : p.layout.Site) :
    let keep := selectedAt e oldF newF cut work extent occupied portUsed successor (x:=x) (oldF.sites (siteID v)).val
    ((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm =
      List.ofFn (fun i => name p oldID portID v (index p oldID portID v i)) :=
  filtered_names p oldID portID v _ (selectedAt_iff e oldF newF cut work extent occupied portUsed successor
    p siteID oldID portID data used ports v)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnFieldPortCover.lean
section

/-! # Combining retained cable and free-word interval rows at a sewn site

Each unchanged physical cable has one affine interval. Each old grouped
port contributes its genuine local list of free, linked and zero intervals.
The source directory converts these word offsets to absolute old input
ordinals, including loop edges and zero-width words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped BigOperators Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (v : N.Site)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port v

/-- The actual old physical wire occupies one interval at its new named sparse row. -/
noncomputable def wireInterval (e : Incident N v) : Interval :=
  ⟨wireStart N oldEdge oldPort v e,N.width e.val,
    some (wireStart out edge port v ⟨.inl e.val,e.property⟩)⟩

/-- Relocate an individual port's within-word interval to the actual old incidence ordinal. -/
def atOffset (start : ℕ) (p : Interval) : Interval := ⟨start+p.oldStart,p.width,p.source⟩

local notation "wr" => wireInterval N lane B gw owner oldEdge oldPort edge port v
local notation "pr" => portStart N oldEdge oldPort v

/-- A true per-port interval cover and the one-to-one old wire rows together
cover the entire source map of the exterior-sewn private program. -/
theorem covers_port_words (chunks : Attached N v → List Interval)
    (cover : ∀ p, Covers (chunks p) (fun k : Fin (width p.val) => read₀ (ord (.inr ⟨p,k⟩)))) :
    Covers ((Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun p => (chunks p).map (atOffset (pr p)))) read₀ := by
  let list := (Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun p => (chunks p).map (atOffset (pr p)))
  have mem (p : Interval) (hp : p ∈ list) : (∃ e, wr e = p) ∨
      ∃ a q, q ∈ chunks a ∧ atOffset (pr a) q = p := by
    simpa [list,List.mem_flatMap,List.mem_map] using hp
  have wire (e : Incident N v) (k : Fin (N.width e.val)) :
      (read₀ (ord (.inl ⟨e,k⟩))).map Fin.val = some ((wireStart out edge port v ⟨.inl e.val,e.property⟩)+k.val) := by
    simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v ⟨.inl e.val,e.property⟩ k)
  constructor
  · intro p hp
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · exact wireEnd_le N oldEdge oldPort v e
    · exact (Nat.add_assoc _ _ _).trans_le ((Nat.add_le_add_left ((cover a).oldFit q hq) _).trans
        (portEnd_le N oldEdge oldPort v a))
  · intro p hp j hj
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · cases hj
      exact wireEnd_le out edge port v ⟨.inl e.val,e.property⟩
    · exact (cover a).newFit q hq j hj
  · intro p hp i hi k hk
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · let j : Fin (N.width e.val) := ⟨i,hi⟩
      have eqn : k = ord (.inl ⟨e,j⟩) := Fin.ext (hk.trans (wireOrdinal N oldEdge oldPort v e j).symm)
      exact eqn ▸ wire e j
    · let j : Fin (width a.val) := ⟨q.oldStart+i,(Nat.add_lt_add_left hi _).trans_le ((cover a).oldFit q hq)⟩
      have eqn : k = ord (.inr ⟨a,j⟩) := Fin.ext
        (hk.trans ((Nat.add_assoc _ _ _).trans (portOrdinal N oldEdge oldPort v a j).symm))
      rw [eqn]
      exact (cover a).agrees q hq i hi j rfl
  · intro k
    obtain ⟨word,rfl⟩ := (ord).surjective k
    rcases word with ⟨e,j⟩ | ⟨a,j⟩
    · exact ⟨wr e,List.mem_append_left _ (List.mem_map.mpr ⟨e,by simp,rfl⟩),j.val,j.isLt,wireOrdinal N oldEdge oldPort v e j⟩
    · obtain ⟨q,hq,i,hi,eqn⟩ := (cover a).covers j
      refine ⟨atOffset (pr a) q,List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,by simp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩),i,hi,?_⟩
      exact (portOrdinal N oldEdge oldPort v a j).trans ((congrArg (pr a+·) eqn).trans (Nat.add_assoc ..).symm)

/-- The actual emitted canonical row count is bounded by one row per old
incident edge plus the exact sum of the old port interval counts. -/
theorem port_words_count (chunks : Attached N v → List Interval)
    (cover : ∀ p, Covers (chunks p) (fun k : Fin (width p.val) => read₀ (ord (.inr ⟨p,k⟩)))) :
    (intervals read₀).length ≤ Fintype.card (Incident N v) + ∑ p, (chunks p).length := by
  have h := intervals_length_le read₀ _ (covers_port_words N lane B gw freeLane owner aligned oldEdge oldPort edge port v chunks cover)
  simpa [List.length_flatMap,List.map_map,Function.comp_def,Finset.sum_toList] using h

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnFieldCopyCover.lean
section

/-! # Concatenating the per-copy exterior intervals within a grouped port -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped BigOperators Classical

/-- The actual copy-major intervals of a grouped word retain their new
source ordinals and shift the old offset by the copy's physical width. -/
noncomputable def copyIntervals (copies width : ℕ) (chunks : Fin copies → List Interval) : List Interval :=
  Finset.univ.toList.flatMap fun i => (chunks i).map (atOffset (i.val*width))

private theorem copyOrdinal {n m : ℕ} (i : Fin n) (j : Fin m) : (finProdFinEquiv (i,j)).val = i.val*m+j.val := by
  change j.val+m*i.val = _
  ac_rfl

/-- Repeated copying preserves the exact source classification of every old
bit, including zero clamps and empty grouped words. -/
theorem copies_cover {copies width next : ℕ} (read : Fin (copies*width) → Option (Fin next))
    (chunks : Fin copies → List Interval) (cover : ∀ i, Covers (chunks i) (fun j => read (finProdFinEquiv (i,j)))) :
    Covers (copyIntervals copies width chunks) read := by
  have mem (p : Interval) (hp : p ∈ copyIntervals copies width chunks) :
      ∃ i q, q ∈ chunks i ∧ atOffset (i.val*width) q = p := by
    simpa [copyIntervals,List.mem_flatMap,List.mem_map] using hp
  constructor
  · intro p hp
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    calc
      (i.val*width+q.oldStart)+q.width = i.val*width+(q.oldStart+q.width) := Nat.add_assoc ..
      _ ≤ i.val*width+width := Nat.add_le_add_left ((cover i).oldFit q hq) _
      _ = (i.val+1)*width := (Nat.succ_mul ..).symm
      _ ≤ copies*width := Nat.mul_le_mul_right width i.isLt
  · intro p hp j hj
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    exact (cover i).newFit q hq j hj
  · intro p hp j hj k hk
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    let l : Fin width := ⟨q.oldStart+j,(Nat.add_lt_add_left hj _).trans_le ((cover i).oldFit q hq)⟩
    have eqn : k = finProdFinEquiv (i,l) := Fin.ext (hk.trans ((Nat.add_assoc ..).trans (copyOrdinal i l).symm))
    rw [eqn]
    exact (cover i).agrees q hq j hj l rfl
  · intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨q,hq,l,hl,eqn⟩ := (cover i).covers j
    refine ⟨atOffset (i.val*width) q,List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,l,hl,?_⟩
    exact (copyOrdinal i j).trans ((congrArg (i.val*width+·) eqn).trans (Nat.add_assoc ..).symm)

/-- One physical width interval per copy of each genuine per-copy descriptor. -/
theorem copyIntervals_length {copies width : ℕ} (chunks : Fin copies → List Interval) :
    (copyIntervals copies width chunks).length = ∑ i, (chunks i).length := by
  simp [copyIntervals,List.length_flatMap]

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end
