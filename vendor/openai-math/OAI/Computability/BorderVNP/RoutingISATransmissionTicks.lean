-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.TransmissionPinsIdentity

-- OAI/Computability/BorderVNP/RoutingCapacity.lean
section

/-!
# Capacity of a physical team link

The common broadcast, both uses of the unordered team link, and the unused
zero bits all occupy the same block. The processor width in (7.2) is rounded
down before division among teams. These estimates retain both roundings.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Filter TeamScales

private theorem fit_integer {r R t H : ℕ} (hr : 1 ≤ r) (hR : 2 < R)
    (hlink : 8 * R ≤ t / R) (hhead : 4 * H ≤ r * (t / R)) :
    H + 2 * (r * t / (64 * (R - 2)) + R) ≤ r * (t / R) := by
  let k := t / R
  let q := r * t / (64 * (R - 2))
  have hround : t < (k + 1) * R :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < R)).mp (Nat.lt_succ_self k)
  have hround' : t ≤ (2 * k) * R := by
    apply hround.le.trans (Nat.mul_le_mul_right R ?_)
    change 8 * R ≤ k at hlink
    omega
  have hden : 8 * R ≤ 64 * (R - 2) := by omega
  have hq := (Nat.mul_le_mul_left q hden).trans (Nat.div_mul_le_self (r*t) (64*(R-2)))
  have hq' : (4*q) * (2*R) ≤ (r*k) * (2*R) := by
    calc
      _ = q * (8 * R) := by ring
      _ ≤ r * t := hq
      _ ≤ r * (2 * k * R) := Nat.mul_le_mul_left r hround'
      _ = _ := by ring
  have hquarter : 4 * q ≤ r*k := Nat.le_of_mul_le_mul_right hq' (by omega)
  have hk : k ≤ r*k := Nat.le_mul_of_pos_left k hr
  change 4*H ≤ r*k at hhead
  change 8*R ≤ k at hlink
  change H + 2*(q + R) ≤ r*k
  omega

/-- Under the scale inequalities of §7, every team block has room for the
broadcast and both relay directions. The threshold is independent of the
number of processors per team and the contents of the demand lists. -/
theorem eventually_fit_block {α ξ : ℝ} (hξ : 0 ≤ ξ)
    (hgap : ξ + 2 * α < 1 / 25) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R H : ℕ) (hR : 2 < R), 1 ≤ r →
      (R : ℝ) ≤ (n : ℝ) ^ (2 * α) → (H : ℝ) ≤ r * (n : ℝ) ^ (24 / 25 : ℝ) →
      ∀ width : Fin R → Fin R → ℕ, (∀ u, ∑ w, demand width u w ≤ exterior ξ r n / 64) →
      ∀ u v : Fin R, H + legLoad hR width u v + legLoad hR width v u ≤ r * link ξ R n := by
  have hb : 0 < 1 - ξ - 2 * α := by linarith
  have small := Packing.eventually_le_rounded_width
    (show 2 * α < 1 - ξ - 2 * α by linarith) hb zero_lt_one 8
  have head := Packing.eventually_le_rounded_width
    (show (24 / 25 : ℝ) < 1 - ξ - 2 * α by linarith) hb zero_lt_one 4
  filter_upwards [small, head, eventually_ge_atTop 1] with n hs hh hn
  intro r R H hR hr hteam hheader width budget u v
  have low := link_lower (ξ := ξ) hn (by omega : 0 < R) hteam
  rw [one_mul] at hs hh
  have hs' : 8 * R ≤ link ξ R n := by
    apply le_trans _ low
    exact_mod_cast (calc
      (8 : ℝ) * R ≤ 8 * (n : ℝ) ^ (2 * α) := by gcongr
      _ ≤ _ := hs)
  have hh' : 4 * H ≤ r * link ξ R n := by
    apply le_trans _ (Nat.mul_le_mul_left r low)
    exact_mod_cast (calc
      (4 : ℝ) * H ≤ 4 * (r * (n : ℝ) ^ (24 / 25 : ℝ)) := by gcongr
      _ = (r : ℝ) * (4 * (n : ℝ) ^ (24 / 25 : ℝ)) := by ring
      _ ≤ (r : ℝ) * TeamScales.width n (1 - ξ - 2 * α) := by gcongr)
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (blockLoad_le hR width (exterior ξ r n) budget u v) H).trans
    (fit_integer hr hR hs' hh')

/-- An actual injection of used bit positions into the fixed-size processor
block; the complement is the zero padding in the local validators. -/
theorem physical_allocation {R : ℕ} (hR : 2 < R) (width : Fin R → Fin R → ℕ)
    (u v : Fin R) (H capacity : ℕ)
    (h : H + legLoad hR width u v + legLoad hR width v u ≤ capacity) :
    ∃ f : (Fin H ⊕ Hop hR width u v ⊕ Hop hR width v u) ↪ Fin capacity,
      (∀ i : Fin H, (f (.inl i)).val = i.val) ∧
      ∀ j : Hop hR width u v ⊕ Hop hR width v u, H ≤ (f (.inr j)).val := by
  let e := (Equiv.sumCongr (legEquiv hR width u v) (legEquiv hR width v u)).trans finSumFinEquiv
  have fit : H + (legLoad hR width u v + legLoad hR width v u) ≤ capacity := by
    simpa only [← Nat.add_assoc] using h
  let encode := (Equiv.sumCongr (Equiv.refl (Fin H)) e).trans finSumFinEquiv
  refine ⟨encode.toEmbedding.trans (Fin.castLEEmb fit), fun _ ↦ rfl, fun j ↦ ?_⟩
  exact Nat.le_add_right H (e j).val

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingDemand.lean
section

/-!
# Incidence of shared lists and literal deliveries

In §8.3, lists assigned to a single team are read locally and do not need a
physical transmission. Every other list or delivery is routed once. The team
weight of §8.2 pays for both incident ends of shared lists and all incoming
deliveries. Proposition 7.2 pays for outgoing literal data separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Filter TeamScales

variable {R : ℕ} {Item : Type*} [Fintype Item]

/-- Total width of descriptors with the given ordered source and destination. -/
def orderedWidth (src dst : Item → Fin R) (bits : Item → ℕ) (u v : Fin R) : ℕ :=
  ∑ i, if src i = u ∧ dst i = v then bits i else 0

/-- The unordered list at each pair concatenates both orientations. -/
def combinedWidth (src dst : Item → Fin R) (bits : Item → ℕ) (u v : Fin R) : ℕ :=
  orderedWidth src dst bits u v + orderedWidth src dst bits v u

/-- Bits paid for at one specified endpoint, restricting to a class of descriptors. -/
def teamBits (endpoint : Item → Fin R) (bits : Item → ℕ) (kind : Item → Bool) (u : Fin R) : ℕ :=
  ∑ i, if kind i ∧ endpoint i = u then bits i else 0

private theorem oneEnd (src dst : Item → Fin R) (bits : Item → ℕ) (u : Fin R) :
    ∑ v, orderedWidth src dst bits u v = ∑ i, if src i = u then bits i else 0 := by
  simp only [orderedWidth]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : src i = u <;> simp [h, eq_comm]

private theorem splitTeamBits (ep : Item → Fin R) (bits : Item → ℕ) (data : Item → Bool)
    (u : Fin R) : (∑ i, if ep i = u then bits i else 0) =
      teamBits ep bits (!data ·) u + teamBits ep bits data u := by
  rw [teamBits, teamBits, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases data i <;> simp

/-- Raw incidence overestimates the actual traffic, since co-located data
and co-located shared lists disappear from the physical blocks. -/
theorem incidence_le (src dst : Item → Fin R) (bits : Item → ℕ) (data : Item → Bool)
    (u : Fin R) :
    ∑ v, demand (combinedWidth src dst bits) u v ≤
      teamBits src bits (!data ·) u + teamBits dst bits (!data ·) u +
        teamBits dst bits data u + teamBits src bits data u := by
  have reverse (v : Fin R) : orderedWidth src dst bits v u = orderedWidth dst src bits u v := by
    simp [orderedWidth, and_comm]
  calc
    _ ≤ ∑ v, (orderedWidth src dst bits u v + orderedWidth dst src bits u v) := by
      apply Finset.sum_le_sum
      intro v _
      rw [← reverse v]
      by_cases hu : u = v
      · simp [demand, hu]
      · rcases le_total u v with huv | hvu
        · simp [demand, hu, min_eq_left huv, max_eq_right huv, combinedWidth]
        · simp [demand, hu, min_eq_right hvu, max_eq_left hvu, combinedWidth, add_comm]
    _ = _ := by
      rw [Finset.sum_add_distrib, oneEnd, oneEnd, splitTeamBits src bits data, splitTeamBits dst bits data]
      omega

/-- Adding the two or three allowed literal fields preserves the incidence
budget required by (8.2), uniformly over all team sizes and descriptor lists. -/
theorem eventually_incidence {ξ α : ℝ} (hlit : ξ < α / 3) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (src dst : Item → Fin R) (bits : Item → ℕ)
      (data : Item → Bool) (u : Fin R),
      256 * (teamBits src bits (!data ·) u + teamBits dst bits (!data ·) u +
        teamBits dst bits data u) ≤ exterior ξ r n →
      teamBits src bits data u ≤ 3 * r * literal α n →
      ∑ v, demand (combinedWidth src dst bits) u v ≤ exterior ξ r n / 64 := by
  filter_upwards [eventually_literals_le hlit 768] with n hn
  intro r src dst bits data u assigned outgoing
  have ho : 256 * teamBits src bits data u ≤ exterior ξ r n := calc
    _ ≤ 256 * (3*r*literal α n) := Nat.mul_le_mul_left _ outgoing
    _ = 768*r*literal α n := by ring
    _ ≤ _ := hn r
  have hi := incidence_le src dst bits data u
  omega

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingWireMessages.lean
section

/-! # A bijection on the actual exterior wire assignment

For an unordered pair the RAM layout concatenates the common prefix, the leg
with the lower-numbered endpoint, the opposite leg, and the zero-padding
suffix. The two-leg order and the quotients agree with the computed addresses.
This identifies the physical processor-by-partner bit variables with precisely
the message variables used in the multiplicity proof.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

/-- A leg starts at an endpoint distinct from its relay. -/
theorem hop_ne_relay {R : ℕ} {hR : 2 < R} {width : Fin R → Fin R → ℕ}
    {u v : Fin R} (p : Hop hR width u v) : u ≠ v := by
  obtain ⟨j,i,hi⟩ := p
  by_cases h : u = j
  · simp only [pairBits,dite_eq_right (not_ne_iff.mpr h),Finset.notMem_empty] at hi
  · rw [pairBits,dite_eq_left h] at hi
    exact (Finset.mem_filter.mp hi).2 ▸ (relay_ne_endpoints hR h i).1.symm

/-- Geometry of the four consecutive regions in every unordered physical block. -/
structure WireLayout (R r link : ℕ) where
  /-- Enough teams for a nonempty relay pool. -/
  three : 2 < R
  /-- All teams use the same public unordered demand lists. -/
  width : Fin R → Fin R → ℕ
  /-- Length of the common broadcast in each block. -/
  header : ℕ
  /-- Both directed uses and the header fit in the real physical block. -/
  fits (b : Block R) : header + legLoad three width b.val.1 b.val.2 +
    legLoad three width b.val.2 b.val.1 ≤ r*link

namespace WireLayout

variable {R r link : ℕ} (L : WireLayout R r link)

/-- The number of unused physical bits on one block. -/
def slack (b : Block R) : ℕ :=
  r*link-(L.header+legLoad L.three L.width b.val.1 b.val.2+legLoad L.three L.width b.val.2 b.val.1)

/-- Every unused physical bit carries its unordered block and its suffix index. -/
abbrev Padding := (b : Block R) × Fin (L.slack b)

/-- The logical variable occupying a word of the physical unordered block. -/
abbrev Slot (b : Block R) :=
  Fin L.header ⊕ Hop L.three L.width b.val.1 b.val.2 ⊕
  Hop L.three L.width b.val.2 b.val.1 ⊕ Fin (L.slack b)

/-- The four regions, in the exact order tested by the word RAM. -/
def position (b : Block R) : L.Slot b ≃ Fin (r*link) :=
  let hi := (Equiv.sumCongr (legEquiv L.three L.width b.val.2 b.val.1) (Equiv.refl _)).trans finSumFinEquiv
  let lo := (Equiv.sumCongr (legEquiv L.three L.width b.val.1 b.val.2) hi).trans finSumFinEquiv
  ((Equiv.sumCongr (Equiv.refl _) lo).trans finSumFinEquiv).trans (finCongr (by
    dsimp [slack]
    have := L.fits b
    omega))

/-- Header bits occupy the unshifted prefix. -/
theorem position_header (b : Block R) (i : Fin L.header) :
    (L.position b (.inl i)).val = i.val := rfl

/-- Ordinal of a used leg with the lower team as its endpoint. -/
theorem position_low (b : Block R) (p : Hop L.three L.width b.val.1 b.val.2) :
    (L.position b (.inr (.inl p))).val = L.header + (legEquiv L.three L.width _ _ p).val := rfl

/-- Ordinal of a used leg with the higher team as its endpoint. -/
theorem position_high (b : Block R) (p : Hop L.three L.width b.val.2 b.val.1) :
    (L.position b (.inr (.inr (.inl p)))).val =
      L.header + (legLoad L.three L.width b.val.1 b.val.2 + (legEquiv L.three L.width _ _ p).val) := rfl

/-- Unused bits start immediately after both complete legs. -/
theorem position_padding (b : Block R) (i : Fin (L.slack b)) :
    (L.position b (.inr (.inr (.inr i)))).val =
      L.header + (legLoad L.three L.width b.val.1 b.val.2 +
        (legLoad L.three L.width b.val.2 b.val.1 + i.val)) := rfl

/-- The actual bit-coordinate space, per block, is processor number times
local link position in row-major order. -/
def coordinates (b : Block R) : L.Slot b ≃ Fin r × Fin link :=
  (L.position b).trans finProdFinEquiv.symm

/-- The typed message value in each of the four regions. -/
def regionValues (m : Messages L.three L.width (Fin L.header → Bool) L.Padding)
    (b : Block R) : L.Slot b → Bool :=
  Sum.elim (m.broadcast b) (Sum.elim (m.hop b.val.1 b.val.2)
    (Sum.elim (m.hop b.val.2 b.val.1) (fun i ↦ m.padding ⟨b,i⟩)))

/-- Recover a typed message from the bit values on the four regions. -/
def fromRegions (value : (b : Block R) → L.Slot b → Bool) :
    Messages L.three L.width (Fin L.header → Bool) L.Padding where
  broadcast b i := value b (.inl i)
  hop u v p := if h : u < v then value ⟨(u,v),h⟩ (.inr (.inl p))
    else if h' : v < u then value ⟨(v,u),h'⟩ (.inr (.inr (.inl p)))
    else false
  padding i := value i.1 (.inr (.inr (.inr i.2)))

private theorem values_fromRegions (value : (b : Block R) → L.Slot b → Bool) :
    L.regionValues (L.fromRegions value) = value := by
  funext b s
  rcases s with a | a | a | a
  · rfl
  · simp [regionValues,fromRegions,b.property]
  · simp [regionValues,fromRegions,b.property,not_lt.mpr b.property.le]
  · rfl

private theorem from_regionValues (m : Messages L.three L.width (Fin L.header → Bool) L.Padding) :
    L.fromRegions (L.regionValues m) = m := by
  cases m with
  | mk broadcast hop pad =>
    unfold fromRegions
    congr 1
    funext u v p
    rcases lt_or_gt_of_ne (hop_ne_relay p) with h | h
    · simp [regionValues,h]
    · simp [regionValues,h,not_lt.mpr h.le]

/-- No physical wire bits or message variables are gained or lost when
partitioning the actual exterior array into common headers, both legs, and padding. -/
def exteriorEquiv : (Block R × Fin r × Fin link → Bool) ≃
    Messages L.three L.width (Fin L.header → Bool) L.Padding where
  toFun ext := L.fromRegions (fun b s ↦ ext (b,L.coordinates b s))
  invFun m := fun x ↦ L.regionValues m x.1 ((L.coordinates x.1).symm x.2)
  left_inv ext := by
    funext x
    dsimp only
    rw [L.values_fromRegions]
    simp
  right_inv m := by
    have h : (fun b s ↦ L.regionValues m b ((L.coordinates b).symm (L.coordinates b s))) =
        L.regionValues m := by funext b s; simp
    dsimp only
    rw [h,L.from_regionValues]

/-- Every logical term has exactly one actual exterior bit assignment, with
all unused wire bits forced to zero by the checked message conditions. -/
theorem existsUnique_exterior (fixedBlock : Block R) (header : Fin L.header → Bool)
    (sourceHigh : Fin R → Fin R → ℕ → Bool) (payload : Fin R → Fin R → ℕ → Bool) :
    ∃! ext : Block R × Fin r × Fin link → Bool,
      Checks L.three L.width fixedBlock header sourceHigh payload (L.exteriorEquiv ext) := by
  obtain ⟨m,valid,unique⟩ := existsUnique_messages (Pad := L.Padding) L.three L.width fixedBlock
    header sourceHigh payload
  exact ⟨L.exteriorEquiv.symm m,by simpa using valid, fun ext h ↦
    L.exteriorEquiv.injective (by simpa using unique (L.exteriorEquiv ext) h)⟩

end WireLayout
end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATransmissionTicks.lean
section

/-! # Native cost of copying or checking assigned transmission bits

A team scans every public row once. An interval contributes per-bit work only
when the team is an endpoint. This includes co-located shared intervals whose
bits are guessed once, and co-located data copied directly to their cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Finset

variable {w : ℕ}

/-- The payload work of any active mode costs at most 107 native ticks per
bit, including its cursor and loop guard. -/
theorem Range.teamCost_le_roleBits (r : Range w) (self : Word w) :
    r.teamCost self ≤ 107*(if self = r.teamA ∨ self = r.teamB then r.width.val else 0) := by
  by_cases h : self = r.teamA ∨ self = r.teamB
  · rw [ite_eq_left h]
    unfold Range.teamCost
    cases r.selected self with
    | none => simp
    | some role =>
      cases role with
      | none => simp [payloadCost]
      | some mode =>
        change r.width.val*(mode.bitCode.slots+2) ≤ 107*r.width.val
        rw [Nat.mul_comm 107]
        exact Nat.mul_le_mul_left _ (by cases mode <;> decide)
  · obtain ⟨ha,hb⟩ := not_or.mp h
    simp [Range.teamCost,Range.selected,decision,Decision.role,Range.bank,ha,hb,payloadCost]
    split <;> (try split) <;> rfl

/-- Bit charge on the sending and receiving ends can be bounded by the four
actual counters used in the cube allocation. Co-located intervals are charged
at most twice in the upper bound. -/
theorem sum_teamCost_le {N R : ℕ} (rows : ℕ → Range w) (self : Word w) (u : Fin R)
    (src dst : Fin N → Fin R) (data : Fin N → Bool)
    (ends : ∀ i : Fin N, (self = (rows i).teamA ↔ src i = u) ∧
      (self = (rows i).teamB ↔ dst i = u)) :
    ∑ i ∈ range N, (rows i).teamCost self ≤
      107*(Routing.teamBits src (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) data u +
        Routing.teamBits src (fun i ↦ (rows i).width.val) data u) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Routing.teamBits, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  apply ((rows i).teamCost_le_roleBits self).trans
  simp only [(ends i).1,(ends i).2]
  apply Nat.mul_le_mul_left
  by_cases ha : src i = u <;> by_cases hb : dst i = u <;> cases data i <;> simp [ha,hb]

/-- With the allocated shared and incoming data widths and the literal-source
budget of §7, the concrete bound for the entire native transmission pass
is linear in the public descriptor count and the exterior budget. -/
theorem eventually_transmitTicks {ξ α : ℝ} (gap : ξ < α/3) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (r N R : ℕ) (rows : ℕ → Range w) (self : Word w) (u : Fin R)
      (src dst : Fin N → Fin R) (data : Fin N → Bool),
      (∀ i : Fin N, (self = (rows i).teamA ↔ src i = u) ∧ (self = (rows i).teamB ↔ dst i = u)) →
      256*(Routing.teamBits src (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) data u) ≤ TeamScales.exterior ξ r n →
      Routing.teamBits src (fun i ↦ (rows i).width.val) data u ≤ 3*r*TeamScales.literal α n →
      setup.slots+(20+decision.depth)*N+(∑ i ∈ range N, (rows i).teamCost self)+1 ≤
        24*(N+1)+TeamScales.exterior ξ r n := by
  filter_upwards [TeamScales.eventually_literals_le gap 768] with n hn
  intro r N R rows self u src dst data ends assigned outgoing
  have large := hn r
  have outer : 256*Routing.teamBits src (fun i ↦ (rows i).width.val) data u ≤
      TeamScales.exterior ξ r n := by
    have h := Nat.mul_le_mul_left 256 outgoing
    have eq : 256*(3*r*TeamScales.literal α n) = 768*r*TeamScales.literal α n := by ring
    exact (h.trans_eq eq).trans large
  have cost := sum_teamCost_le rows self u src dst data ends
  change 19+24*N+(∑ i ∈ range N, (rows i).teamCost self)+1 ≤ _
  omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end
