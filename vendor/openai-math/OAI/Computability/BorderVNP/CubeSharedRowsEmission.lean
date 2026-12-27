-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
import OAI.Computability.BorderVNP.RoutingISATableOrdinalEquiv
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.RoutingISANativeTags
import Mathlib.Data.Nat.Choose.Basic

-- OAI/Computability/BorderVNP/RoutingTicks.lean
section

/-!
# The team tick estimate after physical routing

Equation (8.3) separates public record work, individual wire work, and the
fixed-degree loops on labels and teams. This file checks the final comparison
against the team clock, uniformly in the stretched-exponential batch size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Filter TeamScales

/-- The number of labels in the product alphabet of §8.1, with its integer ceiling. -/
noncomputable def labelCount (a : ℕ) (α : ℝ) (n : ℕ) : ℕ :=
  ⌈(n : ℝ) ^ (3 * α)⌉₊ ^ a

private theorem labels_plus_teams {a R n : ℕ} {α : ℝ} (ha : 1 ≤ a) (hα : 0 ≤ α)
    (hn : 1 ≤ n) (hR : (R : ℝ) ≤ (n : ℝ) ^ (2 * α)) :
    (labelCount a α n : ℝ) + R ≤ ((2 : ℝ)^a + 1) * (n : ℝ) ^ (3 * α * a) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hbase := Real.one_le_rpow hn' (by positivity : 0 ≤ 3*α)
  have ceilbound := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (3*α) by positivity)
  have hc : (⌈(n : ℝ) ^ (3*α)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (3*α) := by linarith
  have hl : (labelCount a α n : ℝ) ≤ (2 : ℝ)^a * (n : ℝ) ^ (3*α*a) := by
    simpa only [labelCount, Nat.cast_pow, mul_pow, Real.rpow_mul (zero_le_one.trans hn'), Real.rpow_natCast]
      using (pow_le_pow_left₀ (by positivity) hc a)
  have hr := hR.trans (Real.rpow_le_rpow_of_exponent_le hn'
    (show 2 * α ≤ 3 * α * (a : ℝ) by nlinarith [mul_nonneg hα (sub_nonneg.mpr ha')]))
  linarith

/-- The fixed broadcast fits the stated `rn^0.96` envelope. The first term
accounts for the epoch history and the second for the `d′²` pair declarations.
The final linear term also permits the additional `o(r)` bits of §11. -/
theorem eventually_broadcast_bits (D : ℕ) {α : ℝ} (hα : 0 ≤ α) (hsmall : α < 1/100) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      A * (r * (n : ℝ) ^ (93/100 : ℝ) +
        (labelCount 1 α n : ℝ)^2 * (logWidth r n : ℝ)^D + r) <
        r * (n : ℝ) ^ (24/25 : ℝ) := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget D (by norm_num : 0 < (1/100:ℝ))
  refine ⟨ω, hω, ?_⟩
  intro A hA
  have epoch := Packing.eventually_le_rounded_width (by norm_num : (93/100:ℝ) < 24/25)
    (by norm_num) (by norm_num : 0 < (1/4:ℝ)) A
  have pairs := Packing.eventually_le_rounded_width (show 6*α + 1/100 < (24/25:ℝ) by linarith)
    (by norm_num) (by norm_num : 0 < (1/4:ℝ)) (A*9)
  have extra := Packing.eventually_le_rounded_width (by norm_num : (0:ℝ) < 24/25)
    (by norm_num) (by norm_num : 0 < (1/4:ℝ)) A
  filter_upwards [hpoly, epoch, pairs, extra, eventually_ge_atTop 1] with n hp he hg hx hn
  intro r hr hrω
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpol := hp r hr hrω
  have hlabel := labels_plus_teams (R := 0) (a := 1) le_rfl hα hn
    (by exact_mod_cast Real.rpow_nonneg hn'.le (2*α))
  norm_num only [Nat.cast_zero, add_zero, pow_one, Nat.cast_one, mul_one] at hlabel
  have hpair : (labelCount 1 α n : ℝ)^2 ≤ 9 * (n : ℝ) ^ (6*α) := by
    have hb := pow_le_pow_left₀ (by positivity) hlabel 2
    rw [show 6*α = (3*α) * 2 by ring, Real.rpow_mul hn'.le, Real.rpow_two]
    nlinarith only [hb]
  rw [Real.rpow_zero, mul_one] at hx
  have ht := Nat.floor_le (Real.rpow_nonneg hn'.le (24/25))
  change (width n (24/25) : ℝ) ≤ _ at ht
  calc
    _ ≤ A * (r * (n : ℝ) ^ (93/100:ℝ) + 9 * (n : ℝ) ^ (6*α) * (n : ℝ) ^ (1/100:ℝ) + r) := by
      gcongr
    _ = r * (A * (n : ℝ) ^ (93/100:ℝ)) + A*9 * (n : ℝ) ^ (6*α + 1/100) + r*A := by
      rw [Real.rpow_add hn']
      ring
    _ ≤ r * (1/4 * (width n (24/25):ℝ)) + 1/4 * (width n (24/25):ℝ) +
        r * (1/4 * (width n (24/25):ℝ)) := by gcongr
    _ ≤ (3/4:ℝ) * r * (n : ℝ) ^ (24/25:ℝ) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (width n (24/25))),
        mul_nonneg (zero_le_one.trans hr') (sub_nonneg.mpr ht)]
    _ < _ := by nlinarith only [mul_pos (zero_lt_one.trans_le hr') (Real.rpow_pos_of_pos hn' (24/25))]

/-- The full upper expression in (8.3) is strictly below the processor clock.
`D` is the fixed polylogarithm degree and `A` the fixed implicit constant.
The bound allows all `1 ≤ r ≤ 2^(n^ω)` with a common threshold. -/
theorem eventually_team_ticks (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (hsmall : α * (a : ℝ) < 1 / 10 ^ 6) (hξ : 0 < ξ) (hξ' : ξ < 1 / 25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r →
      (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) → (R : ℝ) ≤ (n : ℝ) ^ (2 * α) →
      A * (r * (n : ℝ) ^ (19 / 20 : ℝ) +
        (exterior ξ r n + ((labelCount a α n : ℝ) + R)^10) * (logWidth r n : ℝ)^D) <
        r * (n : ℝ) ^ (1 - ξ / 2) := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget D (show 0 < ξ / 4 by positivity)
  refine ⟨ω, hω, ?_⟩
  intro A hA
  have hbudget : 0 < 1 - ξ/2 := by linarith
  have pub := Packing.eventually_le_rounded_width
    (show (19/20 : ℝ) < 1 - ξ/2 by linarith) hbudget (by norm_num : 0 < (1/4:ℝ)) A
  have wire := Packing.eventually_le_rounded_width
    (show 1 - ξ + ξ/4 < 1 - ξ/2 by linarith) hbudget (by norm_num : 0 < (1/4:ℝ)) A
  have sparse := Packing.eventually_le_rounded_width
    (show (3 * α * (a : ℝ)) * 10 + ξ/4 < 1 - ξ/2 by linarith)
    hbudget (by norm_num : 0 < (1/4:ℝ)) (A * ((2 : ℝ)^a + 1)^10)
  filter_upwards [hpoly, pub, wire, sparse, eventually_ge_atTop 1] with n hp hpub hwire hsparse hn
  intro r R hr hrω hR
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpol := hp r hr hrω
  have exterior_le : (exterior ξ r n : ℝ) ≤ r * (n : ℝ) ^ (1 - ξ) := by
    rw [exterior, Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Nat.floor_le (Real.rpow_nonneg hn'.le _)
  have lab := labels_plus_teams ha hα hn hR
  have hlabels : ((labelCount a α n : ℝ) + R)^10 ≤ ((2 : ℝ)^a + 1)^10 *
      (n : ℝ) ^ (3 * α * a * 10) := by
    simpa only [mul_pow, Real.rpow_mul hn'.le (3 * α * a) (10 : ℝ), Real.rpow_ofNat] using
      (pow_le_pow_left₀ (by positivity) lab 10)
  have ht := Nat.floor_le (Real.rpow_nonneg hn'.le (1 - ξ/2))
  change (width n (1 - ξ/2) : ℝ) ≤ _ at ht
  calc
    _ ≤ A * (r * (n : ℝ) ^ (19 / 20 : ℝ) +
        (r * (n : ℝ) ^ (1 - ξ) + ((2 : ℝ)^a + 1)^10 * (n : ℝ) ^ (3*α*a*10)) *
        (n : ℝ) ^ (ξ / 4)) := by gcongr
    _ = r * (A * (n : ℝ) ^ (19 / 20 : ℝ)) + r * (A * (n : ℝ) ^ (1 - ξ + ξ/4)) +
        (A * ((2 : ℝ)^a + 1)^10) * (n : ℝ) ^ (3*α*a*10 + ξ/4) := by
      rw [Real.rpow_add hn' (1 - ξ) (ξ/4), Real.rpow_add hn' (3*α*a*10) (ξ/4)]
      ring
    _ ≤ r * (1/4 * (width n (1 - ξ/2) : ℝ)) + r * (1/4 * (width n (1 - ξ/2) : ℝ)) +
        1/4 * (width n (1 - ξ/2) : ℝ) := by gcongr
    _ ≤ (3/4 : ℝ) * r * (n : ℝ) ^ (1 - ξ/2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (width n (1-ξ/2))),
        mul_nonneg (zero_le_one.trans hr') (sub_nonneg.mpr ht)]
    _ < _ := by nlinarith only [mul_pos (zero_lt_one.trans_le hr') (Real.rpow_pos_of_pos hn' (1-ξ/2))]

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATickBudget.lean
section

/-! # Tick allowance for the actual public routing passes

The common-prefix reader scans all incident copies, and the padding reader can
scan to the ends of all physical links. Their charge is bounded by the total
exterior capacity. The relay scan charges only occupied quotients plus the
upper triangle of endpoint pairs, while table construction charges records
and the cubic prefix directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- With the rounded processor link, the total capacity of all incident block
scans is at most the exterior budget, even when the division has a remainder. -/
theorem BroadcastFrame.total_capacity_le (f : BroadcastFrame) (ξ : ℝ) (n : ℕ)
    (link : f.link = TeamScales.link ξ f.teams n) :
    f.teams*f.capacity ≤ TeamScales.exterior ξ f.processors n := by
  let bits := TeamScales.width n (1-ξ)
  change f.link = bits/f.teams at link
  change f.teams*(f.link*f.processors) ≤ f.processors*bits
  rw [link]
  calc
    _ = f.processors*(bits/f.teams*f.teams) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- True budget of the fixed native reference copy and comparison with every
incident physical header, uniformly in the processor count. -/
theorem BroadcastFrame.readTicks_le_exterior (f : BroadcastFrame) {w base : ℕ}
    (fit : f.Fits w base) (ξ : ℝ) (n : ℕ) (link : f.link = TeamScales.link ξ f.teams n) :
    f.readTicks ≤ 90*(TeamScales.exterior ξ f.processors n+f.teams+1) := by
  have total := f.total_capacity_le ξ n link
  have many : f.teams*f.header ≤ TeamScales.exterior ξ f.processors n :=
    (Nat.mul_le_mul_left _ fit.cap).trans total
  have one : f.header ≤ TeamScales.exterior ξ f.processors n :=
    (Nat.le_mul_of_pos_left _ (by have := fit.three; omega)).trans many
  have eq : f.readTicks = 53+42*f.header+6*f.teams+42*(f.teams*f.header) := by
    unfold readTicks
    change 49 + ((2+f.header*(41+1))+(2+f.teams*(6+f.header*(41+1)))) = _
    ring
  rw [eq]
  omega

/-- Sum of the four native time bounds consumed by broadcast, public schedule,
zero padding, and the actual occupied relay comparisons. -/
def routingCheckTicks (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow) : ℕ :=
  f.readTicks + 256*((l.teams+1)^3+l.count+1) +
    f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
    relayCheckCost l.teams (fun u j ↦ l.partnerLength row u f.team j)

/-- The compiled physical route validators use O(X₀+R³+#rows) ticks per team,
with the actual double rounding and numerical ISA constants. -/
theorem routingCheckTicks_le (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    {w base : ℕ} (fit : f.Fits w base) (same : f.teams = l.teams)
    (ξ : ℝ) (n : ℕ) (link : f.link = TeamScales.link ξ f.teams n)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ TeamScales.exterior ξ f.processors n/64) :
    routingCheckTicks f l row ≤ 768*(TeamScales.exterior ξ f.processors n+(l.teams+1)^3+l.count+1) := by
  let X := TeamScales.exterior ξ f.processors n
  have b := f.readTicks_le_exterior fit ξ n link
  have p := f.linkCheckTicks_le_exterior ξ n
    (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots link
  change f.readTicks ≤ 90*(X+f.teams+1) at b
  change f.linkCheckTicks _ _ ≤ 120*(X+f.teams+1) at p
  let v : Fin l.teams := ⟨f.team,fit.own.trans_eq same⟩
  have r := relayCheckCost_le l row (fit.three.trans_eq same) v X budget
  change relayCheckCost l.teams (fun u j ↦ l.partnerLength row u f.team j) ≤
    37+6+l.teams*4+l.teams^2*(29+4)+(X+l.teams^2)*(157+1) at r
  have sq : l.teams^2 ≤ (l.teams+1)^3 := by nlinarith only [Nat.zero_le (l.teams^3)]
  have team : l.teams ≤ (l.teams+1)^3 := by nlinarith only [Nat.zero_le (l.teams^3),Nat.zero_le (l.teams^2)]
  rw [same] at b p
  unfold routingCheckTicks
  change _ ≤ 768*(X+(l.teams+1)^3+l.count+1)
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionLegRoom.lean
section

/-! # Word-space bounds for the physical transmission legs

The offset and total tables give the exact rank in each oriented leg. Both
orientations, after the common header, fit in the physical link block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem rowMajor_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) :
    a*n+b < m*n := by
  calc
    a*n+b < (a+1)*n := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ ha

/-- A routed hop on an incident physical link fits the triple and pair tables,
the assigned two-direction block, and the initialized processor address space.
The caller can be either the endpoint or its relay. -/
theorem hopLegRoom (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w) {u v : Fin f.teams}
    (caller : f.team = u.val ∨ f.team = v.val) (distinct : u ≠ v)
    (block : f.header + Routing.legLoad fit.three width u v +
      Routing.legLoad fit.three width v u ≤ f.capacity) (bit : Routing.Hop fit.three width u v) :
    LegRoom w pub mem u v bit.1 (bit.2.val / (f.teams-2)) := by
  obtain ⟨h0, h1, _, h3, h4, h5, _⟩ := im
  have hbase : pub 0 + 18 < 2^w := by have := fit.frame; have := fit.out; omega
  have hinput := fit.input
  have hstride : f.stride < 2^w :=
    (Nat.le_mul_of_pos_left _ fit.procs).trans_lt (by omega : f.processors*f.stride < 2^w)
  have hlink : f.link ≤ f.stride :=
    (Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)).trans
      (Nat.le_add_left ..)
  have hcap : f.capacity < 2^w := by
    rw [BroadcastFrame.capacity, Nat.mul_comm]
    exact (Nat.mul_le_mul_left f.processors hlink).trans_lt (by omega)
  have hteam : u.val ≠ v.val := fun e => distinct (Fin.ext e)
  let partner := if f.team = u.val then v.val else u.val
  have hp : partner < f.teams := by unfold partner; split <;> exact Fin.isLt _
  have hd : partner ≠ f.team := by
    unfold partner
    rcases caller with h | h <;> simp [h, hteam, Ne.symm hteam]
  let pos := legPosition pub mem u v bit.1 (bit.2.val / (f.teams-2))
  have hpos : pos < f.capacity := by
    dsimp only [pos]
    rw [tab.legPosition_eq, h5]
    have hr := (Routing.legEquiv fit.three width u v bit).isLt
    split <;> omega
  have ht : (u.val*f.teams+v.val)*f.teams+bit.1.val < f.teams^3 := by
    simpa only [pow_succ, pow_zero, one_mul] using
      rowMajor_lt (rowMajor_lt u.isLt v.isLt) bit.1.isLt
  have hpidx : v.val*f.teams+u.val < f.teams^2 := by
    simpa only [pow_two] using rowMajor_lt v.isLt u.isLt
  refine ⟨hbase, by rw [h1]; have := fit.three; omega, h4 ▸ fit.width, ?_, ?_, ?_, ?_,
    hpos.trans hcap, ?_⟩
  · simpa only [h0] using hd
  · simpa only [h1, h3, h4, BroadcastFrame.stride] using hstride
  · simp only [tripleIndex, h1]
    omega
  · intro _
    simp only [pairIndex, h1]
    omega
  · have ha := f.addr_lt_input fit hp hd hpos
    simpa only [routedAddress, h0, h1, h3, h4, BroadcastFrame.addr, partner, pos] using
      ha.trans_le (hinput.trans (by omega : pub 0 ≤ 2^w))

/-- The endpoint's actual cyclic relay and floor quotient select an in-range
hop for every ordinal of its demand. -/
theorem endpointLegRoom (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w)
    (capacity : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity)
    (peer : Fin f.teams) (hd : f.team ≠ peer.val) (j : ℕ)
    (hj : j < Routing.demand width ⟨f.team,fit.own⟩ peer) :
    LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) peer j)
      peer (j/(frameField pub mem 1-2)) := by
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  have ends : u ≠ peer := fun e => hd (congrArg Fin.val e)
  let v := Routing.relay fit.three ends j
  have relay_ne : v ≠ u := (Routing.relay_ne_endpoints fit.three ends j).1
  have bit : j ∈ Routing.pairBits fit.three u peer v (Routing.demand width u peer) := by
    simpa only [Routing.pairBits, dite_eq_left ends, Finset.mem_filter, Finset.mem_range, v, and_true] using hj
  let hop : Routing.Hop fit.three width u v := ⟨peer,⟨j,bit⟩⟩
  have room := hopLegRoom f im fit tab tripleFit pairFit (Or.inl rfl) relay_ne.symm
    (capacity v (fun e => relay_ne (Fin.ext e))) hop
  rw [im.1, im.2.1, endpointRelay_eq fit.three ends]
  exact room

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionLegTable.lean
section

/-! # Physical address safety from the actual transmission tables

A descriptor's loaded ordinal plus its local index belongs to its unordered
pair's demand. Every quotient inspected by a relay has an original bit on
each of the two incident legs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The offset and total directories read after scheduling name two completely
addressable intervals, of cubic and square length respectively. -/
theorem TableLayout.Image.directoryFits {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before) :
    frameField pub mem 17 + l.teams^3 ≤ 2^w ∧ frameField pub mem 18 + l.teams^2 ≤ 2^w := by
  have frame (i : ℕ) (hi : i < 21) : frameField pub mem i = before (l.frame+i) := by
    rw [frameField, hf]
    have inside := l.contains_offset (a := .frame) hi
    exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
      (al.separate .frame .ordinals _ (by decide) inside)
      (al.separate .frame .offsets _ (by decide) inside)
      (al.separate .frame .used _ (by decide) inside)
  rw [frame 17 (by decide), frame 18 (by decide), loaded.2.2.2.2.1, loaded.2.2.2.2.2.1]
  exact ⟨al.fits .offsets, al.fits .used⟩

/-- Every actual quotient of a scheduled pair gives two fitted addresses at its
relay, with the opposite endpoint supplying the second hop. -/
private theorem relayQuotientRooms (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w)
    (capacity : ∀ u v, f.header + Routing.legLoad fit.three width u v +
      Routing.legLoad fit.three width v u ≤ f.capacity) (u y : Fin f.teams) (hu : u ≠ y)
    (q : ℕ) (hq : q < Routing.scheduledLength u y ⟨f.team,fit.own⟩ (Routing.demand width u y)) :
    LegRoom w pub mem u f.team y q ∧ LegRoom w pub mem y f.team u q := by
  let v : Fin f.teams := ⟨f.team,fit.own⟩
  let e := Routing.ordinalEquiv fit.three u y v (Routing.demand width u y)
  let j := e.symm ⟨q,hq⟩
  let bit : Routing.Hop fit.three width u v := ⟨y,j⟩
  have quotient : j.val / (f.teams-2) = q :=
    (Routing.ordinalEquiv_val fit.three u y v _ j).symm.trans (congrArg Fin.val (e.apply_symm_apply _))
  have path : j.val ∈ Routing.pairBits fit.three u y v (Routing.demand width u y) := j.property
  have hpath : j.val ∈ (Finset.range (Routing.demand width u y)).filter
      (fun k => Routing.relay fit.three hu k = v) := by
    simpa only [Routing.pairBits, dite_eq_left hu] using path
  have routed := (Finset.mem_filter.mp hpath).2
  have ne := Routing.relay_ne_endpoints fit.three hu j.val
  rw [routed] at ne
  rw [← quotient]
  exact ⟨hopLegRoom f im fit tab tripleFit pairFit (Or.inr rfl) ne.1.symm (capacity u v) bit,
    hopLegRoom f im fit tab tripleFit pairFit (Or.inr rfl) ne.2.symm (capacity y v)
      (Routing.otherHop fit.three width bit)⟩

/-- The native triangular loop's two-sided word-space contract follows from
the allocated table image and the physical block capacity of equation (8.2). -/
theorem TableLayout.Image.relayRooms {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At pub mem) (fit : f.Fits w (pub 0))
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    RelayRooms w l.teams (fun u y => l.partnerLength row u f.team y) pub mem f.team := by
  have tab := image.addressTables al pub hf loaded
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al pub hf loaded
  rcases f with ⟨team,teams,processors,literal,link,header,dst⟩
  have hR : teams = l.teams := im.2.1.symm.trans tab.teams
  subst teams
  intro u hu y huy hy q hq
  let U : Fin l.teams := ⟨u,hu⟩
  let Y : Fin l.teams := ⟨y,hy⟩
  let V : Fin l.teams := ⟨team,fit.own⟩
  change q < l.partnerLength row U V Y at hq
  rw [l.partnerLength_eq row U V Y] at hq
  exact relayQuotientRooms _ im fit tab tripleFit pairFit capacity U Y
    (fun h => (Nat.ne_of_lt huy) (congrArg Fin.val h)) q hq

/-- A nonlocal descriptor's stored ordinal and local bit index are always below
the demand for its pair, in either endpoint orientation. -/
theorem TableLayout.Image.recordBit_lt_demand {l : TableLayout} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) {u y : Fin l.teams}
    (hu : u ≠ y) {i k : ℕ} (hi : i < l.count) (hk : k < (row i).width)
    (ends : (row i).first = u.val ∧ (row i).second = y.val ∨
      (row i).first = y.val ∧ (row i).second = u.val) :
    mem (l.ordinals+i)+k < Routing.demand (l.widthMatrix row) u y := by
  rw [image.ordinals i hi, Routing.demand, ite_eq_right hu]
  have ne : u.val ≠ y.val := fun e => hu (Fin.ext e)
  have hrow : (row i).first ≠ (row i).second := by
    rcases ends with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] <;> first | exact ne | exact ne.symm
  have mono : Monotone (@Fin.val l.teams) := fun _ _ e => e
  have hb := (Nat.add_lt_add_left hk (l.ordinal row i)).trans_le (l.ordinal_add_width_le row hi hrow)
  rcases ends with ⟨ha,hb'⟩ | ⟨ha,hb'⟩
  · simpa only [TableLayout.widthMatrix, TableLayout.pairKey, ha, hb', mono.map_min, mono.map_max] using hb
  · simpa only [TableLayout.widthMatrix, TableLayout.pairKey, ha, hb', mono.map_min, mono.map_max,
      min_comm y.val u.val, max_comm y.val u.val] using hb

/-- At either endpoint of a nonlocal seven-word record, the directory lookup
at the stored ordinal plus any local bit offset has word room at every step. -/
theorem TableLayout.Image.endpointRecordRoom {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At pub mem) (fit : f.Fits w (pub 0))
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (peer : Fin l.teams) (hd : f.team ≠ peer.val) {i k : ℕ}
    (hi : i < l.count) (hk : k < (row i).width)
    (ends : (row i).first = f.team ∧ (row i).second = peer.val ∨
      (row i).first = peer.val ∧ (row i).second = f.team) :
    let j := mem (l.ordinals+i)+k
    LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) peer j)
      peer (j/(frameField pub mem 1-2)) := by
  have tab := image.addressTables al pub hf loaded
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al pub hf loaded
  rcases f with ⟨team,teams,processors,literal,link,header,dst⟩
  have hR : teams = l.teams := im.2.1.symm.trans tab.teams
  subst teams
  let u : Fin l.teams := ⟨team,fit.own⟩
  exact endpointLegRoom _ im fit tab tripleFit pairFit (fun v _ => capacity u v) peer hd _
    (image.recordBit_lt_demand (u := u) (fun e => hd (congrArg Fin.val e)) hi hk ends)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATableIntervalImage.lean
section

/-! # The accumulating unordered width and ordinal arrays

One store saves the old pair width at the record's ordinal slot. A nonlocal record
then updates its single pair-width entry. This recurrence proves the exact prefix
image and preserves all addresses outside the two writable arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Memory update for one complete interval in the record pass. -/
def TableLayout.storeRecord (l : TableLayout) (r : TableRow) (i : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let k := l.widths+l.pairKey r.first r.second
  if r.first = r.second then Function.update mem (l.ordinals+i) 0
  else Function.update (Function.update mem (l.ordinals+i) (mem k)) k (mem k+r.width)

/-- The full width table, completed ordinal prefix, and preserved external contents
after processing exactly the first `i` descriptors. -/
structure TableLayout.IntervalImage (l : TableLayout) (row : ℕ → TableRow)
    (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The square table records every unordered pair's cumulative width. -/
  widths : ∀ k < l.teams^2, mem (l.widths+k) = l.pairWidth row i k
  /-- Every processed interval has the starting ordinal of that interval. -/
  ordinals : ∀ j < i, mem (l.ordinals+j) = l.ordinal row j
  /-- Other arrays and unallocated addresses retain their initial contents. -/
  outside : ∀ x, ¬ l.contains .widths x → ¬ l.contains .ordinals x → mem x = before x

/-- A transmission's accessed fields lie in the actual allocated record array. -/
theorem TableLayout.contains_record {l : TableLayout} {i q : ℕ} (hi : i < l.count) (hq : q < 7) :
    l.contains .records (7*i+l.records+q) := by
  change l.records ≤ _ ∧ _ < l.records+7*l.count
  omega

/-- Neither of the two output stores can alter a source descriptor. -/
theorem TableLayout.IntervalImage.recordsMatch {l : TableLayout} {w i : ℕ} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (h : l.IntervalImage row before i mem) (al : l.Allocated w)
    (initial : l.recordsMatch row before) : l.recordsMatch row mem := by
  intro j hj
  have hold (q : ℕ) (hq : q < 7) : mem (7*j+l.records+q) = before (7*j+l.records+q) :=
    h.outside _ (al.separate .records .widths _ (by decide) (l.contains_record hj hq))
      (al.separate .records .ordinals _ (by decide) (l.contains_record hj hq))
  have e := initial j hj
  dsimp only
  rw [← Nat.add_zero (7*j+l.records), hold 0 (by decide), Nat.add_zero, hold 1 (by decide),
    hold 2 (by decide), hold 3 (by decide)]
  exact e

/-- The prefix invariant is preserved by the exact ordinal and width stores. -/
theorem TableLayout.IntervalImage.store {l : TableLayout} {w i : ℕ} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (h : l.IntervalImage row before i mem) (al : l.Allocated w)
    (fit : l.RowsFit w row) (hi : i < l.count) :
    l.IntervalImage row before (i+1) (l.storeRecord (row i) i mem) := by
  have hk : (l.pairKey (row i).first (row i).second) < l.teams^2 := l.pairKey_lt (fit.labels i hi).2.1 (fit.labels i hi).2.2
  have ha : l.contains .widths (l.widths+(l.pairKey (row i).first (row i).second)) := l.contains_offset (a := .widths) hk
  have ho : l.contains .ordinals (l.ordinals+i) := l.contains_offset (a := .ordinals) hi
  have disjoint (k j : ℕ) (kfit : k < l.teams^2) (jfit : j < l.count) : l.widths+k ≠ l.ordinals+j :=
    fun e => al.separate .widths .ordinals _ (by decide) (l.contains_offset (a := .widths) kfit)
      (e ▸ l.contains_offset (a := .ordinals) jfit)
  constructor
  · intro k kfit
    have hd := disjoint k i kfit hi
    rw [TableLayout.pairWidth, Finset.sum_range_succ]
    by_cases eq : (row i).first = (row i).second
    · simp only [TableLayout.storeRecord, eq, ite_true, Function.update_of_ne hd,
        ne_eq, not_true_eq_false, false_and, ite_false, Nat.add_zero]
      exact h.widths k kfit
    · by_cases he : (l.pairKey (row i).first (row i).second) = k
      · subst k
        simpa [TableLayout.storeRecord, eq, TableLayout.pairWidth] using congrArg (· + (row i).width) (h.widths (l.pairKey (row i).first (row i).second) hk)
      · have hn : l.widths+k ≠ l.widths+(l.pairKey (row i).first (row i).second) := by omega
        simp only [TableLayout.storeRecord, eq, ite_false, Function.update_of_ne hn, Function.update_of_ne hd,
          he, and_false, Nat.add_zero]
        exact h.widths k kfit
  · intro j hj
    have hji : j ≤ i := by omega
    have hd := (disjoint (l.pairKey (row i).first (row i).second) j hk (by omega)).symm
    by_cases e : j = i
    · subst j
      by_cases eq : (row i).first = (row i).second
      · simp only [TableLayout.storeRecord, TableLayout.ordinal, eq, ite_true, Function.update_self]
      · simpa only [TableLayout.storeRecord, TableLayout.ordinal, eq, ite_false, Function.update_of_ne hd,
          Function.update_self] using h.widths (l.pairKey (row i).first (row i).second) hk
    · have hn : l.ordinals+j ≠ l.ordinals+i := by omega
      by_cases eq : (row i).first = (row i).second <;>
        simpa [TableLayout.storeRecord, eq, Function.update_of_ne hd, Function.update_of_ne hn]
          using h.ordinals j (by omega)
  · intro x hn ho'
    have ha' : x ≠ l.widths+(l.pairKey (row i).first (row i).second) := fun e => hn (e ▸ ha)
    have ho'' : x ≠ l.ordinals+i := fun e => ho' (e ▸ ho)
    by_cases eq : (row i).first = (row i).second <;>
      simpa [TableLayout.storeRecord, eq, Function.update_of_ne ha', Function.update_of_ne ho'']
        using h.outside x hn ho'

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATableIntervalKernel.lean
section

/-! # The seven-word transmission scan on the physical instruction table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem width_increment_fits {w i : ℕ} {l : TableLayout} {row : ℕ → TableRow}
    (fit : l.RowsFit w row) (hi : i < l.count) (hn : (row i).first ≠ (row i).second) :
    l.pairWidth row i (l.pairKey (row i).first (row i).second) + (row i).width < 2^w := by
  have h := (l.pairWidth_le_sum row (i := i+1) hi (l.pairKey (row i).first (row i).second)).trans_lt fit.widths
  simpa [TableLayout.pairWidth, Finset.sum_range_succ, hn] using h

set_option maxHeartbeats 2000000 in
/-- The actual record kernel saves the previous pair width in the ordinal array and
increments the indicated pair. All arithmetic is certified from the allocated intervals
and the global width bound, including the carry check on a nonlocal interval. -/
theorem run_tabulateInterval {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : TableLayout) (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row)
    (before : ℕ → ℕ) (initial : l.recordsMatch row before) (i : ℕ) (hi : i < l.count)
    (s : Bank w) (m : Memory w) (hreg : l.ready (.ofWords s m)) (h13 : (s 13).val = i)
    (image : l.IntervalImage row before i (readings m)) :
    BoundedRun pub macros tabulateInterval s m tabulateInterval.slots (fun z =>
      l.ready z ∧ z.reg 13 = i+1 ∧ z.mem = l.storeRecord (row i) i (readings m)) := by
  let z := NatState.ofWords s m
  have h0 : z.reg 0 = 0 := hreg 0 (by decide)
  have h1 : z.reg 1 = 1 := hreg 1 (by decide)
  have h2 : z.reg 2 = 2 := hreg 2 (by decide)
  have h3 : z.reg 3 = l.teams := hreg 3 (by decide)
  have h6 : z.reg 6 = l.records := hreg 6 (by decide)
  have h8 : z.reg 8 = l.widths := hreg 8 (by decide)
  have h11 : z.reg 11 = l.ordinals := hreg 11 (by decide)
  have h12 : z.reg 12 = 7 := hreg 12 (by decide)
  have h13' : z.reg 13 = i := h13
  have hm := image.recordsMatch al initial i hi
  dsimp only at hm
  obtain ⟨hk,hx,hy,hw⟩ := hm
  change z.mem (7*i+l.records) = (row i).kind at hk
  change z.mem (7*i+l.records+1) = (row i).first at hx
  change z.mem (7*i+l.records+2) = (row i).second at hy
  change z.mem (7*i+l.records+3) = (row i).width at hw
  have hmul : i*7 = 7*i := Nat.mul_comm _ _
  have hr2 : 7*i+l.records+1+1 = 7*i+l.records+2 := by omega
  have hr3 : 7*i+l.records+2+1 = 7*i+l.records+3 := by omega
  obtain ⟨hkind,hfirst,hsecond⟩ := fit.labels i hi
  have headroom := al.address (l.contains_record (q := 3) hi (by decide))
  have ordinalroom := al.address (l.contains_offset (a := .ordinals) hi)
  change l.ordinals+i < 2^w at ordinalroom
  have incroom : i+1 < 2^w := Nat.lt_of_le_of_lt hi al.countFits
  have pairroom := al.address (l.contains_offset (a := .widths) (l.pairKey_lt hfirst hsecond))
  let key := l.pairKey (row i).first (row i).second
  have widthroom (hn : (row i).first ≠ (row i).second) : z.mem (l.widths+key)+(row i).width < 2^w := by
    rw [show z.mem (l.widths+key) = _ from image.widths key (l.pairKey_lt hfirst hsecond)]
    exact width_increment_fits fit hi hn
  have calcIndex : (min (row i).first (row i).second)*l.teams+max (row i).first (row i).second+l.widths =
      l.widths+key := Nat.add_comm _ _
  have safe : tabulateInterval.fixedSafe w (readings pub) z := by
    by_cases eq : (row i).first = (row i).second
    · simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, Code.fixedSafe,
        Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
        h1,h2,h3,h6,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hkind,hsecond,eq]
      omega
    · have hwfit := widthroom eq
      by_cases ord : (row i).first < (row i).second
      · have hidx := calcIndex
        simp only [min_eq_left ord.le, max_eq_right ord.le] at hidx
        simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
          Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
          h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,hkind,hfirst,hsecond,eq,ord,hidx]
        change l.widths+key < 2^w at pairroom
        omega
      · have hidx := calcIndex
        simp only [min_eq_right (le_of_not_gt ord), max_eq_left (le_of_not_gt ord)] at hidx
        simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
          Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
          h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,hkind,hfirst,hsecond,eq,ord,hidx]
        change l.widths+key < 2^w at pairroom
        omega
  apply (tabulateInterval.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨TableLayout.ready_fixed hreg (c := tabulateInterval) (by decide) _, ?_⟩
  change (tabulateInterval.fixedEval (readings pub) z).reg 13 = i+1 ∧
    (tabulateInterval.fixedEval (readings pub) z).mem = l.storeRecord (row i) i z.mem
  by_cases eq : (row i).first = (row i).second
  · simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, Code.fixedEval,
      Code.evalNat, addressOp, h0,h1,h2,h3,h6,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hkind,hsecond,
      eq, TableLayout.storeRecord]
  · by_cases ord : (row i).first < (row i).second
    · have hidx := calcIndex
      simp only [min_eq_left ord.le, max_eq_right ord.le] at hidx
      simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
        Code.fixedEval, Code.evalNat, addressOp, h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,
        hkind,hfirst,hsecond,eq,ord,hidx, TableLayout.storeRecord,key]
    · have hidx := calcIndex
      simp only [min_eq_right (le_of_not_gt ord), max_eq_left (le_of_not_gt ord)] at hidx
      simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
        Code.fixedEval, Code.evalNat, addressOp, h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,
        hkind,hfirst,hsecond,eq,ord,hidx, TableLayout.storeRecord,key]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATableIntervalPass.lean
section

/-! # Linear-time native compilation of every transmission interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Clearing just the square table establishes the initial width and ordinal invariant. -/
theorem intervalImage_cleared (l : TableLayout) (row : ℕ → TableRow) (m : ℕ → ℕ) :
    l.IntervalImage row m 0 (zeroPrefix l.widths (l.teams^2) m) := by
  constructor
  · intro k hk
    simp [zeroPrefix, TableLayout.pairWidth, hk]
  · intro i hi
    omega
  · intro x hx _
    change ¬ (l.widths ≤ x ∧ x < l.widths+l.teams^2) at hx
    simp [zeroPrefix, hx]

/-- The fixed interval pass visits one whole seven-word descriptor per iteration.
The terminal square table and every interval ordinal are certified against the mathematical
prefix counts, including records with zero width and co-located endpoints. -/
theorem run_intervalPass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : TableLayout) (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row)
    (before : ℕ → ℕ) (initial : l.recordsMatch row before)
    (s : Bank w) (m : Memory w) (ready : l.ready (.ofWords s m))
    (start : l.IntervalImage row before 0 (readings m)) :
    BoundedRun pub macros intervalPass s m (l.count*(tabulateInterval.slots+1)+2)
      (fun z => l.ready z ∧ l.IntervalImage row before l.count z.mem) := by
  let P (i : ℕ) (z : NatState) := l.ready z ∧ z.reg 13 = i ∧ l.IntervalImage row before i z.mem
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 7 = l.count :=
    ⟨h.2.1, h.1 7 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros tabulateInterval u mu tabulateInterval.slots (P (i+1)) :=
    (run_tabulateInterval pub macros l row al fit before initial i hi u mu h.1 h.2.1 h.2.2).mono le_rfl
      (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2 ▸ h.2.2.store al fit hi⟩)
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 7 tabulateInterval)
    (t := (l.count-0)*(tabulateInterval.slots+1)+1) (Q := P l.count)
    (fun u mu hu => run_counted_loop pub macros 13 7 tabulateInterval l.count tabulateInterval.slots
      P regs step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨TableLayout.ready_fixed ready (c := .copy 13 0) (by decide) _, ?_, start⟩
        simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]))
  exact run.mono (by change 1+((l.count-0)*(tabulateInterval.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega)
    fun _ h => ⟨h.1,h.2.2⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeSharedRows.lean
section

/-! # Shared routing intervals for distinct symbol groups

Each unordered distinct pair of symbols gets one descriptor, with a separate
ordered address at each endpoint. The two addresses remain distinct when
both groups belong to the same team. Previously emitted data rows stay at
the beginning of the same seven-word buffer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Layout supplied by the public declaration, group-assignment and data passes. -/
structure Layout where
  /-- Common frame address. -/
  frame : ℕ
  /-- Alphabet size at the chosen coordinate. -/
  groups : ℕ
  /-- Number of cube coordinates. -/
  axes : ℕ
  /-- The chosen coordinate. -/
  axis : ℕ
  /-- Header of the declaration block. -/
  header : ℕ
  /-- Address of the declared crossing widths. -/
  lengths : ℕ
  /-- Fixed selector width of each distinct group pair. -/
  selectors : ℕ
  /-- Address of the symbol-to-team array. -/
  owners : ℕ
  /-- Base of the ordered endpoint buffers. -/
  banks : ℕ
  /-- Fixed spacing between successive endpoint buffers. -/
  stride : ℕ
  /-- The seven-word transmission array. -/
  records : ℕ
  /-- Count of data records at the beginning of the array. -/
  dataCount : ℕ

/-- Public, ordered endpoint view of the shared list. -/
def Layout.view (l : Layout) (s t : ℕ) := l.banks + l.stride*(s*l.groups+t)

/-- The crossing width read from the declared row at the chosen coordinate. -/
def Layout.crossWidth (l : Layout) (m : ℕ → ℕ) (s t : ℕ) :=
  m (l.lengths+(s*l.groups+t)*l.axes+l.axis)

/-- All seven words in the actual shared record. Its kind and source-base fields are zero. -/
def Layout.row (l : Layout) (m : ℕ → ℕ) (s t : ℕ) : Fin 7 → ℕ :=
  ![0,m (l.owners+s),m (l.owners+t),l.selectors+l.crossWidth m s t,0,l.view s t,l.view t s]

/-- Count of completed rows before visiting ordered inner index `s` in outer group `t`. -/
def Layout.rowIndex (l : Layout) (s t : ℕ) := l.dataCount + t.choose 2 + s

/-- Base word address of an output record. -/
def Layout.address (l : Layout) (i : ℕ) := l.records+7*i

/-- Seven actual scalar word stores for a descriptor. -/
def writeRow (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update m a (f 0)) (a+1) (f 1)) (a+2) (f 2)) (a+3) (f 3))
    (a+4) (f 4)) (a+5) (f 5)) (a+6) (f 6)

/-- Read back any of the seven words after the native store sequence. -/
theorem writeRow_inside (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) (j : Fin 7) :
    writeRow m a f (a+j.val) = f j := by
  fin_cases j <;> simp [writeRow]

/-- The store sequence changes no memory outside its single output record. -/
theorem writeRow_outside (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) (x : ℕ) (h : x < a ∨ a+7 ≤ x) :
    writeRow m a f x = m x := by
  unfold writeRow
  repeat rw [Function.update_of_ne (by omega)]

/-- Persistent frame registers throughout emission. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 7 | 3 => l.groups | 4 => l.axes | 5 => l.axis | 6 => l.owners
  | 7 => l.lengths | 8 => l.selectors | 9 => l.banks | 10 => l.stride | 11 => l.records
  | 12 => l.dataCount | _ => 0

/-- Public setup fields are resident in registers zero through twelve. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 12 → z.reg j = l.regValue j.val

/-- Scratch-only row operations preserve the loaded frame. -/
theorem Layout.Ready.fixed {l : Layout} {z : NatState} (h : l.Ready z)
    {c : Code} (hc : c.protects 13 = true) (pub : Arg → ℕ) : l.Ready (c.fixedEval pub z) :=
  fun j hj => (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- Square addresses and the extent of the compact descriptor array fit the word size.
Input words are outside the output region. The view stride covers every declared list. -/
structure Layout.Fits (l : Layout) (w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- Frame and the secondary declaration header are addressable. -/
  headers : l.frame+86 < 2^w ∧ l.header+6 < 2^w
  /-- Group count fits the outer loop counter. -/
  groupFit : l.groups < 2^w
  /-- The chosen axis is a legal coordinate. -/
  axisFit : l.axis < l.axes
  /-- Numeric pair indices fit. -/
  square : l.groups^2 < 2^w
  /-- The entire declared width matrix is addressable. -/
  lengthsFit : l.lengths+l.groups^2*l.axes ≤ 2^w
  /-- The group-owner map is addressable. -/
  ownersFit : l.owners+l.groups ≤ 2^w
  /-- The width of one shared list fits and does not exceed its reserved stride. -/
  widthFit : ∀ t < l.groups, ∀ s < t, l.selectors + l.crossWidth before s t ≤ l.stride
  /-- Each possible ordered endpoint buffer is addressable. -/
  viewsFit : l.banks+l.stride*l.groups^2 ≤ 2^w
  /-- Output record count and byte extent. -/
  countFit : l.dataCount+l.groups.choose 2 < 2^w
  /-- Seven consecutive words are reserved for every data and shared row. -/
  recordsFit : l.address (l.dataCount+l.groups.choose 2) ≤ 2^w
  /-- All width, owner and frame words needed during emission are outside the output records. -/
  separate : ∀ t < l.groups, ∀ s < t, ∀ x ∈ [l.owners+s,l.owners+t,l.lengths+(s*l.groups+t)*l.axes+l.axis,l.frame+13],
    x < l.address l.dataCount ∨ l.address (l.dataCount+l.groups.choose 2) ≤ x

/-- Every completed output row is correct and addresses outside the completed prefix
retain their original values, including the input data records. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (next : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The seven actual fields of each completed pair. -/
  rows : ∀ t < l.groups, ∀ s < t, l.rowIndex s t < next → ∀ j : Fin 7,
    mem (l.address (l.rowIndex s t)+j.val) = l.row before s t j
  /-- All words outside the completed interval. -/
  outside : ∀ x, x < l.address l.dataCount ∨ l.address next ≤ x → mem x = before x

/-- Triangular numbering reserves precisely the distinct symbol pairs before each outer group. -/
theorem choose_succ_two (t : ℕ) : (t+1).choose 2 = t.choose 2 + t := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Distinct oriented pairs occupy distinct compact descriptor indices. -/
theorem Layout.rowIndex_inj {l : Layout} {s t s' t' : ℕ} (hs : s < t) (hs' : s' < t')
    (he : l.rowIndex s t = l.rowIndex s' t') : s = s' ∧ t = t' := by
  dsimp [rowIndex] at he
  have ht : t = t' := by
    rcases lt_trichotomy t t' with h | h | h
    · have hh := Nat.choose_le_choose 2 h
      rw [choose_succ_two] at hh
      omega
    · exact h
    · have hh := Nat.choose_le_choose 2 h
      rw [choose_succ_two] at hh
      omega
  subst t'
  exact ⟨by omega,rfl⟩

/-- Completed rows and outside words remain exact after emitting the next pair. -/
theorem Layout.Image.step {l : Layout} {before mem : ℕ → ℕ} {s t : ℕ} (ht : t < l.groups) (hs : s < t)
    (h : l.Image before (l.rowIndex s t) mem) :
    l.Image before (l.rowIndex s t+1) (writeRow mem (l.address (l.rowIndex s t)) (l.row before s t)) := by
  constructor
  · intro t' _ s' hs' hnext j
    by_cases he : l.rowIndex s' t' = l.rowIndex s t
    · obtain ⟨rfl,rfl⟩ := l.rowIndex_inj hs' hs he
      exact writeRow_inside ..
    · rw [writeRow_outside]
      · exact h.rows t' (by assumption) s' hs' (by omega) j
      · left
        dsimp [Layout.address]
        have := j.isLt
        omega
  · intro x hx
    have hge : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    rw [writeRow_outside]
    · apply h.outside
      dsimp [Layout.address] at *
      omega
    · dsimp [Layout.address] at *
      omega

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeSharedRowsLoad.lean
section

/-! # Native field calculation for the shared record of two distinct groups -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The rank of a real pair fits in the reserved triangular suffix. -/
theorem Layout.index_lt {l : Layout} {s t : ℕ} (hs : s < t) (ht : t < l.groups) :
    l.rowIndex s t < l.dataCount+l.groups.choose 2 := by
  have h := Nat.choose_le_choose 2 ht
  rw [choose_succ_two] at h
  dsimp [rowIndex]
  omega

private theorem square_key {s t d : ℕ} (hs : s < d) (ht : t < d) : s*d+t < d^2 := calc
  _ < (s+1)*d := by rw [Nat.add_mul,one_mul]; omega
  _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans_eq (pow_two _).symm

/-- The fixed instruction block for reading the two owners and the declared width,
and forming the addresses of their two views. The inner symbol is in register 14. -/
def loadFields : Code := .block [
  .binary .mul 16 2 15,.binary .add 16 11 16,
  .binary .add 17 6 14,.load 17 17,.binary .add 18 6 13,.load 18 18,
  .binary .mul 22 14 3,.binary .add 22 22 13,.binary .mul 23 13 3,.binary .add 23 23 14,
  .binary .mul 24 22 4,.binary .add 24 7 24,.binary .add 24 24 5,.load 19 24,.binary .add 19 8 19,
  .binary .mul 20 10 22,.binary .add 20 9 20,.binary .mul 21 10 23,.binary .add 21 9 21]

/-- The buffered row fields, with the original loop indices intact. -/
structure Buffered (l : Layout) (before : ℕ → ℕ) (s t : ℕ) (z : NatState) : Prop where
  /-- Immutable configuration registers. -/
  ready : l.Ready z
  /-- Outer and inner loop counters and output cursor. -/
  counters : z.reg 13 = t ∧ z.reg 14 = s ∧ z.reg 15 = l.rowIndex s t
  /-- Absolute start of this seven-word output. -/
  record : z.reg 16 = l.address (l.rowIndex s t)
  /-- Actual first and second owner, list width and both destination addresses. -/
  fields : z.reg 17 = before (l.owners+s) ∧ z.reg 18 = before (l.owners+t) ∧
    z.reg 19 = l.selectors+l.crossWidth before s t ∧ z.reg 20 = l.view s t ∧ z.reg 21 = l.view t s

set_option maxHeartbeats 2000000 in
/-- Correct natural contents and address safety of the physical group-row read.
The fresh descriptor is computed from the real declaration and owner arrays. -/
theorem run_loadFields {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (ready : l.Ready (.ofWords bank m))
    (ct : (bank 13).val = t) (cs : (bank 14).val = s) (ci : (bank 15).val = l.rowIndex s t)
    (image : l.Image before (l.rowIndex s t) (readings m)) :
    BoundedRun pub macros loadFields bank m loadFields.slots (fun z =>
      Buffered l before s t z ∧ z.mem = readings m) := by
  let z := NatState.ofWords bank m
  have r2 : z.reg 2 = 7 := ready 2 (by decide)
  have r3 : z.reg 3 = l.groups := ready 3 (by decide)
  have r4 : z.reg 4 = l.axes := ready 4 (by decide)
  have r5 : z.reg 5 = l.axis := ready 5 (by decide)
  have r6 : z.reg 6 = l.owners := ready 6 (by decide)
  have r7 : z.reg 7 = l.lengths := ready 7 (by decide)
  have r8 : z.reg 8 = l.selectors := ready 8 (by decide)
  have r9 : z.reg 9 = l.banks := ready 9 (by decide)
  have r10 : z.reg 10 = l.stride := ready 10 (by decide)
  have r11 : z.reg 11 = l.records := ready 11 (by decide)
  have r13 : z.reg 13 = t := ct
  have r14 : z.reg 14 = s := cs
  have r15 : z.reg 15 = l.rowIndex s t := ci
  have hrow := l.index_lt hs ht
  have hout := fit.recordsFit
  change l.records+7*(l.dataCount+l.groups.choose 2) ≤ 2^w at hout
  have ext (a : ℕ) (ha : a ∈ [l.owners+s,l.owners+t,l.lengths+(s*l.groups+t)*l.axes+l.axis,l.frame+13]) :
      z.mem a = before a := by
    apply image.outside
    have ho := fit.separate t ht s hs a ha
    dsimp [Layout.address] at *
    omega
  have ro := ext (l.owners+s) (by simp)
  have rt := ext (l.owners+t) (by simp)
  have rd : z.mem (l.lengths+(s*l.groups+t)*l.axes+l.axis) = l.crossWidth before s t := ext _ (by simp)
  have ks := square_key (hs.trans ht) ht
  have kt := square_key ht (hs.trans ht)
  have kl (k : ℕ) (hk : k < l.groups^2) : l.lengths+k*l.axes+l.axis < 2^w := by
    have h := Nat.mul_le_mul_right l.axes hk
    rw [Nat.succ_mul] at h
    have := fit.lengthsFit
    have := fit.axisFit
    omega
  have kb (k : ℕ) (hk : k < l.groups^2) : l.banks+l.stride*k < 2^w := by
    have h := Nat.mul_le_mul_left l.stride hk
    rw [Nat.mul_succ] at h
    by_cases hz : l.stride = 0
    · have hb : l.banks < 2^w := r9 ▸ (bank 9).isLt
      simpa [hz] using hb
    · have := fit.viewsFit; omega
  have kvs := kb _ ks
  have kvt := kb _ kt
  have kvl := kl _ ks
  have hstride : l.stride < 2^w := r10 ▸ (bank 10).isLt
  have hlen := (fit.widthFit t ht s hs).trans_lt hstride
  have hsafe : loadFields.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r13,r14,r15,
      rd,hlen]
    have := fit.square
    have := fit.ownersFit
    omega
  apply (loadFields.runFixed pub macros bank m hsafe).mono le_rfl
  rintro result rfl
  change Buffered l before s t (loadFields.fixedEval (readings pub) z) ∧ (loadFields.fixedEval (readings pub) z).mem = z.mem
  refine ⟨⟨ready.fixed (c := loadFields) (by decide) _,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,Layout.address,Layout.view,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r13,r14,r15,rd,ro,rt]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeSharedRowsStore.lean
section

/-! # Appending the actual seven-word shared transmission record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Write the complete kind-zero shared interval in the transmission ABI.
The inner symbol and output cursor are then advanced. -/
def storeFields : Code := .block [
  .store 16 0, .binary .add 16 16 1, .store 16 17,
  .binary .add 16 16 1, .store 16 18, .binary .add 16 16 1, .store 16 19,
  .binary .add 16 16 1, .store 16 0, .binary .add 16 16 1, .store 16 20,
  .binary .add 16 16 1, .store 16 21,
  .binary .add 14 14 1, .binary .add 15 15 1]

/-- The full row-emission instruction sequence. -/
def emitPair : Code := .seq loadFields storeFields

/-- Configuration of the nested symbol loops and the contiguous output prefix. -/
structure LoopState (l : Layout) (before : ℕ → ℕ) (s t : ℕ) (z : NatState) : Prop where
  /-- Stable public layout. -/
  ready : l.Ready z
  /-- Outer symbol. -/
  outer : z.reg 13 = t
  /-- Inner symbol. -/
  inner : z.reg 14 = s
  /-- First free output record. -/
  cursor : z.reg 15 = l.rowIndex s t
  /-- The actual seven fields of all completed records. -/
  image : l.Image before (l.rowIndex s t) z.mem

set_option maxHeartbeats 2000000 in
private theorem run_store {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (buffer : Buffered l before s t (.ofWords bank m))
    (image : l.Image before (l.rowIndex s t) (readings m)) :
    BoundedRun pub macros storeFields bank m storeFields.slots (LoopState l before (s+1) t) := by
  let z := NatState.ofWords bank m
  have r0 : z.reg 0 = 0 := buffer.ready 0 (by decide)
  have r1 : z.reg 1 = 1 := buffer.ready 1 (by decide)
  obtain ⟨r13,r14,r15⟩ := buffer.counters
  change z.reg 13 = t at r13
  change z.reg 14 = s at r14
  change z.reg 15 = l.rowIndex s t at r15
  have r16 : z.reg 16 = l.address (l.rowIndex s t) := buffer.record
  obtain ⟨r17,r18,r19,r20,r21⟩ := buffer.fields
  change z.reg 17 = _ at r17
  change z.reg 18 = _ at r18
  change z.reg 19 = _ at r19
  change z.reg 20 = _ at r20
  change z.reg 21 = _ at r21
  have hrow := l.index_lt hs ht
  have ha : l.address (l.rowIndex s t)+6 < 2^w := by
    have ha := fit.recordsFit
    dsimp [Layout.address] at *
    omega
  have hi : s+1 < 2^w := by have := fit.groupFit; omega
  have hc : l.rowIndex s t+1 < 2^w := by have := fit.countFit; omega
  have hsafe : storeFields.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [storeFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r1,r14,r15,r16,hi,hc]
    omega
  apply (storeFields.runFixed pub macros bank m hsafe).mono le_rfl
  rintro out rfl
  change LoopState l before (s+1) t (storeFields.fixedEval (readings pub) z)
  have wrote : (storeFields.fixedEval (readings pub) z).mem =
      writeRow z.mem (l.address (l.rowIndex s t)) (l.row before s t) := by
    simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      r0,r1,r16,r17,r18,r19,r20,r21,writeRow,Layout.row]
  refine ⟨buffer.ready.fixed (c := storeFields) (by decide) _,?_,?_,?_,?_⟩
  · simpa (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp] using r13
  · simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,r14,r1]
  · simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,r15,r1,Layout.rowIndex,Nat.add_assoc]
  · rw [wrote]
    exact image.step ht hs

/-- Each genuinely executed symbol-pair step emits its declared interval, keeps the outer symbol
fixed, and advances both the inner symbol and contiguous record cursor by one. -/
theorem run_emitPair {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (state : LoopState l before s t (.ofWords bank m)) :
    BoundedRun pub macros emitPair bank m (loadFields.slots+storeFields.slots) (LoopState l before (s+1) t) := by
  apply (run_loadFields pub macros l before fit hs ht bank m state.ready state.outer state.inner state.cursor state.image).seq
  intro u mu hu
  apply run_store pub macros l before fit hs ht u mu hu.1
  rw [show readings mu = _ from hu.2]
  exact state.image

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeSharedRowsPass.lean
section

/-! # Sparse native enumeration of all and only distinct symbol-pair lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Emit one triangular row of the public symbol-pair matrix. -/
def outerStep : Code := .seq (.copy 14 0) (.seq (.whileLt 14 13 emitPair) (.binary .add 13 13 1))

/-- The group-pair array is built without a scan of the packet population. -/
def pass : Code := .seq (.block [.copy 13 0,.copy 15 12]) (.whileLt 13 3 outerStep)

/-- The prefix before beginning outer symbol `t`. -/
structure OuterState (l : Layout) (before : ℕ → ℕ) (t : ℕ) (z : NatState) : Prop where
  /-- Public configuration registers. -/
  ready : l.Ready z
  /-- Outer symbol counter. -/
  outer : z.reg 13 = t
  /-- Free descriptor cursor at the beginning of the new triangular row. -/
  cursor : z.reg 15 = l.rowIndex 0 t
  /-- Actual fields of the emitted symbol pairs. -/
  image : l.Image before (l.rowIndex 0 t) z.mem

private theorem outer_next (l : Layout) (t : ℕ) : l.rowIndex t t = l.rowIndex 0 (t+1) := by
  simp [Layout.rowIndex,choose_succ_two,Nat.add_assoc]

private theorem run_outer {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {t : ℕ} (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (st : OuterState l before t (.ofWords bank m)) :
    BoundedRun pub macros outerStep bank m (3 + l.groups*(loadFields.slots+storeFields.slots+1))
      (OuterState l before (t+1)) := by
  have regs (i : ℕ) (z : NatState) (hi : LoopState l before i t z) :
      z.reg 14 = i ∧ z.reg 13 = t := ⟨hi.inner,hi.outer⟩
  have step (i : ℕ) (hi : i < t) (s : Bank w) (mu : Memory w) (hz : LoopState l before i t (.ofWords s mu)) :=
    run_emitPair pub macros l before fit hi ht s mu hz
  have start := (Code.copy 14 0).runFixed pub macros bank m trivial
  have after (u : Bank w) (mu : Memory w) (hu : LoopState l before t t (.ofWords u mu)) :
      BoundedRun pub macros (.binary .add 13 13 1) u mu 1 (OuterState l before (t+1)) := by
    have one : (u 1).val = 1 := hu.ready 1 (by decide)
    have pos : t+1 < 2^w := by have := fit.groupFit; omega
    have ct : (u 13).val = t := hu.outer
    have code := (Code.binary .add 13 13 1).runFixed pub macros u mu
      (by simpa [Code.fixedSafe,Code.safeReadOnly,addressOpFits,NatState.ofWords,readings,ct,one] using pos)
    apply code.mono le_rfl
    rintro z rfl
    refine ⟨hu.ready.fixed (c := .binary .add 13 13 1) (by decide) _,?_,?_,?_⟩
    · simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,ct,one]
    · simpa (config := {decide := true}) [← outer_next,Code.fixedEval,Code.evalNat] using hu.cursor
    · simpa only [← outer_next,Code.fixedEval] using hu.image
  have result := start.seq (b := .seq (.whileLt 14 13 emitPair) (.binary .add 13 13 1))
    (t := (t-0)*(loadFields.slots+storeFields.slots+1)+1+1) (Q := OuterState l before (t+1))
    (fun u mu hu => (run_counted_loop pub macros 14 13 emitPair t _ (fun i z => LoopState l before i t z)
      regs step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        exact ⟨st.ready.fixed (c := .copy 14 0) (by decide) _, st.outer,st.ready 0 (by decide),st.cursor,st.image⟩)).seq after)
  apply result.mono _ fun _ => id
  change 1+((t-0)*(loadFields.slots+storeFields.slots+1)+1+1) ≤ _
  rw [Nat.sub_zero]
  have := Nat.mul_le_mul_right (loadFields.slots+storeFields.slots+1) ht.le
  omega

/-- Native execution appends one seven-word record per unordered distinct symbol pair.
The cost depends quadratically on the alphabet size, independently of the shared width. -/
theorem run_pass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (bank : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (ready : l.Ready (.ofWords bank m)) :
    BoundedRun pub macros pass bank m (3 + l.groups*(3+l.groups*(loadFields.slots+storeFields.slots+1)+1))
      (OuterState l (readings m) l.groups) := by
  let setup := Code.block [.copy 13 0,.copy 15 12]
  have init := setup.runFixed pub macros bank m (by trivial)
  have regs (i : ℕ) (z : NatState) (hz : OuterState l (readings m) i z) : z.reg 13 = i ∧ z.reg 3 = l.groups :=
    ⟨hz.outer,hz.ready 3 (by decide)⟩
  have hi : l.Image (readings m) (l.rowIndex 0 0) (readings m) := by
    constructor
    · intro t ht s hs hlt
      simp [Layout.rowIndex] at hlt
      omega
    · exact fun _ _ => rfl
  have run := init.seq (b := .whileLt 13 3 outerStep)
    (t := (l.groups-0)*(3+l.groups*(loadFields.slots+storeFields.slots+1)+1)+1)
    (Q := OuterState l (readings m) l.groups) (fun u mu hu =>
      run_counted_loop pub macros 13 3 outerStep l.groups _ (OuterState l (readings m)) regs
        (fun _ ht s m hz => run_outer pub macros l _ fit ht s m hz) 0 (Nat.zero_le _) u mu (by
          rw [hu]
          refine ⟨ready.fixed (c := setup) (by decide) _,?_,?_,hi⟩
          · exact ready 0 (by decide)
          · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,Layout.rowIndex,Layout.regValue] using ready 12 (by decide)))
  apply run.mono _ fun _ => id
  change 2+((l.groups-0)*_+1) ≤ _
  rw [Nat.sub_zero]
  omega

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeSharedRowsSetup.lean
section

/-! # Reading the real group, declaration and bank frames before shared-row emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The actual public layout produced by the data, declaration and group-assignment passes. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Record buffer and the number of already written data rows. -/
  records : mem (l.frame+12) = l.records ∧ mem (l.frame+13) = l.dataCount
  /-- Alphabet size and cube dimension. -/
  shape : mem (l.frame+59) = l.groups ∧ mem (l.frame+60) = l.axes
  /-- Declaration header pointer. -/
  declaration : mem (l.frame+63) = l.header
  /-- The public base of the owner map. -/
  owners : mem (l.frame+77) = l.owners
  /-- Ordered pair-bank base and address stride. -/
  views : mem (l.frame+85) = l.banks ∧ mem (l.frame+86) = l.stride
  /-- Crossing-width matrix, chosen coordinate and fixed selector length. -/
  header : mem (l.header+1) = l.lengths ∧ mem (l.header+5) = l.axis ∧ mem (l.header+6) = l.selectors

/-- Indirect lookup inside the declaration header, whose base is in register 27. -/
def indirect (dst : Reg) (field : Word 8) : Code :=
  .block [.constant 63 field,.binary .add 62 27 63,.load dst 62]

private theorem indirect_eval (dst : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (indirect dst f).fixedEval pub z =
      ⟨Function.update (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 27+f.val))
        dst (z.mem (z.reg 27+f.val)),z.mem⟩ := by
  simp (config := {decide := true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

/-- Load all twelve physical input registers, reading the variable declaration fields indirectly. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 7,
  readFrame 3 62 63 59,readFrame 4 62 63 60,readFrame 27 62 63 63,
  readFrame 6 62 63 77,readFrame 9 62 63 85,readFrame 10 62 63 86,
  readFrame 11 62 63 12,readFrame 12 62 63 13,indirect 5 5,indirect 7 1,indirect 8 6]

set_option maxHeartbeats 2000000 in
/-- The native setup obtains its actual declarations from RAM. Its cost is fixed and it leaves all memory intact. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (h : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 86) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := fit.headers.1; omega)
  have room : 7 < 2^w := by have := fit.headers.1; omega
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,hp,h.declaration,room,
      fs _ _ _ (by decide : (59 : Word 8).val ≤ 86),fs _ _ _ (by decide : (60 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (63 : Word 8).val ≤ 86),fs _ _ _ (by decide : (77 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (85 : Word 8).val ≤ 86),fs _ _ _ (by decide : (86 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (12 : Word 8).val ≤ 86),fs _ _ _ (by decide : (13 : Word 8).val ≤ 86),
      indirect, addressOpFits,addressOp]
    have := fit.headers.2
    have hn : w ≠ 0 := by rintro rfl; norm_num at room
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 12 at hj
    interval_cases j <;> simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,indirect_eval,NatState.ofWords,hp,h.declaration,h.records.1,h.records.2,
      h.owners,h.views.1,h.views.2,h.shape.1,h.shape.2,h.header.1,h.header.2.1,h.header.2.2,Layout.regValue]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,indirect_eval,NatState.ofWords]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeSharedRowsEmission.lean
section

/-! # Complete native shared-row emission, including the public record count -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Commit the output cursor to the transmission-count field of the common frame. -/
def commit : Code := .block [.publicWord 62 0,.constant 63 13,.binary .add 62 62 63,.store 62 15]

/-- All native instructions needed after the data records have been written. -/
def program : Code := .seq setup (.seq pass commit)

/-- Clock for setup, quadratic symbol-pair traversal, and the count commit. -/
def budget (groups : ℕ) :=
  setup.slots + (3+groups*(3+groups*(loadFields.slots+storeFields.slots+1)+1) + commit.slots)

/-- The final count, all genuine shared records, and the retained prefix and outside contents. -/
structure Layout.Emitted (l : Layout) (before after : ℕ → ℕ) : Prop where
  /-- Count of data records and of all distinct symbol pairs together. -/
  count : after (l.frame+13) = l.dataCount+l.groups.choose 2
  /-- All seven words as actually consumed by the transmission scheduler. -/
  rows : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
    after (l.address (l.rowIndex s t)+j.val) = l.row before s t j
  /-- Addresses outside the shared suffix retain their values, except the count field itself. -/
  outside : ∀ x, x ≠ l.frame+13 →
    (x < l.address l.dataCount ∨ l.address (l.dataCount+l.groups.choose 2) ≤ x) → after x = before x

private theorem run_commit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (hf : (pub 0).val = l.frame)
    (bank : Bank w) (m : Memory w) (out : OuterState l before l.groups (.ofWords bank m)) :
    BoundedRun pub macros commit bank m commit.slots (fun z => l.Emitted before z.mem) := by
  have hp : readings pub 0 = l.frame := hf
  have hc : (bank 15).val = l.dataCount+l.groups.choose 2 := by
    change (NatState.ofWords bank m).reg 15 = _
    simpa only [Layout.rowIndex,Nat.add_zero] using out.cursor
  have addr : l.frame+13 < 2^w := by have := fit.headers.1; omega
  have safe : commit.fixedSafe w (readings pub) (.ofWords bank m) := by
    simp (config := {decide := true}) [commit,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,hp,addr]
    omega
  apply (commit.runFixed pub macros bank m safe).mono le_rfl
  rintro z rfl
  have written : (commit.fixedEval (readings pub) (.ofWords bank m)).mem =
      Function.update (readings m) (l.frame+13) (l.dataCount+l.groups.choose 2) := by
    simp (config := {decide := true}) [commit,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,hf,hc]
  rw [written]
  refine ⟨Function.update_self ..,?_,?_⟩
  · intro t ht s hs j
    have lo : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    have hi := l.index_lt hs ht
    have hsep := fit.separate t ht s hs (l.frame+13) (by simp)
    have distinct : l.address (l.rowIndex s t)+j.val ≠ l.frame+13 := by
      dsimp [Layout.address] at *
      have := j.isLt
      omega
    rw [Function.update_of_ne distinct]
    exact out.image.rows t ht s hs (by simpa only [Layout.rowIndex,Nat.add_zero] using hi) j
  · intro x hx ho
    rw [Function.update_of_ne hx]
    apply out.image.outside
    simpa only [Layout.rowIndex,Nat.add_zero] using ho

/-- The complete fixed program appends every distinct-symbol pair once and records the new count.
The measured native clock is independent of the number of packets and the number of bits. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (bank : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros program bank m (budget l.groups) (fun z => l.Emitted (readings m) z.mem) := by
  apply (run_setup pub macros l bank m fit hf fields).seq
  intro u mu hu
  have hm : readings mu = readings m := hu.2
  apply (run_pass pub macros l u mu (hm.symm ▸ fit) hu.1).seq
  intro v mv hv
  apply run_commit pub macros l (readings m) fit hf v mv
  rw [← hm]
  exact hv

/-- An absolute square-alphabet budget for this public preparation, including empty and singleton alphabets. -/
theorem budget_le (groups : ℕ) :
    budget groups ≤ (setup.slots+loadFields.slots+storeFields.slots+commit.slots+9)*(groups+1)^2 := by
  dsimp [budget]
  nlinarith [Nat.zero_le (setup.slots*groups),Nat.zero_le (setup.slots*groups^2),
    Nat.zero_le (commit.slots*groups),Nat.zero_le (commit.slots*groups^2),
    Nat.zero_le (loadFields.slots*groups),Nat.zero_le (storeFields.slots*groups)]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end
