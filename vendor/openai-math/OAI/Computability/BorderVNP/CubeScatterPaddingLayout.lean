-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeLabelISAEdgeRows
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.CubeGroupChargeBounds
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.CubeMeanPacked
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.TransmissionImageReturns
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.CubeISARowAccumDecoder
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank
import OAI.Computability.BorderVNP.FragmentBucketLayout

-- OAI/Computability/BorderVNP/CubeGroupWeightPhysicalSchedule.lean
section

/-! # Physical communication loads of the native team schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical

variable {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- Rational joint cost of a symbol, using its actual incident shared lists,
incoming deliveries and original padded wire slots. -/
def jointCost (blocks b K h : ℕ) (D : LengthDeclaration n l.groups)
    (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ) (s : Fin l.groups) : ℚ :=
  (incidentWidth blocks K h D s : ℚ) + (incomingWidth label recv w D.1 s : ℚ) +
    (groupRaw (blocks*(h*b)) D.1 s : ℚ)/1000000

/-- The group-weight word is an exact representation of its physical cost. -/
theorem ScheduleResult.weight_physical (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (s : Fin l.groups) :
    TeamNative.unscale (mem (l.weights+s.val)) = jointCost blocks b K h D label recv w s := by
  rw [result.weights s.val s.isLt, image.weight_eq, TeamNative.unscale_scaledWeight]
  rfl

private theorem range_sum (f : ℕ → ℚ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,Finset.sum_range_succ,ih]

/-- The rational weight held by an actual physical team is bounded by the mean
plus the maximal physical symbol weight. -/
theorem ScheduleResult.team_physical_le (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (M : ℚ) (hM : 0 ≤ M)
    (hgroup : ∀ s, jointCost blocks b K h D label recv w s ≤ M) (j : Fin (teams.r+1)) :
    TeamNative.unscale (mem (teams.totals+j.val)) ≤
      (∑ s, jointCost blocks b K h D label recv w s)/(teams.r+1) + M := by
  let f (k : ℕ) := TeamNative.unscale (l.weight orig k)
  have fe (s : Fin l.groups) : f s.val = jointCost blocks b K h D label recv w s := by
    simp only [f,image.weight_eq,TeamNative.unscale_scaledWeight,jointCost]
  have sum : ((List.range l.groups).map f).sum = ∑ s, jointCost blocks b K h D label recv w s := by
    rw [range_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun s _ => fe s
  rw [result.totals,congrFun (TeamNative.loads_unscale teams.r (l.weight orig) l.groups) j,← sum]
  apply assigned_weight_le _ M hM
  intro t ht
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  exact ⟨by unfold TeamNative.unscale; positivity,
    (fe ⟨k,List.mem_range.mp hk⟩).trans_le (hgroup _)⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupNativeRoom.lean
section

/-! # The one-epoch team bound on the native output array

Equation (8.1) bounds the total shared widths. A fixed packet has a bounded
ratio of shared to raw width, and the balanced cell labels bound all incoming
data for each symbol. Together these give the constants on page 30 for every
word written by the verified team assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical VPVNP VPVNP.MotifBase Finset

variable {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- The total physical load in rational word units, using the exact lengths
in a passing declaration. -/
theorem sum_jointCost_le (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤
      2*(cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n l.groups blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℕ) +
      (∑ a, w a : ℕ) + 2*(padded n l.groups blocks (h*b) : ℚ)/1000000 := by
  have raw : ((∑ u : Fin l.groups, groupRaw (blocks*(h*b)) D.1 u : ℕ) : ℚ) ≤
      2*(padded n l.groups blocks (h*b) : ℚ) := by
    unfold padded
    exact_mod_cast SharedRows.sum_groupRaw_le (d := l.groups) (blocks*(h*b)) D.1
  have eq : (∑ u, jointCost blocks b K h D label recv w u) =
      ((∑ u, incidentWidth blocks K h D u : ℕ) : ℚ) + (∑ u, incomingWidth label recv w D.1 u : ℕ) +
        ((∑ u : Fin l.groups, groupRaw (blocks*(h*b)) D.1 u : ℕ) : ℚ)/1000000 := by
    simp [jointCost,sum_add_distrib,sum_div]
  rw [eq,sum_incidentWidth b s select D pass,sum_incomingWidth]
  push_cast
  have h := div_le_div_of_nonneg_right raw (by norm_num : (0 : ℚ) ≤ 1000000)
  push_cast at h
  linarith only [h]

/-- The verified physical cut of this declaration bounds the total group load. -/
theorem sum_jointCost_le_cut (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) (volume : ℕ) (η : ℝ)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (dir : (cutWidth b s select (chosen b s select) : ℝ) +
      ∑ _p : Packet n l.groups blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n l.groups blocks (h*b) * (2/Real.sqrt (n+1)+(n+1)/l.groups+η))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*volume)
    (dataRoom : 4096*(∑ a, w a) ≤ volume) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ (volume : ℚ)/1024 := by
  let W : ℝ := volume
  let P : ℝ := padded n l.groups blocks (h*b)
  have posW : 0 ≤ W := by dsimp [W]; positivity
  have hP : P ≤ 5*W := by dsimp only [P,W]; exact_mod_cast paddingRoom
  have hdata : ((∑ a, w a : ℕ) : ℝ) ≤ W/4096 := by
    have := Nat.cast_le (α := ℝ).mpr dataRoom
    dsimp only [W]
    push_cast at this ⊢
    linarith
  simp only [sum_const,card_univ,nsmul_eq_mul] at dir
  have rate : 2/Real.sqrt (n+1)+(n+1)/l.groups+η ≤ (2 : ℝ)/10^6 := by linarith
  have dtotal : ((cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n l.groups blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℕ) : ℝ) ≤
      (5*W)*((2 : ℝ)/10^6) := by
    push_cast
    exact dir.trans ((mul_le_mul_of_nonneg_left rate (show 0 ≤ P by dsimp [P]; positivity)).trans
      (mul_le_mul_of_nonneg_right hP (by norm_num)))
  apply Rat.cast_le (K := ℝ) |>.mp
  have he := Rat.cast_le (K := ℝ) |>.mpr (sum_jointCost_le (label := label) (recv := recv) (w := w) s select pass)
  push_cast at he dtotal ⊢
  dsimp only [P,W] at hdata hP posW dtotal
  push_cast at hdata
  linarith only [he,hdata,hP,posW,dtotal]

/-- The aggregate bound only depends on the verified row declaration and physical
widths, so it can be established before allocating or running the team passes. -/
theorem sum_jointCost_le_volume (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) (volume : ℕ) (hd : 0 < l.groups) (η : ℝ) (hη : 0 ≤ η)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*volume)
    (dataRoom : 4096*(∑ a, w a) ≤ volume) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ (volume : ℚ)/1024 :=
  sum_jointCost_le_cut s select pass volume η fixed (chosen_coordinate_budget b s select hd hη width selector)
    groupRoom paddingRoom dataRoom

/-- One symbol's incident, delivered and padded widths fit a single team
charge before any native schedule has been executed. -/
theorem jointCost_le_symbol_budget (s : ℕ)
    (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X R M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(R+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (localRoom : 1024*(10*(M+1)+4)*(R+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(R+1)))
    (u : Fin l.groups) : jointCost blocks b K h D label recv w u ≤ (X : ℚ)/1024 := by
  let W : ℝ := (X*(R+1) : ℕ)
  let P : ℝ := padded n l.groups blocks (h*b)
  have hP : P ≤ 5*W := by dsimp only [P,W]; exact_mod_cast paddingRoom
  apply Rat.cast_le (K := ℝ) |>.mp
  have hd' : 0 < (l.groups : ℝ) := by exact_mod_cast hd
  have hr : (groupRaw (blocks*(h*b)) D.1 u : ℝ) ≤ 2*P/l.groups := by
    apply (le_div_iff₀ hd').mpr
    dsimp only [P,padded]
    exact_mod_cast groupRaw_le (blocks*(h*b)) D.1 u
  have hi : (incidentWidth blocks K h D u : ℝ) ≤ M*(groupRaw (blocks*(h*b)) D.1 u : ℝ) := by
    exact_mod_cast incidentWidth_le_raw b s select D pass u M hM packet
  have hinc := incomingWidth_le label recv w D.1 u W balanced
  have raw : (groupRaw (blocks*(h*b)) D.1 u : ℝ) ≤ 10*W/l.groups := hr.trans
    (div_le_div_of_nonneg_right (by linarith) hd'.le)
  have rough := mul_le_mul_of_nonneg_left raw (show (0 : ℝ) ≤ M by positivity)
  have charge : (jointCost blocks b K h D label recv w u : ℝ) ≤ (10*(M+1)+4)*W/l.groups := by
    rw [jointCost]
    push_cast
    have hrpos : 0 ≤ (groupRaw (blocks*(h*b)) D.1 u : ℝ) := by positivity
    calc
      _ ≤ M*(10*W/l.groups) + 4*W/l.groups + 10*W/l.groups := by
        linarith only [hi,hinc,rough,raw,hrpos]
      _ = _ := by ring
  have cap : (10*(M+1)+4)*W/l.groups ≤ (X : ℝ)/1024 := by
    apply (div_le_iff₀ hd').mpr
    have room : 1024*(10*((M : ℝ)+1)+4)*(R+1) ≤ l.groups := by exact_mod_cast localRoom
    have := mul_le_mul_of_nonneg_left room (show (0 : ℝ) ≤ X by positivity)
    dsimp only [W]; push_cast
    nlinarith only [this]
  push_cast
  exact charge.trans cap

/-- The native schedule at the verified cut fits the total and per-team exterior budgets. -/
theorem ScheduleResult.team_le_exterior_of_cut (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (s : ℕ) (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups) (η : ℝ)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (dir : (cutWidth b s select (chosen b s select) : ℝ) +
      ∑ _p : Packet n l.groups blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n l.groups blocks (h*b) * (2/Real.sqrt (n+1)+(n+1)/l.groups+η))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (localRoom : 1024*(10*(M+1)+4)*(teams.r+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(teams.r+1)))
    (dataRoom : 4096*(∑ a, w a) ≤ X*(teams.r+1)) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256 := by
  have total := sum_jointCost_le_cut (label := label) (recv := recv) s select pass
    (X*(teams.r+1)) η fixed dir groupRoom paddingRoom dataRoom
  refine ⟨total,fun j => ?_⟩
  have maxGroup := jointCost_le_symbol_budget s select pass X teams.r M hM hd packet balanced localRoom paddingRoom
  have team := result.team_physical_le image ((X : ℚ)/1024) (by positivity) maxGroup j
  have hR : 0 < (teams.r : ℚ)+1 := by positivity
  have mean : (∑ u, jointCost blocks b K h D label recv w u)/(teams.r+1) ≤ (X : ℚ)/1024 := by
    apply (div_le_iff₀ hR).mpr
    push_cast at total
    linarith only [total]
  linarith only [team,mean,show (0 : ℚ) ≤ X by positivity]

/-- From the actual packet identity estimates and the balancing and padding
budgets, all native group words together use at most `X₀R/1024` units. Each
native team word uses at most `X₀/256` units. -/
theorem ScheduleResult.team_le_exterior (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (s : ℕ) (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups) (η : ℝ) (hη : 0 ≤ η)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (localRoom : 1024*(10*(M+1)+4)*(teams.r+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(teams.r+1)))
    (dataRoom : 4096*(∑ a, w a) ≤ X*(teams.r+1)) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256 :=
  result.team_le_exterior_of_cut image s select pass X M hM hd η fixed packet
    (chosen_coordinate_budget b s select hd hη width selector) balanced groupRoom localRoom paddingRoom dataRoom

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRowClock.lean
section

/-! # Clock of the owned group-row traversal

A team tests all ordered symbol pairs. Each owned first symbol selects its
role in the unordered row; a team owning both distinct symbols has two roles.
Packets and singleton bits charge their original padded widths to that first
symbol. Its weight in the public assignment therefore bounds the local work.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset

variable {n d : ℕ}

/-- Number of physical packets in an unordered symbol row. -/
def packetCount (blocks : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  Fintype.card {p : Packet n d blocks // itemRow i (.inl p : Item n d blocks 0) = Sym2.mk u v}

/-- Number of singleton bits in an unordered row, counting all actual orientations. -/
def singleCount (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  Fintype.card {z : SingleSlot n d blocks width // itemRow i (.inr z) = Sym2.mk u v}

/-- Raw packet wires and singleton bits processed in this role. -/
def rowRaw (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  packetCount blocks i u v*(2^n*width) + singleCount blocks width i u v

private theorem fiber_charge {T : Type*} [Fintype T] (row : T → Sym2 (Fin d))
    (u : Fin d) (width : ℕ) :
    (∑ v : Fin d, Fintype.card {z : T // row z = Sym2.mk u v}*width) =
      ∑ z : T, if u ∈ row z then width else 0 := by
  classical
  have per (v : Fin d) :
      Fintype.card {z : T // row z = Sym2.mk u v}*width =
        ∑ z : T, if row z = Sym2.mk u v then width else 0 := by
    rw [← sum_filter, Fintype.card_subtype]
    simp
  simp_rw [per]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases hit : u ∈ row z
  · obtain ⟨t,ht⟩ := Sym2.mem_iff_exists.mp hit
    have he (v : Fin d) : row z = Sym2.mk u v ↔ t = v := ht ▸ (Sym2.mkEmbedding u).injective.eq_iff
    simp [he,hit]
  · have miss (v : Fin d) : row z ≠ Sym2.mk u v := fun h => hit (Sym2.mem_iff_exists.mpr ⟨v,h⟩)
    simp [miss,hit]

/-- Summing over partners counts each physical item once for this endpoint
symbol, even when both endpoints of a singleton have the same symbol. -/
theorem sum_rowRaw (blocks width : ℕ) (i : Fin (n+1)) (u : Fin d) :
    (∑ v, rowRaw blocks width i u v) = groupRaw (blocks*width) i u := by
  simp only [rowRaw,packetCount,singleCount,sum_add_distrib]
  rw [fiber_charge (fun p : Packet n d blocks => itemRow i (.inl p : Item n d blocks 0))]
  have hs := fiber_charge (fun z : SingleSlot n d blocks width => itemRow i (.inr z)) u 1
  simp only [mul_one] at hs
  rw [hs]
  rw [← item_raw_eq_groupRaw (blocks := blocks) (width := width) i u]
  apply congrArg₂ Nat.add
  all_goals
    apply sum_congr rfl
    intro z _
    simp only [itemRow]
  all_goals split_ifs <;> rfl

/-- Total raw volume assigned to the given team. -/
def ownedRaw (owner : Fin d → ℕ) (team S : ℕ) (i : Fin (n+1)) :=
  ∑ u : Fin d, if owner u = team then groupRaw S i u else 0

/-- Actual ordered outer-loop clock with a fixed per-position owner test.
The accepted callback receives the owned endpoint first. -/
def teamClock (owner : Fin d → ℕ) (team overhead : ℕ) (cost : Fin d → Fin d → ℕ) :=
  ∑ u : Fin d, ∑ v : Fin d, (overhead + if owner u = team then cost u v else 0)

/-- Sum a fixed candidate allowance over the actual square traversal. Only the
owned first symbols contribute a term for their raw wires. -/
theorem teamClock_le_rows (blocks width : ℕ) (i : Fin (n+1)) (owner : Fin d → ℕ)
    (team overhead rowProbe bit : ℕ) (cost : Fin d → Fin d → ℕ)
    (row : ∀ u v, cost u v ≤ rowProbe + bit*rowRaw blocks width i u v) :
    teamClock owner team overhead cost ≤ d*d*(overhead+rowProbe) + bit*ownedRaw owner team (blocks*width) i := by
  have localBound (u : Fin d) :
      (∑ v, (overhead + if owner u = team then cost u v else 0)) ≤
        d*(overhead+rowProbe) + bit*(if owner u = team then groupRaw (blocks*width) i u else 0) := by
    by_cases owned : owner u = team
    · simp only [owned,ite_true]
      calc
        _ ≤ ∑ v : Fin d, ((overhead+rowProbe) + bit*rowRaw blocks width i u v) :=
          sum_le_sum fun v _ => by have := row u v; omega
        _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_rowRaw]; simp
    · simp [owned,Nat.mul_add]
  calc
    _ ≤ ∑ u : Fin d, (d*(overhead+rowProbe) + bit*(if owner u = team then groupRaw (blocks*width) i u else 0)) :=
      sum_le_sum fun u _ => localBound u
    _ = _ := by
      rw [sum_add_distrib]
      simp only [ownedRaw,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Finset.mul_sum]
      ring

/-- Aggregate bound for the filtered traversal, with per-row candidate preparation
and variable work charged only to the raw volume of the symbols the team owns. -/
theorem teamClock_le (blocks width : ℕ) (i : Fin (n+1)) (owner : Fin d → ℕ)
    (team overhead probe bit : ℕ) (cost : Fin d → Fin d → ℕ)
    (row : ∀ u v, cost u v ≤ probe*(d^(n+1))^2 + bit*rowRaw blocks width i u v) :
    teamClock owner team overhead cost ≤
      (overhead+probe)*(d^(n+1))^4 + bit*ownedRaw owner team (blocks*width) i := by
  let Z := d^(n+1)
  have hd : d ≤ Z := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hsq : d*d ≤ Z^2 := by simpa only [pow_two] using Nat.mul_le_mul hd hd
  have h4 : d*d ≤ Z^4 := hsq.trans (by
    rw [show Z^4 = (Z^2)^2 by ring]
    exact Nat.le_self_pow (by decide) _)
  apply (teamClock_le_rows blocks width i owner team overhead _ bit cost row).trans
  apply Nat.add_le_add_right
  have b1 := Nat.mul_le_mul_right overhead h4
  have b2 := Nat.mul_le_mul_right probe (Nat.mul_le_mul_right (Z^2) hsq)
  rw [show Z^2*Z^2 = Z^4 by ring] at b2
  change d*d*(overhead+probe*Z^2) ≤ (overhead+probe)*Z^4
  rw [Nat.mul_add,show d*d*(probe*Z^2) = d*d*Z^2*probe by ring,
    Nat.add_mul,Nat.mul_comm overhead,Nat.mul_comm probe]
  exact Nat.add_le_add b1 b2

/-- Each ordered symbol position fixes one coordinate of each endpoint label.
Its two tails have only `d^(2n)` candidates, so the total candidate volume is exactly `Z²`. -/
theorem teamClock_le_sq (blocks width : ℕ) (i : Fin (n+1)) (owner : Fin d → ℕ)
    (team overhead probe bit : ℕ) (cost : Fin d → Fin d → ℕ)
    (row : ∀ u v, cost u v ≤ probe*(d^n)^2 + bit*rowRaw blocks width i u v) :
    teamClock owner team overhead cost ≤
      (overhead+probe)*(d^(n+1))^2 + bit*ownedRaw owner team (blocks*width) i := by
  apply (teamClock_le_rows blocks width i owner team overhead _ bit cost row).trans
  apply Nat.add_le_add_right
  have hd : d ≤ d^(n+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have eq : d*d*(probe*(d^n)^2) = probe*(d^(n+1))^2 := by rw [pow_succ]; ring
  rw [Nat.mul_add,eq,Nat.add_mul]
  apply Nat.add_le_add_right
  rw [Nat.mul_comm overhead,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hd)

private theorem loads_owned (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) (j : Fin (r+1)) :
    TeamNative.loads r ws k j =
      ∑ i ∈ range k, if TeamNative.owner r ws i = j then ws i else 0 := by
  induction k with
  | zero => simp [TeamNative.loads]
  | succ k ih =>
    rw [sum_range_succ]
    by_cases hit : TeamNative.owner r ws k = j
    · subst j
      simp only [TeamNative.owner,TeamNative.loads,Function.update_self,ite_true] at ih ⊢
      rw [ih]
    · have miss : j ≠ firstMinimum (TeamNative.loads r ws k) := Ne.symm hit
      simp [TeamNative.loads,miss,ih,hit]

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- The scaled team word is exactly the sum over its stored owner fiber. -/
theorem stored_team_eq (result : GroupWeights.ScheduleResult l teams orig mem) (team : Fin (teams.r+1)) :
    mem (teams.totals+team.val) =
      ∑ u : Fin l.groups, if mem (teams.owners+u.val) = team.val then mem (l.weights+u.val) else 0 := by
  rw [result.totals, loads_owned, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro u _
  simp only [result.owners u.val u.isLt, result.weights u.val u.isLt, Fin.val_inj]

/-- The scanned raw volume on the actual native owner fiber is bounded by
the stored scaled team weight, which includes one unit for each raw wire. -/
theorem ownedRaw_le_stored (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) :
    ownedRaw (fun u : Fin l.groups => mem (teams.owners+u.val)) team.val (blocks*(h*b)) D.1 ≤ mem (teams.totals+team.val) := by
  rw [stored_team_eq result team]
  apply sum_le_sum
  intro u _
  by_cases hit : mem (teams.owners+u.val) = team.val
  · simp only [hit,ite_true,result.weights u.val u.isLt,image.weight_eq,TeamNative.scaledWeight]
    omega
  · simp only [hit,ite_false,le_refl]

/-- Applying the genuine per-team exterior bound yields a clock controlled
by the fourth power of the label count and by `X₀`. -/
theorem teamClock_le_exterior (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (X overhead probe bit : ℕ) (cost : Fin l.groups → Fin l.groups → ℕ)
    (row : ∀ u v, cost u v ≤ probe*(l.groups^(n+1))^2 + bit*rowRaw blocks (h*b) D.1 u v)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    teamClock (fun u => mem (teams.owners+u.val)) team.val overhead cost ≤
      (overhead+probe)*(l.groups^(n+1))^4 + bit*(1000000*X/256) := by
  have hw := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).2 cap
  exact (teamClock_le blocks (h*b) D.1 _ team.val overhead probe bit cost row).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((ownedRaw_le_stored result image team).trans hw)) _)

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupWeightCheckedSchedule.lean
section

/-! # Checked native group schedules and their exact aggregate load -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem loads_sum (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) :
    (∑ j, TeamNative.loads r ws k j) = ∑ i ∈ Finset.range k, ws i := by
  induction k with
  | zero => simp [TeamNative.loads]
  | succ k ih =>
    let j := TeamNative.owner r ws k
    let x := TeamNative.loads r ws k
    change (∑ i, Function.update x j (x j + ws k) i) = _
    rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
      Finset.sum_range_succ, ← ih]
    have h := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
    change x j + ws k + ∑ u ∈ Finset.univ.erase j, x u = (∑ u, x u)+ws k
    omega

/-- The sum of the actual team-total words counts every group charge exactly once. -/
theorem ScheduleResult.aggregate {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : ScheduleResult l teams orig mem) :
    (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) =
      ∑ i ∈ Finset.range l.groups, l.weight orig i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [result.totals, loads_sum]

/-- Aggregate physical cost represented by the written team totals. -/
theorem ScheduleResult.aggregate_physical {l : Layout} {teams : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ} (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) :
    TeamNative.unscale (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) =
      ∑ s, jointCost blocks b K h D label recv w s := by
  rw [result.aggregate,← Fin.sum_univ_eq_sum_range,TeamNative.unscale,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simpa [TeamNative.unscale, result.weights s.val s.isLt] using result.weight_physical image s

/-- The paper's physical aggregate and team bounds make the exact native
capacity predicates true on the output memory of an authentic schedule. -/
theorem ScheduleResult.passes_of_physical {l : Layout} {teams : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ} (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (X : ℕ)
    (caps : (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256) :
    (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem := by
  rw [TeamBudget.Layout.passes_iff_rational]
  refine ⟨fun i hi => caps.2 ⟨i,hi⟩,?_⟩
  change TeamNative.unscale (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) ≤ _
  rw [result.aggregate_physical image]
  simpa only [Nat.cast_mul] using caps.1

/-- Actual histogram and group assignment followed by the two independent capacity checks. -/
def checkedSchedule : Code := schedule.seq TeamBudget.check

/-- The native checks on the physical arrays agree with the mathematical group weights. -/
theorem ScheduleResult.passes_iff {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : ScheduleResult l teams orig mem) (X₀ : ℕ) :
    let budget : TeamBudget.Layout := ⟨teams.r+1,X₀,teams.totals⟩
    budget.Passes mem ↔
      (∀ j, TeamNative.loads teams.r (l.weight orig) l.groups j ≤ budget.teamLimit) ∧
        (∑ i ∈ Finset.range l.groups, l.weight orig i) ≤ budget.totalLimit := by
  dsimp only [TeamBudget.Layout.Passes, TeamBudget.Layout.prefix]
  rw [result.aggregate]
  apply and_congr_left
  intro _
  exact ⟨fun h j => result.totals j ▸ h j.val j.isLt, fun h i hi => result.totals ⟨i,hi⟩ ▸ h ⟨i,hi⟩⟩

/-- From the verified schedule execution, the physical capacity test returns
exactly when the computed allocation obeys the per-team and aggregate bounds. -/
theorem checked_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (teams : TeamNative.Layout) (s : Bank w) (m : Memory w) (X₀ : ℕ)
    (hs : BoundedRun pub macros schedule s m (ticks l+TeamNative.assignmentTicks teams)
      (fun z => ScheduleResult l teams (readings m) z.mem))
    (budget : TeamBudget.Layout) (hb : budget = ⟨teams.r+1,X₀,teams.totals⟩)
    (fields : budget.Fields (readings pub 0) (readings m)) (fit : budget.Fits (readings pub 0) w)
    (separate : ∀ f ∈ ([1,31,76] : List ℕ),
      (∀ i < l.groups, readings pub 0+f ≠ l.weights+i) ∧
      (∀ j : Fin (teams.r+1), readings pub 0+f ≠ teams.totals+j.val) ∧
      (∀ i < l.groups, readings pub 0+f ≠ teams.owners+i)) :
    TestRun pub macros checkedSchedule s m
      (ticks l+TeamNative.assignmentTicks teams+(TeamBudget.setup.slots+budget.teams*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads teams.r (l.weight (readings m)) l.groups j ≤ budget.teamLimit) ∧
        (∑ i ∈ Finset.range l.groups, l.weight (readings m) i) ≤ budget.totalLimit)
      (fun z => ScheduleResult l teams (readings m) z.mem) := by
  subst budget
  let cap : TeamBudget.Layout := ⟨teams.r+1,X₀,teams.totals⟩
  let ok := (∀ j, TeamNative.loads teams.r (l.weight (readings m)) l.groups j ≤ cap.teamLimit) ∧
    (∑ i ∈ Finset.range l.groups, l.weight (readings m) i) ≤ cap.totalLimit
  have stage (u : Bank w) (mu : Memory w) (hr : ScheduleResult l teams (readings m) (readings mu)) :
      TestRun pub macros TeamBudget.check u mu
        (TeamBudget.setup.slots+cap.teams*(TeamBudget.row.slots+1)+1) ok
        (fun z => ScheduleResult l teams (readings m) z.mem) := by
    have keep (f : ℕ) (hf : f ∈ ([1,31,76] : List ℕ)) :
        readings mu (readings pub 0+f) = readings m (readings pub 0+f) :=
      hr.other _ (separate f hf).1 (separate f hf).2.1 (separate f hf).2.2
    have fs : cap.Fields (readings pub 0) (readings mu) :=
      ⟨(keep 1 (by decide)).trans fields.teams,
       (keep 31 (by decide)).trans fields.X₀,(keep 76 (by decide)).trans fields.totals⟩
    apply (TeamBudget.check_test pub macros cap u mu fs fit).mono le_rfl (hr.passes_iff X₀)
    intro z hz
    rw [hz]
    exact hr
  exact ((hs.asTest schedule_deterministic).seq stage).mono le_rfl (Iff.of_eq (true_and ok)) (fun _ h => h)

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupWeightClock.lean
section

/-! # The sparse public clock for the actual group scheduler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Filter

/-- Tick allowance of the histogram, first-minimum assignment and capacity check. -/
def checkedTicks (l : Layout) (teams : TeamNative.Layout) :=
  ticks l + TeamNative.assignmentTicks teams +
    (TeamBudget.setup.slots+(teams.r+1)*(TeamBudget.row.slots+1)+1)

/-- Exact native instruction accounting for the three consecutive stages. -/
theorem checkedTicks_eq (l : Layout) (teams : TeamNative.Layout) (hg : teams.groups = l.groups) :
    checkedTicks l teams = 124+13*l.groups+21*(l.groups*l.groups)+13*l.cells+
      13*(teams.r+1)+12*(l.groups*(teams.r+1)) := by
  change 66+(l.groups*4+2+(l.groups*l.groups*21+2+(l.cells*13+2)))+
    (22+(4*(teams.r+1)+2+(teams.groups*(12*(teams.r+1)+9)+2)))+
    (25+(teams.r+1)*9+1) = _
  rw [hg]
  ring

/-- The native group scheduler fits the public descriptor envelope from Section 8.1. -/
theorem checkedTicks_le_envelope (l : Layout) (teams : TeamNative.Layout) (Z : ℕ)
    (hg : teams.groups = l.groups) (hr : teams.r+1 ≤ l.groups) (hd : l.groups ≤ Z) :
    checkedTicks l teams ≤ MeanChoice.scanEnvelope 256 l.cells 0 Z := by
  let A := (l.cells+1)*(Z+1)^6
  have pos : 0 < (Z+1)^6 := pow_pos (Nat.zero_lt_succ _) _
  have one : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) pos.ne')
  have cells : l.cells ≤ A := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ pos)
  have power : (Z+1)^2 ≤ (Z+1)^6 := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have room : (Z+1)^2 ≤ A := power.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  rw [pow_two] at room
  have dz : l.groups*l.groups ≤ A := (Nat.mul_self_le_mul_self (hd.trans (Nat.le_succ _))).trans room
  have dr : l.groups*(teams.r+1) ≤ A := (Nat.mul_le_mul_left _ hr).trans dz
  have gd : l.groups ≤ A := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ teams.r)).trans dr
  have rd : teams.r+1 ≤ A := hr.trans gd
  rw [checkedTicks_eq _ _ hg,MeanChoice.scanEnvelope]
  change _ ≤ 256*(l.cells+1)*(0+1)*(Z+1)^6
  rw [Nat.mul_one,Nat.mul_assoc]
  change _ ≤ 256*A
  omega

/-- The threshold is chosen before team size, cell count and the actual RAM layout.
Together with the grouping-room bounds this puts the full checked schedule
strictly below the public term `r n^0.95` of (8.3). -/
theorem eventually_checkedTicks {α : ℝ} (hα : 0 < α) (a B : ℕ) (small : α*a < 1/10^6) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout),
      1 ≤ r → teams.groups = l.groups → teams.r+1 ≤ l.groups → l.groups ≤ labelCount α a n →
      (l.cells : ℝ) ≤ B*r*(n : ℝ)^(9/10 : ℝ) → (checkedTicks l teams : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small 256 B] with n hn
  intro r l teams hr hg hR hd hc
  have bound := checkedTicks_le_envelope l teams (labelCount α a n) hg hR hd
  exact (Nat.cast_le (α := ℝ).2 bound).trans_lt (hn r l.cells 0 hr hc (by
    simpa using Real.rpow_nonneg (Nat.cast_nonneg n) (1/100 : ℝ)))

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupNativeEventually.lean
section

/-! # Eventual acceptance of the physical team-weight guard

Fix the packet format over the field before taking the processor length large.
The same threshold works for every team multiplicity, passing selector
declaration, balanced labeling, and admissible delivery inventory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical TeamScales Filter

universe u v

/-- At the paper's rounded dimensions, a verified group schedule satisfies both
native capacity tests on its actual output memory. -/
theorem PacketFormat.eventually_budget_passes {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout) (blocks : ℕ)
      (orig mem : ℕ → ℕ) (A : Type v) [Fintype A] (D : LengthDeclaration n l.groups)
      (select : Packet n l.groups blocks → Selector n p.K p.h)
      (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(teams.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
      ScheduleResult l teams orig mem → PhysicalImage l orig blocks p.b p.K p.h D label recv w →
      passesLengths p.b p.s select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(teams.r+1)*r*literal α k →
      (⟨teams.r+1,exterior ξ r k,teams.totals⟩ : TeamBudget.Layout).Passes mem := by
  have gap : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (n+1) (p.h*p.b) p.expansion p.blockPositive gap,
    eventually_ge_atTop 1] with k room hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (teams.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small localCap pad
  rw [← blockCount] at pad
  have hd : 0 < l.groups := by
    rw [groups]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk : (0:ℝ) < k) _)
  have cap := result.team_le_exterior image p.s select pass (exterior ξ r k) p.expansion
    (by dsimp [PacketFormat.expansion]; omega) hd η hη.le fixed p.expansion_le p.width p.selector balanced
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) localCap pad (dataCap _ data)
  exact result.passes_of_physical image (exterior ξ r k) cap

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupNativeCheckedRun.lean
section

/-! # Clocked accepting execution of the native group allocation and capacity check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA TeamScales Filter VPVNP.BurstRAM

/-- The word and frame premises of the actual three passes: histogram, greedy
assignment, and the guard over the resulting team totals. -/
structure CheckedFrame (l : Layout) (t : TeamNative.Layout) (orig : ℕ → ℕ) (wordWidth X : ℕ) : Prop where
  /-- The histogram reads its real frame and does representable arithmetic. -/
  fields : l.Fields orig
  setup : l.SetupRoom wordWidth
  fits : l.Fits wordWidth orig
  /-- Allocation and frame read by the greedy traversal. -/
  allocated : t.Allocated wordWidth
  frameFit : l.frame+77 < 2^wordWidth
  frame : t.Frame l.frame orig
  groups : t.groups = l.groups
  weights : t.weights = l.weights
  keepAssign : ∀ f ∈ ([1,74,75,76,77] : List ℕ), ∀ i < l.groups, l.frame+f ≠ l.weights+i
  /-- Native budget fields and limit calculations fit before scanning the totals. -/
  budgetFields : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fields l.frame orig
  budgetFits : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fits l.frame wordWidth
  keepBudget : ∀ f ∈ ([1,31,76] : List ℕ),
    (∀ i < l.groups, l.frame+f ≠ l.weights+i) ∧
    (∀ j : Fin (t.r+1), l.frame+f ≠ t.totals+j.val) ∧
    (∀ i < l.groups, l.frame+f ≠ t.owners+i)

/-- The rational total bound implies word-safety of the aggregate histogram.
The guard's own scalar product must be representable before its division. -/
theorem histogram_sum_fits {l : Layout} {t : TeamNative.Layout} {orig : ℕ → ℕ} {wordWidth X : ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (total : (∑ s, jointCost blocks b K h D label recv w s) ≤ ((X*(t.r+1) : ℕ) : ℚ)/1024)
    (fit : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fits l.frame wordWidth) :
    ∑ i ∈ Finset.range l.groups, l.weight orig i < 2^wordWidth := by
  let cap : TeamBudget.Layout := ⟨t.r+1,X,t.totals⟩
  let mass := ∑ i ∈ Finset.range l.groups, l.weight orig i
  have eq : TeamNative.unscale mass = ∑ s, jointCost blocks b K h D label recv w s := by
    simp only [mass,← Fin.sum_univ_eq_sum_range,TeamNative.unscale,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    change TeamNative.unscale (l.weight orig s.val) = _
    rw [image.weight_eq,TeamNative.unscale_scaledWeight]
    rfl
  have bounded : mass ≤ cap.totalLimit := (cap.le_totalLimit mass).mpr (by
    rw [eq]
    simpa only [cap,Nat.cast_mul] using total)
  exact bounded.trans_lt ((Nat.div_le_self ..).trans_lt fit.allScaled)

/-- End-to-end positive execution, with all writes and the cost of the final
memory-preserving test. -/
theorem checked_run_of_capacity {wordWidth : ℕ} (pub : Arg → Word wordWidth)
    (mac : TeamOpcode.Macros wordWidth 8) (regs : Bank wordWidth) (m : Memory wordWidth)
    (l : Layout) (t : TeamNative.Layout) (X : ℕ) (base : readings pub 0 = l.frame)
    (setup : CheckedFrame l t (readings m) wordWidth X)
    (sumFits : ∑ i ∈ Finset.range l.groups, l.weight (readings m) i < 2^wordWidth)
    (capacity : ∀ next, ScheduleResult l t (readings m) next →
      (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Passes next) :
    BoundedRun pub mac checkedSchedule regs m
      (ticks l+TeamNative.assignmentTicks t + (TeamBudget.setup.slots+(t.r+1)*(TeamBudget.row.slots+1)+1))
      (fun z => ScheduleResult l t (readings m) z.mem) := by
  let budget : TeamBudget.Layout := ⟨t.r+1,X,t.totals⟩
  have first := run_schedule pub mac l t regs m base setup.fields setup.setup setup.fits setup.allocated
    setup.frameFit setup.frame setup.groups setup.weights setup.keepAssign sumFits
  have test := checked_test pub mac l t regs m X first budget rfl
    (base ▸ setup.budgetFields) (base ▸ setup.budgetFits) (base ▸ setup.keepBudget)
  obtain ⟨_,_,mt,_,_,result⟩ := first
  exact test.complete ((result.passes_iff X).mp (capacity (readings mt) result))

universe u v

/-- Fix a genuine cube format. On each passing declaration at every sufficiently
large processor length, the actual public group schedule executes and accepts.
The threshold precedes the choice of team size, delivery type, layout and state. -/
theorem PacketFormat.eventually_checked_run {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r wordWidth : ℕ) (l : Layout) (t : TeamNative.Layout) (blocks : ℕ)
      (pub : Arg → Word wordWidth) (mac : TeamOpcode.Macros wordWidth 8) (regs : Bank wordWidth) (m : Memory wordWidth)
      (A : Type v) [Fintype A] (D : LengthDeclaration n l.groups) (select : Packet n l.groups blocks → Selector n p.K p.h)
      (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (t.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(t.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
      readings pub 0 = l.frame → CheckedFrame l t (readings m) wordWidth (exterior ξ r k) →
      PhysicalImage l (readings m) blocks p.b p.K p.h D label recv w → passesLengths p.b p.s select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(t.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(t.r+1)*r*literal α k →
      BoundedRun pub mac checkedSchedule regs m
        (ticks l+TeamNative.assignmentTicks t + (TeamBudget.setup.slots+(t.r+1)*(TeamBudget.row.slots+1)+1))
        (fun z => ScheduleResult l t (readings m) z.mem) := by
  have gap : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [p.eventually_budget_passes hη fixed hα hξ hgap,
    eventually_group_charge_room hα hξ (n+1) (p.h*p.b) p.expansion p.blockPositive gap] with k cap room
  intro r wordWidth l t blocks pub mac regs m A _ D select label recv w hr hR groups blockCount base frame
    image pass balanced volume
  obtain ⟨small,_,pad,data⟩ := room r (t.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small pad
  rw [← blockCount] at pad
  have total := sum_jointCost_le_volume (label := label) (recv := recv) p.s select pass
    (exterior ξ r k*(t.r+1)) frame.fits.positive η hη.le fixed p.width p.selector
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) pad (data _ volume)
  apply checked_run_of_capacity pub mac regs m l t (exterior ξ r k) base frame
    (histogram_sum_fits image total frame.budgetFits)
  exact fun next result => cap r l t blocks (readings m) next A D select label recv w hr hR groups blockCount
    result image pass balanced volume

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACellBankPhysical.lean
section

/-! # The two-word receiving-cell directory realizes the physical team assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM BorderVNP.Cube
open BorderVNP.Cube.GroupWeights

variable {l : Layout} {g : GroupWeights.Layout} {teams : TeamNative.Layout}
variable {old after : ℕ → ℕ} {n blocks b K h : ℕ} {D : Physical.LengthDeclaration n g.groups}
variable {label : Fin g.cells → Cube.Label (n+1) g.groups}
variable {A : Type*} [Fintype A] {recv : A → Fin g.cells} {width : A → ℕ}

/-- The bank installer consumes the actual label and owner arrays. The
three output banks of the preceding team schedule lie after the label array. -/
structure ScheduleLayout (l : Layout) (g : GroupWeights.Layout) (teams : TeamNative.Layout) : Prop where
  /-- Both passes enumerate exactly the same cells. -/
  cells : l.cells=g.cells
  /-- Both use the same coordinate alphabet. -/
  groups : l.groups=g.groups
  /-- The label word addresses agree. -/
  labels : l.labels=g.labels
  /-- The chosen positional factor agrees. -/
  place : l.place=g.place
  /-- The group-owner address is the schedule's actual output. -/
  owners : l.owners=teams.owners
  /-- All computed group weights follow the immutable labels. -/
  weightSep : g.labels+g.cells ≤ g.weights
  /-- The team totals follow the immutable labels. -/
  totalSep : g.labels+g.cells ≤ teams.totals
  /-- The emitted owners follow the immutable labels. -/
  ownerSep : g.labels+g.cells ≤ teams.owners

/-- The owner lookup in the new directory is the greedy owner of the actual
chosen digit of this cell's geometric label. -/
theorem ScheduleLayout.cell_owner (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old after) (image : PhysicalImage g old blocks b K h D label recv width)
    (c : Fin g.cells) :
    l.owner after c.val = (TeamNative.owner teams.r (g.weight old) (label c D.1).val).val := by
  have preserve : after (g.labels+c.val) = old (g.labels+c.val) := by
    apply res.other
    · intro t _; have := layout.weightSep; have := c.isLt; omega
    · intro t; have := layout.totalSep; have := c.isLt; omega
    · intro t _; have := layout.ownerSep; have := c.isLt; omega
  have digit : l.group after c.val = (label c D.1).val := by
    rw [Layout.group,layout.labels,layout.groups,layout.place,preserve]
    exact image.symbol_eq c
  rw [Layout.owner,layout.owners,digit]
  exact res.owners _ (label c D.1).isLt

/-- In rational units this is the first least-loaded team after all symbols
preceding the cell's chosen symbol have been assigned. -/
theorem ScheduleLayout.rational_owner (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old after) (image : PhysicalImage g old blocks b K h D label recv width)
    (c : Fin g.cells) :
    let t := label c D.1
    let prior := (List.finRange t.val).map (fun j ↦ jointCost blocks b K h D label recv width
      ⟨j.val, j.isLt.trans t.isLt⟩)
    l.owner after c.val = (firstMinimum (assignGroups prior (fun _ : Fin (teams.r+1) ↦ 0))).val := by
  intro t prior
  have he : ((List.range t.val).map (fun j ↦ TeamNative.unscale (g.weight old j))) = prior := by
    apply List.ext_getElem (by simp [prior])
    intro j hj hj'
    have hjt : j<t.val := by simpa using hj
    have h : TeamNative.unscale (g.weight old j) = jointCost blocks b K h D label recv width
        ⟨j,hjt.trans t.isLt⟩ := by
      rw [← res.weights j (hjt.trans t.isLt)]
      exact res.weight_physical image ⟨j,hjt.trans t.isLt⟩
    simpa only [prior,List.getElem_map,List.getElem_range,List.getElem_finRange,Fin.val_cast] using h
  rw [layout.cell_owner res image c, TeamNative.owner,← he,← TeamNative.loads_unscale,
    TeamNative.firstMinimum_unscale]

/-- The actual register-machine loop publishes the correct first-minimum
owner and the true absolute input-bank address for every cell. -/
theorem install_physical {W : ℕ} (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
    (s : Bank W) (m : Memory W) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits W) (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old (readings m)) (image : PhysicalImage g old blocks b K h D label recv width) :
    BoundedRun pub mac install s m (setup.slots+l.cells*15+1) (fun z ↦
      z.mem=l.written (readings m) l.cells ∧ ∀ c : Fin g.cells,
        z.mem (l.dest+2*c.val)=(TeamNative.owner teams.r (g.weight old) (label c D.1).val).val ∧
        z.mem (l.dest+2*c.val+1)=l.bank c.val) := by
  apply (install_run pub mac l s m frame fields fit).mono le_rfl
  intro z hz
  refine ⟨hz,?_⟩
  intro c
  rw [hz]
  have r := l.written_at (readings m) (i:=l.cells) (c:=c.val) (by rw [layout.cells]; exact c.isLt)
  exact ⟨r.1.trans (layout.cell_owner res image c),r.2⟩

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalGreedyTally.lean
section

/-! # Native greedy ownership in the tagged path expansion

The owner of each symbol is computed from the actual selected cut, its crossing
lists, incoming deliveries and raw padded slots. Thus two selector tuples can
give different team allocations in the same polynomial path sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {n d blocks b h K s B D r : ℕ} {Cell A : Type*} [Fintype A]

/-- The integral weight word charged to the group entering the first-minimum schedule.
Addresses outside the group list have zero weight. -/
def declarationWeight (blocks b K h : ℕ) (decl : LengthDeclaration n d)
    (label : Cell → Label (n+1) d) (recv : A → Cell) (dataWidth : A → ℕ) (k : ℕ) : ℕ :=
  if hk : k < d then TeamNative.scaledWeight (incidentWidth blocks K h decl ⟨k,hk⟩)
    (incomingWidth label recv dataWidth decl.1 ⟨k,hk⟩) (groupRaw (blocks*(h*b)) decl.1 ⟨k,hk⟩)
  else 0

/-- Group ownership in the physical schedule generated from the unique passing declaration. -/
def greedyOwner (r b s : ℕ) (label : Cell → Label (n+1) d) (recv : A → Cell) (dataWidth : A → ℕ)
    (select : Packet n d blocks → Selector n K h) (g : Fin d) : Fin (r+1) :=
  let i := chosen b s select
  let decl : LengthDeclaration n d := (i,subtotals itemRow (crossCount b s select) i)
  TeamNative.owner r (declarationWeight blocks b K h decl label recv dataWidth) g.val

private theorem loads_congr (r k : ℕ) (f g : ℕ → ℕ) (he : ∀ j < k, f j = g j) :
    TeamNative.loads r f k = TeamNative.loads r g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [TeamNative.loads,ih (fun j hj => he j (by omega)),he k (by omega)]

/-- The owner RAM word written by the native group-weight program equals the physical
least-loaded team for this very selector tuple. -/
theorem greedyOwner_stored {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    {decl : LengthDeclaration n l.groups} (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select decl) (label : Fin l.cells → Label (n+1) l.groups)
    (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv dataWidth)
    (g : Fin l.groups) :
    mem (teams.owners+g.val) = (greedyOwner teams.r b s label recv dataWidth select g).val := by
  obtain rfl := (passesLengths_iff _ _ _ _).mp pass
  rw [result.owners g g.isLt]
  unfold greedyOwner TeamNative.owner
  apply congrArg Fin.val
  apply congrArg firstMinimum
  apply loads_congr
  intro j hj
  have hk : j < l.groups := hj.trans g.isLt
  exact (image.weight_eq ⟨j,hk⟩).trans (by simp [declarationWeight,hk])

section Network
variable {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {Param Gadget E : Type*} [Fintype Param] [Fintype Gadget] [Field E]

set_option synthInstance.maxSize 768 in
/-- The mean-balanced physical placement and the path's own native greedy team assignment
give the original network value as the sum of the realized team tallies. -/
theorem value_eq_greedy_tallied_paths {m : ℕ} (N : Network D P bits) (cell : N.Site → C)
    (recv : A → C) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List C) (nodup : cs.Nodup) (cover : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b)
    {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (words : PowerWords (Fin (r+1)) Param Gadget B N tags) :
    let slot := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb budget
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    let record := pathTag N cell slot tags x (fun _ => pos)
    let tally (a : Path N cell n d (blocksFor W (h*b) (d^(n+1))) b h K s) :=
      pathTally slot tags x (fun _ => pos) words label (greedyOwner r b s label recv dataWidth a.2.2.2.1) a
    N.value (fun v e p => interpret values (tags v e p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0), monomial (tally a).exponents ((tally a).coefficient values) := by
  intro slot label record tally
  rw [value_eq_physical_paths N cell slot tags x (fun _ => pos) values (fun _ => valid),Finset.sum_filter]
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro a _
  by_cases hz : record a = 0
  · simp only [hz,ne_self_iff_false,ite_false]
    exact congrArg (interpret values) hz
  · rw [ite_eq_left hz]
    exact interpret_path_tally slot tags x (fun _ => pos) words label
      (greedyOwner r b s label recv dataWidth a.2.2.2.1) values a hz

end Network
end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteIncidentLoad.lean
section

/-! # Charging the complete physical exterior incidence to the native team limit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- Every shared width and every delivery into a group's cell is charged in full
to the actual team holding that group. The raw-wire contribution of the schedule
can only increase its stored load. -/
theorem charge_le_stored (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (group : Fin l.groups → Fin (teams.r+1)) (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (team : Fin (teams.r+1)) :
    1000000*(∑ x : Fin l.groups, if group x = team then
      SharedRows.incident blocks K h decl x + incomingWidth label recv width decl.1 x else 0) ≤
      assigned (teams.totals+team.val) := by
  rw [Finset.mul_sum,TeamRowClock.stored_team_eq sched team]
  apply Finset.sum_le_sum
  intro x _
  simp only [owners,Fin.val_inj,sched.weights x.val x.isLt,image.weight_eq,GroupWeights.incidentWidth_eq_strict]
  by_cases e : group x = team <;> simp [e,TeamNative.scaledWeight]

/-- A passing native per-team limit bounds the sum of real incident shared and
incoming widths in ordinary (unscaled) bits, with the advertised integer rounding. -/
theorem charge_le_teamLimit (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (group : Fin l.groups → Fin (teams.r+1)) (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (team : Fin (teams.r+1)) (X : ℕ) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256) :
    (∑ x : Fin l.groups, if group x = team then
      SharedRows.incident blocks K h decl x + incomingWidth label recv width decl.1 x else 0) ≤ X/256 := by
  have charged := charge_le_stored sched image group owners team
  have lim := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).mpr cap
  change assigned (teams.totals+team.val) ≤ 1000000*X/256 at lim
  omega

/-- A public ordering of the emitted data records preserves their full incoming
symbol sum, even when a delivery is split across processor boundaries. -/
theorem incoming_compact {A : Type*} [Fintype A] {n d : ℕ} {C : Type*}
    (data : List Packing.Directory.Row) (order : Fin data.length ≃ A) (label : C → Label (n+1) d)
    (recv : A → C) (width : A → ℕ) (sizes : ∀ j : Fin data.length, data[j.val].width = width (order j))
    (i : Fin (n+1)) (s : Fin d) :
    (∑ j : Fin data.length, if label (recv (order j)) i = s then data[j.val].width else 0) =
      incomingWidth label recv width i s := by
  simp_rw [sizes]
  exact order.sum_comp (fun x => if label (recv x) i = s then width x else 0)

/-- Capacity estimate for one length at the manuscript's rounded literal and link scales. -/
def FitsLinksAt (α ξ : ℝ) (n : ℕ) : Prop :=
    ∀ (tab : TableLayout) (row : ℕ → TableRow),
      (∀ i < tab.count, (row i).first < tab.teams ∧ (row i).second < tab.teams) →
      ∀ (hR : 2 < tab.teams) (f : BroadcastFrame), 1 ≤ f.processors →
      (tab.teams : ℝ) ≤ (n : ℝ)^(2*α) → (f.header : ℝ) ≤ f.processors*(n : ℝ)^(24/25 : ℝ) →
      f.link = TeamScales.link ξ tab.teams n →
      (∀ u : Fin tab.teams, (∑ i ∈ range tab.count, (row i).exteriorWidth u) ≤
        3*(f.processors*TeamScales.literal α n)+TeamScales.exterior ξ f.processors n/256) →
      ∀ u v, f.header + Routing.legLoad hR (tab.widthMatrix row) u v +
        Routing.legLoad hR (tab.widthMatrix row) v u ≤ f.capacity

/-- The paper's literal scale absorbs all three outgoing source fields of a team.
Together with the checked receiving/shared load this gives the actual two-hop
capacity on every unordered team block, uniformly after a single threshold. -/
theorem eventually_leg_capacity_of_incidence {α ξ : ℝ} (hξ : 0 ≤ ξ) (literalGap : ξ < α/3) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, FitsLinksAt α ξ n := by
  filter_upwards [TeamScales.eventually_literals_le literalGap 768,eventually_table_leg_capacity hξ gap] with n source leg
  intro tab row labels hR f hp ht hh hl bounds
  apply leg tab row labels hR f hp ht hh hl
  intro u
  have bound := bounds u
  have sent := source f.processors
  rw [Nat.mul_assoc] at sent
  omega

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeBudget.lean
section

/-! # The finite evaluator's capacity guard for its selected cube

The cube used by the field evaluator supplies the physical cut inequality for
every passing selector assignment. That inequality controls the actual team
weights written by its own verified grouping schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.FixedCube

open Cube Cube.Physical Cube.GroupWeights VPVNP TeamScales Filter
open scoped BigOperators

universe u v

variable {F : Type u} [Field F] (cube : FixedCube F)

/-- The dimension encoded as a power of two has exactly the scale used by the
physical minimum-cut and group-weight estimates. -/
theorem scale_sqrt : 100*(2/Real.sqrt (cube.pred+1)+cube.tolerance) < 1/10^6 := by
  have dim : (cube.pred : ℝ)+1=(2 : ℝ)^cube.power := by exact_mod_cast cube.dimension
  rw [dim,Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg (by positivity),
    show -(1/(2:ℝ)) = -1/2 by ring]
  exact cube.scale

/-- At every sufficiently large length the actual native capacity guard passes
on the physical schedule of this same fixed cube and its true declaration. -/
theorem eventually_budget_passes {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3)
    (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout) (blocks : ℕ)
      (orig mem : ℕ → ℕ) (A : Type v) [Fintype A] (D : LengthDeclaration cube.pred l.groups)
      (select : Packet cube.pred l.groups blocks → Selector cube.pred cube.copies cube.h)
      (label : Fin l.cells → Label (cube.pred+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(teams.r+1) : ℕ) (cube.h*cube.b) (l.groups^(cube.pred+1)) →
      ScheduleResult l teams orig mem → PhysicalImage l orig blocks cube.b cube.copies cube.h D label recv w →
      passesLengths cube.b cube.width select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(teams.r+1) : ℕ) : ℝ)/((l.groups^(cube.pred+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(teams.r+1)*r*literal α k →
      (⟨teams.r+1,exterior ξ r k,teams.totals⟩ : TeamBudget.Layout).Passes mem := by
  let M := cube.h*cube.width+MotifWidths.selectorBits cube.copies (Fintype.card (Edge (cube.pred+1))) cube.h+1
  have gap : 8*α*((cube.pred+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (cube.pred+1) (cube.h*cube.b) M cube.block_pos gap,
    eventually_ge_atTop 1] with k room hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (teams.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small localCap pad
  rw [← blockCount] at pad
  have hd : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  have mult : M ≤ M*(2^cube.pred*(cube.h*cube.b)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) cube.block_pos)
  exact result.passes_of_physical image _ (result.team_le_exterior_of_cut image cube.width select pass
    (exterior ξ r k) M (Nat.succ_pos _) hd cube.tolerance cube.scale_sqrt
    ((Nat.le_succ _).trans mult) (cube.cost _ _ hd select) balanced
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) localCap pad (dataCap _ data))

end Diagonal.FixedCube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterCableAddress.lean
section

/-! # The native ordered label-pair address recovers the actual packet end

The kind bit distinguishes singletons. For a full pair, dividing the cable
ordinal by the block width selects the packet's block, and the remaining
ordinal selects its demand bit. The first label comparison gives the orientation
and the remaining comparisons give the actual antipodal vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostAddress

open PairDirectory Physical Tally VPVNP.MotifBase

variable {n d blocks width : ℕ}

/-- Little-endian code of a product-alphabet label. -/
def code {a : ℕ} (x : Label a d) : ℕ := (finFunctionFinEquiv x).val

/-- The native digit used at each coordinate is the corresponding label symbol. -/
theorem code_digit {a : ℕ} (x : Label a d) (j : Fin a) : digit d (code x) j.val = (x j).val :=
  VertexIndex.digit_number x j

/-- The kind flag of the native pair directory detects exactly the physical full pairs. -/
theorem code_kind (u v : Label (n+1) d) : kind d (code u) (code v) (n+1) = 1 ↔ ∀ j, u j ≠ v j := by
  rw [kind_one_iff]
  constructor
  · intro h j he
    exact h j j.isLt (by rw [code_digit,code_digit,he])
  · intro h j hj he
    let k : Fin (n+1) := ⟨j,hj⟩
    exact h k (Fin.ext ((code_digit u k).symm.trans (he.trans (code_digit v k))))

private theorem flip_code (u v : Label (n+1) d) (j : Fin (n+1)) :
    flip d (code u) (code v) j.val = (decide (v j < u j)).toNat := by
  rw [PairDirectory.flip,code_digit,code_digit]
  rfl

private theorem boxDigit (u v : Label (n+1) d) (full : ∀ j, u j ≠ v j) (j : Fin (n+1)) :
    (finProdFinEquiv (((fullPairEquiv _ _) ⟨(u,v),full⟩).1 j).val).val =
      pairDigit d (code u) (code v) j.val := by
  rw [pairDigit,code_digit,code_digit]
  rcases lt_or_gt_of_ne (full j) with lt | gt
  · change ((if h : u j < v j then _ else _) : Symbols d).val.2.val +
        d*((if h : u j < v j then _ else _) : Symbols d).val.1.val = _
    rw [dite_eq_left lt,min_eq_left (show (u j).val ≤ (v j).val from lt.le),max_eq_right (show (u j).val ≤ (v j).val from lt.le)]
    ring
  · change ((if h : u j < v j then _ else _) : Symbols d).val.2.val +
        d*((if h : u j < v j then _ else _) : Symbols d).val.1.val = _
    rw [dite_eq_right gt.not_gt,min_eq_right (show (v j).val ≤ (u j).val from gt.le),max_eq_left (show (v j).val ≤ (u j).val from gt.le)]
    ring

/-- The block-zero field of a directory row plus the block number is the
stable global packet ordinal used by the team ownership scan. -/
theorem packet_rank (u v : Label (n+1) d) (full : ∀ j, u j ≠ v j) (block : Fin blocks) :
    let parts := fullPairEquiv _ _ ⟨(u,v),full⟩
    Physical.Owned.packetIndex ((parts.1,parts.2 0),block) =
      firstPacketIndex d (code u) (code v) (n+1) blocks + block.val := by
  intro parts
  unfold Physical.Owned.packetIndex firstPacketIndex
  have rank : (finFunctionFinEquiv (fun j => finProdFinEquiv (parts.1 j).val)).val =
      cubeRank d (code u) (code v) (n+1) := by
    rw [finFunctionFinEquiv_apply,cubeRank,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (· * (d*d)^j.val) (boxDigit u v full j)
  have orient : (parts.2 0).toNat = orientation d (code u) (code v) (n+1) := by
    simp only [orientation,Nat.succ_ne_zero,ite_false]
    exact (flip_code u v 0).symm
  change (_*2 + (parts.2 0).toNat)*blocks+block.val = _
  rw [rank,orient]

/-- The numeric vertex field is the corner supplied to the concrete antipodal table. -/
theorem vertex_rank (u v : Label (n+1) d) :
    (vertexOrder n (fun j => finTwoEquiv.symm (decide (v j.succ < u j.succ)))).val =
      vertexNo d (code u) (code v) (n+1) := by
  change (finFunctionFinEquiv (fun j : Fin n => finTwoEquiv.symm (decide (v j.succ < u j.succ)))).val = _
  rw [finFunctionFinEquiv_apply,vertexNo,← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  simp only [Fin.val_zero,ite_eq_left,zero_add,Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Fin.val_succ,flip_code]
  have hb (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  rw [hb]

/-- Exact split at a full pair, including source orientation, the ordinal quotient,
the corner, and the within-block bit. -/
theorem split_full (u v : Label (n+1) d) (j : Fin (blocks*width)) (full : ∀ k, u k ≠ v k) :
    let parts := fullPairEquiv _ _ ⟨(u,v),full⟩
    splitSlot n d blocks width ((u,v),j) =
      .inl (((parts.1,parts.2 0),(finProdFinEquiv.symm j).1),
        (fun i => finTwoEquiv.symm (parts.2 i.succ)),(finProdFinEquiv.symm j).2) := by
  intro parts
  simp only [splitSlot,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    Equiv.sumCompl_symm_apply_of_pos (a := (u,v)) (p := fun q : Label (n+1) d × Label (n+1) d => ∀ k, q.1 k ≠ q.2 k) full]
  rfl

/-- At a repeated symbol the native slot is the same singleton bit at both ends. -/
theorem split_single (u v : Label (n+1) d) (j : Fin (blocks*width)) (single : ¬∀ k, u k ≠ v k) :
    splitSlot n d blocks width ((u,v),j) = .inr (⟨(u,v),single⟩,j) := by
  simp only [splitSlot,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    Equiv.sumCompl_symm_apply_of_neg (a := (u,v)) (p := fun q : Label (n+1) d × Label (n+1) d => ∀ k, q.1 k ≠ q.2 k) single]
  rfl

/-- Address read by a native cell-copy instruction or a padding-bit guard. -/
def address (d axes blocks width packetBank bankWidth selectors singleBank u v ordinal : ℕ) (dst : Bool) : ℕ :=
  if kind d u v axes = 1 then
    packetBank+(firstPacketIndex d u v axes blocks + ordinal/width)*bankWidth+
      (selectors+(2*vertexNo d u v axes + dst.toNat)*width+ordinal%width)
  else singleBank+(u*d^axes+v)*(blocks*width)+ordinal

/-- The emitted arithmetic address equals the reservation of the genuine singleton or packet demand end. -/
theorem address_eq_split {h b K s : ℕ} (packetBank singleBank : ℕ) (dst : Bool)
    (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) :
    address d (n+1) blocks (h*b) packetBank (bankWidth n b h K s) (selectorWidth n K h)
      singleBank (code u) (code v) j.val dst =
      match splitSlot n d blocks (h*b) ((u,v),j) with
      | .inl (p,a,k) => packetBank+Physical.Owned.packetIndex p*bankWidth n b h K s+
          demandOffset n b h K (a,dst) k
      | .inr single => singleBank+(code single.1.val.1*d^(n+1)+code single.1.val.2)*(blocks*(h*b))+single.2.val := by
  by_cases full : ∀ k, u k ≠ v k
  · rw [split_full u v j full,address,ite_eq_left ((code_kind u v).mpr full)]
    simp only [packet_rank,demandOffset,endOrder_val]
    change _ = packetBank+(firstPacketIndex d (code u) (code v) (n+1) blocks+j.val/(h*b))*_+
      (selectorWidth n K h+(dst.toNat+2*(vertexOrder n (fun i => finTwoEquiv.symm (decide (v i.succ < u i.succ)))).val)*(h*b)+j.val%(h*b))
    rw [vertex_rank]
    ring
  · rw [split_single u v j full,address,ite_eq_right (fun e => full ((code_kind u v).mp e))]

end Cube.HostAddress

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingLayout.lean
section

/-! # Runtime header and arithmetic layout for the physical padding check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM HostScatter

/-- Public quantities cached once, prior to traversing the directed label pairs. -/
structure Layout where
  /-- Address of the public RAM frame. -/
  frame : ℕ
  /-- Number of symbols at the selected product axis. -/
  groups : ℕ
  /-- Number of whole product labels. -/
  labels : ℕ
  /-- Positional radix power at the selected axis. -/
  place : ℕ
  /-- Base of the symbol-to-team owner table. -/
  owners : ℕ
  /-- Base of the actual occupied-width table for directed bins. -/
  widths : ℕ
  /-- Base of the three-word kind, packet and vertex directory. -/
  triples : ℕ
  /-- Base of the resident singleton bit bank. -/
  singles : ℕ
  /-- Base of the resident packet bit banks. -/
  packets : ℕ
  /-- Number of packet-sized blocks allocated per bin. -/
  blocks : ℕ
  /-- Width of one reserved block. -/
  bc : ℕ
  /-- Distance between successive packet banks. -/
  bankWidth : ℕ
  /-- Selector prefix before the first demand lane. -/
  selectorWidth : ℕ
  /-- Numeric identifier of the executing team. -/
  team : ℕ

/-- Cache contents decoded from the published frame and declaration. -/
def Layout.fromFrame (frame : ℕ) (m : ℕ → ℕ) : Layout :=
  let H := m (frame+63)
  ⟨frame,m (frame+59),m (frame+56),m (m (frame+62)+m (H+5)),m (frame+77),m (frame+57),m (frame+91),
    m (frame+88),m (H+8),m (H+7),m (frame+61),m (frame+93),m (frame+94),m frame⟩

/-- Number of ordered label pairs. -/
def Layout.count (l : Layout) := l.labels*l.labels

/-- Size of the reserved directed bin. -/
def Layout.stride (l : Layout) := l.blocks*l.bc

/-- Input and output owner read the source and target digits respectively. -/
def Layout.label (l : Layout) (key : ℕ) (side : Bool) := if side then key%l.labels else key/l.labels

/-- Physical address of the group-owner lookup. -/
def Layout.ownerAt (l : Layout) (key : ℕ) (side : Bool) := l.owners+(l.label key side/l.place)%l.groups

/-- Physical group assignment of the selected endpoint. -/
def Layout.owner (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) := m (l.ownerAt key side)

/-- The cached physical host address routine is applied from the occupied width to
the end of this bin. Its destination is unused by this read-only verification. -/
def Layout.fields (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) : BitFields :=
  let used := m (l.widths+key)
  let metadata := l.triples+3*key
  ⟨l.stride-used,key,used,m metadata,m (metadata+1),m (metadata+2),side.toNat,0,
    l.singles,l.packets,l.blocks,l.bc,l.bankWidth,l.selectorWidth⟩

/-- Shared native register cache that survives both endpoint checks and cursor updates. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  z.reg 0=0 ∧ z.reg 1=1 ∧ z.reg 2=2 ∧ z.reg 3=3 ∧ z.reg 4=l.groups ∧ z.reg 5=l.count ∧
  z.reg 6=l.place ∧ z.reg 7=l.labels ∧ z.reg 8=l.owners ∧ z.reg 9=l.widths ∧ z.reg 11=l.triples ∧
  z.reg 12=l.singles ∧ z.reg 24=l.packets ∧ z.reg 25=l.blocks ∧ z.reg 26=l.bc ∧ z.reg 27=l.bankWidth ∧
  z.reg 28=l.selectorWidth ∧ z.reg 29=l.team

/-- Word bounds on the genuinely executed directory arithmetic and physical bit reads. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  groups : 0 < l.groups
  place : 0 < l.place
  labels : 0 < l.labels
  count : l.count < 2^w
  stride : l.stride < 2^w
  owner : ∀ key < l.count, ∀ side, l.ownerAt key side < 2^w
  widthAddress : ∀ key < l.count, l.widths+key < 2^w
  tripleAddress : ∀ key < l.count, l.triples+3*key+2 < 2^w
  used : ∀ key < l.count, m (l.widths+key) ≤ l.stride
  bits : ∀ key < l.count, ∀ side, l.owner m key side = l.team → (l.fields m key side).Fits w

/-- All owned endpoints pass the actual zero tests on every unused physical slot. -/
def Layout.Valid (l : Layout) (m : ℕ → ℕ) : Prop :=
  ∀ key < l.count, ∀ side, l.owner m key side = l.team →
    ∀ j < (l.fields m key side).width, m ((l.fields m key side).source j) = 0

/-- Number of physical padding slots actually assigned to this team and endpoint. -/
def Layout.assigned (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) :=
  if l.owner m key side = l.team then (l.fields m key side).width else 0

end Cube.Padding

end BorderVNP
end Computability
end OAI

end
