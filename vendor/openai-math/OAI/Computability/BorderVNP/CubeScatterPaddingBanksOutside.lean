-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.CubeISAPacketTally
import OAI.Computability.BorderVNP.CubeScatterSharedStreams
import OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan
import OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
import OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm
import OAI.Computability.BorderVNP.CubeLabelISAEdgeRows
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.CubeScatterCommonPrepared

-- OAI/Computability/BorderVNP/CubeTeamScatterRowClock.lean
section

/-! # Team clock for the actual native packet and singleton scatter loops -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset

variable {n d : ℕ}

/-- Exact packet-row tick allowance from `PacketRowData.scatterRow_run`. -/
def packetTicks (n d blocks b h K s : ℕ) :=
  (∑ t : Fin (packetTrials n d blocks), (6*n+22 +
    if packetTrialValid t then Scatter.ownedPacketCost n b h K s else 1)) + 1

/-- Exact ordered singleton-row tick allowance from `SingleRowData.scatterRow_run`. -/
def singleTicks (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  (∑ t : Fin (singlePairTrials n d), (6*n+20 + if singleTrialValid i u v t then
    Scatter.startSingle.slots+5*(blocks*width)+2 else 1)) + 1

/-- One owned role in an unordered row. A strict row scatters its packet
sides and both orientations of its singleton intervals. -/
def scatterRoleTicks (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  if u = v then singleTicks blocks (h*b) i u v else
    packetTicks n d blocks b h K s + singleTicks blocks (h*b) i u v + singleTicks blocks (h*b) i v u

/-- Coefficient on the fixed-cost trial preparation in an owned row. -/
def scatterProbe (n : ℕ) := 2*(6*n+22+Scatter.startSingle.slots)+3

/-- Work factor for a raw packet wire or an actual singleton bit. -/
def scatterBit (n b h K s : ℕ) := max (4^n*(6*n+23+Scatter.ownedPacketCost n b h K s)) 5

private theorem packetCount_strict (blocks : ℕ) (i : Fin (n+1)) (sym : Symbols d) :
    packetCount blocks i sym.val.1 sym.val.2 =
      Fintype.card {p : Packet n d blocks // p.1.1 i = sym} :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => packet_itemRow_eq_iff (width := 0) i sym _)

/-- Padded candidate work in a strict packet row is proportional to its physical packet count. -/
theorem packetTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (hne : u ≠ v) :
    packetTicks n d blocks b h K s ≤
      scatterBit n b h K s * packetCount blocks i u v + 1 := by
  let C := 6*n+23+Scatter.ownedPacketCost n b h K s
  have count : packetTrials n d blocks ≤ 4^n * packetCount blocks i u v := by
    rcases lt_or_gt_of_ne hne with huv | hvu
    · let sym : Symbols d := ⟨(u,v),huv⟩
      rw [packetCount_strict blocks i sym]
      exact packetTrials_le_four_pow_card i sym
    · let sym : Symbols d := ⟨(v,u),hvu⟩
      have swap : packetCount blocks i u v = packetCount blocks i v u := by
        unfold packetCount
        rw [show Sym2.mk u v = Sym2.mk v u from Sym2.eq_swap]
      rw [swap,packetCount_strict blocks i sym]
      exact packetTrials_le_four_pow_card i sym
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ : Fin (packetTrials n d blocks), C := sum_le_sum fun t _ => by dsimp [C]; split <;> omega
    _ = packetTrials n d blocks*C := by simp
    _ ≤ (4^n*packetCount blocks i u v)*C := Nat.mul_le_mul_right _ count
    _ = (4^n*C)*packetCount blocks i u v := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left ..)

private def singleProbe (n : ℕ) := 6*n+22+Scatter.startSingle.slots

/-- Only the valid ordered singleton families consume any per-bit ticks. -/
theorem singleTicks_le_trials (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    singleTicks blocks width i u v ≤ (6*n+22+Scatter.startSingle.slots)*(d^n)^2 +
      5*Fintype.card (SingleScan blocks width i u v) + 1 := by
  let good := singleTrialValid i u v
  have bits : (∑ t : Fin (singlePairTrials n d), if good t then 5*(blocks*width) else 0) =
      5*Fintype.card (SingleScan blocks width i u v) := by
    rw [← sum_filter, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,good]
    ring
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ t : Fin (singlePairTrials n d), (singleProbe n + if good t then 5*(blocks*width) else 0) :=
      sum_le_sum fun t _ => by
        by_cases h : good t <;> simp [singleProbe,show good t = singleTrialValid i u v t from rfl] at h ⊢ <;> simp [h] <;> omega
    _ = singleProbe n * singlePairTrials n d + 5*Fintype.card (SingleScan blocks width i u v) := by
      rw [sum_add_distrib,bits]; simp [Nat.mul_comm]
    _ = _ := by rw [pow_two]; rfl

/-- Concrete row callbacks used by the scatter code satisfy the generic physical-row budget. -/
theorem scatterRoleTicks_le_trials (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (positive : 0 < h*b) :
    scatterRoleTicks blocks b h K s i u v ≤
      scatterProbe n*(d^n)^2 + scatterBit n b h K s*rowRaw blocks (h*b) i u v := by
  let Z := (d^n)^2
  let C := scatterBit n b h K s
  let B := singleProbe n
  have zpos : 1 ≤ Z := pow_pos (pow_pos (Nat.zero_lt_of_lt u.isLt) _) _
  have cb : 5 ≤ C := le_max_right ..
  have pw : 0 < 2^n*(h*b) := Nat.mul_pos (pow_pos (by decide) _) positive
  let count := packetCount blocks i u v
  have wire := Nat.le_mul_of_pos_right count pw
  have cover := Nat.mul_le_mul_left C wire
  have probeEq : scatterProbe n*Z = 2*(B*Z)+3*Z := by dsimp [scatterProbe,B,singleProbe]; ring
  have h1 := singleTicks_le_trials blocks (h*b) i u v
  change singleTicks blocks (h*b) i u v ≤ B*Z+5*Fintype.card (SingleScan blocks (h*b) i u v)+1 at h1
  by_cases diag : u = v
  · subst v
    have hd : Fintype.card (SingleScan blocks (h*b) i u u) = singleCount blocks (h*b) i u u :=
      Fintype.card_congr (singleDiagRowEquiv blocks (h*b) i u)
    rw [hd] at h1
    have bits := Nat.mul_le_mul_right (singleCount blocks (h*b) i u u) cb
    simp only [scatterRoleTicks,ite_true,rowRaw,Nat.mul_add]
    change _ ≤ scatterProbe n*Z + (C*(_*_) + C*_)
    rw [probeEq]
    omega
  · have h2 := singleTicks_le_trials blocks (h*b) i v u
    change singleTicks blocks (h*b) i v u ≤ B*Z+5*Fintype.card (SingleScan blocks (h*b) i v u)+1 at h2
    have hc : Fintype.card (SingleScan blocks (h*b) i u v) + Fintype.card (SingleScan blocks (h*b) i v u) =
        singleCount blocks (h*b) i u v := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (singleStrictRowEquiv blocks (h*b) i u v diag)
    have bits : 5*Fintype.card (SingleScan blocks (h*b) i u v) + 5*Fintype.card (SingleScan blocks (h*b) i v u) ≤
        C*singleCount blocks (h*b) i u v := by
      rw [← Nat.mul_add,hc]
      exact Nat.mul_le_mul_right _ cb
    have pack := packetTicks_le blocks b h K s i u v diag
    change packetTicks n d blocks b h K s ≤ C*count+1 at pack
    simp only [scatterRoleTicks,diag,ite_false,rowRaw,Nat.mul_add]
    change _ ≤ scatterProbe n*Z + (C*(count*_) + C*_)
    rw [probeEq]
    omega

/-- The full-label preparation bound follows from the smaller exact two-tail bound. -/
theorem scatterRoleTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (positive : 0 < h*b) :
    scatterRoleTicks blocks b h K s i u v ≤
      scatterProbe n*(d^(n+1))^2 + scatterBit n b h K s*rowRaw blocks (h*b) i u v := by
  have hd : d^n ≤ d^(n+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt u.isLt)
  exact (scatterRoleTicks_le_trials blocks b h K s i u v positive).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)) _)

/-- The exact owned-role scatter work of a native team is within the paper's local clock. -/
theorem scatterTeamClock_le_exterior {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (X overhead s : ℕ) (positive : 0 < h*b)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    teamClock (fun u : Fin l.groups => mem (teams.owners+u.val)) team.val overhead (scatterRoleTicks blocks b h K s D.1) ≤
      (overhead+scatterProbe n)*(l.groups^(n+1))^4 + scatterBit n b h K s*(1000000*X/256) :=
  teamClock_le_exterior result image team X overhead _ _ _ (fun u v => scatterRoleTicks_le _ _ _ _ _ _ u v positive) cap

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamNativeRowClock.lean
section

/-! # Whole-team clock for scatter, declared-row tally and vertex emission

All three phases traverse the same physical row. The fixed-format packet
callbacks and the singleton bit tally have bounded costs per scatter trial.
The per-coordinate initialization and equality scan are charged separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset RoutingISA

variable {n d : ℕ}

/-- The allowance of a native packet candidate loop with the indicated callback. -/
def packetScan (n d blocks callback : ℕ) :=
  (∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then callback else 1))+1

private theorem scale_scan {N : ℕ} (a b : Fin N → ℕ) (K : ℕ) (hk : 1 ≤ K)
    (bound : ∀ t, a t ≤ K*b t) : (∑ t, a t)+1 ≤ K*((∑ t, b t)+1) := by
  rw [Nat.mul_add,Finset.mul_sum,Nat.mul_one]
  exact Nat.add_le_add (sum_le_sum fun t _ => bound t) hk

private theorem packetScan_le (n d blocks b h K s callback : ℕ) :
    packetScan n d blocks callback ≤ (callback+1)*packetTicks n d blocks b h K s := by
  apply scale_scan _ _ _ (Nat.le_add_left 1 callback)
  intro t
  split_ifs with hv
  · have pos : 1 ≤ 6*n+22+Scatter.ownedPacketCost n b h K s := by omega
    have le := Nat.mul_le_mul_left callback pos
    rw [Nat.mul_one] at le
    rw [Nat.add_mul callback 1, Nat.one_mul]
    omega
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem singleTally_le (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    SingleTally.rowCost i u v (blocks*width) ≤ (13*(n+1)+8)*singleTicks blocks width i u v := by
  let k := 13*(n+1)+7
  change _ ≤ (k+1)*_
  apply scale_scan _ _ _ (Nat.le_add_left 1 k)
  intro t
  split_ifs with hv
  · let x := 6*n+20+(Scatter.startSingle.slots+5*(blocks*width)+2)
    have st : 3 ≤ Scatter.startSingle.slots := by decide
    have len : blocks*width ≤ x := by dsimp only [x]; omega
    have base : 6*n+20+5 ≤ x := by dsimp only [x]; omega
    have le := Nat.mul_le_mul_right k len
    rw [Nat.mul_comm x k] at le
    change 6*n+20+(5+blocks*width*k) ≤ (k+1)*x
    rw [Nat.add_mul k 1,Nat.one_mul]
    omega
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- Actual local declaration tally. A strict tally has one packet and two ordered
singleton passes, with their initializations and intervening register swap. -/
def tallyTicks (blocks b h K : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  if u = v then 4+SingleTally.rowCost i u v (blocks*(h*b)) else
    packetScan n d blocks (PacketTally.cost n K h) + ((4+SingleTally.rowCost i u v (blocks*(h*b)))+
      (3+(4+SingleTally.rowCost i v u (blocks*(h*b)))))

/-- The numerical allowance agrees with the strict tally in either local role. -/
theorem tallyTicks_strict (blocks b h K : ℕ) (i : Fin (n+1)) (sym : Symbols d) :
    tallyTicks blocks b h K i sym.val.1 sym.val.2 = DeclaredRow.strictCost i sym blocks b K h ∧
    tallyTicks blocks b h K i sym.val.2 sym.val.1 = DeclaredRow.strictCost i sym blocks b K h := by
  constructor <;> simp only [tallyTicks,sym.property.ne,sym.property.ne',ite_false,DeclaredRow.strictCost,packetScan]
  all_goals omega

/-- The directory emitter runs only at strict rows and charges its true selector width. -/
def vertexTicks (n d blocks K h : ℕ) (u v : Fin d) :=
  if u = v then 0 else packetScan n d blocks (2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h))

/-- Constant relating a packet or singleton declaration tally to its scatter trial. -/
def tallyFactor (n K h : ℕ) := max (PacketTally.cost n K h+1) (13*(n+1)+8)

/-- Fixed-format factor for the half-cube directory writer. -/
def vertexFactor (n K h : ℕ) := 2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h)+1

private theorem tallyTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    tallyTicks blocks b h K i u v ≤ tallyFactor n K h*scatterRoleTicks blocks b h K s i u v+11 := by
  let C := tallyFactor n K h
  have hp := (packetScan_le n d blocks b h K s (PacketTally.cost n K h)).trans
    (Nat.mul_le_mul_right _ (show PacketTally.cost n K h+1 ≤ C from le_max_left ..))
  have single (x y : Fin d) := (singleTally_le blocks (h*b) i x y).trans
    (Nat.mul_le_mul_right _ (show 13*(n+1)+8 ≤ C from le_max_right ..))
  have huv := single u v
  have hvu := single v u
  by_cases diag : u = v
  · simp only [tallyTicks,scatterRoleTicks,diag,ite_true] at huv ⊢
    dsimp only [C] at huv
    omega
  · simp only [tallyTicks,scatterRoleTicks,diag,ite_false,Nat.mul_add]
    dsimp only [C] at hp huv hvu
    omega

private theorem vertexTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    vertexTicks n d blocks K h u v ≤ vertexFactor n K h*scatterRoleTicks blocks b h K s i u v := by
  by_cases diag : u = v
  · simp [vertexTicks,diag]
  · simp only [vertexTicks,scatterRoleTicks,diag,ite_false]
    exact (packetScan_le n d blocks b h K s _).trans (Nat.mul_le_mul_left _ (by omega))

/-- Cost of one local group role, including fixed setup and a clear and comparison
at each coordinate, followed by the three actual selected-row phases. -/
def nativeRoleTicks (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  fixed + (n+1)*each + scatterRoleTicks blocks b h K s i u v +
    tallyTicks blocks b h K i u v + vertexTicks n d blocks K h u v

/-- Combined coefficient for the three fixed-format phases. -/
def phaseFactor (n K h : ℕ) := 1+tallyFactor n K h+vertexFactor n K h

/-- Coefficient on candidate scans and per-coordinate initialization. -/
def nativeProbe (n K h fixed each : ℕ) := fixed+(n+1)*each+11+phaseFactor n K h*scatterProbe n

/-- Coefficient on physical raw wires. -/
def nativeBit (n b h K s : ℕ) := phaseFactor n K h*scatterBit n b h K s

/-- The full checked row has a fixed preparation budget and a charge for exactly its raw inventory. -/
theorem nativeRoleTicks_le_trials (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d)
    (positive : 0 < h*b) :
    nativeRoleTicks blocks b h K s fixed each i u v ≤
      nativeProbe n K h fixed each*(d^n)^2 + nativeBit n b h K s*rowRaw blocks (h*b) i u v := by
  let Z := (d^n)^2
  have hz : 0 < Z := pow_pos (pow_pos (Nat.zero_lt_of_lt u.isLt) _) _
  have hs := scatterRoleTicks_le_trials blocks b h K s i u v positive
  have ht := tallyTicks_le blocks b h K s i u v
  have hv := vertexTicks_le blocks b h K s i u v
  let k := fixed+(n+1)*each+11
  calc
    _ ≤ k+phaseFactor n K h*scatterRoleTicks blocks b h K s i u v := by
      simp only [nativeRoleTicks,k,phaseFactor,Nat.add_mul,Nat.one_mul]
      omega
    _ ≤ k*Z+phaseFactor n K h*(scatterProbe n*Z+scatterBit n b h K s*rowRaw blocks (h*b) i u v) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hz) (Nat.mul_le_mul_left _ hs)
    _ = _ := by dsimp only [nativeProbe,nativeBit,k,Z]; ring

/-- A full-label squared allowance also bounds each checked role. -/
theorem nativeRoleTicks_le (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d)
    (positive : 0 < h*b) :
    nativeRoleTicks blocks b h K s fixed each i u v ≤
      nativeProbe n K h fixed each*(d^(n+1))^2 + nativeBit n b h K s*rowRaw blocks (h*b) i u v := by
  have hd : d^n ≤ d^(n+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt u.isLt)
  exact (nativeRoleTicks_le_trials blocks b h K s fixed each i u v positive).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)) _)

/-- The numeric quotient and remainder in the native outer counter are exactly
the two coordinates of the finite product used to charge the ordered roles. -/
theorem linear_teamClock (d : ℕ) (owner cost : ℕ → ℕ) (team overhead : ℕ) :
    (∑ q ∈ range (d*d), (overhead + if owner (q/d) = team then cost q else 0)) =
      teamClock (fun u : Fin d => owner u.val) team overhead (fun u v => cost (finProdFinEquiv (u,v)).val) := by
  let f (p : Fin d × Fin d) := overhead + if owner p.1.val = team then cost (finProdFinEquiv p).val else 0
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ p, f p := Fintype.sum_equiv finProdFinEquiv.symm _ f fun q => by
      dsimp only [f]; rw [Equiv.apply_symm_apply]; rfl
    _ = _ := Fintype.sum_prod_type f

/-- Clock for the native linear dispatcher with its actual setup, classifications,
advances and final guard, using the weight cap of the team chosen by the schedule. -/
theorem nativeTeamTicks_le {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s fixed each : ℕ) (cost : ℕ → ℕ) (positive : 0 < h*b)
    (role : ∀ u v : Fin l.groups, cost (finProdFinEquiv (u,v)).val ≤
      nativeRoleTicks blocks b h K s fixed each D.1 u v)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u)) cost ≤
      TeamRowPrepare.setup.slots + ((TeamRowPrepare.prepare.slots+5+nativeProbe n K h fixed each)*
      (l.groups^(n+1))^4 + nativeBit n b h K s*(1000000*X/256)) + 1 := by
  rw [TeamRows.ticks,hd,ht,linear_teamClock l.groups (fun u => mem (teams.owners+u)) cost team.val
    (TeamRowPrepare.prepare.slots+5)]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact teamClock_le_exterior result image team X _ _ _ _ (fun u v =>
    (role u v).trans (nativeRoleTicks_le blocks b h K s fixed each D.1 u v positive)) cap

/-- Read a physical role allowance at the corresponding linear counter position. -/
def roleAt {d : ℕ} (role : Fin d → Fin d → ℕ) (q : ℕ) :=
  if hq : q < d*d then
    let p := finProdFinEquiv.symm (⟨q,hq⟩ : Fin (d*d))
    role p.1 p.2
  else 0

/-- The actual ordered row key retrieves its role in either orientation. -/
theorem roleAt_pair {d : ℕ} (role : Fin d → Fin d → ℕ) (u v : Fin d) :
    roleAt role (finProdFinEquiv (u,v)).val = role u v := by
  simp only [roleAt,dite_eq_left (finProdFinEquiv (u,v)).isLt,Fin.eta,Equiv.symm_apply_apply]

/-- At the actual role allowance, the only length-dependent terms in the team clock
are the fourth power of the number of labels and the scaled team cap. -/
theorem nativeTeamTicks_at_roles {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s fixed each : ℕ) (positive : 0 < h*b)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (nativeRoleTicks blocks b h K s fixed each D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      TeamRowPrepare.setup.slots + ((TeamRowPrepare.prepare.slots+5+nativeProbe n K h fixed each)*
      (l.groups^(n+1))^4 + nativeBit n b h K s*(1000000*X/256)) + 1 :=
  nativeTeamTicks_le result image team dispatch hd ht X s fixed each _ positive
    (fun u v => (roleAt_pair _ u v).le) cap

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamCheckedRowClock.lean
section

/-! # Fixed-format bound on the native checked row clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open RoutingISA Physical

variable {n d : ℕ}

/-- The strict scatter and vertex passes each prepare the packet frame. Both
singleton orientations load their frame and perform the two three-tick swaps. -/
def strictSetupSlots (n b h K s : ℕ) :=
  2*(OwnedRowSetup.packet n b h K s).slots + 2*OwnedRowSetup.single.slots + 6

/-- Fixed allowance for scatter, directory and local tally setup plus the two final
guards of the clear and comparison loops and the strict tally's final register swap. -/
def roleFixed (n b h K s : ℕ) (tallySetup tallyFinish : Code) :=
  strictSetupSlots n b h K s + tallySetup.slots + tallyFinish.slots + 5

/-- Four ticks to clear a coordinate, then the actual comparison body and its guard. -/
def coordinateTicks := 4+(CubeLengths.rowBody.slots+1)

/-- Each scanned coordinate costs thirteen ticks across initialization and comparison. -/
theorem coordinateTicks_eq : coordinateTicks = 13 := by decide

/-- The per-role native clock with its separate strict/diagonal setups, all three
candidate loops, zeroing of the local tallies and the final comparison. -/
def checkedRoleTicks (blocks b h K s : ℕ) (tallySetup tallyFinish : Code) (i : Fin (n+1)) (u v : Fin d) :=
  (if u = v then OwnedRowSetup.single.slots else strictSetupSlots n b h K s) +
    tallySetup.slots + (4*(n+1)+1) + tallyFinish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1) +
    (if u = v then 0 else 3) + scatterRoleTicks blocks b h K s i u v + tallyTicks blocks b h K i u v +
    vertexTicks n d blocks K h u v

/-- The strict preparation cost bounds both roles, including the single diagonal orientation. -/
theorem checkedRoleTicks_le (blocks b h K s : ℕ) (tallySetup tallyFinish : Code) (i : Fin (n+1)) (u v : Fin d) :
    checkedRoleTicks blocks b h K s tallySetup tallyFinish i u v ≤
      nativeRoleTicks blocks b h K s (roleFixed n b h K s tallySetup tallyFinish) coordinateTicks i u v := by
  have fixed : (if u = v then OwnedRowSetup.single.slots else strictSetupSlots n b h K s) ≤
      strictSetupSlots n b h K s := by
    split_ifs <;> simp only [strictSetupSlots] <;> omega
  have swap : (if u = v then 0 else 3) ≤ 3 := by split_ifs <;> decide
  simp only [checkedRoleTicks,nativeRoleTicks,roleFixed,coordinateTicks,Nat.mul_add,Nat.mul_comm 4 (n+1)]
  omega

/-- Coefficient in the team clock. Every quantity in it is fixed once the packet
format and tally setup instructions are fixed, independently of the label count and padding. -/
def formatCoefficient (n b h K s : ℕ) (tallySetup tallyFinish : Code) :=
  TeamRowPrepare.setup.slots+1 + TeamRowPrepare.prepare.slots+5 +
    nativeProbe n K h (roleFixed n b h K s tallySetup tallyFinish) coordinateTicks +
    1000000*nativeBit n b h K s

private theorem absorb_clock (setup Q V Z X : ℕ) (positive : 0 < Z) :
    setup+(Q*Z+V*(1000000*X/256))+1 ≤ (setup+1+Q+1000000*V)*(Z+X) := by
  have init := Nat.le_mul_of_pos_right (setup+1) positive
  have raw := Nat.mul_le_mul_left V (Nat.div_le_self (1000000*X) 256)
  have rearrange : (setup+1+Q+1000000*V)*(Z+X) = (setup+1)*Z + Q*Z + V*(1000000*X) +
      ((setup+1)*X+Q*X+(1000000*V)*Z) := by ring
  rw [rearrange]
  omega

/-- For a passing physical schedule, the team clock is at most a format-dependent
multiple of `Z⁴+X₀`. The owner queries, row cost and both capacity comparisons are
those used by the native programs. -/
theorem checkedTeamTicks_le {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s : ℕ) (tallySetup tallyFinish : Code)
    (positive : 0 < h*b) (groups : 0 < l.groups)
    (pass : (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (checkedRoleTicks blocks b h K s tallySetup tallyFinish D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      formatCoefficient n b h K s tallySetup tallyFinish*((l.groups^(n+1))^4+X) := by
  let F := roleFixed n b h K s tallySetup tallyFinish
  let U := TeamRowPrepare.setup.slots+1
  let Q := TeamRowPrepare.prepare.slots+5+nativeProbe n K h F coordinateTicks
  let V := nativeBit n b h K s
  let Z := (l.groups^(n+1))^4
  have cap := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).1 (pass.1 team.val team.isLt)
  have run := nativeTeamTicks_le result image team dispatch hd ht X s F coordinateTicks _ positive
    (fun u v => (roleAt_pair _ u v).le.trans (checkedRoleTicks_le blocks b h K s tallySetup tallyFinish D.1 u v)) cap
  apply run.trans
  have cEq : formatCoefficient n b h K s tallySetup tallyFinish = U+Q+1000000*V := by
    dsimp only [formatCoefficient,F,U,Q,V]
    omega
  rw [cEq]
  exact absorb_clock TeamRowPrepare.setup.slots Q V Z X (pow_pos (pow_pos groups _) _)

/-- The role cost of the actual local checker, including its strict-only register swap. -/
def physicalRoleTicks (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  checkedRoleTicks blocks b h K s (LocalRow.setup n b h K s) LocalRow.finish i u v

/-- The actual packet and tally instruction tables determine a single constant. -/
def physicalCoefficient (n b h K s : ℕ) :=
  formatCoefficient n b h K s (LocalRow.setup n b h K s) LocalRow.finish

/-- Counting only the two unfixed label tails gives the stronger native bound
`formatCoefficient*(Z²+X₀)` for the physically assembled scatter, check and directory loops. -/
theorem checkedTeamTicks_le_sq {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s : ℕ) (positive : 0 < h*b) (groups : 0 < l.groups)
    (pass : (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (physicalRoleTicks blocks b h K s D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      physicalCoefficient n b h K s*((l.groups^(n+1))^2+X) := by
  let U := TeamRowPrepare.setup.slots
  let overhead := TeamRowPrepare.prepare.slots+5
  let F := roleFixed n b h K s (LocalRow.setup n b h K s) LocalRow.finish
  let Q := nativeProbe n K h F coordinateTicks
  let V := nativeBit n b h K s
  let Z := (l.groups^(n+1))^2
  let role : Fin l.groups → Fin l.groups → ℕ := physicalRoleTicks blocks b h K s D.1
  let owner (u : Fin l.groups) := mem (teams.owners+u.val)
  have rows (u v : Fin l.groups) : role u v ≤ Q*(l.groups^n)^2+V*rowRaw blocks (h*b) D.1 u v :=
    (checkedRoleTicks_le blocks b h K s _ _ D.1 u v).trans (nativeRoleTicks_le_trials _ _ _ _ _ _ _ _ u v positive)
  have clock := teamClock_le_sq blocks (h*b) D.1 owner team.val overhead Q V role rows
  have raw : ownedRaw owner team.val (blocks*(h*b)) D.1 ≤ 1000000*X/256 :=
    (ownedRaw_le_stored result image team).trans (pass.1 team.val team.isLt)
  have clock' := clock.trans (Nat.add_le_add_left (Nat.mul_le_mul_left V raw) _)
  have coeff : physicalCoefficient n b h K s = U+1+(overhead+Q)+1000000*V := by
    dsimp only [physicalCoefficient,formatCoefficient,U,overhead,Q,F,V]
    omega
  rw [TeamRows.ticks,hd,ht,linear_teamClock l.groups (fun u => mem (teams.owners+u)) (roleAt role) team.val overhead]
  simp only [roleAt_pair]
  rw [coeff]
  exact (Nat.add_le_add_right (Nat.add_le_add_left clock' U) 1).trans
    (absorb_clock U (overhead+Q) V Z X (pow_pos (pow_pos groups _) _))

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRowClockEventually.lean
section

/-! # Eventual exterior-width clock of the actual owned-row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical GroupWeights TeamScales Filter

/-- At the rounded group scales, even one processor's exterior width covers
all ordered endpoint-label candidates once the processor length is large. -/
theorem eventually_labelSquare_le_exterior {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (gap : 8*α*a < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ((alphabet α k)^a)^2 ≤ exterior ξ r k := by
  have pos : 0 < 1-ξ := lt_of_le_of_lt (by positivity) gap
  filter_upwards [eventually_labelCount_power hα a 2, eventually_rpow_gap gap 2,
    eventually_exterior_volume_lower pos] with k labels room exteriorRoom
  have eq : 4*α*a*(2 : ℕ) = 8*α*a := by push_cast; ring
  rw [eq] at labels
  intro r hr
  have h := exteriorRoom r 1 hr le_rfl
  rw [Nat.mul_one] at h
  have le : (labelCount α a k : ℝ)^2 ≤ exterior ξ r k := by linarith only [labels,room,h]
  simp only [labelCount,Nat.cast_pow] at le
  exact_mod_cast le

universe u v

/-- For a fixed packet identity, every sufficiently large processor length
gives a clock at most a fixed multiple of `X₀` on every physical team. The
capacity guard follows from the balanced labels and the actual passing lengths. -/
theorem eventually_physicalTeamTicks {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (gap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : GroupWeights.Layout) (teams : TeamNative.Layout) (blocks : ℕ)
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
      ∀ (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout),
      dispatch.d = l.groups → dispatch.teamID = team.val →
      TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
        (roleAt (physicalRoleTicks blocks p.b p.h p.K p.s D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
        2*physicalCoefficient n p.b p.h p.K p.s*exterior ξ r k := by
  have gap' : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using gap
  filter_upwards [p.eventually_budget_passes hη fixed hα hξ gap,
    eventually_labelSquare_le_exterior hα (n+1) gap', eventually_ge_atTop 1] with k budget labels hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
    team dispatch hd ht
  have ok := budget r l teams blocks orig mem A D select label recv w hr hR groups blockCount result image pass balanced data
  have pos : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk : (0:ℝ) < k) _)
  have volume : (l.groups^(n+1))^2 ≤ exterior ξ r k := groups ▸ labels r hr
  apply (checkedTeamTicks_le_sq result image team dispatch hd ht (exterior ξ r k) p.s p.blockPositive pos ok).trans
  calc
    _ ≤ physicalCoefficient n p.b p.h p.K p.s*(exterior ξ r k+exterior ξ r k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right volume _)
    _ = _ := by ring

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRowClockStages.lean
section

/-! # Identification of the accepted row clock with the assembled native stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open RoutingISA RoutingISA.OwnedStages Physical

variable {n d blocks b h K s : ℕ}

/-- Charged ticks of the concrete local strict-row check, including the swap
which restores the sorted endpoint registers. -/
def strictCheckTicks (i : Fin (n+1)) (sym : Symbols d) (blocks b h K s : ℕ) :=
  (LocalRow.setup n b h K s).slots + (4*(n+1)+1) + DeclaredRow.strictCost i sym blocks b K h +
    3 + LocalRow.finish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1)

/-- The diagonal check has one ordered scalar pass and leaves the symbol pair in place. -/
def diagonalCheckTicks (i : Fin (n+1)) (u : Fin d) (blocks b h K s : ℕ) :=
  (LocalRow.setup n b h K s).slots + (4*(n+1)+1) +
    (4+SingleTally.rowCost i u u (blocks*(h*b))) +
    LocalRow.finish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1)

private theorem singleStage_ticks (D : Scatter.SingleRowData n d (blocks*(h*b))) :
    singleStageCost D = OwnedRowSetup.single.slots + singleTicks blocks (h*b) D.axis D.left D.right := rfl

/-- Both local sides of a strict pair have the cost of the actual packet stage,
the two initialized singleton stages with their swaps, the vertex stage, and the
local strict declaration check. -/
theorem strict_stage_cost (i : Fin (n+1)) (sym : Symbols d)
    (first second : Scatter.SingleRowData n d (blocks*(h*b)))
    (axis : first.axis = i ∧ second.axis = i) (left : first.left = sym.val.1 ∧ second.left = sym.val.2)
    (right : first.right = sym.val.2 ∧ second.right = sym.val.1) :
    let ticks := (packetStageCost n d blocks b h K s +
      (singleStageCost first + (3+(singleStageCost second+3))) + vertexStageCost n d blocks b h K s) +
      strictCheckTicks i sym blocks b h K s
    physicalRoleTicks blocks b h K s i sym.val.1 sym.val.2 = ticks ∧
      physicalRoleTicks blocks b h K s i sym.val.2 sym.val.1 = ticks := by
  dsimp only
  have pk : packetStageCost n d blocks b h K s =
      (OwnedRowSetup.packet n b h K s).slots + packetTicks n d blocks b h K s := rfl
  have vertex : vertexStageCost n d blocks b h K s = (OwnedRowSetup.packet n b h K s).slots +
      packetScan n d blocks (2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h)) := rfl
  rw [pk,vertex,singleStage_ticks first,singleStage_ticks second,axis.1,axis.2,left.1,left.2,right.1,right.2]
  obtain ⟨t1,t2⟩ := tallyTicks_strict blocks b h K i sym
  simp only [physicalRoleTicks,checkedRoleTicks,strictSetupSlots,scatterRoleTicks,vertexTicks,
    strictCheckTicks,sym.property.ne,sym.property.ne',ite_false,t1,t2]
  constructor <;> omega

/-- A repeated-symbol pair has one initialized singleton stage and one local
diagonal declaration check, independent of the unvisited packet directory. -/
theorem diagonal_stage_cost (i : Fin (n+1)) (u : Fin d) (row : Scatter.SingleRowData n d (blocks*(h*b)))
    (axis : row.axis = i) (left : row.left = u) (right : row.right = u) :
    physicalRoleTicks blocks b h K s i u u = singleStageCost row + diagonalCheckTicks i u blocks b h K s := by
  rw [singleStage_ticks,axis,left,right]
  simp only [physicalRoleTicks,checkedRoleTicks,scatterRoleTicks,tallyTicks,vertexTicks,diagonalCheckTicks,ite_true]
  omega

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPacketReadback.lean
section

/-! # Reading owned vertex words after the chronological packet-row scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM Tally
open RoutingISA.OwnedVertex (bankAt)
open private vertex_iff from OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

/-- A visited packet changes memory only inside its own complete bank. -/
theorem visit_outside (p : Packet n d blocks) (z : State w) (a : ℕ)
    (away : a < bankAt D.base D.stride p ∨ bankAt D.base D.stride p + bankWidth n b h K s ≤ a) :
    (D.visit p z).mem a = z.mem a := by
  let base := bankAt D.base D.stride p
  have pre : (selectorPositions (D.select p)).length = selectorWidth n K h := List.length_ofFn
  have len : (D.body p).length = bodyWidth n b h s := List.length_ofFn
  have span : selectorWidth n K h+bodyWidth n b h s = bankWidth n b h K s := by
    simp [bodyWidth,bankWidth,supplyBase,Nat.add_assoc]
  change a < base ∨ base+bankWidth n b h K s ≤ a at away
  change image _ (base+selectorWidth n K h) (image _ base z.mem) a = _
  rw [image_outside _ _ _ (by rw [len]; omega)]
  exact image_outside _ _ _ (by rw [pre]; omega)

/-- A lane in a different packet bank survives the entire update. -/
theorem visit_other_bank (p q : Packet n d blocks) (ne : p ≠ q) (z : State w)
    (stride : bankWidth n b h K s ≤ D.stride) (j : Fin (bankWidth n b h K s)) :
    (D.visit q z).mem (bankAt D.base D.stride p+j.val) = z.mem (bankAt D.base D.stride p+j.val) := by
  apply D.visit_outside
  have different : packetIndex p ≠ packetIndex q := fun eq => ne (packetIndex_injective eq)
  rcases lt_or_gt_of_ne different with less | more
  · have st := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt less)
    rw [Nat.succ_mul] at st
    exact Or.inl (by unfold bankAt; have := j.isLt; omega)
  · have st := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt more)
    rw [Nat.succ_mul] at st
    exact Or.inr (by unfold bankAt; omega)

/-- A predicate preserved by every selected update holds after every prefix of the row. -/
theorem before_invariant (m : Memory w) (P : Memory w → Prop) (initial : P m)
    (keep : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ z : State w,
      P z.mem → P (D.visit p z).mem) (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    P (D.before m k).mem := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
    by_cases ok : packetTrialValid t
    · rw [D.before_visit m t ok]
      exact keep _ (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property _ (ih (by omega))
    · rw [D.before_skip m t ok]
      exact ih (by omega)

/-- The bank of a selected packet at the end of its row equals its own chronological update. -/
theorem final_word (m : Memory w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) (j : Fin (bankWidth n b h K s)) :
    let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
    let a := bankAt D.base D.stride p+j.val
    (D.before m (packetTrials n d blocks)).mem a = (D.visit p (D.before m t.val.val)).mem a := by
  intro t a
  have he : D.packet t.val t.property = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have done (k : ℕ) (lo : t.val.val+1 ≤ k) (hi : k ≤ packetTrials n d blocks) :
      (D.before m k).mem a = (D.visit p (D.before m t.val.val)).mem a := by
    induction lo with
    | refl => rw [D.before_visit m t.val t.property,he]
    | @step l prev ih =>
      let u : Fin (packetTrials n d blocks) := ⟨l,hi⟩
      by_cases ok : packetTrialValid u
      · rw [D.before_visit m u ok]
        have ne : p ≠ D.packet u ok := by
          intro eq
          have er : packetRowEquiv D.axis D.pair t = packetRowEquiv D.axis D.pair ⟨u,ok⟩ := Subtype.ext (he.trans eq)
          have ev := congrArg (fun k : {t : Fin (packetTrials n d blocks) // packetTrialValid t} => k.val.val)
            ((packetRowEquiv D.axis D.pair).injective er)
          change t.val.val = l at ev
          exact Nat.not_succ_le_self l (ev ▸ prev)
        exact (D.visit_other_bank p _ ne _ stride j).trans (ih (by omega))
      · rw [D.before_skip m u ok]
        exact ih (by omega)
  exact done _ t.val.isLt le_rfl

/-- The full selector, demand, and supply inputs of an owned vertex after the actual row scan. -/
theorem final_vertexAt (m : Memory w) (hw : 0 < w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) (v : Vertex (n+1))
    (owned : vertexLabel p v D.axis = groupSymbol p D.axis D.high) :
    VertexAt (D.before m (packetTrials n d blocks)).mem (bankAt D.base D.stride p)
      (D.select p) v (D.demand p) (D.supply p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
  have atVisit := image_vertexAt hw (bankAt D.base D.stride p) (D.before m t.val.val).mem (D.select p)
    D.axis (ownerBit D.axis p.1.2 D.high) v ((vertex_iff ..).mp owned) (D.demand p) (D.supply p)
  change VertexAt (D.visit p (D.before m t.val.val)).mem _ _ _ _ _ at atVisit
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,bound⟩)).trans (atVisit.selector j)
  · intro e atV j
    have bound := (demandOffset_range (K := K) e j).2
    have below : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,below⟩)).trans (atVisit.demand e atV j)
  · intro e atV j
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,(supplyOffset_range (b := b) (D.select p) e j).2⟩)).trans
      (atVisit.supply e atV j)

end PacketRowData
end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPacketPreservation.lean
section

/-! # Retaining already scattered vertices when both endpoint groups share a team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.MotifBase VPVNP.BurstRAM DiagonalResidueRAM Tally
open RoutingISA.OwnedVertex (bankAt)

/-- A reserved unused slot has no physical store. Its original word survives the list of opcodes. -/
theorem image_unused {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) (k : Fin ps.length)
    (none : ps[k].value = Option.none) : image ps dst m (dst+k.val) = m (dst+k.val) := by
  induction ps generalizing dst m with
  | nil => exact Fin.elim0 k
  | cons p ps ih =>
    refine Fin.cases ?_ (fun j => ?_) k none
    · intro h
      have e : p.value = Option.none := h
      rw [image,image_outside _ _ _ (Or.inl (by simp)),Position.write,e]
    · intro h
      have preserved := ih (dst+1) (p.write dst m) j h
      have other : p.write dst m (dst+1+j.val) = m (dst+1+j.val) := by
        cases p <;> simp [Position.write,Position.value,Function.update_of_ne (show dst+1+j.val ≠ dst by omega)]
      simpa [image,Nat.add_assoc,Nat.add_comm 1] using preserved.trans other

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem visit_keeps_body (p : Packet n d blocks) (z : State w) (hw : 0 < w)
    (q : BodySlot n b h s) (bit : Bool)
    (ok : (ownedPosition (D.select p) D.axis (ownerBit D.axis p.1.2 D.high) (D.demand p) (D.supply p) q).value ∈
      ([some bit,none] : List (Option Bool)))
    (old : (z.mem (bankAt D.base D.stride p+selectorWidth n K h+(bodyOrder n b h s q).val)).val = bit.toNat) :
    ((D.visit p z).mem (bankAt D.base D.stride p+selectorWidth n K h+(bodyOrder n b h s q).val)).val = bit.toNat := by
  let base := bankAt D.base D.stride p
  let sel := image (selectorPositions (D.select p)) base z.mem
  let j := bodyOrder n b h s q
  have len : (D.body p).length = bodyWidth n b h s := List.length_ofFn
  let k : Fin (D.body p).length := ⟨j.val, by rw [len]; exact j.isLt⟩
  have state : (D.body p)[k].value ∈ ([some bit,none] : List (Option Bool)) := by
    simpa only [body,bodyPositions,List.getElem_ofFn,Fin.getElem_fin,k,j,Fin.eta,Equiv.symm_apply_apply] using ok
  change (image (D.body p) (base+selectorWidth n K h) sel (base+selectorWidth n K h+k.val)).val = bit.toNat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at state
  obtain assigned | skipped := state
  · rw [image_at _ _ _ k assigned]
    exact Nat.mod_eq_of_lt (bit.toNat_le.trans_lt (one_lt_pow₀ (by decide) hw.ne'))
  · rw [image_unused _ _ _ k skipped]
    have pre : (selectorPositions (D.select p)).length = selectorWidth n K h := List.length_ofFn
    have stay := image_outside (selectorPositions (D.select p)) base z.mem (a := base+selectorWidth n K h+k.val)
      (Or.inr (by rw [pre]; omega))
    exact (congrArg Fin.val stay).trans old

/-- Visiting the same packet from either symbol side preserves every previously correct
vertex lookup. Crossing and selector words are shared, and an unused local slot has no store. -/
theorem visit_preserves_vertexAt (p : Packet n d blocks) (v : Vertex (n+1)) (z : State w)
    (hw : 0 < w)
    (old : VertexAt z.mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p)) :
    VertexAt (D.visit p z).mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p) := by
  let base := bankAt D.base D.stride p
  constructor
  · intro j
    have body := image_outside (D.body p) (base+selectorWidth n K h) (image (selectorPositions (D.select p)) base z.mem)
      (a := base+j.val) (Or.inl (Nat.add_lt_add_left j.isLt base))
    exact (congrArg Fin.val body).trans ((selectorImage_stored z.mem base (D.select p) (one_lt_pow₀ (by decide) hw.ne')) j)
  · intro e atV j
    rw [← bodyOrder_end (s := s) e j,← Nat.add_assoc]
    apply D.visit_keeps_body p z hw (.inl (e,j))
    · simp only [ownedPosition]; split_ifs <;> simp [Position.value]
    · rw [Nat.add_assoc,bodyOrder_end]
      exact old.demand e atV j
  · intro e atV j
    let k : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (D.select p) e s)⟩
    rw [show j.val = k.val from rfl,← bodyOrder_supply (b := b) e k,← Nat.add_assoc]
    apply D.visit_keeps_body p z hw (.inr (e,k))
    · simp only [ownedPosition,dite_eq_left (show k.val < payload (onEdge s) (D.select p).2 e from j.isLt)]
      split_ifs <;> simp [Position.value,k]
    · rw [Nat.add_assoc,bodyOrder_supply]
      exact old.supply e atV j

/-- Every prefix of a subsequent oriented row preserves a previously correct vertex. -/
theorem before_preserves_vertexAt (p : Packet n d blocks) (v : Vertex (n+1)) (m : Memory w) (hw : 0 < w)
    (stride : bankWidth n b h K s ≤ D.stride)
    (old : VertexAt m (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p))
    (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    VertexAt (D.before m k).mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p) := by
  apply D.before_invariant m (fun m => VertexAt m (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p)) old _ k hk
  intro q _ z previous
  by_cases eq : p = q
  · subst q; exact D.visit_preserves_vertexAt p v z hw previous
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,bound⟩)).trans (previous.selector j)
  · intro e atV j
    have bound := (demandOffset_range (K := K) e j).2
    have below : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,below⟩)).trans (previous.demand e atV j)
  · intro e atV j
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,(supplyOffset_range (b := b) (D.select p) e j).2⟩)).trans
      (previous.supply e atV j)

end PacketRowData
end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingBanks.lean
section

/-! # Readback of packet vertices and singleton endpoints across mixed scatter rows

A physical view records either one singleton word or all lookup inputs of a packet
vertex. The ordered symbol pair identifies the team-row iteration that supplies it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Physical.VertexIndex HostAddress Scatter RoutingISA
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally
open RoutingISA.OwnedVertex (bankAt)

variable {n d blocks b h K s w : ℕ}

/-- Global assignment, packet bank and singleton reservation as seen by this team. -/
structure Data (n d blocks b h K s : ℕ) where
  /-- Chosen grouping coordinate. -/
  axis : Fin (n+1)
  /-- Absolute packet-bank base. -/
  packetBase : ℕ
  /-- Absolute singleton-bank base. -/
  singleBase : ℕ
  /-- Selector of each globally indexed packet. -/
  select : Packet n d blocks → Selector n K h
  /-- Packet demand words in the physical assignment. -/
  demand : Packet n d blocks → Ends n → Fin (h*b) → Bool
  /-- Packet supply words in the physical assignment. -/
  supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool
  /-- Singleton words indexed by their actual label pair and ordinal. -/
  value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool

/-- A physical local input that must survive the whole native team traversal. -/
inductive View (n d blocks width : ℕ)
  | single (q : SingleSlot n d blocks width) (side : Bool)
  | vertex (p : Packet n d blocks) (v : Vertex (n+1))

variable (A : Data n d blocks b h K s)

/-- Address of a real singleton slot in the linear product-label-pair bank. -/
def Data.singleAddr (q : SingleSlot n d blocks (h*b)) :=
  A.singleBase+(code q.1.val.1*d^(n+1)+code q.1.val.2)*(blocks*(h*b))+q.2.val

/-- Address of the packet bank used by this team's vertex lookups. -/
def Data.packetAddr (p : Packet n d blocks) := bankAt A.packetBase (bankWidth n b h K s) p

/-- Native words read by a correct local view. -/
def Data.Holds (m : Memory w) : View n d blocks (h*b) → Prop
  | .single q _ => m (A.singleAddr q) = wordBit w (A.value q.1.val q.2)
  | .vertex p v => VertexAt m (A.packetAddr p) (A.select p) v (A.demand p) (A.supply p)

/-- Ordered symbol row, starting with the owned endpoint's group. -/
def View.row (axis : Fin (n+1)) : View n d blocks (h*b) → Fin d × Fin d
  | .single q side =>
    if side then (q.1.val.2 axis,q.1.val.1 axis) else (q.1.val.1 axis,q.1.val.2 axis)
  | .vertex p v =>
    if cornerBits p v axis then ((p.1.1 axis).val.2,(p.1.1 axis).val.1)
    else ((p.1.1 axis).val.1,(p.1.1 axis).val.2)

/-- The first symbol of the visiting packet row is precisely its endpoint's physical owner symbol. -/
theorem View.vertex_row_owner (axis : Fin (n+1)) (p : Packet n d blocks) (v : Vertex (n+1)) :
    ((View.vertex p v : View n d blocks (h*b)).row axis).1 = vertexLabel p v axis := by
  by_cases c : cornerBits p v axis <;> simp [View.row,vertexLabel,c]

/-- The actual per-row scatter data before a packet stage. -/
def Data.packet (pair : Symbols d) (high : Bool) (sel cross : ℕ) : PacketRowData n d blocks b h K s :=
  ⟨A.axis,pair,high,A.packetBase,bankWidth n b h K s,sel,cross,A.select,A.demand,A.supply⟩

/-- The actual singleton row data used on the diagonal or after the packet stage. -/
def Data.single (left right : Fin d) (sel cross : ℕ) : SingleRowData n d (blocks*(h*b)) :=
  ⟨A.axis,left,right,A.singleBase,sel,cross,A.value⟩

/-- The two physical reservations are disjoint on the addressed packet rectangles. -/
def Data.Separate : Prop := ∀ p : Packet n d blocks,
  A.packetAddr p+bankWidth n b h K s ≤ A.singleBase ∨
    A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ A.packetAddr p

/-- Transport a vertex's entire native lookup across agreement on its packet bank. -/
theorem Data.vertex_congr {m m' : Memory w} (p : Packet n d blocks) (v : Vertex (n+1))
    (eq : ∀ j : Fin (bankWidth n b h K s), m' (A.packetAddr p+j.val) = m (A.packetAddr p+j.val))
    (old : A.Holds m (.vertex p v)) : A.Holds m' (.vertex p v) := by
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (eq ⟨_,bound⟩)).trans (old.selector j)
  · intro e hit j
    have range := (demandOffset_range (K := K) e j).2
    have bound : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (eq ⟨_,bound⟩)).trans (old.demand e hit j)
  · intro e hit j
    exact (congrArg Fin.val (eq ⟨_,(supplyOffset_range (b := b) (A.select p) e j).2⟩)).trans (old.supply e hit j)

/-- A singleton stage preserves all previously correct physical views, including those
in the disjoint packet reservation and those revisited from another owned endpoint. -/
theorem Data.single_keeps (sep : A.Separate) (left right : Fin d) (sel cross : ℕ)
    (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (((A.single left right sel cross).before m (singlePairTrials n d)).2) x := by
  let D := A.single left right sel cross
  cases x with
  | single q side => exact D.final_preserves_correct m q.1.val q.2 old
  | vertex p v =>
    apply A.vertex_congr p v _ old
    intro j
    apply D.final_outside
    have hj := j.isLt
    change _ < A.singleBase ∨ A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ _
    rcases sep p with small | large <;> omega

private theorem singleAddr_range (q : SingleSlot n d blocks (h*b)) :
    A.singleBase ≤ A.singleAddr q ∧ A.singleAddr q < A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) := by
  let k := code q.1.val.1*d^(n+1)+code q.1.val.2
  have lt : k < d^(n+1)*d^(n+1) := by
    have he := (finProdFinEquiv (finFunctionFinEquiv q.1.val.1,finFunctionFinEquiv q.1.val.2)).isLt
    change code q.1.val.2 + d^(n+1)*code q.1.val.1 < _ at he
    simpa only [k,Nat.mul_comm,Nat.add_comm] using he
  have lim := Nat.mul_le_mul_right (blocks*(h*b)) lt
  rw [Nat.succ_mul] at lim
  have hj := q.2.isLt
  change A.singleBase ≤ A.singleBase+k*(blocks*(h*b))+q.2.val ∧ _
  change _ ∧ A.singleBase+k*(blocks*(h*b))+q.2.val < _
  omega

/-- A packet stage preserves every previously correct singleton and every previously
correct vertex, even if the two opposing symbol groups are assigned to the same team. -/
theorem Data.packet_keeps (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (((A.packet pair high sel cross).before m (packetTrials n d blocks)).mem) x := by
  let D := A.packet pair high sel cross
  cases x with
  | vertex p v => exact D.before_preserves_vertexAt p v m hw le_rfl old _ le_rfl
  | single q side =>
    apply D.before_invariant m (fun u => u (A.singleAddr q) = wordBit w (A.value q.1.val q.2)) old _ _ le_rfl
    intro p _ z hold
    rw [D.visit_outside p z _ ?_]
    · exact hold
    have bounds := singleAddr_range A q
    change A.singleAddr q < A.packetAddr p ∨ A.packetAddr p+bankWidth n b h K s ≤ A.singleAddr q
    rcases sep p with small | large <;> omega

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingBanksRow.lean
section

/-! # Concrete three-pass and diagonal updates of the physical view banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Physical.VertexIndex Scatter RoutingISA VPVNP.BurstRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- The packet scatter, then the two singleton orientations, using each preceding
stage's actual returned selector and crossing cursors and its complete memory. -/
def Data.strictMem (pair : Symbols d) (high : Bool) (sel cross : ℕ) (m : Memory w) : Memory w :=
  let D := A.packet pair high sel cross
  let endP := D.before m (packetTrials n d blocks)
  let first := A.single pair.val.1 pair.val.2 endP.sel endP.cross
  let endA := first.before endP.mem (singlePairTrials n d)
  let second := A.single pair.val.2 pair.val.1 endP.sel endA.1
  (second.before endA.2 (singlePairTrials n d)).2

/-- Scatter update at one actual ordered endpoint view; the diagonal has only one
singleton family, and the lower and upper rows visit the two sides of each packet. -/
def Data.rowMem (left right : Fin d) (sel cross : ℕ) (m : Memory w) : Memory w :=
  if lt : left < right then A.strictMem ⟨(left,right),lt⟩ false sel cross m
  else if gt : right < left then A.strictMem ⟨(right,left),gt⟩ true sel cross m
  else ((A.single left right sel cross).before m (singlePairTrials n d)).2

/-- All three stages of a strict endpoint view retain every previously correct local input. -/
theorem Data.strict_keeps (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (A.strictMem pair high sel cross m) x :=
  A.single_keeps sep _ _ _ _ _ x (A.single_keeps sep _ _ _ _ _ x (A.packet_keeps sep hw pair high sel cross m x old))

/-- The memory returned by either kind of native row retains all earlier reads. -/
theorem Data.row_keeps (sep : A.Separate) (hw : 0 < w) (left right : Fin d) (sel cross : ℕ)
    (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (A.rowMem left right sel cross m) x := by
  unfold Data.rowMem
  split
  · exact A.strict_keeps sep hw _ _ _ _ _ _ old
  split
  · exact A.strict_keeps sep hw _ _ _ _ _ _ old
  · exact A.single_keeps sep _ _ _ _ _ _ old

private theorem strict_single (sep : A.Separate) (pair : Symbols d) (high : Bool) (sel cross : ℕ)
    (m : Memory w) (q : SingleSlot n d blocks (h*b)) (side : Bool)
    (hit : (q.1.val.1 A.axis = pair.val.1 ∧ q.1.val.2 A.axis = pair.val.2) ∨
      (q.1.val.1 A.axis = pair.val.2 ∧ q.1.val.2 A.axis = pair.val.1)) :
    A.Holds (A.strictMem pair high sel cross m) (.single q side) := by
  let endP := (A.packet pair high sel cross).before m (packetTrials n d blocks)
  let first := A.single pair.val.1 pair.val.2 endP.sel endP.cross
  let endA := first.before endP.mem (singlePairTrials n d)
  let second := A.single pair.val.2 pair.val.1 endP.sel endA.1
  rcases hit with ab | ba
  · apply A.single_keeps sep pair.val.2 pair.val.1 endP.sel endA.1 endA.2 (.single q side)
    exact first.final_slot endP.mem q ab.1 ab.2
  · exact second.final_slot endA.2 q ba.1 ba.2

private theorem strict_vertex (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool) (sel cross : ℕ)
    (m : Memory w) (p : Packet n d blocks) (v : Vertex (n+1))
    (inRow : p.1.1 A.axis = pair) (own : vertexLabel p v A.axis = groupSymbol p A.axis high) :
    A.Holds (A.strictMem pair high sel cross m) (.vertex p v) := by
  let D := A.packet pair high sel cross
  exact A.single_keeps sep _ _ _ _ _ _ (A.single_keeps sep _ _ _ _ _ _
    (D.final_vertexAt m hw le_rfl p inRow v own))

/-- A complete native iteration supplies every physical view designated by its ordered
row, even when the two ends of a singleton share the chosen coordinate symbol. -/
theorem Data.row_hits (sep : A.Separate) (hw : 0 < w) (sel cross : ℕ) (m : Memory w)
    (x : View n d blocks (h*b)) : A.Holds (A.rowMem (x.row A.axis).1 (x.row A.axis).2 sel cross m) x := by
  cases x with
  | single q side =>
    let u := q.1.val.1 A.axis
    let v := q.1.val.2 A.axis
    rcases lt_trichotomy u v with lt | eq | gt
    · cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [Data.rowMem,dite_eq_left lt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl⟩)
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [Data.rowMem,dite_eq_right lt.not_gt,dite_eq_left lt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl⟩)
    · have same (sd : Bool) : A.Holds (A.rowMem u u sel cross m) (.single q sd) := by
        rw [Data.rowMem,dite_eq_right (lt_irrefl _),dite_eq_right (lt_irrefl _)]
        exact (A.single u u sel cross).final_slot m q rfl eq.symm
      cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [← eq]; exact same _
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [← eq]; exact same _
    · cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [Data.rowMem,dite_eq_right gt.not_gt,dite_eq_left gt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inr ⟨rfl,rfl⟩)
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [Data.rowMem,dite_eq_left gt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inr ⟨rfl,rfl⟩)
  | vertex p v =>
    have lt : (p.1.1 A.axis).val.1 < (p.1.1 A.axis).val.2 := (p.1.1 A.axis).property
    cases bit : cornerBits p v A.axis
    · change A.Holds (A.rowMem (((View.vertex p v : View n d blocks (h*b)).row A.axis).1) _ _ _ _) _
      simp only [View.row,bit,Bool.false_eq_true,ite_false,Data.rowMem,dite_eq_left lt]
      apply strict_vertex A sep hw _ _ _ _ _ _ _ rfl
      simp [vertexLabel,bit,groupSymbol]
    · simp only [View.row,bit,ite_true,Data.rowMem,dite_eq_right lt.not_gt,dite_eq_left lt]
      apply strict_vertex A sep hw _ _ _ _ _ _ _ rfl
      simp [vertexLabel,bit,groupSymbol]

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingBanksFrame.lean
section

/-! # Preserving scattered words through the vertex directory and row tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned HostAddress RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- Actual words needed by the team's scattered singleton and packet banks. -/
def Data.BankWord (a : ℕ) : Prop :=
  (∃ q : SingleSlot n d blocks (h*b), a = A.singleAddr q) ∨
    ∃ p : Packet n d blocks, ∃ j : Fin (bankWidth n b h K s), a = A.packetAddr p+j.val

/-- A subsequent native memory update with the same reserved words preserves every local view. -/
theorem Data.holds_of_words {m m' : Memory w} (eq : ∀ a, A.BankWord a → m' a = m a)
    (x : View n d blocks (h*b)) (old : A.Holds m x) : A.Holds m' x := by
  cases x with
  | single q side => exact (eq _ (Or.inl ⟨q,rfl⟩)).trans old
  | vertex p v => exact A.vertex_congr p v (fun j => eq _ (Or.inr ⟨p,j,rfl⟩)) old

/-- The actual append-only vertex directory preserves every bank word below its start,
and the subsequent native row tally preserves every bank word outside its scratch and totals. -/
theorem Data.post_row_words {scatter final : Memory w} (pair : Symbols d) (high : Bool) (out base scratch : ℕ)
    (below : ∀ a, A.BankWord a → a < out)
    (away : ∀ a, A.BankWord a → PacketTally.Outside n h base scratch a)
    (tally : ∀ a, PacketTally.Outside n h base scratch a →
      readings final a = (OwnedVertex.rowImage (blocks := blocks) A.axis pair high A.packetBase
        (bankWidth n b h K s) (selectorWidth n K h) out (readings scatter) (packetTrials n d blocks)).2 a) :
    ∀ a, A.BankWord a → final a = scatter a := by
  intro a word
  apply Fin.ext
  exact (tally a (away a word)).trans
    ((OwnedVertex.rowImage_frame (blocks := blocks) A.axis pair high A.packetBase (bankWidth n b h K s)
      (selectorWidth n K h) out (readings scatter) (packetTrials n d blocks)).2 a (below a word))

/-- One physical assignment with the native reservations of its current team. -/
def Data.atTeam {Team : Type*} (pack singles : Team → ℕ) (t : Team) : Data n d blocks b h K s :=
  {A with packetBase := pack t, singleBase := singles t}

/-- Extract the two kinds of actual endpoint words from completed owned packet and
singleton views, in the address convention of the padded host. -/
theorem Data.endBanks_of_views {Team : Type*} (hw : 0 < w) (group : Fin d → Team)
    (pack singles : Team → ℕ) (mem : Team → Memory w)
    (views : ∀ t (x : View n d blocks (h*b)), group (x.row A.axis).1 = t →
      (A.atTeam pack singles t).Holds (mem t) x) :
    EndBanks A.axis group pack singles (fun t => readings (mem t))
      (fun q => A.value q.1.val q.2) A.demand K s := by
  constructor
  · intro q side t
    have own : group (((View.single q side).row A.axis).1) = t := by
      cases side <;> rfl
    have ok := views t (.single q side) own
    change mem t ((A.atTeam pack singles t).singleAddr q) = wordBit w (A.value q.1.val q.2) at ok
    exact (congrArg Fin.val ok).trans (Nat.mod_eq_of_lt
      ((A.value q.1.val q.2).toNat_le.trans_lt (one_lt_pow₀ (by decide) hw.ne')))
  · intro p v side j t
    let vertex := if side then stop v else start v
    have own := congrArg group (View.vertex_row_owner (b := b) (h := h) A.axis p vertex)
    have read := views t (.vertex p vertex) own
    exact read.demand (v,side) rfl j

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingBanksFold.lean
section

/-! # Owned bank readback at the end of the complete native team-row traversal

For each physical view, the ordered-pair counter reaches its designated row once.
All later rows preserve the completed view, including another side of the same packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical HostAddress TeamRows VPVNP.BurstRAM RoutingISA Tally

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
  (A : Data n l.d blocks b h K s)

/-- Once the ordered-pair cursor has passed an owned view's row, its actual local
input is present. The per-row premise concerns only the genuine scatter's memory
image on its reserved addresses, permitting the vertex directory and tally writes. -/
theorem Data.fold_holds (owner : Fin l.d → ℕ) (step : Fin l.d → Fin l.d → ViewState w → ViewState w)
    (start : ViewState w) (sel cross : Fin l.d → Fin l.d → ℕ) (sep : A.Separate) (hw : 0 < w)
    (row : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step start q.val
      owner p.1 = l.teamID → ∀ a, A.BankWord a →
        (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a)
    (x : View n l.d blocks (h*b)) (owned : owner (x.row A.axis).1 = l.teamID)
    (k : ℕ) (past : (finProdFinEquiv (x.row A.axis)).val < k) (hk : k ≤ l.d*l.d) :
    A.Holds (fold l owner step start k).mem x := by
  let q := finProdFinEquiv (x.row A.axis)
  change q.val < k at past
  induction k with
  | zero => omega
  | succ k ih =>
    let pos : Fin (l.d*l.d) := ⟨k,hk⟩
    let p := finProdFinEquiv.symm pos
    have unfoldRow : fold l owner step start (k+1) =
        if owner p.1 = l.teamID then step p.1 p.2 (fold l owner step start k) else fold l owner step start k := by
      exact fold_succ l owner step start k hk
    rw [unfoldRow]
    by_cases here : q.val = k
    · have same : p = x.row A.axis := by
        have eq : pos = q := Fin.ext here.symm
        rw [show p = finProdFinEquiv.symm pos from rfl,eq,show q = finProdFinEquiv (x.row A.axis) from rfl,
          Equiv.symm_apply_apply]
      rw [same,ite_eq_left owned]
      have matchRow := row pos (by change owner p.1 = l.teamID; rw [same]; exact owned)
      change ∀ a, A.BankWord a → (step p.1 p.2 (fold l owner step start k)).mem a =
        A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) (fold l owner step start k).mem a at matchRow
      rw [same] at matchRow
      exact A.holds_of_words matchRow x (A.row_hits sep hw _ _ _ x)
    · have old := ih (by omega) (by omega)
      by_cases visit : owner p.1 = l.teamID
      · rw [ite_eq_left visit]
        exact A.holds_of_words (row pos visit) x (A.row_keeps sep hw p.1 p.2 _ _ _ x old)
      · rw [ite_eq_right visit]
        exact old

/-- The final memories of the native team folds supply both actual endpoint banks of
the padded host, uniformly across singleton bits and packet demand words. -/
theorem Data.fold_endBanks {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (step : Team → Fin l.d → Fin l.d → ViewState w → ViewState w)
    (start : Team → ViewState w) (sel cross : Team → Fin l.d → Fin l.d → ℕ) (hw : 0 < w)
    (sep : ∀ t, (A.atTeam pack singles t).Separate)
    (row : ∀ t (q : Fin (l.d*l.d)), let p := pairAt l.d q
      let z := fold {l with teamID := number t} (number ∘ group) (step t) (start t) q.val
      number (group p.1) = number t → ∀ a, (A.atTeam pack singles t).BankWord a →
        (step t p.1 p.2 z).mem a = (A.atTeam pack singles t).rowMem p.1 p.2 (sel t p.1 p.2) (cross t p.1 p.2) z.mem a) :
    EndBanks A.axis group pack singles
      (fun t => readings (fold {l with teamID := number t} (number ∘ group) (step t) (start t) (l.d*l.d)).mem)
      (fun q => A.value q.1.val q.2) A.demand K s := by
  apply A.endBanks_of_views hw
  intro t x owned
  exact (A.atTeam pack singles t).fold_holds (l := {l with teamID := number t}) (number ∘ group) (step t)
    (start t) (sel t) (cross t) (sep t) hw (row t) x (congrArg number owned) _ (finProdFinEquiv (x.row A.axis)).isLt le_rfl

/-- Fold the concrete strict and diagonal store images themselves. Each returned team
memory has all the physical singleton and packet endpoint words, independently of its
initial memory and the native source cursor positions. -/
theorem Data.scatter_endBanks {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (start : Team → ViewState w) (sel cross : Team → Fin l.d → Fin l.d → ℕ)
    (hw : 0 < w) (sep : ∀ t, (A.atTeam pack singles t).Separate) :
    let step t g f (z : ViewState w) := {z with mem := (A.atTeam pack singles t).rowMem g f (sel t g f) (cross t g f) z.mem}
    EndBanks A.axis group pack singles
      (fun t => readings (fold {l with teamID := number t} (number ∘ group) (step t) (start t) (l.d*l.d)).mem)
      (fun q => A.value q.1.val q.2) A.demand K s := by
  intro step
  exact A.fold_endBanks (l := l) group number pack singles step start sel cross hw sep (fun _ _ _ _ _ => rfl)

/-- The native ordered-row program has a complete positive trace, with its prescribed
private choices, whose output memory contains every owned physical input. The inventory,
role runs and row-word equality are needed only at the genuine reached prefix states. -/
theorem Data.scan_views (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (owner : Fin l.d → ℕ) (cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (r : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame)
    (inventory : ∀ q, let z := fold l owner step ⟨readings r 7,m⟩ q
      l.Fields (readings z.mem) ∧ ∀ g : Fin l.d, readings z.mem (l.ownerBase+g.val) = owner g)
    (role : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step ⟨readings r 7,m⟩ q.val
      let next := step p.1 p.2 z
      owner p.1 = l.teamID → ∀ u : Bank w, readings u 7 = z.out →
        TeamRowPrepare.ReadyRow l (readings z.mem) q.val (.ofWords u z.mem) →
        Owned.TraceRun pub mac (if p.1 = p.2 then diagonal else strict) u z.mem (bits q.val) (cost q.val)
          (fun t mt => readings t 7 = next.out ∧ mt = next.mem ∧ readings t 22 = q.val ∧ readings t 23 = l.d*l.d))
    (sel cross : Fin l.d → Fin l.d → ℕ) (sep : A.Separate) (hw : 0 < w)
    (row : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step ⟨readings r 7,m⟩ q.val
      owner p.1 = l.teamID → ∀ a, A.BankWord a →
        (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a) :
    Owned.TraceRun pub mac (scan strict diagonal) r m (choices l (wordOwner owner) bits)
      (ticks l (wordOwner owner) cost) (fun _ mt => ∀ x : View n l.d blocks (h*b),
        owner (x.row A.axis).1 = l.teamID → A.Holds mt x) := by
  apply (scan_fold pub mac strict diagonal l owner cost bits step r m fit hf inventory role).mono le_rfl
  intro _ _ post x own
  rw [post.2.1]
  exact A.fold_holds owner step _ sel cross sep hw row x own _ (finProdFinEquiv (x.row A.axis)).isLt le_rfl

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingBanksOutside.lean
section

/-! # Survival of the literal frame and metadata outside both scatter banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Scatter Physical Physical.Owned TeamRows RoutingISA VPVNP.BurstRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- A metadata address outside the complete singleton allocation and every packet bank. -/
def Data.Outside (a : ℕ) : Prop :=
  (a < A.singleBase ∨ A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ a) ∧
    ∀ p : Packet n d blocks, a < A.packetAddr p ∨ A.packetAddr p+bankWidth n b h K s ≤ a

/-- The actual stores of a strict or diagonal row preserve any original metadata word
outside both reservations. This covers the group owners, width and packet tables. -/
theorem Data.row_outside (g f : Fin d) (sel cross : ℕ) (m : Memory w) (a : ℕ) (away : A.Outside a) :
    A.rowMem g f sel cross m a = m a := by
  have single (u v : Fin d) (sc cc : ℕ) (input : Memory w) :
      ((A.single u v sc cc).before input (singlePairTrials n d)).2 a = input a :=
    (A.single u v sc cc).final_outside _ _ _ away.1
  have strict (pair : Symbols d) (high : Bool) : A.strictMem pair high sel cross m a = m a := by
    let D := A.packet pair high sel cross
    have packet := D.before_invariant m (fun z => z a = m a) rfl (fun p _ state hold =>
      (D.visit_outside p state a (away.2 p)).trans hold) (packetTrials n d blocks) le_rfl
    exact (single _ _ _ _ _).trans ((single _ _ _ _ _).trans packet)
  unfold Data.rowMem
  split
  · apply strict
  split
  · apply strict
  · apply single

/-- In the chronological team fold, each preserved metadata word equals its input value,
including on every skipped row and before the first owned row. -/
theorem Data.fold_outside {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)
    (owner : Fin l.d → ℕ) (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (sel cross : Fin l.d → Fin l.d → ℕ) (a : ℕ) (away : A.Outside a) (keep : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step start q.val
      owner p.1 = l.teamID → (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a) (k : ℕ) (hk : k ≤ l.d*l.d) :
    (fold l owner step start k).mem a = start.mem a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have old := ih (by omega)
    rw [fold_succ _ _ _ _ k hk]
    by_cases active : owner (pairAt l.d ⟨k,hk⟩).1 = l.teamID
    · rw [ite_eq_left active]; exact (keep ⟨k,hk⟩ active).trans ((A.row_outside _ _ _ _ _ _ away).trans old)
    · simpa only [ite_eq_right active] using old

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end
