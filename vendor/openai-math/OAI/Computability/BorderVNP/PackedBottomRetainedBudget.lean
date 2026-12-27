-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.SignedVerifier
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.CellSparseExteriorUnique
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.PackedFieldBoundSites
import OAI.Computability.BorderVNP.CoverLorentzFrames
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.PackedSewnTileImage
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
import OAI.Computability.BorderVNP.PackedBottomScalarWiring
import OAI.Computability.BorderVNP.PackedBottomGridBank
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

-- OAI/Computability/BorderVNP/TransmissionEarlyWorkspace.lean
section

/-! # The actual demand directory before the geometry output and cell-placement tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing.Directory
open GeometryAdviceRate (packetWords)

/-- A private site contributes two slice records. The initial site block width `g`
satisfies `r*t₀ ≤ V*g` since the initial slot sequence contains the literal field of
every processor. This bounds all live slices by their actual site count. -/
theorem demand_reserve_le {D : Packing.Directory.Layout} {packs V r : ℕ}
    (procs : D.processors = r) (count : D.entries = packs*V)
    (fields : D.fields = 2) (block : 0 < D.block) (slots : r*D.literal ≤ V*D.block) :
    7*D.candidates ≤ 14*(packs*V+D.teams*(V+2*r)) := by
  have h : r*(D.literal/D.block) ≤ V := by
    apply Nat.le_of_mul_le_mul_right (c := D.block) _ block
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans slots
  calc
    _ = 14*(packs*V+D.teams*(r*(D.literal/D.block)+2*r)) := by
      rw [Layout.candidates,procs,count,fields]; ring
    _ ≤ _ := by gcongr

/-- The initial site count and the pack growth from (7.1) give sublinear space per
processor for all seven words of every unfiltered demand candidate. -/
theorem eventually_raw_demand {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 ≤ τ)
    {K : ℕ} (hK : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) (A : ℝ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V : ℕ) (D : Packing.Directory.Layout),
      D.teams = teams α τ K n → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      0 < D.block → r*D.literal ≤ V*D.block → (V:ℝ) ≤ A*r*(n:ℝ)^(9/10:ℝ) →
      factor*(7*D.candidates) ≤ r*n := by
  have gap := eventually_rpow_gap (by linarith : 2*α+(9/10:ℝ) < 1) ((factor:ℝ)*14*(2*(abs A)+2))
  filter_upwards [gap,eventually_ge_atTop 1] with n large hn
  intro r V D ts ps cnt fs bk slots cap
  let low : ℝ := (n:ℝ)^(9/10:ℝ)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  have one : 1 ≤ low := Real.one_le_rpow hn' (by norm_num)
  have small : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have room : (D.teams:ℝ) ≤ (n:ℝ)^(2*α) := ts ▸ teams_le hK hn ht growth
  have packs : K^epochs τ n ≤ D.teams := ts ▸ Nat.le_mul_of_pos_left _ small
  have copies : (↑(K^epochs τ n):ℝ) ≤ (n:ℝ)^(2*α) := (show (↑(K^epochs τ n):ℝ) ≤ D.teams by exact_mod_cast packs).trans room
  have hv : (V:ℝ) ≤ (abs A)*r*low := cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg r)) (by positivity : 0 ≤ (n:ℝ)^(9/10:ℝ)))
  have vr : (V:ℝ)+2*r ≤ ((abs A)+2)*r*low := by
    calc
      _ ≤ (abs A)*r*low+2*r*low := add_le_add hv (le_mul_of_one_le_right (by positivity) one)
      _ = _ := by ring
  have raw := demand_reserve_le ps cnt fs bk slots
  have hraw : (7*D.candidates : ℝ) ≤ 14*((K^epochs τ n:ℕ)*(V:ℝ)+D.teams*(V+2*(r:ℝ))) := by exact_mod_cast raw
  rw [Real.rpow_one] at large
  have target : (factor:ℝ)*(7*D.candidates) ≤ (r:ℝ)*n := by
    calc
      _ ≤ (factor:ℝ)*(14*((K^epochs τ n:ℕ)*(V:ℝ)+D.teams*(V+2*(r:ℝ)))) := mul_le_mul_of_nonneg_left hraw (Nat.cast_nonneg factor)
      _ ≤ (factor:ℝ)*(14*((n:ℝ)^(2*α)*((abs A)*r*low)+(n:ℝ)^(2*α)*(((abs A)+2)*r*low))) := by gcongr
      _ = (r:ℝ)*(((factor:ℝ)*14*(2*(abs A)+2))*(n:ℝ)^(2*α+(9/10:ℝ))) := by
        dsimp only [low]; rw [Real.rpow_add hnpos]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left large (Nat.cast_nonneg r)
  exact_mod_cast target

/-- The end of the real packed-word geometry allocation consumes at most six times
its serialized bit count after the unfiltered demand reserve. -/
theorem geometry_stop_le (base rows u k o b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    GeometryAdvice.Allocation.stop (base+7*rows) u k o b w ≤
      base+7*rows+6*(packetWords k u o b*w) := by
  have ho : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have n : 8+4*k+2*u+o*(b+1) ≤ 2*packetWords k u o b := by
    rw [Nat.mul_add,Nat.mul_one]; unfold packetWords; omega
  apply (GeometryAdvice.Allocation.stop_le ..).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (2*packetWords k u o b)*(3*w) := by gcongr; omega
    _ = _ := by ring

/-- With the directory at the first free address and geometry placed immediately
after its maximum capacity, their combined end and all intervening writes fit below
the machine word modulus. The remaining interval beyond this end can be made any
fixed fraction of the reserved `r*n` words. -/
theorem eventually_geometry_stop {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 ≤ τ)
    {K : ℕ} (hK : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) (A : ℝ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V base u k o b w : ℕ) (D : Packing.Directory.Layout),
      D.teams = teams α τ K n → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      0 < D.block → r*D.literal ≤ V*D.block → (V:ℝ) ≤ A*r*(n:ℝ)^(9/10:ℝ) →
      1 ≤ b → 1 ≤ w → packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let stop := GeometryAdvice.Allocation.stop (base+7*D.candidates) u k o b w
      factor*(stop-base) ≤ r*n ∧ (0 < factor → base+r*n < 2^w → stop < 2^w) := by
  have geom := eventually_rpow_gap (by norm_num : (95/100:ℝ) < 1) ((factor:ℝ)*12)
  filter_upwards [eventually_raw_demand ha ha' ht hK growth A (2*factor),geom] with n raw room
  intro r V base u k o b w D ts ps cnt fs bk lit cap hb hw serialized stop
  have rc := raw r V D ts ps cnt fs bk lit cap
  rw [Real.rpow_one] at room
  have half : 12*factor*width n (95/100:ℝ) ≤ n := by
    have round : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(95/100:ℝ) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Nat.mul_comm 12 factor]
    exact_mod_cast (mul_le_mul_of_nonneg_left round (show 0 ≤ (factor:ℝ)*12 by positivity)).trans room
  have gc : 2*factor*(6*(packetWords k u o b*w)) ≤ r*n := by
    calc
      _ ≤ 2*factor*(6*(r*width n (95/100:ℝ))) := by gcongr
      _ = r*(12*factor*width n (95/100:ℝ)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ half
  have endRoom := geometry_stop_le base D.candidates u k o b w hb hw
  change stop ≤ base+7*D.candidates+6*(packetWords k u o b*w) at endRoom
  have scale : 2*factor*(stop-base) ≤ 2*(r*n) := by
    calc
      _ ≤ 2*factor*(7*D.candidates+6*(packetWords k u o b*w)) := by gcongr; omega
      _ = 2*factor*(7*D.candidates)+2*factor*(6*(packetWords k u o b*w)) := Nat.mul_add ..
      _ ≤ _ := by omega
  have bound : factor*(stop-base) ≤ r*n := by rw [Nat.mul_assoc] at scale; omega
  exact ⟨bound,fun pos fit => by have h := (Nat.le_mul_of_pos_left (stop-base) pos).trans bound; omega⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionCoverWorkspace.lean
section

/-! # Demand and geometry scratch for the actual rounded initial product cover -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing
open GeometryAdviceRate (packetWords)

/-- The unfiltered demand rows are placed at the true startup end. The subsequent
geometry packet and its outputs therefore stay addressable at the actual initial
cover depth and ceiling block width. The estimate uses the full count of occupied
processor slots, including at least all literal slots. -/
theorem eventually_cover_workspace (I : Type) [Fintype I] [Nonempty I]
    {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100)
    {K : ℕ} (hK : 1 ≤ K) (fan : τ*Real.logb 2 K ≤ α) (factor : ℕ) (positive : 0 < factor) :
    ∀ᶠ n : ℕ in atTop, ∀ (r header copied w slots u k o b : ℕ) (D : Directory.Layout),
      0 < r → 0 < slots → r*literal α n ≤ slots → slots ≤ r*n →
      let N := teams α τ K n
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let arena : StartupArena := ⟨N,r,literal α n,link (τ/5) N n,header,copied⟩
      D.teams = N → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      D.block = blockWidth slots V → D.literal = literal α n →
      header ≤ r*arena.link → copied ≤ r*block (τ/5) n → logWidth r n ≤ w → 1 ≤ b → 1 ≤ w →
      packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let fresh := arena.next+7*D.candidates
      let stop := GeometryAdvice.Allocation.stop fresh u k o b w
      arena.frame+112 ≤ arena.next ∧ arena.next+7*D.candidates = fresh ∧
      factor*(stop-arena.next) ≤ r*n ∧ stop < 2^w := by
  have cover := eventually_rpow_gap (by norm_num : (0:ℝ) < 9/10) (CoverScale.sites I 1)
  have stages := eventually_geometry_stop ha ha' ht.le hK fan 1 factor
  have blocks := Diagonal.ExternalSew.eventually_block_fields I ha ha' ht.le hts hK fan
  have arenas := StartupArena.eventually_fits (by linarith : 0<τ/5) (by linarith : τ/5≤α)
  filter_upwards [cover,stages,blocks,arenas,eventually_many_teams ha τ hK 3] with n cn ns nb na three
  intro r header copied w slots u k o b D hr hs enough short N V arena team procs entries fields width lit
    hdr packet wide hb hw data fresh stop
  have ci : (CoverScale.sites I 1 : ℝ) ≤ (r:ℝ)*(n:ℝ)^(9/10:ℝ) := by
    rw [Real.rpow_zero,mul_one] at cn
    exact cn.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr))
  have cap := (CoverScale.initial_sites I ci).2
  obtain ⟨gpos,blockFits,_,_⟩ := nb r hr slots hs short
  have a := na r N header copied w hr three hdr packet wide
  have cost := ns r V arena.next u k o b w D team procs entries fields (width ▸ gpos)
    (lit ▸ (enough.trans (width ▸ blockFits))) (by simpa only [one_mul] using cap) hb hw data
  refine ⟨?_,rfl,cost.1,cost.2 positive a.2⟩
  dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingWorkspace.lean
section

/-! # Placement workspace for the actual selected geometry output

The one-field and two-field instances reserve the true candidate count before
the selected circuit's scratch. Both placement-table bases and all thirty-seven
indirect controls lie within that allocation. The site block width is the
ceiling obtained from the actual number of occupied verifier slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing RoutingOutputs
open GeometryAdviceRate (packetWords)

/-- Uniform room for the real directory and geometry, including a verifier
whose occupied slots use just one live field. -/
theorem eventually_cover_workspace_fields (I : Type) [Fintype I] [Nonempty I]
    {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100)
    {K : ℕ} (hK : 1 ≤ K) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r header copied w slots u k o b : ℕ) (D : Directory.Layout),
      0 < r → 0 < slots → r*literal α n ≤ slots → slots ≤ r*n →
      let N := teams α τ K n
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let arena : StartupArena := ⟨N,r,literal α n,link (τ/5) N n,header,copied⟩
      D.teams = N → D.processors = r → D.entries = K^epochs τ n*V → D.fields ≤ 2 →
      D.block = blockWidth slots V → D.literal = literal α n →
      header ≤ r*arena.link → copied ≤ r*block (τ/5) n → logWidth r n ≤ w → 1 ≤ b → 1 ≤ w →
      packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let fresh := arena.next+7*D.candidates
      let stop := GeometryAdvice.Allocation.stop fresh u k o b w
      arena.frame+112 ≤ arena.next ∧ stop ≤ 2*r*n ∧ stop < 2^w := by
  have base := eventually_cover_workspace I ha ha' ht hts hK fan 1 (by decide)
  have arenas := StartupArena.eventually_fits (by linarith : 0<τ/5) (by linarith : τ/5≤α)
  filter_upwards [base,arenas,eventually_many_teams ha τ hK 3] with n cut asize three
  intro r header copied w slots u k o b D hr hs litSlots slotCap N V arena nt nr ne nf nb nl hH hC hw hb hw' cap fresh stop
  let two := { D with fields := 2 }
  have x := cut r header copied w slots u k o b two hr hs litSlots slotCap nt nr ne rfl nb nl hH hC hw hb hw' cap
  let top := GeometryAdvice.Allocation.stop (arena.next+7*two.candidates) u k o b w
  change arena.frame+112 ≤ arena.next ∧ _ ∧ 1*(top-arena.next) ≤ r*n ∧ top < 2^w at x
  have counts : D.candidates ≤ two.candidates := by
    change 2*D.entries+D.teams*D.processors*D.fields*(D.literal/D.block+2) ≤
      2*D.entries+D.teams*D.processors*2*(D.literal/D.block+2)
    gcongr
  have le : stop ≤ top := by
    dsimp only [stop,top,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense,
      GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp,fresh]
    omega
  have arenaRoom := (asize r N header copied w hr three hH hC hw).1
  change arena.next < r*n at arenaRoom
  have diff := x.2.2.1
  rw [one_mul] at diff
  exact ⟨x.1,by rw [Nat.mul_assoc]; omega,le.trans_lt x.2.2.2⟩

/-- Concrete placement room obtained from the real evaluator's output count
and the end of its allocated scratch, on each selected network. -/
theorem output_directory_room {n r W base u k o b gap m C slots : ℕ} {α ξ : ℝ}
    (D : Directory.Layout) (hn : 1 ≤ n) (hr : 1 ≤ r) (ha : 0 ≤ α) (hx : 0 ≤ ξ)
    (teams : D.teams ≤ n) (procs : D.processors = r) (fields : D.fields ≤ 2)
    (lit : D.literal = literal α n) (linkEq : D.link = link ξ D.teams n)
    (sites : r ≤ D.sites) (cover : D.sites ≤ r*n) (block : D.block = blockWidth slots D.sites)
    (pos : 0 < slots) (supply : r*D.literal ≤ slots) (slotCap : slots ≤ r*n)
    (desc : D.description ≤ D.literal/2) (entries : D.entries ≤ D.teams*D.sites)
    (tails : D.entries*D.description ≤ D.teams*r*(D.literal/2))
    (extra : gap ≤ n^2) (wide : 16*(logWidth r n+2) ≤ W) :
    let a := D.teams*D.sites
    let fresh := base+7*D.candidates
    let origin := GeometryAdvice.Allocation.dest fresh u k o b
    let stop := GeometryAdvice.Allocation.stop fresh u k o b W
    let p := bases origin m C D.entries
    m*3+RoutingOutputs.count m C D.entries a+((C+(D.entries+C))+37) ≤ o →
    stop ≤ 2*r*n → stop < 2^W →
    base+7*D.candidates ≤ origin ∧ controlsBase origin m C D.entries a+36 < 2^W ∧
      width n (1/5)+gap+D.entries*D.description ≤ 3*(r*n)^2 ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound D p.privatePairs p.livePairs (3*(r*n)^2)) < 2^W := by
  intro a fresh origin stop p out small room
  have whole : controlsBase origin m C D.entries a+37 ≤ stop := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at out ⊢
    change _ ≤ origin+o+GeometryOutput.packetCount u k o b*W+GeometryOutput.packetCount u k o b
    omega
  have indices : p.privatePairs ≤ 2*r*n ∧ p.livePairs ≤ 2*r*n := by
    dsimp only [controlsBase,p,bases] at whole ⊢
    omega
  exact ⟨by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp,fresh]; omega,
    by omega,Directory.ISA.directory_slot_word_room D hn hr ha hx teams procs fields lit linkEq sites cover block
      pos supply slotCap desc entries tails indices extra wide⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCubeSelectedWorkspace.lean
section

/-! # The selected native cube allocation on the real rounded terminal arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open GeometryAdvice

/-- The demand stream is reserved before the geometry packet. Its candidate
count therefore fits the already checked geometry end, including empty rows. -/
theorem candidates_le_geometry_stop (dir : Packing.Directory.Layout) (next profile gates outputs width w : ℕ) :
    dir.candidates ≤ Allocation.stop (next+7*dir.candidates) profile gates outputs width w := by
  dsimp only [Allocation.stop,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp]
  omega

/-- Primitive arrays of the concrete arena. The native router has one possible
row per candidate and one per strict symbol pair. The cell stride covers all
supplied bits, the report interval and the opaque descriptions. -/
def selectedSizes (base symbols traffic cells cables candidates teams r n profile : ℕ) : Sizes :=
  ⟨base,symbols,traffic,cells,cables,candidates+symbols.choose 2,teams,3*(r*n)^2+1,profile⟩

theorem selectedSizes_bound {base symbols traffic cells cables candidates teams r n profile : ℕ}
    (hr : 1 ≤ r) (baseFit : base ≤ 2*r*n) (sy : symbols ≤ n) (volume : traffic ≤ (r*n+1)^2)
    (cs : cells ≤ r*n) (es : cables ≤ r*n) (cand : candidates ≤ base) (team : teams ≤ n) :
    (selectedSizes base symbols traffic cells cables candidates teams r n profile).Le (4*(r*n+1)^2) := by
  have rn : n ≤ r*n := Nat.le_mul_of_pos_left _ hr
  have sq : r*n ≤ (r*n+1)^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have pair : symbols.choose 2 ≤ (r*n+1)^2 := by
    rw [Nat.choose_two_right,pow_two]
    apply (Nat.div_le_self _ _).trans
    exact Nat.mul_le_mul ((sy.trans rn).trans (Nat.le_succ _)) ((Nat.sub_le symbols 1).trans ((sy.trans rn).trans (Nat.le_succ _)))
  have stride : (r*n)^2 ≤ (r*n+1)^2 := Nat.pow_le_pow_left (Nat.le_succ (r*n)) 2
  have pos : 1 ≤ (r*n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  dsimp only [selectedSizes,Sizes.Le]
  rw [Nat.mul_assoc] at baseFit
  omega

end RoutingISA.CubeArena

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

set_option maxRecDepth 4000 in
/-- On the actual terminal cell and cable counts, one address word accommodates
the entire selected arena. The only placement input is the end of the concrete
geometry workspace, bounded by the selected cover workspace theorem. The row
extent covers the true compact directory for every placement. -/
theorem JointSchedule.eventually_selected_cube_workspace {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        base ≤ 2*r*n →
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        0 < arena.header.d ∧ 0 < arena.header.blocks ∧ 1000000 < 2^w ∧ 1000000*X < 2^w ∧
          arena.stop < 2^w ∧ ∀ pp lp, (dir.directory pp lp).length+symbols.choose 2 ≤ arena.maxRows := by
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,
    eventually_selected_word cube.pred cube.b cube.h cube.copies cube.width 4 2 E,eventually_ge_atTop 1]
    with n scalars geometry selected hn
  intro r R w X symbols start V T cells cables dir next profile gates outputs width base baseFit sizes arena
  have hr := stretch_one b.ρ n
  have bounds := geometry r hr
  have small := bounds.2.2.1
  have teams := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [← teams] at small
  change routingRows (boundary S start T) cells ((S.fanIn^S.rounds)^T*V) (R*V) ≤ r*n at small
  unfold routingRows CellAddressCircuit.count at small
  have cellFit : cells ≤ r*n := by omega
  have cableFit : cables ≤ r*n := by dsimp only [cables]; omega
  have tuple : sizes.Le (4*(r*n+1)^2) :=
    selectedSizes_bound hr baseFit scalars.2.1 scalars.2.2.2.2.1 cellFit cableFit
      (candidates_le_geometry_stop dir next profile gates outputs width w) scalars.2.2.1
  refine ⟨scalars.1,scalars.2.2.2.2.2.1,scalars.2.2.2.2.2.2.1,scalars.2.2.2.2.2.2.2,
    ?_,fun pp lp => Nat.add_le_add_right (dir.directory_length_le pp lp) _⟩
  exact selected r sizes hr tuple

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCubeHistogramRoom.lean
section

/-! # Word room for every candidate histogram on the selected geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

set_option maxRecDepth 4000 in
/-- Uniform accumulator room for all raw in-range declarations, including candidates that the
capacity or subsequent row checks reject. The independent data budget is the three live source
fields of the literal directory. -/
theorem JointSchedule.eventually_selected_histogram_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        base ≤ 2*r*n →
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        1000000*(arena.stop+3*R*(r*n))+2*arena.stop < 2^w := by
  obtain ⟨e,fit⟩ := uniform_exponent cube.pred cube.b cube.h cube.copies cube.width
  let degree := max (2*e) 2
  let factor := 1000002*6^e+3000000
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,
    b.eventually_word_capacity factor degree,eventually_ge_atTop 1] with n scalars geometry words hn
  intro r R w X symbols start V T cells cables dir next profile gates outputs width base baseFit sizes arena
  have hr := stretch_one b.ρ n
  have bounds := geometry r hr
  have small := bounds.2.2.1
  have teams := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [← teams] at small
  change routingRows (boundary S start T) cells ((S.fanIn^S.rounds)^T*V) (R*V) ≤ r*n at small
  unfold routingRows CellAddressCircuit.count at small
  have cellFit : cells ≤ r*n := by omega
  have cableFit : cables ≤ r*n := by dsimp only [cables]; omega
  have tuple : sizes.Le (4*(r*n+1)^2) :=
    selectedSizes_bound hr baseFit scalars.2.1 scalars.2.2.2.2.1 cellFit cableFit
      (candidates_le_geometry_stop dir next profile gates outputs width w) scalars.2.2.1
  let z := r*n+1
  have zz : 1 ≤ z^2 := Nat.one_le_pow _ _ (by omega)
  have six : 4*z^2+2 ≤ 6*z^2 := by omega
  have ar : arena.stop ≤ 6^e*z^(2*e) := by
    have p := (fit _ sizes tuple).trans (Nat.pow_le_pow_left six e)
    simpa only [mul_pow,← pow_mul] using p
  have roomE : z^(2*e) ≤ z^degree := Nat.pow_le_pow_right (by dsimp only [z]; omega) (le_max_left ..)
  have roomD : z^2 ≤ z^degree := Nat.pow_le_pow_right (by dsimp only [z]; omega) (le_max_right ..)
  have rb : R ≤ z := (scalars.2.2.1).trans ((Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _))
  have product : R*(r*n) ≤ z^2 := by rw [pow_two]; exact Nat.mul_le_mul rb (Nat.le_succ _)
  have stop := ar.trans (Nat.mul_le_mul_left _ roomE)
  have data := product.trans roomD
  apply lt_of_le_of_lt _ words.2.2.1
  dsimp only [factor]
  rw [Nat.add_mul]
  calc
    _ = 1000002*arena.stop+3000000*(R*(r*n)) := by ring
    _ ≤ 1000002*(6^e*z^degree)+3000000*z^degree := Nat.add_le_add (Nat.mul_le_mul_left _ stop) (Nat.mul_le_mul_left _ data)
    _ = _ := by ring

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPhysicalRoomSeed.lean
section

/-! # Concrete original-site roster and one-copy sidecar capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube
open private log_width from OAI.Computability.BorderVNP.CoverLorentzFrames

private theorem header_word_polynomial {n r : ℕ} (hn : 1≤n) (hr : 1≤r) :
    2^(60*logWidth r n) ≤ (4*(r*n+1))^60 := by
  have pos : 1 < 2*n*r := by
    have h := Nat.mul_le_mul_right (2*n) hr
    rw [one_mul,Nat.mul_comm r (2*n)] at h; omega
  have before := Nat.pow_pred_clog_lt_self (b:=2) (by decide) pos
  have power : 2^Nat.clog 2 (2*n*r) ≤ 4*(r*n+1) := by
    have step : Nat.clog 2 (2*n*r) = Nat.clog 2 (2*n*r)-1+1 := by
      have := Nat.clog_pos (by decide : 1<2) pos; omega
    conv_lhs => rw [step,pow_succ]
    have adjusted : (2:ℕ)^(Nat.clog 2 (2*n*r)-1)<2*n*r := before
    have right : 2*n*r = 2*(r*n) := by ring
    have raw := Nat.mul_le_mul_right 2 adjusted.le
    omega
  rw [log_width,Nat.mul_comm 60,pow_mul]
  exact Nat.pow_le_pow_left power _

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- The public seed's actually installed channel width has a polynomial
ceiling before any private routing choices are made. -/
theorem channel_room_of_seed {a : ℕ} (scales : EpochScales S a extra) {n r header : ℕ}
    (hn : 1≤n) (hr : 1≤r) (seed : Nonempty (SeedPlan S n r (CoverScale.initialDepth (Epoch.Cube D) r n-1)
      (epochs scales.τ n) (TeamScales.width n scales.α) header Q)) :
    DeckGrid.seedChannelWidth n r (Fintype.card (Epoch.Cube D))
        (CoverScale.initialDepth (Epoch.Cube D) r n-1) ≤ (4*(r*n+1))^60 := by
  obtain ⟨plan⟩ := seed
  have copies : 1≤width n scales.α := by
    have real : 1≤(n:ℝ) := by exact_mod_cast hn
    exact Nat.le_floor (by simpa using Real.one_le_rpow real (by exact_mod_cast scales.alpha_pos.le))
  have size := plan.small
  have channel := (Nat.le_mul_of_pos_left _ copies).trans size.le
  exact channel.trans (header_word_polynomial hn hr)

/-- The actual nonempty seed plan supplies the one-copy mark ceiling. This
polynomial estimate uses only its already fitted physical channel and holds
for every original-tile placement and every accepted history. -/
theorem mark_room_of_seed {a : ℕ} (scales : EpochScales S a extra) {n r header : ℕ}
    (hn : 1≤n) (hr : 1≤r) (seed : Nonempty (SeedPlan S n r (CoverScale.initialDepth (Epoch.Cube D) r n-1)
      (epochs scales.τ n) (TeamScales.width n scales.α) header Q)) :
    DeckGrid.seedSiteCapacity n r (Fintype.card (Epoch.Cube D))
        (CoverScale.initialDepth (Epoch.Cube D) r n-1) ≤ 2*(4*(r*n+1))^60 :=
  (DeckGrid.seed_capacity_le n r _ _).2.trans (Nat.mul_le_mul_left 2 (channel_room_of_seed scales hn hr seed))

/-- Primitive bounds for the exact selected cube and the global number of
retained original bundle rows. The geometry end is the real allocated end of
the decoder preceding the cube. -/
theorem JointSchedule.eventually_signed_source_sizes {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width W
        base ≤ 2*r*n →
        (selectedSizes base symbols X cells cables dir.candidates R r n profile).Le (4*(r*n+1)^2) ∧
          (epochCopies S)^T*V ≤ r*n+1 := by
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,eventually_ge_atTop 1]
    with n primitive geometry hn
  intro r R W X symbols start V T cells cables dir next profile gates outputs width base baseFit
  have hr := stretch_one b.ρ n
  have bounds := (geometry r hr).2.2.1
  have teams := (b.sizes hn).1
  change R=TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [←teams] at bounds
  change routingRows (boundary S start T) cells ((epochCopies S)^T*V) (R*V)≤r*n at bounds
  unfold routingRows CellAddressCircuit.count at bounds
  refine ⟨selectedSizes_bound hr baseFit primitive.2.1 primitive.2.2.2.2.1 (by omega)
    (by dsimp only [cables]; omega) (candidates_le_geometry_stop dir next profile gates outputs width W) primitive.2.2.1,by omega⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSewnHistory.lean
section

/-! # Sewn geometry arrays on the native accepted histogram

The row-major count broadcast, the current routed network and the native
array outputs all refer to one history. The edge rows include the stable
four-slot exterior intervals as well as the old compressed cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TerminalCells Inherited.WorkWords
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {tiles pw start T w C b : ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {iw : ℕ → ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start}
variable (M : Machine deep (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w)
    (bits:=fun _ : Fin tiles => pw) budget) V iw)
    (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w)
      (bits:=fun _ : Fin tiles => pw) budget) 0)
    {X : Type} [Fintype X] (bottom : VerifierNetwork.Frame X (Boundary.Pins S start shape w 0))
    (x : X → Bool) (base : bottom.eval x = leaf.val.words)
    {active reserve J o native : ℕ}
local notation "guessType" => Slot (fan S) (Guess S start iw) T
local notation "tree" => repeatLeaf (fan S) bottom T
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "Γ" => (X ⊕ Fin reserve) ⊕ Boundary.Pins S start shape w T
local notation "Z" => TerminalCells.Wires (allowedMoves (Cube D) S.budget) (Fintype.card (Cube D))
    (depth S start T) (Shape.sites (shape T)) (Shape.edges (shape T)) w b

include base in
/-- Exact correspondence of the mathematical sewn network with the physical
cable, delivery placement and cell-offset words at the end of the signed
processor's geometry phase. Its raw profile is the one read from the
reserved broadcast, including the canonical tail checked by the interpreter. -/
theorem checked_sewn_image (number : (Cube D → Deck (depth S start T+1)) ≃ Fin C)
    (vf : (shape T).sites ≤ 2^w) (cf : C ≤ 2^b) (width : pw < 2^w) (hb : b ≤ w) (hw : w ≤ native)
    (ord : guessType ≃ Fin active) (fit : active ≤ reserve) (word : Fin reserve → Bool)
    (offs : Fin ((fan S)^T) → ℕ) (aux : VerifierNetwork.Frame Γ (Fin (shape T).sites × Fin w))
    (q : (M.system.histories T le_rfl leaves).Index)
    (selected : readProfile ord fit word = encode M.codec T le_rfl leaves q)
    (p : Params) (hp : p.Valid) (gWidth : p.g < 2^w)
    {P : Type} (lane : P ↪ Σ _ : Fin ((fan S)^T) × Fin tiles, Fin pw)
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (name : ℕ → ℕ → ℕ) (original : Fin J → Fin (shape T).sites)
    (rest : VerifierNetwork.Frame (Z ⊕ Bool) (Outputs o w))
    {pub : Arg → Word native} {mac : TeamOpcode.Macros native 8} {bank after : Bank native} {mem result : Memory native}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event native)} :
    let s := (state (S:=M.system) T le_rfl leaves q).val
    let N := (flattenPack T s.pack).layout
    let raw := Sum.elim x word
    let g := readProfile ord fit word
    let y := Sum.elim raw (output M.steps T le_rfl tree x g)
    let F := TerminalCells.fields (Move:=allowedMoves (Cube D) S.budget) (q:=Fintype.card (Cube D))
      (d:=depth S start T) (E:=(shape T).edges) vf cf (groupRow (tiles:=tiles) offs) (fun _ => pw)
    let source := boundFrame (factorEnum D) number cf (VerifierNetwork.Frame.initial Sum.inr) aux
    let B := FieldExport.fields F p name
    let newSource := withSewnFields source
    let emit := terminalEmitter B hb original id rest newSource
    let hist := compile M.steps T le_rfl tree
    (∀ z : Fin ((fan S)^T) × Fin tiles, offs z.1+z.2.val = (s.rows.site (N.attach z)).val) →
    ∀ (size : N.Site → ℕ), Covers s.rows.site size aux y →
    ∀ h : BlockHosts (FineView.layout N lane) phys p.g,
    (∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (s.rows.site (h.host (u,i)))).val) →
    GeometryReturn pub mac bank mem fresh dest clock (emittedWords hist ord fit emit x word) es after result →
      Packing.CellAddressPhysical.Represents (finalLayout p h)
        (fun v => number (reduceMove (depth S start T) (s.route.origin v))) size
        s.rows.site (mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding B (newSource.eval y) ∧
      RoutingISA.Runs pub mac GeometryAdvice.reconstruct bank mem es after result ∧ traceCost es ≤ clock ∧
      RoutingOutputs.Image B original id (newSource.eval y) dest (readings result) ∧
      (∀ i : Fin o, result (dest+((shape T).edges+p.slots)*3+
        RoutingOutputs.count ((shape T).edges+p.slots) C J ((p.R+1)*p.sites)+i.val) =
        DiagonalResidueRAM.word native (ParseBatchSort.value fun j => rest.eval (newSource.eval y) (.inl (i,j)))) ∧
      ∀ a < fresh, result a = mem a := by
  intro s N raw g y F source B newSource emit hist originalNames size covered hosts hostNames run
  have checked := checked_fields M leaf bottom x base number vf cf width offs raw aux q g selected originalNames size covered
  have sewn := frame_represents p hp N lane hosts _ size s.rows.site s.rows.edge finProdFinEquiv.toEmbedding
    F source y checked.2 name hostNames gWidth
  exact ⟨sewn,GeometryReturn.routing_image hist ord fit B hb hw original id rest newSource x word run⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridSeedNativeNames.lean
section

/-! # The real prewired seed's named bits in the native report bank

The immutable body and positions come from the routed witness. Each emitted
row reads its own selected wire on the chosen hidden assignment. The report
function that makes the seed tensor survive is therefore the same function
read by the private checker at the real cell's use cursor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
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
/-- Equality on the real deck cells used in the hidden grid assignment. -/
noncomputable local instance nativeNamesDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "S₀" => seedSiteCapacity n r q depth
local notation "orig₀" => 3*S₀+incoming (W.seedGrouped position) c
local notation "rows₀" => W.nativeFactors position code siteID edgeID portID c
local notation "body₀" => W.seedStored position code siteID edgeID portID channelID groupID c
local notation "rules₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)

/-- The scanner's six public fields for this real initial grid box. -/
noncomputable def seedUseHeader (slot base copies : ℕ) : BundleHeader :=
  ⟨slot,copies,base,bottomStride orig₀ S₀,S₀,orig₀⟩

variable (slot base copies : ℕ)
local notation "h₀" => W.seedUseHeader position c slot base copies

/-- The typed bundle whose body and source positions are precisely the
complete one-copy packet transmitted for the original routed witness. -/
noncomputable abbrev seedUseBundle (bank : ℕ → Bool) : ReportBundle :=
  physicalBundle h₀ body₀ rows₀ bank

local notation "b₀" => W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies

/-- Typed native use count of this witness equals the actual sidecar count
times the true local bundle multiplicity. -/
theorem seedUseBundle_count (bank : ℕ → Bool) :
    (b₀ bank).useCount = count rows₀*copies := by
  change (positions orig₀ rows₀).length*copies = _
  rw [positions_length]

private theorem unique_report :
    ∀ u v p, ruleTag ((rules₀) u) = some p → ruleTag ((rules₀) v) = some p → u = v := by
  intro u v p hu hv
  obtain ⟨j,hj,hpj⟩ := (W.routed_ruleTag_iff position (sidecarReport code) u p).mp hu
  obtain ⟨k,hk,hpk⟩ := (W.routed_ruleTag_iff position (sidecarReport code) v p).mp hv
  have hjk := sidecarReport_injective code (hpj.trans hpk.symm)
  exact hj.symm.trans ((congrArg (W.routedPowerSite position) hjk).trans hk)

set_option maxHeartbeats 1000000 in
/-- A true typed operand reads the actual selected fine wire of the uniquely
decoded parameter and exponent, even if that bit is false. -/
theorem seedUseBundle_at (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (r : Fin (W.seedPositions position code siteID edgeID portID c).length)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    (b₀ bank).uses (finProdFinEquiv (r,i)) = trueReports rules₀ (cell position W.route) position z
      pack₀ c a x (sidecarReport code (W.sidecarEquiv position code siteID edgeID portID c orig₀ r).val) := by
  let rank : Fin (sidecar orig₀ rows₀).length := ⟨r.val,by simpa [seedPositions,sidecarPositions,positions] using r.isLt⟩
  have read := physicalBundle_trueReport rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i rank a x aligned
  apply read.trans
  exact congrArg _ (W.sidecar_tag_at position code siteID edgeID portID c orig₀ rank)

set_option maxHeartbeats 1000000 in
/-- The emitted native tally operand increments precisely its decoded parameter
by the correct exponent-place value on selection, and by zero otherwise. -/
theorem seedUseBundle_operand_pair (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (r : Fin (W.seedPositions position code siteID edgeID portID c).length) (cursor : ReportCursor) (external : ℕ)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    let j := (W.sidecarEquiv position code siteID edgeID portID c orig₀ r).val
    ((b₀ bank).operand cursor external (finProdFinEquiv (r,i))).pair =
      (code j.1, if trueReports rules₀ (cell position W.route) position z pack₀ c a x (sidecarReport code j)
        then 2^j.2.val else 0) := by
  intro j
  have fields := W.sidecarEquiv_fields position code siteID edgeID portID c orig₀ r
  have source := physicalBundle_source h₀ body₀ rows₀ bank r i
  have hp : ((b₀ bank).source (finProdFinEquiv (r,i))).parameter = code j.1 :=
    (congrArg TallySidecar.Position.parameter source).trans fields.1
  have he : ((b₀ bank).source (finProdFinEquiv (r,i))).place = j.2.val :=
    (congrArg TallySidecar.Position.place source).trans fields.2.1
  have pair (b : ReportBundle) (k : Fin b.useCount) : (b.operand cursor external k).pair =
      ((b.source k).parameter, if b.uses k then 2^(b.source k).place else 0) :=
    DiagonalTallyMaterialize.unaryOperand_pair _ _ _ _ _ _ _
  apply (pair (b₀ bank) (finProdFinEquiv (r,i))).trans
  rw [hp,he,W.seedUseBundle_at position code siteID edgeID portID channelID groupID c slot base copies z a x bank i r aligned]

set_option maxHeartbeats 1000000 in
/-- The W-specific true report function satisfies the private checker's
recursive name condition on the actual cell tape, following the count words
and all earlier bundles. -/
theorem seedUseBundle_namedAt (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (bundleOrder : out.bundles = before++(b₀ bank)::after)
    (tailAt : ∀ k < out.bits.length, bank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false) :
    NamedAt bank (trueReports rules₀ (cell position W.route) position z pack₀ c a x)
      copies i.val (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum)
      (sidecar orig₀ rows₀) := by
  have unique := W.sidecar_tags_nodup position code siteID edgeID portID c orig₀
  have bound := namedAt_report_tape out before after h₀ body₀ rows₀ bank bundleOrder unique i tailAt
  apply (namedAt_iff ..).mpr
  intro j
  have hb := (namedAt_iff ..).mp bound j
  apply hb.trans
  apply (bundleUse_row h₀ body₀ rows₀ bank i unique j).trans
  exact physicalBundle_trueReport rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i j a x aligned

set_option maxHeartbeats 1000000 in
/-- The tag of a real prewired seed term survives exactly when its physical
padding and every fine check pass with the actual native selected-wire uses. -/
theorem seed_alive_native {Gadget : Type} (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔ padOK pack₀ c a x ∧
      ∀ u,cellRead (cell position W.route) position z pack₀ (guard rules₀ (bundleUse h₀ body₀ rows₀ bank i)) c u a x = true := by
  have uses := bundleUse_trueReports rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i
    (W.sidecar_tags_nodup position code siteID edgeID portID c orig₀) a x aligned
  rw [uses]
  exact W.seed_alive_trueReports position (sidecarReport code) (sidecarReport_injective code) z c a x

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomWiredSite.lean
section

/-! # The real weighted query seed's pass condition on the padded work slab

This joins the sparse original box interpreter to the prewired verifier's
tagged seed tables. The chosen internal fine wires are the free variables.
Every padding, cable and use slot satisfies the complete reconstruction
equations. The named uses in the physical bit stream are the ones decoded
by the original source sidecar.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "cardV" => GridHosts.tileCount q depth
local notation "net₀" => W.routedFine position
local notation "owner₀" => GridPlacement.cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "liveLane" => GridHosts.wiredLane G cardV Fintype.card_pos
local notation "width₀" => (fun _ : Fin cardV => GridHosts.inputBlockWidth r n q depth)
local notation "cap₀" => seedSiteCapacity n r q depth
local notation "h₀" => seedChannelWidth n r q depth
local notation "rule₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => W.seedGrouped position
local notation "at₀" => W.seedLane_aligned position

/-- Equality used in the true conditioned prewire tables at each public tile. -/
noncomputable local instance checkedSeedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

variable {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The actual fine guesses, grouped incidence bits and weighted slots of the
prewired verifier at this cell, with the certified common public capacities. -/
noncomputable def seedSlab : Slab :=
  BottomGridBank.slab (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a) (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a))
    net₀ owner₀ position width₀ order siteID edgeID portID c (fun u => W.routedRules position (sidecarReport code) u.val)
    (3*cap₀) cap₀ (W.seed_stride_le position c) (W.seed_sites_le position c)

local notation "s₀" => W.seedSlab position code siteID edgeID portID c
local notation "fs" => W.nativeFactors position code siteID edgeID portID c
local notation "pr" => W.seedBorn position code siteID edgeID portID channels groups c
local notation "index₀" => publicIndex net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "wire₀" => channelRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "port₀" => argumentRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order liveLane at₀ channels groups c

/-- In the native supplemented box every non-free lane is forced and every copy
has a nonzero tagged seed entry at its true fine assignment. Conversely these
conditions make all original private and public checks pass. -/
theorem seed_checked_iff {Gadget : Type} (copies cursor : ℕ) (bank : ℕ → Bool) (boxes : List (List Factor))
    (z : Fin copies → W.Hidden position) :
    let input := slice₀ copies (s₀).stride bank
    let wires := fun i => wire₀ (input i)
    let args := fun i => port₀ (input i)
    let uses := fun i => trueReports rule₀ owner₀ position (z i) packing₀ c (wires i) (args i)
    let forced := ∀ i : Fin copies, (s₀).Checks (fun k => bank (i.val*(s₀).stride+k))
      (fun k => input i (index₀ k)) (input i) (fun k => bank (cursor+k.val*copies+i.val))
    (∀ (i : Fin copies) (k : Fin (s₀).guessed), bank (i.val*(s₀).stride+k.val) =
      ((guessedWords net₀ owner₀ c edgeID).symm (z i c)) k) →
    (∀ i : Fin copies, NamedAt bank (uses i) copies i.val cursor (sidecar (s₀).orig fs)) →
    (((pr copies).observe bank).isSome = true ∧
      (∀ row ∈ reportRows 0 (s₀).orig cap₀ copies cursor fs, row.Valid boxes bank) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0) := by
  intro input wires args uses forced guess names
  have ok := complete_acceptance net₀ owner₀ position packing₀ width₀ order liveLane at₀ siteID edgeID portID
    channels groups c (fun v => W.routedRules position (sidecarReport code) v.val) copies (3*cap₀) cap₀ cursor
    (W.seed_stride_le position c) (W.seed_sites_le position c) bank boxes uses names
  apply ok.trans
  apply and_congr_right
  intro hforced
  have physical (i : Fin copies) : ∀ k : Fin (GridBoxes.stride net₀ owner₀ c),
      bank (i.val*(s₀).stride+k.val) = physicalBits owner₀ position (z i) packing₀ edgeID portID c (wires i) (args i) k :=
    prefix_physical net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      (input i) (z i) bank (i.val*(s₀).stride) (guess i) (hforced i).1
  have guardRead (i : Fin copies) (v : {w : (W.routedFine position).Site // owner₀ w = c}) :
      (rule₀ v.val).passes (fun l => bank (i.val*(s₀).stride+(GridBoxes.lane net₀ owner₀ c edgeID portID v l).val)) (uses i) =
        cellRead owner₀ position (z i) packing₀ (guard rule₀ (uses i)) c v (wires i) (args i) :=
    named_guard_read net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      rule₀ (uses i) v (input i) (z i) bank (i.val*(s₀).stride) (physical i)
  have alive (i : Fin copies) := W.seed_alive_trueReports (Gadget := Gadget) position (sidecarReport code)
    (sidecarReport_injective code) (z i) c (wires i) (args i)
  constructor
  · rintro ⟨pad,guards⟩ i
    exact (alive i).mpr ⟨pad i,fun v => (guardRead i v).symm.trans (guards i v)⟩
  · intro h
    exact ⟨fun i => ((alive i).mp (h i)).1,fun i v => (guardRead i v).trans (((alive i).mp (h i)).2 v)⟩

open DiagonalTallyCellReports

/-- The true native report tape closes the named-report premise. The birth
view reads its own incidence suffix, while the retained private prefix and
the final count-following report suffix are read at their physical addresses. -/
theorem seed_physical_iff {Gadget : Type} (slot base copies cursor : ℕ)
    (birthBank physicalBank : ℕ → Bool) (boxes : List (List Factor))
    {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (z : Fin copies → W.Hidden position) :
    let realCursor := out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum
    let bundle := W.seedUseBundle position code siteID edgeID portID channels groups c slot base copies physicalBank
    let input := slice₀ copies (s₀).stride birthBank
    let wires := fun i => wire₀ (input i)
    let args := fun i => port₀ (input i)
    let forced := ∀ i : Fin copies, (s₀).Checks (fun k => birthBank (i.val*(s₀).stride+k))
      (fun k => input i (index₀ k)) (input i) (fun k => birthBank (cursor+k.val*copies+i.val))
    out.bundles = before++bundle::after →
    (∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false) →
    (∀ (i : Fin copies) (k : Fin (s₀).stride), physicalBank (base+i.val*(s₀).stride+k.val) =
      birthBank (i.val*(s₀).stride+k.val)) →
    (∀ (i : Fin copies) (rank : Fin (count fs)), birthBank (cursor+rank.val*copies+i.val) =
      physicalBank (realCursor+rank.val*copies+i.val)) →
    (∀ (i : Fin copies) (k : Fin (s₀).guessed), birthBank (i.val*(s₀).stride+k.val) =
      ((guessedWords net₀ owner₀ c edgeID).symm (z i c)) k) →
    (((pr copies).observe birthBank).isSome = true ∧
      (∀ row ∈ reportRows base (s₀).orig cap₀ copies realCursor fs, row.Valid boxes physicalBank) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0) := by
  intro realCursor bundle input wires args forced sequence tape workAt use guess
  have rows := reportRows_rebase_iff birthBank physicalBank boxes base (s₀).orig cap₀ copies cursor
    realCursor fs (s₀).reportFits workAt use
  rw [← rows]
  have iffOf (checked : forced) : (((pr copies).observe birthBank).isSome = true ∧
        (∀ row ∈ reportRows 0 (s₀).orig cap₀ copies cursor fs, row.Valid boxes birthBank)) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0 := by
    apply W.seed_checked_iff (Gadget := Gadget) position code siteID edgeID portID channels groups c copies cursor
      birthBank boxes z guess
    intro i
    have small : GridBoxes.stride net₀ owner₀ c ≤ (s₀).stride :=
      (W.seed_stride_le position c).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have physical := prefix_physical net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      (input i) (z i) birthBank (i.val*(s₀).stride) (guess i) (checked i).1
    have aligned (k : Fin (GridBoxes.stride net₀ owner₀ c)) :
        physicalBank (base+i.val*(s₀).stride+k.val) =
          physicalBits owner₀ position (z i) packing₀ edgeID portID c (wires i) (args i) k :=
      (workAt i ⟨k.val,k.isLt.trans_le small⟩).trans (physical k)
    have names := W.seedUseBundle_namedAt position code siteID edgeID portID channels groups c slot base copies
      (z i) (wires i) (args i) physicalBank i aligned out before after sequence tape
    apply (namedAt_iff ..).mpr
    intro j
    exact (use i ⟨j.val,by simpa using j.isLt⟩).trans ((namedAt_iff ..).mp names j)
  constructor
  · intro hp
    have checked (i : Fin copies) := accepted_checks net₀ owner₀ position packing₀ width₀ order liveLane at₀
      siteID edgeID portID channels groups c (fun v => W.routedRules position (sidecarReport code) v.val)
      copies (3*cap₀) cap₀ cursor (W.seed_stride_le position c) (W.seed_sites_le position c) birthBank boxes i hp.1 hp.2
    exact (iffOf checked).mp hp
  · intro hp
    exact (iffOf hp.1).mpr hp

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSignedSeedGuards.lean
section

/-! # Guard conditions at the actual original signed verifier banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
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
    {K : Type*} [Field K] {b : ℕ} (e : PaidIdentity K D b)

/-- Equality of the finite deck positions used in the prewired batch's physical bank. -/
noncomputable local instance seedGuardDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation3 "V₀" => GridHosts.tileCount q depth
local notation3 "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation3 "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation3 "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation3 "S₀" => seedSiteCapacity n r q depth
local notation3 "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation3 "rules₀" => fun v => W.routedRules position (sidecarReport code) (Subtype.val v)

/-- The actual sparse original-site program is local and has only relative
box operands; the finite addresses in the cell can therefore be relocated. -/
theorem seedBorn_guard (copies : ℕ) :
    let a := W.seedBorn position code siteID edgeID portID channelID groupID c copies
    a.Local ∧ a.RelativeBoxes := by
  intro a
  constructor
  · exact born_local (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
      (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ (3*S₀) S₀ copies
      (W.seed_stride_le position c) (W.seedSlab position code siteID edgeID portID c).reportFits
  · exact born_relative (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
      (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomCoreChoices.lean
section

/-! # Canonical weighted use choices in a fixed physical cell prefix

A successful retained box makes its staged report equal the original unary
wire at every real copy. Its stored zero factors force the unused stage lanes.
Neither assertion uses a supplemental use guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse BottomGridBank DiagonalTallyCellReports
open private mapM_present from OAI.Computability.BorderVNP.PackedBankPacket

/-- The original unary wire selected in this source-major, copy-minor
occurrence. It is read from the fixed cell prefix before the count and use tail. -/
def Bundle.useChoice (b : Bundle) (pre : List Bool) (k : Fin b.useBits) : Bool :=
  let rc : Fin (count b.factors) × Fin b.header.copies := finProdFinEquiv.symm k
  lookup pre (b.header.boxBase+rc.2.val*b.header.stride+(selectedWires b.factors)[rc.1.val]'(by
    simpa only [selectedWires_length] using rc.1.isLt))

/-- Recover the address of the actual selected wire at its original copy. -/
theorem Bundle.useChoice_pair (b : Bundle) (pre : List Bool) (r : Fin (count b.factors)) (i : Fin b.header.copies) :
    b.useChoice pre (finProdFinEquiv (r,i)) = lookup pre
      (b.header.boxBase+i.val*b.header.stride+(selectedWires b.factors)[r.val]'(by simp)) := by
  simp only [useChoice,Equiv.symm_apply_apply]

/-- The unique use list computed from the old core, ordered by physical
bundle, original marked source and actual copy. -/
def useTape (pre : List Bool) (bs : List Bundle) := bs.flatMap fun b => List.ofFn (b.useChoice pre)

/-- The number of compact use bits is the exact sum of source-copy counts. -/
@[simp] theorem useTape_length (pre : List Bool) (bs : List Bundle) :
    (useTape pre bs).length = (bs.map Bundle.useBits).sum := by
  simp [useTape,List.length_flatMap]

/-- On the true native bundle, its physical choice list is exactly the canonical
list even when its source count or its multiplicity is zero. -/
theorem Bundle.useChoice_native (b : Bundle) (pre : List Bool) (body : List Factor) :
    List.ofFn (b.useChoice pre) =
      List.ofFn (physicalBundle b.header body b.factors (lookup pre)).uses := by
  have size : (positions b.header.orig b.factors).length = count b.factors := positions_length ..
  let castRow : Fin (count b.factors) → Fin (positions b.header.orig b.factors).length := Fin.cast size.symm
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_ofFn]
    exact congrArg (fun k => k*b.header.copies) size.symm
  · intro k hk₁ hk₂
    let z : Fin b.useBits := ⟨k,by simpa using hk₁⟩
    let rc : Fin (count b.factors) × Fin b.header.copies := finProdFinEquiv.symm z
    let w := finProdFinEquiv (castRow rc.1,rc.2)
    have hw : w.val = k := by
      change rc.2.val+b.header.copies*rc.1.val = k
      exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply z)
    rw [List.getElem_ofFn,List.getElem_ofFn]
    change b.useChoice pre z = _
    rw [← finProdFinEquiv.apply_symm_apply z,b.useChoice_pair]
    exact (physicalBundle_use b.header body b.factors (lookup pre) (castRow rc.1) rc.2).symm.trans
      (congrArg (physicalBundle b.header body b.factors (lookup pre)).uses (Fin.ext hw))

/-- The declared box geometry and the observations of its original stages
and zero suffix in the fixed physical bank. -/
structure Bundle.CorePass (b : Bundle) (pre : List Bool) : Prop where
  /-- Actual distance between two copies of the physical box. -/
  stride : b.header.stride = bottomStride b.header.orig b.header.cap
  /-- The number of real marked sources fits the reserved use area. -/
  capacity : count b.factors ≤ b.header.cap
  /-- All copies lie inside the pre-report bank. -/
  extent : b.header.boxBase+b.header.copies*b.header.stride ≤ pre.length
  /-- Every staged original factor passes at its physical copy. -/
  staged : ∀ i : Fin b.header.copies, ∀ f ∈ stage b.header.orig b.factors,
    (f.observe (lookup pre) (b.header.boxBase+i.val*b.header.stride) i.val).isSome = true
  /-- The actual private zero factors force the whole unused report suffix. -/
  zero : ∀ i : Fin b.header.copies, ∀ k < b.header.cap-count b.factors,
    lookup pre (b.header.boxBase+i.val*b.header.stride+(b.header.orig+count b.factors+k)) = false

/-- Every actual factor in a referenced box is observed in each genuine copy
when the pre-supplement directory passes. -/
theorem guarded_box_factors {D : Directory} (pre : List Bool) {os : List (Bool × Option ℕ)}
    (pass : D.guardedObservations (lookup pre) = some os) {id base copies stride : ℕ}
    (row : Record.box id base copies stride ∈ D.records) (i : Fin copies) :
    ∀ f ∈ D.boxes.getD id [], (f.observe (lookup pre) (base+i.val*stride) i.val).isSome = true := by
  have hp := (Directory.guarded_some.mp pass).2
  have present : (D.observations (lookup pre)).isSome = true := by rw [hp]; rfl
  have all := (mapM_present D.occurrences (fun o => o.factor.observe (lookup pre) o.offset o.copy)).mp present
  intro f hf
  apply all (⟨f,base+i.val*stride,i.val⟩ : Occurrence)
  apply List.mem_flatMap.mpr ⟨_,row,?_⟩
  exact List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr ⟨f,hf,rfl⟩⟩

/-- The observed stored factors, including its physical zero rows, discharge
the original-stage and padding premises using the actual referenced box. -/
theorem Bundle.corePass_of_guarded (b : Bundle) (pre : List Bool) {D : Directory} {os : List (Bool × Option ℕ)}
    (pass : D.guardedObservations (lookup pre) = some os) (id : ℕ)
    (row : Record.box id b.header.boxBase b.header.copies b.header.stride ∈ D.records)
    (staged : ∀ f ∈ stage b.header.orig b.factors, f ∈ D.boxes.getD id [])
    (zeros : ∀ f ∈ reportZeros b.header.orig (count b.factors) b.header.cap, f ∈ D.boxes.getD id [])
    (hs : b.header.stride = bottomStride b.header.orig b.header.cap) (hc : count b.factors ≤ b.header.cap)
    (he : b.header.boxBase+b.header.copies*b.header.stride ≤ pre.length) : b.CorePass pre := by
  have hp := guarded_box_factors pre pass row
  refine ⟨hs,hc,he,fun i f hf => hp i f (staged f hf),?_⟩
  intro i
  apply (reportZeros_pass ..).mp
  rw [List.all_eq_true]
  exact fun f hf => hp i f (zeros f hf)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomRetainedCorePass.lean
section

/-! # Recovering the original bottom checks in the true final merged cell

The original site's box stays in its table through every retention. At final
placement its real box row moves to the stable merged ordinal and true physical
work prefix. A passing merged observation therefore checks both the original
unary stages and the private zero suffix for every represented copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse Inherited CellAddresses BottomGridBank
open scoped Classical

/-- The actual birth site of a report bundle, including the full private box
and the public row that visits all its copies. -/
structure Bundle.Birth (b : Bundle) (s : Site) : Prop where
  /-- Private input, incidence and padding rows are all stored once. -/
  boxes : ∃ wiring : List Factor, s.boxes = [stage b.header.orig b.factors ++ wiring ++
    reportZeros b.header.orig (count b.factors) b.header.cap]
  /-- The compact birth row points at its sole local box. -/
  row : Record.box 0 0 b.header.copies b.header.stride ∈ s.rows
  /-- All old copies occupy the birth site's actual work prefix. -/
  work : b.header.copies*b.header.stride = s.work
  /-- Each reserved original work region ends with its report stage. -/
  stride : b.header.stride = bottomStride b.header.orig b.header.cap
  /-- The private one-copy original source list fits the reserved report region. -/
  capacity : count b.factors ≤ b.header.cap

private theorem oldRows {birth s : Site} (ret : birth.Retention s) : ∀ r ∈ birth.rows, r ∈ s.rows := by
  induction ret with
  | refl => exact fun _ h => h
  | layer prev cuts read cover ih =>
    intro r hr
    rw [Site.retain_rows]
    exact List.mem_append_left _ (ih r hr)
  | forced prev read ih =>
    intro r hr
    rw [SewnField.stage_rows]
    exact List.mem_append_left _ (ih r hr)

variable {D n m p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin n) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (owner : Fin n → ℕ) (state : N.Site → Site) (v : N.Site) (reports : List (List ℕ))
local notation3 "aux" => fun z => (state z).size
local notation3 "offset" => siteBase N cell (cell v) siteID aux ⟨v,rfl⟩
local notation3 "id₀" => FinalCell.firstBox siteID owner state v
local notation3 "dir₀" => FinalCell.directory owner N cell siteID edgeID portID state (cell v) reports

/-- The passed original core of a genuinely retained bottom site is certified
by its actual box in the final directory. No supplemental-use equality has
been used to obtain the original-stage or padding observations. -/
theorem Bundle.corePass_of_retained (b : Bundle) (birth : Site) (matchBirth : b.Birth birth)
    (ret : birth.Retention (state v)) (owned : v ∈ FinalCell.sites siteID owner (cell v))
    (whereAt : b.header.boxBase = offset) (pre : List Bool)
    (room : guessedSize N cell (cell v)+siteSize N cell (cell v) aux ≤ pre.length)
    {os : List (Bool × Option ℕ)} (pass : (dir₀).guardedObservations (lookup pre) = some os) : b.CorePass pre := by
  obtain ⟨wiring,table⟩ := matchBirth.boxes
  have priorTable := (retention_boxes ret).trans table
  have zeroIdx : 0 < (state v).boxes.length := by simp [priorTable]
  have lookupBox := FinalCell.box_get siteID owner state owned 0 zeroIdx
  rw [Nat.add_zero,priorTable] at lookupBox
  have tableAt : (dir₀).boxes.getD id₀ [] =
      stage b.header.orig b.factors ++ wiring ++ reportZeros b.header.orig (count b.factors) b.header.cap :=
    lookupBox
  have row : Record.box id₀ b.header.boxBase b.header.copies b.header.stride ∈ (dir₀).records := by
    refine List.mem_flatMap.mpr ⟨v,owned,List.mem_append_left _ ?_⟩
    refine List.mem_map.mpr ⟨Record.box 0 0 b.header.copies b.header.stride,
      oldRows ret _ matchBirth.row,?_⟩
    simp only [Record.shift,Record.rebaseBox,Nat.add_zero]
    rw [whereAt]
  have span : b.header.boxBase+b.header.copies*b.header.stride ≤ pre.length := by
    rw [whereAt,matchBirth.work]
    exact (Nat.add_le_add_left (ret.work_le.trans (Nat.le_add_right _ _)) _).trans
      ((siteBase_fits N cell (cell v) siteID aux ⟨v,rfl⟩).trans room)
  apply b.corePass_of_guarded pre pass id₀ row _ _ matchBirth.stride matchBirth.capacity span
  · intro f hf
    rw [tableAt]
    exact List.mem_append_left _ (List.mem_append_left _ hf)
  · intro f hf
    rw [tableAt]
    exact List.mem_append_right _ hf

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedCoreChoices.lean
section

/-! # The original physical weighted-choice bundle at each actual prewired seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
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

/-- Equality on physical deck coordinates for the routed source and box headers. -/
noncomputable local instance seedCoreDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation3 "cap₀" => seedSiteCapacity n r q depth
local notation3 "width₀" => fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth
local notation3 "lane₀" => GridHosts.wiredLane G (GridHosts.tileCount q depth) Fintype.card_pos
local notation3 "pack₀" => routedPacking position W.route (fun _ => le_rfl)

/-- The actual native six-field header and original unstaged fine factors.
Its use choices are later read in the chronological native tape order. -/
noncomputable abbrev seedCoreBundle (slot base copies : ℕ) : BottomReports.Bundle :=
  ⟨W.seedUseHeader position c slot base copies,W.nativeFactors position code siteID edgeID portID c⟩

set_option maxHeartbeats 2000000 in
/-- The public birth record, complete private box including zero suffix, and
work/capacity metadata of the true prewired seed discharge the birth witness. -/
theorem seedCoreBundle_birth (slot base copies : ℕ) :
    (W.seedCoreBundle position code siteID edgeID portID c slot base copies).Birth
      (W.seedBorn position code siteID edgeID portID channelID groupID c copies) := by
  refine ⟨⟨wiring (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) edgeID portID channelID groupID c (3*cap₀),rfl⟩,?_,rfl,rfl,?_⟩
  · simp [seedBorn,BottomGridBank.born,Site.rows,seedUseHeader]
    exact Or.inl rfl
  · have hc := W.seedPositions_length position code siteID edgeID portID c
    rw [seedPositions,sidecarPositions,positions_length] at hc
    exact hc

/-- The canonical use block of this fixed prewire is exactly the list seen
by the native scanner of its full true stored box. -/
theorem seedCoreBundle_native (slot base copies : ℕ) (pre : List Bool) :
    List.ofFn ((W.seedCoreBundle position code siteID edgeID portID c slot base copies).useChoice pre) =
    List.ofFn (W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies (lookup pre)).uses :=
  (W.seedCoreBundle position code siteID edgeID portID c slot base copies).useChoice_native pre
    (W.seedStored position code siteID edgeID portID channelID groupID c)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomRetainedBudget.lean
section

/-! # Actual retained bottom bundles meet the supplemented private-call bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing Shortening CellSparse CellAddresses Inherited
open scoped Classical

variable {D : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (state : N.Site → Site)
variable {s : ℕ} (siteID : N.Site ↪ Fin s) (host : J ↪ N.Site) (bundle : J → Bundle)

/-- The delivered metadata identifies an actual retained birth at its true final
cell offset. Its one-copy table, copied box record and sparse source count all
come from the same original. -/
def RetainedBirths : Prop :=
  ∀ j, (bundle j).header.boxBase = siteBase N cell (cell (host j)) siteID (fun v => (state v).size) ⟨host j,rfl⟩ ∧
    ∃ birth : Site, (bundle j).Birth birth ∧ Nonempty (birth.Retention (state (host j)))

/-- The actual prewired private payload and true original hosts supply the
three numerical premises of the supplemented cell evaluator. Its clock counts
the stable list of sparse rows, and its bit budget counts their true copies. -/
theorem retained_call_bounds (inventory : RetainedBirths N cell state siteID host bundle)
    (c M E gadgets digits : ℕ) (origins : List J) (nd : origins.Nodup)
    (owner : ∀ j ∈ origins, cell (host j) = c)
    (positive : ∀ j ∈ origins, 0 < (bundle j).header.copies ∧ 0 < (bundle j).header.stride)
    (incoming : ∀ v, (state v).incoming = Inherited.incoming N v)
    (publicLoad : localRecords N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c) ≤ M)
    (expandedLoad : localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c) ≤ M) (room : 3*M+gadgets*digits ≤ E) :
    let bs := origins.map bundle
    (bs.map (fun x => count x.factors)).sum + bs.length ≤ 2*(M+1) ∧
      suppliedSize N cell c + gadgets*digits + (bs.map Bundle.useBits).sum ≤ E ∧
      ∀ x ∈ bs, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3 := by
  intro bs
  have operands : RetainedOperands N cell state siteID host bundle := by
    intro j
    obtain ⟨atHost,birth,matchBirth,ret⟩ := inventory j
    exact ⟨atHost,birth,matchBirth.work,ret⟩
  have cap (j : J) : count (bundle j).factors ≤ (bundle j).header.cap := by
    obtain ⟨_,_,matchBirth,_⟩ := inventory j
    exact matchBirth.capacity
  have stride (j : J) : (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap := by
    obtain ⟨_,_,matchBirth,_⟩ := inventory j
    exact matchBirth.stride
  have rows := supplemental_rows_le N cell state host bundle c origins nd owner (by
    intro j hj
    obtain ⟨_,birth,matchBirth,ret⟩ := inventory j
    obtain ⟨wire,table⟩ := matchBirth.boxes
    exact ⟨birth,_,ret,table,by simp⟩)
  have uses := supplemental_uses_le N cell state host bundle c siteID operands cap stride origins nd owner
  have bank := (merged_bank_capacity N state cell c incoming).trans (Nat.mul_le_mul_left 3 expandedLoad)
  have scale : M+E+1 ≤ (M+E+1)^3 := Nat.le_self_pow (by decide) _
  constructor
  · exact (rows.trans publicLoad).trans (by omega)
  constructor
  · dsimp only [bs]
    omega
  · rintro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hc,hs⟩ := positive j hj
    have endAt := retained_box_end N cell state siteID host bundle operands j
    have scalar := retained_report_scalar N cell state siteID host bundle operands j (bundle j).header.cap
      le_rfl (stride j) hc
    rw [owner j hj] at endAt scalar
    have mult := Nat.mul_le_mul_left (bundle j).header.copies hs
    rw [Nat.mul_one] at mult
    exact ⟨cap j,by omega,by omega⟩

end Packing.BottomReports

namespace Packing.DeckGrid

open GridPlacement Cover

/-- Nonempty batch parameters give a nonempty public original work stride,
including at tiles with no live private sources. -/
theorem seedSiteCapacity_pos {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (q depth : ℕ) :
    0 < seedSiteCapacity n r q depth := by
  let V := Fintype.card (Fin q → Deck (depth+2))
  have hv : 0 < V := Fintype.card_pos
  have slots : r*n ≤ V*blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have block : 0 < blockWidth (r*n) V := by
    by_contra! h
    have hz : blockWidth (r*n) V = 0 := by omega
    rw [hz,Nat.mul_zero] at slots
    exact (Nat.mul_pos hr hn).not_ge slots
  change 0 < blockWidth (r*n) V + _ + _
  omega

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end
