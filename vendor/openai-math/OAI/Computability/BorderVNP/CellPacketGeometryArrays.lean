-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.SignedVerifier
import OAI.Computability.BorderVNP.ShortenPublicEndpointDense
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.TransmissionChosenPacket
import OAI.Computability.BorderVNP.ParseBatchStretchScale
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.CellPacketGeometryMarkers
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.CellPacketEncodeRecord
import OAI.Computability.BorderVNP.PackedBankProfiles
import OAI.Computability.BorderVNP.CellPacketSourceSize
import OAI.Computability.BorderVNP.PackedDeckMean
import OAI.Computability.BorderVNP.PackedBankBoxOrdinal
import OAI.Computability.BorderVNP.PackedBankPacket

-- OAI/Computability/BorderVNP/DiagonalJointSchedule.lean
section

/-! # A simultaneous physical schedule for the border diagonal

The shortening and cube fix the rational scales. The common processor
exponent is reduced to meet all fixed-program bounds. The replication
and candidate-circuit exponents are chosen strictly inside that range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing PackedHistoryCircuit.Normalized Cover Epoch TeamScales

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

theorem EpochScales.copy_rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra) :
    (s.τ : ℝ)*Real.logb 2 (epochCopies S) ≤ (s.α : ℝ) := by
  have h := s.rate (epochCopies_pos S) (epochGrowth_bounds S extra).2.1
  have pos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  linarith

/-- Exponents and uniform runtime estimates for the same normalized epoch
and fixed machine-size choices. The fourth and fifth integer parameters
bound the packet translator, independent of the later field chart. -/
structure JointSchedule {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (E d Q A B j : ℕ) where
  /-- Largest admitted batch exponent. -/
  ω : ℝ
  /-- Exponent of the actual batch size. -/
  ρ : ℝ
  /-- Exponent of the candidate circuit size. -/
  σ : ℝ
  sigma_pos : 0 < σ
  sigma_rho : σ < ρ
  rho_omega : ρ < ω
  parse_gap : 3*ρ < (s.τ:ℝ)/20
  publicWork : WorkBudget s d Q ω
  geometry : GeometryBudget E d (epochCopies S) s.α s.τ ω
  program : ProgramBudget s.α s.τ E d ω
  machine : MachineBudget.{u} s.α s.τ E d A B j ω

/-- Choose the processor exponent after the fixed machine and history bounds
are known. Any additional fixed-program cutoff can be included in the same
choice. Neither stretched-exponential parameter has yet been selected. -/
theorem exists_jointSchedule {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (ha : 1 ≤ a) (E d Q A B j : ℕ) {limit : ℝ} (hlimit : 0 < limit) :
    ∃ b : JointSchedule.{u} s E d Q A B j, b.ω ≤ limit := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  obtain ⟨wm,hm,machine⟩ := exists_machineBudget.{u} α0 s.alpha_small τ0 s.tau_small E d A B j
  obtain ⟨wg,hg,geometry⟩ := exists_geometryBudget α0 s.alpha_small τ0 s.tau_small E d (epochCopies S)
  obtain ⟨wp,hp,work⟩ := exists_workBudget s ha d Q
  obtain ⟨wt,ht,program⟩ := exists_programBudget α0 s.alpha_small τ0 s.tau_small E d
  let ω := min limit (min wt (min wp (min wg wm)))
  have hω : 0 < ω := lt_min hlimit (lt_min ht (lt_min hp (lt_min hg hm)))
  let ρ := min ω ((s.τ:ℝ)/60)/2
  have hρ : 0 < ρ := by dsimp [ρ]; exact div_pos (lt_min hω (by positivity)) (by norm_num)
  have hρw : ρ < ω := by
    have h := min_le_left ω ((s.τ:ℝ)/60)
    dsimp [ρ]; linarith
  have gap : 3*ρ < (s.τ:ℝ)/20 := by
    have h := min_le_right ω ((s.τ:ℝ)/60)
    dsimp [ρ]; linarith
  have hus : ω ≤ min wt (min wp (min wg wm)) := min_le_right ..
  have hu := hus.trans (min_le_right ..)
  have hgm := hu.trans (min_le_right ..)
  exact ⟨⟨ω,ρ,ρ/2,by positivity,by linarith,hρw,gap,
    work.shrink (hu.trans (min_le_left ..)), geometry.shrink (hgm.trans (min_le_left ..)),
    program.shrink (hus.trans (min_le_left ..)),machine.shrink (hgm.trans (min_le_right ..))⟩,min_le_left ..⟩

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- Use the actual evaluator's 64-register sorter edge type. The subtotal
and occurrence words share the chosen RAM word capacity. -/
noncomputable def JointSchedule.physical (b : JointSchedule.{u} s E d Q A B j) : StretchSchedule :=
  physicalSchedule b.sigma_pos b.sigma_rho (epochCopies S) (epochCopies_pos S)
    (by exact_mod_cast s.tau_pos.le) s.copy_rate (by linarith [s.alpha_small]) 64 (E+1) (E+1) (E+1)

/-- The source multiplicity and all machine widths agree on every positive input. -/
theorem JointSchedule.sizes (b : JointSchedule.{u} s E d Q A B j) {n : ℕ} (hn : 1 ≤ n) :
    let R := teams s.α s.τ (epochCopies S) n
    let w := logWidth (stretch b.ρ n) n^(E+1)
    b.physical.teamsPred n+1 = R ∧ b.physical.link n = link ((s.τ:ℝ)/5) R n ∧
    b.physical.word n = w ∧ b.physical.tally n = w ∧ b.physical.multBits n = w := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  apply physicalSchedule_teams
  · exact_mod_cast s.alpha_pos.le
  · exact hn

/-- Calibration precedes all hardware and length choices. The returned
normalized epoch runs on enriched public states, including complete-pin programs. -/
theorem exists_calibrated_scales (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum extra : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
      ∃ S : SiteSchedule e, (∀ t ≥ S.floor, S.FitsLevels t ∧ S.HasLeaves t ∧ S.RunsEnriched.{v} t) ∧
        Nonempty (EpochScales S (cube.pred+1) extra) := by
  obtain ⟨cube,hc⟩ := exists_fixedCube K minimum
  obtain ⟨S,run⟩ := exists_enriched_executions.{v} e hm
  exact ⟨cube,hc,S,run,exists_epochScales S (cube.pred+1) extra (by omega)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointLength.lean
section

/-! # Simultaneous room on the actual stretched sequence of lengths

The rounded output offset is one below the terminal site depth. This
identifies each program's input cover with the preceding epoch's output.
The chart is selected only after the processor length and ground field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open VPVNP MvPolynomial Branch

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The parse network fits at the largest admitted candidate size. The
geometric estimates use the exact rounded initial and terminal covers. -/
structure LengthBudget (b : JointSchedule.{u} s E d Q A B j) (cut n : ℕ) : Prop where
  replication : (n + stretch b.σ n + 2)^24 ≤ stretch b.ρ n
  parse : ((180000000*(n*stretch b.ρ n)*(Nat.clog 2 (2*n*stretch b.ρ n)+3)^3 : ℕ):ℝ) ≤
    volume s.τ (stretch b.ρ n) n
  teams : 3 ≤ b.physical.teamsPred n+1 ∧ (b.physical.teamsPred n+1:ℕ) ≤ (n:ℝ)^(2*(s.α:ℝ))
  cover : let r := stretch b.ρ n
    let start := CoverScale.initialDepth (Cube D) r n
    let finish := start-S.drop*epochs s.τ n
    S.floor+1 ≤ finish ∧ finish+S.drop*epochs s.τ n = start ∧
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)/CoverScale.factor (Cube D) < CoverScale.sites (Cube D) start ∧
    (CoverScale.sites (Cube D) start:ℝ) ≤ (r:ℝ)*(n:ℝ)^(9/10:ℝ) ∧
    (r:ℝ)*(n:ℝ)^(9/10-(s.α:ℝ)/10)/CoverScale.factor (Cube D) < CoverScale.sites (Cube D) finish
  offsets : let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    ∀ t < epochs s.τ n, ∃ low ≥ S.floor,
      low+1 = start-S.drop*(t+1) ∧ S.high low = start-S.drop*t
  levels : let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    let word := fun i => (S.source.pattern i).word
    (∀ t i, Shortening.PublicCapacity.seedDepth word S.last start t i ≤ start+1) ∧
    ∀ t < epochs s.τ n, ∀ i, ∃ z : ℕ, 1 ≤ z ∧
      z+2*word i = Shortening.PublicCapacity.seedDepth word S.last start t i ∧
      cut ≤ z+2*word i+2*word i ∧
      z+2*word i+2*word i =
        Shortening.Adaptive.Levels.level word (Shortening.PublicCapacity.terminalDepth word S.last start t) S.last i.val+1
  localCall : PacketBudgetAt A B j n (stretch b.ρ n)
  logs : (logWidth (stretch b.ρ n) n:ℝ)^d ≤ (n:ℝ)^((s.τ:ℝ)/2000)

theorem JointSchedule.eventually_lengths (b : JointSchedule.{u} s E d Q A B j) (cut : ℕ) :
    ∀ᶠ n : ℕ in atTop, LengthBudget b cut n := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cov := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S extra).2.2.1
  have he : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cov
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have cover := CoverScale.eventually_depths (Cube D) S.drop S.floor τ0.le he small
  have seeds := Shortening.PublicCapacity.eventually_schedule_levels (fun i => (S.source.pattern i).word) S.last
    (Cube D) cut τ0.le he small
  filter_upwards [ParseBatchVerifier.eventually_replication b.sigma_pos b.sigma_rho,
    ParseBatchVerifier.eventually_parse_volume (b.sigma_pos.trans b.sigma_rho) b.parse_gap,
    eventually_many_teams α0 (s.τ:ℝ) (epochCopies_pos S) 3,cover,seeds,
    b.machine.packet.stretched b.rho_omega.le,b.machine.log.stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n rep parse many sites ranges packet logs hn
  let r := stretch b.ρ n
  let start := CoverScale.initialDepth (Cube D) r n
  have hc := sites r (stretch_one ..)
  refine ⟨rep,parse,?_,hc,?_,ranges r (stretch_one ..),packet,logs⟩
  · rw [(b.sizes hn).1]
    exact ⟨many,teams_le (epochCopies_pos S) hn τ0.le s.copy_rate⟩
  · change ∀ t < epochs s.τ n, ∃ low ≥ S.floor,
      low+1 = start-S.drop*(t+1) ∧ S.high low = start-S.drop*t
    intro t ht
    let T := epochs s.τ n
    have cap : S.drop*T ≤ start := by
      have q : start-S.drop*T+S.drop*T=start := hc.2.1
      omega
    have ht' : t+1 ≤ T := ht
    have used := Nat.mul_le_mul_left S.drop ht'
    have floor : S.floor+1 ≤ start-S.drop*T := hc.1
    have hi : S.drop*(t+1) = S.drop*t+S.drop := Nat.mul_succ ..
    have hu : S.drop*t+S.drop ≤ start := hi ▸ used.trans cap
    have back : start-S.drop*(t+1)-1+1 = start-S.drop*(t+1) := by omega
    refine ⟨start-S.drop*(t+1)-1,by omega,by omega,?_⟩
    change (start-S.drop*(t+1)-1+1)+S.drop = start-S.drop*t
    rw [back,hi]
    omega

/-- Every rounded execution in this common range has its genuine calibrated
enriched state program, leaves and terminal bounds at the required absolute level. -/
theorem LengthBudget.epochs {b : JointSchedule.{u} s E d Q A B j} {cut n : ℕ}
    (h : LengthBudget b cut n)
    (run : ∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) :
    let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    ∀ t < TeamScales.epochs s.τ n, ∃ z, S.high z = start-S.drop*t ∧
      z+1 = start-S.drop*(t+1) ∧ S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z := by
  intro start t ht
  obtain ⟨z,good,finish,initial⟩ := h.offsets t ht
  exact ⟨z,initial,finish,run z good⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointPlacement.lean
section

/-! # Simultaneous cell, cube-group and exterior budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized TeamScales Packing Epoch
open VPVNP BurstRAM TeamContraction

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : SiteSchedule G} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The same rational parameters meet the slack and traffic conditions used
for native label selection and cube-group enumeration. -/
theorem EpochScales.label_slack (s : EpochScales S a extra) :
    (s.τ:ℝ)/5 < (s.α:ℝ)/3 ∧
    24*(s.α:ℝ)*a+1/4 < 1-(s.τ:ℝ)/5 ∧ 8*(s.α:ℝ)*a < 1-(s.τ:ℝ)/5 := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have bounds := s.alpha_cube
  have hτ := s.tau_small
  have hs := s.alpha_small
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [α0,bounds,hτ,hs]

/-- Word blocks at the exact input-cover volume fit the literal and exterior
links. Packet padding and loads fit for the actual cube block size. -/
theorem JointSchedule.eventually_placement {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s E d Q A B j) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
      let ξ := (s.τ:ℝ)/5
      let l := Cube.alphabet s.α n
      let X := exterior ξ r n*R
      (∀ slots : ℕ, 0 < slots → slots ≤ r*n → let g := Packing.blockWidth slots V
        0 < g ∧ slots ≤ V*g ∧ g ≤ literal s.α n ∧ g ≤ b.physical.link n) ∧
      ((cube.pred+1:ℕ):ℝ)/l ≤ 1/10^6 ∧ 1024*(10*(M+1)+4)*R ≤ l ∧
      Cube.Physical.blocksFor X (cube.h*cube.b) (l^(cube.pred+1)) *
        (cube.h*cube.b)*(l^(cube.pred+1))^2 ≤ 5*X ∧
      ∀ z : ℕ, z ≤ 3*R*r*literal s.α n → 4096*z ≤ X := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cap := ExternalSew.eventually_block_fields (Cube D) α0 s.alpha_small τ0.le s.tau_small
    (epochCopies_pos S) s.copy_rate
  have cub := Cube.Physical.eventually_group_charge_room α0 s.label_slack.1 (cube.pred+1)
    (cube.h*cube.b) M cube.block_pos s.label_slack.2.2
  filter_upwards [cap,cub,b.eventually_lengths 0,eventually_ge_atTop 1] with n hb hc fits hn
  let r := stretch b.ρ n
  have hr := stretch_one b.ρ n
  have gr := hc r _ hr (by have := fits.teams.1; omega) fits.teams.2
  exact ⟨hb r hr,gr⟩

/-- A trusted timed or field-valued processor has the correct sorter geometry
and complete literal stream, while the final nonlocal width fits the budget.
All three conclusions refer to the same processor and team parameters. -/
theorem JointSchedule.eventually_program (b : JointSchedule.{u} s E d Q A B j)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g)
    (physical : UniversalMachine.Program) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      FieldProcessor.Scale physical pc 64 32 s.α ((s.τ:ℝ)/5) r n (b.physical.teamsPred n)
        (b.physical.word n) (Wires.sortExponent (block ((s.τ:ℝ)/5) n)) ∧
      programStreamAt physical E d s.α C n r ∧
      nonlocalWidthAt s.τ d C S.error ε n r := by
  filter_upwards [(b.program.table P lib physical).stretched b.rho_omega.le,
    (b.program.stream C hC physical).stretched b.rho_omega.le,
    (b.program.nonlocalWidth C S.error ε hC S.error_pos.le hε).stretched b.rho_omega.le]
    with n geom stream nonlocalWidth
  exact ⟨geom _,stream,nonlocalWidth⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenGridProcessors.lean
section

/-! # One initial physical tile for every processor in the selected batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing Filter TeamScales Epoch PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E degree Q A B j : ℕ} {s : EpochScales S a extra}

/-- The initial cover grows faster than its fixed single-level loss, so
after one common threshold the physical tile list covers the whole batch. -/
theorem JointSchedule.eventually_frozen_grid_processors (b : JointSchedule s E degree Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      r ≤ ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) r n-1) := by
  filter_upwards [b.eventually_lengths 0,eventually_rpow_gap (by norm_num : (0:ℝ)<9/10) (CoverScale.factor (Cube D))]
    with n measured floor
  let r := stretch b.ρ n
  let start := CoverScale.initialDepth (Cube D) r n
  have positive : 0 < start := Nat.succ_pos _
  have tile : ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) (start-1) = CoverScale.sites (Cube D) start := by
    have h : start-1+2=start+1 := by omega
    simp only [ExternalSew.GridHosts.tileCount,CoverScale.sites,h,Fintype.card_fun,Fintype.card_fin]
  rw [Real.rpow_zero,mul_one] at floor
  have factorPos : (0:ℝ) < CoverScale.factor (Cube D) := by exact_mod_cast zero_lt_one.trans (CoverScale.one_lt_factor _)
  have lower : (r:ℝ) ≤ (CoverScale.sites (Cube D) start : ℝ) :=
    ((le_div_iff₀ factorPos).mpr (mul_le_mul_of_nonneg_left floor (by positivity))).trans measured.cover.2.2.1.le
  change r ≤ ExternalSew.GridHosts.tileCount _ (start-1)
  rw [tile]
  exact_mod_cast lower

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryPhysical.lean
section

/-! # Reading sorted packet sections from the physical geometry return

A fixed Boolean frame combines public-word sorting and its validity wire, and the
shared RAM evaluates it from the actual literal stripes. Section base and word count
are obtained from two positions in the return's own memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding GeometryAdvice RoutingISA.CellPacket

variable {σ : Type*} [Fintype σ] {b k w u : ℕ}

/-- Join the runtime key/payload pin rows and upstream validity flag with one sort.
The dense output is the sorted payload bank followed by the inverse-address bank. -/
noncomputable def geometry (source : Frame σ (Stable.Input b k w ⊕ Unit)) :
    Frame σ (Outputs (2^b+2^b) w) :=
  let sorted := (sortedFrame b k w).subst (Frame.initial (Sum.inl : Stable.Input b k w → _ ⊕ Unit))
  (sorted.withInput.select (fun i : Outputs (2^b+2^b) w => i.elim
    (fun p => .inr (finSumFinEquiv.symm p.1,p.2)) (fun _ => .inl (.inr ())))).subst source

/-- No extra logic is needed to retain the validity flag or to number the two banks. -/
theorem geometry_size (source : Frame σ (Stable.Input b k w ⊕ Unit)) :
    (geometry source).size = source.size + (sortedFrame b k w).size := by
  simp [geometry,Frame.subst_size]

/-- The geometry stage preserves the source's own profile validity check. -/
theorem geometry_valid (source : Frame σ (Stable.Input b k w ⊕ Unit)) (x : σ → Bool) :
    (geometry source).eval x (.inr ()) = source.eval x (.inr ()) := by simp [geometry]

private theorem geometry_word (source : Frame σ (Stable.Input b k w ⊕ Unit)) (x : σ → Bool)
    (p : Bank b) (j : Fin w) :
    (geometry source).eval x (.inl (finSumFinEquiv p,j)) =
      (sortedFrame b k w).eval (fun i => source.eval x (.inl i)) (p,j) := by
  simp only [geometry, Frame.subst_eval, Frame.select_eval, Sum.elim_inl, Equiv.symm_apply_apply, Frame.withInput_eval_inr]
  congr 1
  funext i
  exact Frame.initial_eval _ _ _

/-- The two scalar loads required to address one section of the geometry output. -/
def sectionRange (mem : ℕ → ℕ) (dest : ℕ) (lo hi : Fin (2^b)) : ℕ × ℕ :=
  let l := mem (dest + (2^b+lo.val))
  let r := mem (dest + (2^b+hi.val))
  (dest+l+1,r-l-1)

/-- Reading a selected cell section from any two physical sort-result banks. -/
theorem range_read (key payload : Fin (2^b) → ℕ) (mem : ℕ → ℕ) (dest : ℕ)
    (π : Equiv.Perm (Fin (2^b))) (rank : Monotone fun i => 2*key (π i)*2^b+(π i).val)
    (words : ∀ i, mem (dest+i.val) = payload (π i))
    (locations : ∀ i, mem (dest+(2^b+i.val)) = (π.symm i).val)
    (lo hi : Fin (2^b)) (same : key lo = key hi) :
    (sectionRange mem dest lo hi).2 = (inside (key) lo hi).length ∧
    WordsAt mem (sectionRange mem dest lo hi).1 ((inside (key) lo hi).map (payload)) := by
  simp only [sectionRange,locations]
  refine ⟨interval_count _ π rank lo hi same,?_⟩
  rw [← inside_sorted _ π rank lo hi same,List.map_ofFn]
  intro j
  let i : Fin ((π.symm hi).val-(π.symm lo).val-1) := ⟨j.val,by simpa using j.isLt⟩
  have hw := words (innerIndex (π.symm lo) (π.symm hi) i)
  simpa [innerIndex,i,Nat.add_assoc] using hw

set_option maxRecDepth 4000 in
/-- Actual accepted RAM execution places every compact public packet interval at the
addresses read from its original marker rows. The assumptions are the striped literal
input, profile validity, and allocation bounds of the existing physical evaluator. -/
theorem execute_sections (source : Frame σ (Stable.Input b k w ⊕ Unit)) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout)
    (base start : ℕ) (src : Fin u → ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) (positionsFit : 2^b ≤ 2^w) :
    let g := geometry source
    let t := compile g pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let raw := fun i => source.eval input (.inl i)
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    source.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (2^b+2^b) w w ∧
      (∀ lo hi : Fin (2^b), Stable.key raw lo = Stable.key raw hi →
        (sectionRange (readings mz) l.dest lo hi).2 = (inside (Stable.key raw) lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) l.dest lo hi).1
          ((inside (Stable.key raw) lo hi).map (Stable.weight raw))) ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro g t input raw layout physical valid
  have accept : g.eval input (.inr ()) = true := (geometry_valid ..).trans valid
  obtain ⟨es,z,mz,run,ticks,output,unique⟩ :=
    (frame_execute pub mac s m f a L P l base start src g pins x fit space layout physical).2 accept
  obtain ⟨π,rank,payload,position⟩ := sortedFrame_values raw positionsFit
  have read (p : Bank b) : readings mz (l.dest+(finSumFinEquiv p).val) =
      value (fun j => (sortedFrame b k w).eval raw (p,j)) := by
    rw [readings,output]
    simp only [g,geometry_word,word,Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (value_lt _)
  refine ⟨es,z,mz,run,ticks,fun lo hi same => range_read (Stable.key raw) (Stable.weight raw) (readings mz) l.dest π rank
    (fun i => (read (.inl i)).trans (payload i)) (fun i => (read (.inr i)).trans (position i)) lo hi same,unique⟩

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryDirectory.lean
section

/-! # Dynamic chunk descriptors from sorted public-word positions

The first sort computes the rank of every public word. The public chunk descriptor
can therefore use the actual RAM address of its first word and the distance to its
last word, even as sites move across cells. The descriptor sort uses the same
evaluated input frame and retains all the original validity and word outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word

/-- Upstream public word rows, the cell keys of the descriptor rows, numerical
operand wires such as received site bases, and a profile validity wire. -/
abbrev Columns (p d k w : ℕ) (E : Type*) :=
  Stable.Input p k w ⊕ ((Fin (2^d) × Fin k) ⊕ ((E × Fin w) ⊕ Unit))

private abbrev Prepared (p d k w : ℕ) (E : Type*) := Columns p d k w E ⊕ (Bank p × Fin w)

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w : ℕ}

/-- First public RAM payload address, measured from the start of the sorted array. -/
def addressExpr (dest : ℕ) (first : Fin (2^p)) : WidthExpr (E ⊕ Fin (2^p)) :=
  .binary .add (.const dest) (.field (.inr first))

/-- Inclusive number of public words in a nonempty part. -/
def extentExpr (first last : Fin (2^p)) : WidthExpr (E ⊕ Fin (2^p)) :=
  .binary .add (.binary .sub (.field (.inr last)) (.field (.inr first))) (.const 1)

/-- The three expression fields of a public word chunk in the second sort. -/
def publicDescriptor (dest : ℕ) (first last : Fin (2^p)) : Fin 3 → WidthExpr (E ⊕ Fin (2^p)) :=
  ![.const 0,addressExpr dest first,extentExpr first last]

/-- A private chunk descriptor exposes just the geometry's absolute slot address
and common length-header width. -/
def privateDescriptor (slot : E) (header : ℕ) : Fin 3 → WidthExpr (E ⊕ Fin (2^p)) :=
  ![.const 1,.field (.inl slot),.const header]

private def pin (r : (E ⊕ Fin (2^p)) × Fin w) : Prepared p d k w E :=
  r.1.elim (fun e => .inl (.inr (.inr (.inl (e,r.2))))) (fun i => .inr (.inr i,r.2))

private noncomputable def valuesFrame (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    Frame (Prepared p d k w E) (Fin (2^d) × Fin w) :=
  let one := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  ((Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) one).choose).select
    fun ij => ⟨ij.1,ij.2⟩

private theorem valuesFrame_size (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    (valuesFrame (k := k) (w := w) expr).size ≤ 1 + (∑ i, (expr i).nodes)*(100*(w+1)^2) := by
  let leaf := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  have hs := (Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) leaf).choose_spec.1
  have hl (i) : (leaf i).size ≤ (expr i).nodes*(100*(w+1)^2) := by
    simpa only [leaf,Frame.subst_size,Frame.initial_size,zero_add] using (expr i).frame_size w
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [← Finset.sum_mul] at hsum
  exact hs.trans (Nat.add_le_add_left hsum 1)

private theorem valuesFrame_eval (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (z : Prepared p d k w E → Bool) (i : Fin (2^d)) :
    let h := fun r => value fun j => z (pin (r,j))
    (expr i).Fits w h → value (fun j => (valuesFrame expr).eval z (i,j)) = (expr i).eval h := by
  intro h fit
  let leaf := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  have get := (Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) leaf).choose_spec.2
  have hw (j) : (valuesFrame expr).eval z (i,j) = ((expr i).frame w).eval (fun r => z (pin r)) j := by
    rw [valuesFrame,Frame.select_eval,get]
    simp only [leaf,Frame.subst_eval]
    congr 1
    funext r
    exact Frame.initial_eval _ _ _
  simp only [hw]
  exact (expr i).frame_value w (fun r => z (pin r)) fit

private noncomputable def pre (source : Frame σ (Columns p d k w E)) : Frame σ (Prepared p d k w E) :=
  (((sortedFrame p k w).subst (Frame.initial Sum.inl)).withInput).subst source

private noncomputable def descRows (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    Frame (Prepared p d k w E) (Stable.Input d k w) :=
  (valuesFrame expr).withInput.select fun r => r.2.elim
    (fun j => .inl (.inl (.inr (.inl (r.1,j))))) (fun j => .inr (r.1,j))

/-- Global output order consists of the two public word banks, then the two chunk
descriptor banks. Each pair holds sorted payload and inverse position. -/
abbrev Total (p d : ℕ) := (2^p+2^p)+(2^d+2^d)

/-- Fixed joint frame. The public word sort is evaluated once, before any chunk
address is formed. Its payload and both banks of marker positions survive. -/
noncomputable def joint (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) : Frame σ (Outputs (Total p d) w) :=
  let second := (sortedFrame d k w).subst (descRows expr)
  let read (i : Outputs (Total p d) w) : Prepared p d k w E ⊕ (Bank d × Fin w) :=
    i.elim (fun r => (finSumFinEquiv.symm r.1).elim
      (fun j => .inl (.inr (finSumFinEquiv.symm j,r.2))) (fun j => .inr (finSumFinEquiv.symm j,r.2)))
      (fun _ => .inl (.inl (.inr (.inr (.inr ())))))
  (second.withInput.select read).subst (pre source)

/-- Two Batcher frames and one arithmetic expression of constant size per
descriptor word suffice. All incoming geometry gates are charged exactly once. -/
theorem joint_size (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    (joint source expr).size ≤ source.size + (sortedFrame p k w).size + (sortedFrame d k w).size +
      1 + (∑ i, (expr i).nodes)*(100*(w+1)^2) := by
  have hs := valuesFrame_size (k := k) (w := w) expr
  simp only [joint,Frame.subst_size,Frame.select_size,Frame.withInput_size,pre,
    Frame.initial_size,zero_add,descRows]
  omega

/-- Public operand values and actual returned rank words of the first sort. -/
def operands (up : Columns p d k w E → Bool) (π : Equiv.Perm (Fin (2^p))) :
    E ⊕ Fin (2^p) → ℕ :=
  Sum.elim (fun e => value fun j => up (.inr (.inr (.inl (e,j))))) (fun i => (π.symm i).val)

/-- Each bank is located at its static offset in the dense native output array. -/
def outputIndex (r : Bank p ⊕ Bank d) : Fin (Total p d) :=
  finSumFinEquiv (r.map finSumFinEquiv finSumFinEquiv)

private theorem pre_value (source : Frame σ (Columns p d k w E)) (x : σ → Bool) (pnt : Bank p × Fin w) :
    (pre source).eval x (.inr pnt) = (sortedFrame p k w).eval (fun i => source.eval x (.inl i)) pnt := by
  simp only [pre,Frame.subst_eval,Frame.withInput_eval_inr]
  congr 1
  funext i
  exact Frame.initial_eval _ _ _

private theorem pre_input (source : Frame σ (Columns p d k w E)) (x : σ → Bool) (pnt : Columns p d k w E) :
    (pre source).eval x (.inl pnt) = source.eval x pnt := by simp [pre]

/-- The retained validation wire belongs to the upstream geometry frame. -/
theorem joint_valid (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool) :
    (joint source expr).eval x (.inr ()) = source.eval x (.inr (.inr (.inr ()))) := by
  simp [joint,pre_input]

private theorem joint_first (source : Frame σ (Columns p d k w E)) (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (x : σ → Bool) (r : Bank p) (j : Fin w) :
    (joint source expr).eval x (.inl (outputIndex (.inl r),j)) =
      (sortedFrame p k w).eval (fun i => source.eval x (.inl i)) (r,j) := by
  simp [joint,outputIndex,pre_value]

private theorem joint_second (source : Frame σ (Columns p d k w E)) (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (x : σ → Bool) (r : Bank d) (j : Fin w) :
    (joint source expr).eval x (.inl (outputIndex (.inr r),j)) =
      (sortedFrame d k w).eval ((descRows expr).eval ((pre source).eval x)) (r,j) := by
  simp [joint,outputIndex]

/-- Both actual sorting permutations, payload banks and returned-position banks of
the single shared circuit. The descriptor values use the real first-sort positions. -/
theorem joint_values (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool)
    (hp : 2^p ≤ 2^w) (hd : 2^d ≤ 2^w) :
    let up := source.eval x
    let raw := fun i => up (.inl i)
    let key := fun (i : Fin (2^d)) => value fun j => up (.inr (.inl (i,j)))
    let read := fun r => value fun j => (joint source expr).eval x (.inl (outputIndex r,j))
    ∃ π : Equiv.Perm (Fin (2^p)), Monotone (fun u => 2*Stable.key raw (π u)*2^p+(π u).val) ∧
      (∀ u, read (.inl (.inl u)) = Stable.weight raw (π u)) ∧
      (∀ u, read (.inl (.inr u)) = (π.symm u).val) ∧
      ((∀ i, (expr i).Fits w (operands up π)) → ∃ τ : Equiv.Perm (Fin (2^d)),
        Monotone (fun u => 2*key (τ u)*2^d+(τ u).val) ∧
        (∀ u, read (.inr (.inl u)) = (expr (τ u)).eval (operands up π)) ∧
        ∀ u, read (.inr (.inr u)) = (τ.symm u).val) := by
  intro up raw key read
  obtain ⟨π,rank,words,ranks⟩ := sortedFrame_values raw hp
  have first (r : Bank p) : read (.inl r) = value (fun j => (sortedFrame p k w).eval raw (r,j)) :=
    congrArg value (funext fun j => joint_first source expr x r j)
  refine ⟨π,rank,fun u => (first _).trans (words u),fun u => (first _).trans (ranks u),?_⟩
  intro fit
  let z := (pre source).eval x
  let input := (descRows expr).eval z
  have heq : (fun r => value fun j => z (pin (r,j))) = operands up π := by
    funext r
    cases r with
    | inl e => simp [pin,z,operands,pre_input,up]
    | inr i =>
      simp only [pin,Sum.elim_inr,z,pre_value,operands]
      exact ranks i
  have keys (i) : Stable.key input i = key i := by
    simp [Stable.key,input,descRows,z,pre_input,key,up]
  have nums (i) : Stable.weight input i = (expr i).eval (operands up π) := by
    have fit' := heq.symm ▸ fit i
    simpa [Stable.weight,input,descRows,heq] using valuesFrame_eval expr z i fit'
  obtain ⟨τ,order,word,rank'⟩ := sortedFrame_values input hd
  have second (r : Bank d) : read (.inr r) = value (fun j => (sortedFrame d k w).eval input (r,j)) :=
    congrArg value (funext fun j => joint_second source expr x r j)
  exact ⟨τ,by simpa only [keys] using order,fun u => (second _).trans ((word u).trans (nums _)),
    fun u => (second _).trans (rank' u)⟩

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryDescriptors.lean
section

/-! # Three addressed fields for each sparse cell chunk

Public chunks use the returned positions of the first and last words of their
own section. Original boxes use the independently computed site delivery pointer.
Filtering these descriptors by cell gives the exact native chunk table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open Packing.Word RoutingISA.CellPacket CellSparse CellSparse.Packet.Source

/-- Source-word references of a public block, or the upstream absolute received-slot
operand of an original box. Neither alternative contains private factor bytes. -/
inductive Reference (N : ℕ) (E : Type*) where
  | words (first last : Fin N)
  | site (slot : E)
  | blank

variable {C N p d k w : ℕ} {E S : Type*}

-- Only the finite source ordinal is used in the public chunk expressions.
/-- A reference generates exactly three output words for the native dispatcher. -/
def Reference.fields (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    Reference N E → Fin 3 → WidthExpr (E ⊕ Fin (2^p))
  | .words first last => publicDescriptor dest (Markers.dataRow fit first) (Markers.dataRow fit last)
  | .site slot => privateDescriptor slot H
  | .blank => fun _ => .const 0

/-- Concrete three words read by a cell, obtained by evaluating the public
expressions. -/
def Reference.values (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ)
    (ref : Reference N E) : List ℕ := List.ofFn fun j => ((ref.fields fit dest H) j).eval oper

private theorem values_words (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (a b : Fin N) :
    (Reference.words a b).values fit dest H oper =
      [0,dest+oper (.inr (Markers.dataRow fit a)),
       oper (.inr (Markers.dataRow fit b))-oper (.inr (Markers.dataRow fit a))+1] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,publicDescriptor,addressExpr,extentExpr,
    WidthExpr.eval,Op.apply]

private theorem values_site (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (slot : E) :
    (Reference.site slot).values fit dest H oper = [1,oper (.inl slot),H] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,privateDescriptor,WidthExpr.eval]

/-- An unused reserved descriptor is a triple of zeros before the local tally scan. -/
theorem Reference.values_blank (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ) :
    (Reference.blank : Reference N E).values fit dest H oper = [0,0,0] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,WidthExpr.eval]

/-- Word-size checks for every descriptor field and each of its intermediates.
The same check works before selecting any private values or actual permutation. -/
theorem Reference.fits (fit : C+N+C ≤ 2^p) (dest H : ℕ) (up : Columns p d k w E → Bool)
    (π : Equiv.Perm (Fin (2^p))) (ref : Reference N E) (i : Fin 3)
    (endFit : dest+2^p < 2^w) (headerFit : H < 2^w) (one : 1 < 2^w) :
    (ref.fields fit dest H i).Fits w (operands up π) := by
  have hw : w ≠ 0 := by rintro rfl; simp at one
  cases ref with
  | words a b =>
    have ha := (π.symm (Markers.dataRow fit a)).isLt
    have hb := (π.symm (Markers.dataRow fit b)).isLt
    fin_cases i <;> simp [Reference.fields,publicDescriptor,addressExpr,extentExpr,
      WidthExpr.Fits,WidthExpr.eval,Op.apply,operands,hw] <;> omega
  | site s =>
    have hs := ParseBatchSort.value_lt (fun j : Fin w => up (.inr (.inr (.inl (s,j)))))
    fin_cases i <;> simp [Reference.fields,privateDescriptor,WidthExpr.Fits,operands,hw,hs,headerFit]
  | blank => exact Nat.two_pow_pos _

/-- Source references certify the first/last *raw* word at each public prefix.
The site clause checks an individual geometry slot operand. The private body
remains wholly absent from the reference and from all its address arithmetic. -/
inductive Links {Site : Type} (owner : Fin N → Fin C) (c : Fin C) (arg : E → ℕ)
    (slot : Site → ℕ) : ℕ → List (CellSparse.Packet.Source.Part Site) → List (Reference N E) → Prop
  | nil (pos) : Links owner c arg slot pos [] []
  | words {pos : ℕ} {xs : List ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)}
      (a b : Fin N) (nonempty : 0 < xs.length)
      (firstOwner : owner a = c) (lastOwner : owner b = c)
      (first : (((List.finRange N).take a.val).filter fun t => decide (owner t = c)).length = pos)
      (last : (((List.finRange N).take b.val).filter fun t => decide (owner t = c)).length = pos+xs.length-1)
      (rest : Links owner c arg slot (pos+xs.length) ps refs) :
      Links owner c arg slot pos (.publicWords xs :: ps) (.words a b :: refs)
  | site {pos : ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)} (j : Site) (s : E)
      (pointer : arg s = slot j) (rest : Links owner c arg slot pos ps refs) :
      Links owner c arg slot pos (.original j :: ps) (.site s :: refs)

/-- All addresses and lengths in the three-word array coincide with the native
typed source plan, including the variable cell-wide record tail. -/
theorem Links.descriptors {Site : Type} {owner : Fin N → Fin C} {c : Fin C} {arg : E → ℕ}
    {slot : Site → ℕ} {pos : ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)}
    (h : Links owner c arg slot pos ps refs) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (fs : Site → List Factor) (π : Equiv.Perm (Fin (2^p)))
    (sorted : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^p+(π i).val) :
    refs.flatMap (Reference.values fit dest H (Sum.elim arg (fun i => (π.symm i).val))) =
      RoutingISA.CellPacket.descriptors
        (chunks slot H fs (dest+(π.symm (Markers.start fit c)).val+1+pos) ps) := by
  induction h with
  | nil => rfl
  | @words pos xs ps refs a b nonempty firstOwner lastOwner first last rest ih =>
    have ha := (Markers.rank_prefix fit owner c π sorted a firstOwner).trans (congrArg (_ + ·) first)
    have hb := (Markers.rank_prefix fit owner c π sorted b lastOwner).trans (congrArg (_ + ·) last)
    simp only [List.flatMap_cons,values_words,Sum.elim_inr,chunks,RoutingISA.CellPacket.descriptors,
      List.cons_append,List.nil_append,Chunk.descriptor,ha,hb] at ih ⊢
    rw [ih]
    have length_eq (r : ℕ) : r+1+(pos+xs.length-1)-(r+1+pos)+1 = xs.length := by omega
    rw [length_eq]
    simp only [Nat.add_assoc]
  | site j s pointer rest ih =>
    simp only [List.flatMap_cons,values_site,Sum.elim_inl,pointer,chunks,
      RoutingISA.CellPacket.descriptors,List.cons_append,List.nil_append,Chunk.descriptor] at ih ⊢
    rw [ih]

/-- Global sparse descriptor source rows. Triples are adjacent in raw order and
receive the common runtime owner of their part. -/
def descriptorRows (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    List (Fin C × WidthExpr (E ⊕ Fin (2^p))) :=
  parts.flatMap fun z => (List.ofFn (z.2.fields fit dest H)).map (fun e => (z.1,e))

/-- The padded sort reserves exactly three live input words per source part. -/
theorem descriptorRows_length (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    (descriptorRows parts fit dest H).length = 3*parts.length := by
  induction parts with
  | nil => rfl
  | cons hd tl ih => simp [descriptorRows] at ih ⊢; omega

/-- Stable selection keeps all three words of each part and no field from other
cells, even if several parts reference the same static payload. -/
theorem select_descriptors (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (c : Fin C) :
    ((descriptorRows parts fit dest H).filter (fun v => decide (v.1 = c))).map
      (fun v => v.2.eval oper) =
      ((parts.filter (fun v => decide (v.1 = c))).map Prod.snd).flatMap (Reference.values fit dest H oper) := by
  induction parts with
  | nil => rfl
  | cons z ps ih =>
    by_cases eqn : z.1 = c <;>
      simp [descriptorRows,List.ofFn_succ,Reference.values,eqn] at ih ⊢ <;> exact ih

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySchema.lean
section

/-! # Physical row numbering and wiring of both geometry sort inputs

The shared source frame supplies per-word cell and payload pins, a current cell key
for each chunk and the ordinary geometry operand pins. The fixed pin map inserts
all public markers and padding, fans each chunk key to its three adjacent raw rows,
and preserves the numerical geometry operands used by private-slot descriptors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort ParseBatchCounts Packing.Word

/-- Live source fields before inserting sort markers and power-of-two padding. -/
abbrev Pins (N M k w : ℕ) (E : Type*) :=
  (Fin N × (Fin k ⊕ Fin w)) ⊕ ((Fin M × Fin k) ⊕ ((E × Fin w) ⊕ Unit))

/-- Fixed raw ordering of the three fields of all source descriptors. -/
def coords (M : ℕ) : List (Fin M × Fin 3) :=
  (List.finRange M).flatMap fun i => [(i,0),(i,1),(i,2)]

/-- Exactly three sortable scalar words per chunk. -/
theorem coords_length (M : ℕ) : (coords M).length = 3*M := by
  have h (xs : List (Fin M)) :
      (xs.flatMap fun i => ([(i,0),(i,1),(i,2)] : List (Fin M × Fin 3))).length = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons,ih]; omega
  simpa [coords] using h (List.finRange M)

variable {C N M p d k w : ℕ} {E σ : Type*} [Fintype σ] [Fintype E]

private noncomputable def natBit (n : ℕ) (j : Fin k) := (numberWords k).symm (Fin.ofNat (2^k) n) j

private noncomputable def keyPin {T : Type*} {n : ℕ}
    (wire : Fin n → Fin k → T) (r : Markers.Row C n) (j : Fin k) : Expr T :=
  match r with
  | .start c | .stop c => .const (natBit c.val j)
  | .data i => .input (wire i j)
  | .pad => .const (natBit C j)

private def valuePin {T : Type*} {n : ℕ}
    (wire : Fin n → Fin w → T) (r : Markers.Row C n) (j : Fin w) : Expr T :=
  match r with
  | .data i => .input (wire i j)
  | _ => .const false

private noncomputable def field (C N M p d k w : ℕ) (E : Type*) :
    Columns p d k w E → Expr (Pins N M k w E)
  | .inl (i,.inl j) => keyPin (fun a b => .inl (a,.inl b)) (Markers.row C N i.val) j
  | .inl (i,.inr j) => valuePin (fun a b => .inl (a,.inr b)) (Markers.row C N i.val) j
  | .inr (.inl (i,j)) => keyPin (fun z b => .inr (.inl (((coords M)[z.val]).1,b)))
      (Markers.row C (coords M).length i.val) j
  | .inr (.inr x) => .input (.inr (.inr x))

/-- Every source pin is selected wire the actual upstream frame or hardwired to a
single constant bit. Dynamic ownership never changes the circuit or its row count. -/
noncomputable def source (C p d : ℕ) (upstream : Frame σ (Pins N M k w E)) : Frame σ (Columns p d k w E) :=
  upstream.step (field C N M p d k w E)

/-- The descriptor expression in a physical raw lane. The empty cells still have
markers and holes, which carry zero payload. -/
def expression (C d : ℕ) (fit : C+N+C ≤ 2^p) (dest H : ℕ) (ref : Fin M → Reference N E)
    (r : Fin (2^d)) : WidthExpr (E ⊕ Fin (2^p)) :=
  match Markers.row C (coords M).length r.val with
  | .data i => let z := (coords M)[i.val]; (ref z.1).fields fit dest H z.2
  | _ => .const 0

private theorem keyPin_value {T : Type*} {n : ℕ} (wire : Fin n → Fin k → T) (x : T → Bool)
    (owner : Fin n → Fin C) (correct : ∀ i, value (x ∘ wire i) = (owner i).val)
    (r : Markers.Row C n) (fit : C < 2^k) :
    wordValue x (keyPin wire r) = Markers.key owner r := by
  cases r with
  | start c | stop c => simp [wordValue,keyPin,Markers.key,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      Nat.mod_eq_of_lt (c.isLt.trans fit)]
  | data i => exact correct i
  | pad => simp [wordValue,keyPin,Markers.key,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,Nat.mod_eq_of_lt fit]

private theorem valuePin_value {T : Type*} {n : ℕ} (wire : Fin n → Fin w → T) (x : T → Bool)
    (r : Markers.Row C n) : wordValue x (valuePin wire r) = Markers.word (fun i => value (x ∘ wire i)) r := by
  have zero (b : ℕ) : value (fun _ : Fin b => false) = 0 := by induction b <;> simp_all [value]
  cases r <;> simp [valuePin,wordValue,Markers.word,Function.comp_def,
    BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,zero]

/-- Values of the raw words, dynamic keys and retained physical slot operands in
the two geometry sorts. The only semantic inputs concern the actual upstream
pins of the original site and chunk keys. -/
theorem source_values (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (wordOwner : Fin N → Fin C) (partOwner : Fin M → Fin C) (fit : C < 2^k)
    (pw : ∀ i, value (fun j => upstream.eval x (.inl (i,.inl j))) = (wordOwner i).val)
    (pr : ∀ i, value (fun j => upstream.eval x (.inr (.inl (i,j)))) = (partOwner i).val) :
    let z := (source C p d upstream).eval x
    let raw := fun i => z (.inl i)
    let word := fun i => value fun j => upstream.eval x (.inl (i,.inr j))
    (∀ i, Stable.key raw i = Markers.key wordOwner (Markers.row C N i.val)) ∧
    (∀ i, Stable.weight raw i = Markers.word word (Markers.row C N i.val)) ∧
    (∀ i : Fin (2^d), value (fun j => z (.inr (.inl (i,j)))) =
      Markers.key (fun q => partOwner ((coords M)[q.val]).1) (Markers.row C (coords M).length i.val)) ∧
    ∀ y, z (.inr (.inr y)) = upstream.eval x (.inr (.inr y)) := by
  intro z raw word
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun y => ?_⟩
  · simpa only [Stable.key,raw,z,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun a b => .inl (a,.inl b)) (upstream.eval x) wordOwner pw (Markers.row C N i.val) fit
  · simpa only [Stable.weight,raw,z,source,Frame.step_eval,field,wordValue,word,Function.comp_def] using
      valuePin_value (fun a b => .inl (a,.inr b)) (upstream.eval x) (Markers.row C N i.val)
  · simpa only [z,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun q b => .inr (.inl (((coords M)[q.val]).1,b))) (upstream.eval x)
        (fun q => partOwner ((coords M)[q.val]).1) (fun q => pr _) (Markers.row C (coords M).length i.val) fit
  · simp [z,source,field,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

omit [Fintype E] in
/-- Every raw row expression fits before knowing the first sorting permutation. -/
theorem expression_fits (fit : C+N+C ≤ 2^p) (dest H : ℕ) (ref : Fin M → Reference N E)
    (up : Columns p d k w E → Bool) (π : Equiv.Perm (Fin (2^p))) (r : Fin (2^d))
    (space : dest+2^p < 2^w) (header : H < 2^w) (one : 1 < 2^w) :
    (expression C d fit dest H ref r).Fits w (operands up π) := by
  unfold expression
  cases Markers.row C (coords M).length r.val with
  | data i => exact (ref _).fits fit dest H up π _ space header one
  | _ => exact Nat.two_pow_pos _

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryCounts.lean
section

/-! # Computing the two dynamic list counts and the live sparse geometry words

Each site has a fixed number of boxes and a fixed sparse row schema. Two batched
histograms sum these lengths by the actual cell labels. Every word of the live
source table is then a constant, an existing geometry result, or one of those
two list counts. No dynamic cell table is installed as advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ E : Type*} [Fintype σ] [Fintype E] {s C k w N M : ℕ}

/-- A tag is either a moving original site or a hardwired cell. -/
abbrev Owner (s C : ℕ) := Fin s ⊕ Fin C

/-- The numeric sources in the sparse public tape. -/
inductive Atom (E : Type*) (C : ℕ)
  | field (field : E)
  | literal (n : ℕ)
  | boxes (c : Fin C)
  | rows (c : Fin C)

/-- Original site-location pins, upstream evaluated scalar words, and validation. -/
abbrev Input (s k w : ℕ) (E : Type*) := (Fin s × Fin k) ⊕ ((E × Fin w) ⊕ Unit)

private noncomputable def scalar {T : Type*} (w n : ℕ) : Fin w → Expr T := PackedHistogram.fixed (Fin.ofNat (2^w) n)

private theorem scalar_value {T : Type*} (x : T → Bool) (w n : ℕ) (h : n < 2^w) :
    wordValue x (scalar w n) = n := by simp [scalar,PackedHistogram.fixed_value,Nat.mod_eq_of_lt h]

/-- Number of designated entries in all sites owned by this cell. -/
def total (owner : Fin s → Fin C) (n : Fin s → ℕ) (c : Fin C) :=
  ∑ j, if owner j = c then n j else 0

private noncomputable def counts (s C k w : ℕ) (E : Type*) [Fintype E] (n : Fin s → ℕ) :
    Frame (Input s k w E) (Fin C × Fin w) :=
  PackedHistogram.queries (layout (Fin s) (Fin C)) (fun j i => .input (.inl (j,i)))
    (fun j => scalar w (n j)) (fun c => scalar k c.val)

private theorem counts_value (n : Fin s → ℕ) (x : Input s k w E → Bool) (owner : Fin s → Fin C)
    (keys : ∀ j, value (fun i => x (.inl (j,i))) = (owner j).val)
    (small : C < 2^k) (fits : ∀ c, total owner n c < 2^w) (c : Fin C) :
    value (fun i => (counts s C k w E n).eval x (c,i)) = total owner n c := by
  have entry (j : Fin s) : n j < 2^w := by
    have h := Finset.single_le_sum (f := fun a : Fin s => if owner a = owner j then n a else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (by simpa only [total,ite_true] using h : n j ≤ total owner n (owner j)).trans_lt (fits _)
  let K := fun (j : Fin s) i => (StatementCircuit.Expr.input (.inl (j,i)) : Expr (Input s k w E))
  have hk (j) : wordValue x (K j) = (owner j).val := keys j
  have all (a : ℕ) : (∑ j : Fin s, if wordValue x (K j) = a then wordValue x (scalar w (n j)) else 0) < 2^w := by
    simp only [hk,scalar_value x w _ (entry _)]
    by_cases h : a < C
    · have eqn (j : Fin s) : (owner j).val = a ↔ owner j = ⟨a,h⟩ := ⟨fun he => Fin.ext he,fun he => congrArg Fin.val he⟩
      simpa only [eqn,total] using fits ⟨a,h⟩
    · have no (j : Fin s) : (owner j).val ≠ a := by have := (owner j).isLt; omega
      simp [no]
  have read := queries_value (layout (Fin s) (Fin C)) K (fun j => scalar w (n j)) (fun c => scalar k c.val) x all c
  simpa only [counts,K,hk,scalar_value x w _ (entry _),scalar_value x k c.val (c.isLt.trans small),
    Fin.val_inj,total] using read

private abbrev Stage (s C k w : ℕ) (E : Type*) :=
  Input s k w E ⊕ ((Fin C × Fin w) ⊕ (Fin C × Fin w))

private noncomputable def ownerBit (z : Owner s C) (j : Fin k) : Expr (Stage s C k w E) :=
  z.elim (fun v => .input (.inl (.inl (v,j)))) (fun c => scalar k c.val j)

private noncomputable def atomBit (z : Atom E C) (j : Fin w) : Expr (Stage s C k w E) :=
  match z with
  | .field e => .input (.inl (.inr (.inl (e,j))))
  | .literal n => scalar w n j
  | .boxes c => .input (.inr (.inl (c,j)))
  | .rows c => .input (.inr (.inr (c,j)))

private noncomputable def prepare (boxes rows : Fin s → ℕ) (C k w : ℕ) (E : Type*) [Fintype E] :=
  (Crossing.parallelFrame (counts _ C k w E boxes) (counts _ C k w E rows)).withInput

private noncomputable def emit (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) :
    Schema.Pins N M k w E → Expr (Stage s C k w E)
  | .inl (i,.inl j) => ownerBit (data i).1 j
  | .inl (i,.inr j) => atomBit (data i).2 j
  | .inr (.inl (i,j)) => ownerBit (chunk i) j
  | .inr (.inr x) => .input (.inl (.inr x))

/-- Form all public natural words and all chunk cell keys from the true geometry
labels, upstream scalar operands, and the two counts computed by batched sort. -/
noncomputable def frame (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) : Frame σ (Schema.Pins N M k w E) :=
  ((prepare boxes rows C k w E).step (emit data chunk)).subst up

/-- Numerical value of one of the four word sources. -/
def Atom.eval (owner : Fin s → Fin C) (boxes rows : Fin s → ℕ) (field : E → ℕ) : Atom E C → ℕ
  | .field e => field e
  | .literal n => n
  | .boxes c => total owner boxes c
  | .rows c => total owner rows c

/-- Each retained word and the source/descriptor owners are values of the actual
shared frames, with only word-capacity and physical location hypotheses. -/
theorem frame_values (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) (x : σ → Bool)
    (owner : Fin s → Fin C) (keys : ∀ i, value (fun j => up.eval x (.inl (i,j))) = (owner i).val)
    (small : C < 2^k) (bf : ∀ c, total owner boxes c < 2^w) (rf : ∀ c, total owner rows c < 2^w)
    (literals : ∀ i n, (data i).2 = .literal n → n < 2^w) :
    let f := frame up boxes rows data chunk
    let args := fun e => value fun j => up.eval x (.inr (.inl (e,j)))
    (∀ i, value (fun j => f.eval x (.inl (i,.inl j))) = ((data i).1.elim owner id).val) ∧
    (∀ i, value (fun j => f.eval x (.inl (i,.inr j))) = (data i).2.eval owner boxes rows args) ∧
    (∀ i, value (fun j => f.eval x (.inr (.inl (i,j)))) = ((chunk i).elim owner id).val) ∧
    ∀ y, f.eval x (.inr (.inr y)) = up.eval x (.inr y) := by
  intro f args
  let z := (prepare boxes rows C k w E).eval (up.eval x)
  have own (a : Owner s C) : wordValue z (ownerBit a) = (a.elim owner id).val := by
    cases a with
    | inl i => simpa [ownerBit,wordValue,z,prepare,StatementCircuit.Expr.eval] using keys i
    | inr c => exact scalar_value z k c.val (c.isLt.trans small)
  have vals (i) : wordValue z (atomBit (data i).2) = (data i).2.eval owner boxes rows args := by
    cases h : (data i).2 with
    | literal n => exact scalar_value z w n (literals i n h)
    | field e => simp [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval,args]
    | boxes c => simpa [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval] using
        counts_value boxes (up.eval x) owner keys small bf c
    | rows c => simpa [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval] using
        counts_value rows (up.eval x) owner keys small rf c
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun y => ?_⟩
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using own (data i).1)
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using vals i)
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using own (chunk i))
  · simp [f,frame,emit,prepare,StatementCircuit.Expr.eval]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryLiveTemplate.lean
section

/-! # Fixed source pins for all actual public site-word records

One slot per row-code word is selected from the shared record emitter. Its local
count prefix is omitted. Cell headers use the genuine dynamic box and row counts,
and the report vectors retain their fixed list lengths and actual numeric addresses.
Private box bodies contribute no source word and no geometry gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse Packet Packing.BankPacket Packing.Word

variable {E I Orig : Type} {s C : ℕ}
variable {α β γ δ η : Type*}

/-- The static types of the cell's public operand fields. -/
structure Template (E I Orig : Type) (s C : ℕ) where
  /-- Box tags and fixed one-copy crossing metadata, in per-site order. -/
  boxes : Fin s → List (Source.Box Orig)
  /-- Each typed per-site record has a fixed number of scalar arithmetic operands. -/
  format : Fin s → List (RecordCode I)
  /-- Source operand containing this cell's number of private assignment bits. -/
  privateWires : Fin C → E
  /-- Fixed list shapes of the reported gadget subtotals and their address operands. -/
  reports : Fin C → List (List E)

/-- Output word of the shared sparse site-record emitter. -/
abbrev Template.RowPin (T : Template E I Orig s C) := Σ i : Fin s, Fin (tape (T.format i)).length

/-- Numeric fields in the public word table after adjoining the shared row outputs. -/
abbrev Template.Fields (T : Template E I Orig s C) := E ⊕ T.RowPin

/-- The typed sparse directory on the branch determined by the input operand values. -/
def Template.directory (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) : SiteWords.Directory (Fin s) Orig C where
  sites := List.finRange s
  owner := owner
  boxes := T.boxes
  rows i := (T.format i).map (RecordCode.read (fields i))
  privateWires c := args (T.privateWires c)
  reports c := (T.reports c).map (List.map args)

/-- Interpretation of both kinds of upstream word pin. -/
def Template.arguments (T : Template E I Orig s C) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.Fields → ℕ :=
  Sum.elim args fun z => ((tape (T.format z.1))[z.2.val]).eval (fields z.1)

private def reportAtoms (T : Template E I Orig s C) (c : Fin C) : List (Atom T.Fields C) :=
  .literal (T.reports c).length :: (T.reports c).flatMap (fun v =>
    .literal v.length :: v.map (fun e => .field (.inl e)))

private def rowAtoms (T : Template E I Orig s C) (i : Fin s) : List (Atom T.Fields C) :=
  ((List.finRange (tape (T.format i)).length).drop 1).map (fun j => .field (.inr ⟨i,j⟩))

private def group (xs : List α) (owner : α → β) (values : α → List γ) : List (β × γ) :=
  xs.flatMap fun i => (values i).map (Prod.mk (owner i))

/-- Fixed array of geometry pins before adding the cell markers. Input-dependent
labels and operands change values but never change the array length or order. -/
def Template.atoms (T : Template E I Orig s C) : List (Owner s C × Atom T.Fields C) :=
  group (List.finRange C) Sum.inr (fun c => [.field (.inl (T.privateWires c)),.boxes c]) ++
  group (List.finRange s) Sum.inl (fun i => (SiteWords.boxWords (T.boxes i)).map Atom.literal) ++
  group (List.finRange C) Sum.inr (fun c => [.rows c]) ++
  group (List.finRange s) Sum.inl (rowAtoms T) ++ group (List.finRange C) Sum.inr (reportAtoms T)

private theorem group_values (xs : List α) (owner : α → β) (values : α → List γ)
    (f : β → δ) (g : γ → η) : (group xs owner values).map (Prod.map f g) =
      group xs (f ∘ owner) (fun i => (values i).map g) := by
  simp [group,List.map_flatMap,List.map_map,Function.comp_def]

/-- The batched site histogram is the length of the actual stable cell list. -/
theorem merged_length {A : Type*} (owner : Fin s → Fin C) (boxes : Fin s → List A) (c : Fin C) :
    total owner (fun i => (boxes i).length) c = ((SiteWords.owned c owner (List.finRange s)).flatMap boxes).length := by
  have h := Packing.BankBoxOrdinal.table_length (fun i => (owner i).val) boxes c.val
  rw [Packing.BankBoxOrdinal.table_eq_filtered] at h
  simpa only [total,SiteWords.owned,Fin.val_inj] using h.symm

/-- Evaluating every fixed public source word gives the exact typed global sparse
stream, including the dynamic merged list counts. -/
theorem Template.atoms_eval (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) :
    let eval := Atom.eval owner (fun i => (T.boxes i).length) (fun i => (T.format i).length)
      (T.arguments args fields)
    T.atoms.map (Prod.map (Sum.elim owner id) eval) = (T.directory owner args fields).words := by
  intro eval
  let D := T.directory owner args fields
  have hboxes (c) : total owner (fun i => (T.boxes i).length) c = (D.cellBoxes c).length :=
    merged_length owner T.boxes c
  have hrows (c) : total owner (fun i => (T.format i).length) c = (D.cellRecords c).length := by
    simpa [D,Template.directory,SiteWords.Directory.cellRecords] using
      merged_length owner (fun i => (T.format i).map (RecordCode.read (fields i))) c
  have hr (i : Fin s) : (rowAtoms T i).map eval = (D.rows i).flatMap Packet.record := by
    let xs := tape (T.format i)
    have idx : (List.finRange xs.length).map (fun j => xs[j.val].eval (fields i)) = xs.map (WidthExpr.eval (fields i)) := by
      simpa only [List.map_map,List.get_eq_getElem,Function.comp_def] using
        congrArg (List.map (WidthExpr.eval (fields i))) (List.map_get_finRange xs)
    have tail := congrArg (List.drop 1) ((idx.trans (tape_eval (fields i) (T.format i))))
    simpa only [rowAtoms,List.map_map,List.map_drop,Function.comp_def,eval,Atom.eval,arguments,Sum.elim_inr,
      Packet.fieldList,List.drop_succ_cons,List.drop_zero,D,Template.directory,xs] using tail
  have ht (c : Fin C) : (reportAtoms T c).map eval = Packet.fieldList Packet.vector (D.reports c) := by
    simp [reportAtoms,eval,Atom.eval,arguments,D,Template.directory,Packet.fieldList,Packet.vector,
      List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  have head (c : Fin C) : ([.field (.inl (T.privateWires c)),.boxes c] : List (Atom T.Fields C)).map eval =
      [D.privateWires c,(D.cellBoxes c).length] := by simp [eval,Atom.eval,arguments,D,directory,hboxes c]
  have count (c : Fin C) : ([.rows c] : List (Atom T.Fields C)).map eval = [(D.cellRecords c).length] := by
    simp only [List.map_cons,List.map_nil,eval,Atom.eval,hrows]
  have box (i : Fin s) : ((SiteWords.boxWords (T.boxes i)).map Atom.literal).map eval =
      SiteWords.boxWords (T.boxes i) := by simp [eval,List.map_map,Function.comp_def,Atom.eval]
  change _ = D.words
  simp only [atoms,List.map_append,group_values,head,box,count,hr,ht]
  rfl

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryExecute.lean
section

/-! # Simultaneous physical public-word and descriptor arrays

Executing the one advised geometry gate table writes the original-word and chunk
directory intervals. The first sort's returned ranks are the real inputs to address
arithmetic in the second sort. Both kinds of section can be empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w u : ℕ}

/-- The descriptor sort's dense region directly follows the public words and ranks. -/
def descriptorBank (dest p : ℕ) : ℕ := dest+(2^p+2^p)

set_option maxRecDepth 4500 in
/-- Native execution from the actual geometry stripes returns both compact arrays at
their computed addresses, together with the unique trace and full serialization charge. -/
theorem execute_directory (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout)
    (base start : ℕ) (src : Fin u → ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) (hp : 2^p ≤ 2^w) (hd : 2^d ≤ 2^w) :
    let g := joint source expr
    let t := compile g pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let up := source.eval input
    let raw := fun i => up (.inl i)
    let key := fun (i : Fin (2^d)) => value fun j => up (.inr (.inl (i,j)))
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    up (.inr (.inr (.inr ()))) = true →
    (∀ (π : Equiv.Perm (Fin (2^p))) i, (expr i).Fits w (operands up π)) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) ∧
      (∀ i, readings mz (l.dest+(2^p+i.val)) = (π.symm i).val) ∧
      (∀ lo hi : Fin (2^p), Stable.key raw lo = Stable.key raw hi →
        (sectionRange (readings mz) l.dest lo hi).2 = (inside (Stable.key raw) lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) l.dest lo hi).1
          ((inside (Stable.key raw) lo hi).map (Stable.weight raw))) ∧
      (∀ lo hi : Fin (2^d), key lo = key hi →
        (sectionRange (readings mz) (descriptorBank l.dest p) lo hi).2 = (inside key lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) (descriptorBank l.dest p) lo hi).1
          ((inside key lo hi).map fun i => (expr i).eval (operands up π))) ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro g t input up raw key layout physical valid safe
  have accepted : g.eval input (.inr ()) = true := (joint_valid ..).trans valid
  obtain ⟨es,z,mz,run,ticks,output,unique⟩ :=
    (frame_execute pub mac s m f a L P l base start src g pins x fit space layout physical).2 accepted
  obtain ⟨π,rk,wp,rp,hdesc⟩ := joint_values source expr input hp hd
  obtain ⟨τ,rd,wd,rt⟩ := hdesc (safe π)
  have mem (r : Bank p ⊕ Bank d) : readings mz (l.dest+(outputIndex r).val) =
      value (fun j => g.eval input (.inl (outputIndex r,j))) := by
    rw [readings,output]
    exact Nat.mod_eq_of_lt (value_lt _)
  have pos (i : Fin (2^p)) : readings mz (l.dest+(2^p+i.val)) = (π.symm i).val :=
    (mem (.inl (.inr i))).trans (rp i)
  refine ⟨es,z,mz,π,run,ticks,rk,pos,fun lo hi same => range_read _ _ _ l.dest π rk
    (fun i => (mem (.inl (.inl i))).trans (wp i)) pos lo hi same,fun lo hi same => ?_,unique⟩
  apply range_read key _ _ (descriptorBank l.dest p) τ rd _ _ lo hi same
  · intro i
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,Sum.map_inl,
      finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Fin.val_natAdd,Fin.val_castAdd] using
      (mem (.inr (.inl i))).trans (wd i)
  · intro i
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,
      Fin.val_natAdd] using (mem (.inr (.inr i))).trans (rt i)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryArrays.lean
section

/-! # Canonical public and descriptor subsequences of a physical sort return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort Packing.Word RoutingISA.CellPacket

variable {C N p d k w M : ℕ} {E S Orig : Type}

private theorem get_filter {α β : Type*} (xs : List α) (keep : α → Bool) (v : α → β) :
    (((List.finRange xs.length).filter (fun i => keep xs[i.val])).map (fun i => v xs[i.val])) =
      (xs.filter keep).map v := by
  have h := congrArg (fun ys : List α => (ys.filter keep).map v) (List.map_get_finRange xs)
  simpa only [List.filter_map,List.map_map,Function.comp_def,List.get_eq_getElem] using h

private theorem select_eq (rows : List (Fin C × ℕ)) (c : Fin C) :
    (rows.filter (fun r => decide (r.1=c))).map Prod.snd = SiteWords.select c rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih => by_cases h : r.1=c <;> simp [SiteWords.select,h] at ih ⊢ <;> exact ih

/-- The sorted word section of the typed public shape is precisely the public
portion of the private macro packet for this cell. -/
theorem publicArray (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p) (c : Fin C) :
    let owner := fun i : Fin D.words.length => D.words[i.val].1
    let payload := fun i : Fin D.words.length => D.words[i.val].2
    (inside (fun i => Markers.key owner (Markers.row C D.words.length i.val))
      (Markers.start fit c) (Markers.stop fit c)).map
      (fun i => Markers.word payload (Markers.row C D.words.length i.val)) =
    (CellSparse.Packet.Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      CellSparse.Packet.Source.Part.publicBuffer := by
  intro owner payload
  rw [Markers.inside_words]
  exact (get_filter D.words _ Prod.snd).trans ((select_eq D.words c).trans (D.select_words c))

/-- The weighted source-array prefix computed from raw ordinals is exactly the
rank used by a typed span in the public shape. -/
theorem select_prefix (xs : List (Fin C × ℕ)) (c : Fin C) (i : Fin xs.length) :
    (((List.finRange xs.length).take i.val).filter (fun j => decide (xs[j.val].1=c))).length =
      (SiteWords.select c (xs.take i.val)).length := by
  rw [← select_eq,List.length_map]
  have eqn := congrArg (fun ys : List (Fin C × ℕ) => ((ys.take i.val).filter (fun r => decide (r.1=c))).length)
    (List.map_get_finRange xs)
  simpa only [← List.map_take,List.filter_map,List.length_map,Function.comp_def,List.get_eq_getElem] using eqn

/-- First and last public ordinals of the typed block certify the arithmetic
descriptor against the actual stable sort. -/
theorem Links.of_span {raw : List (Fin C × ℕ)} {c : Fin C} {prior : ℕ} {xs : List ℕ}
    (sp : SiteWords.Span raw c prior xs.length) (nonempty : 0 < xs.length)
    {arg : E → ℕ} {slot : Orig → ℕ} {parts : List (CellSparse.Packet.Source.Part Orig)}
    {refs : List (Reference raw.length E)}
    (rest : Links (fun i => raw[i.val].1) c arg slot (prior+xs.length) parts refs) :
    Links (fun i => raw[i.val].1) c arg slot prior (.publicWords xs :: parts)
      (.words sp.first.ordinal sp.last.ordinal :: refs) :=
  .words _ _ nonempty sp.first.owner sp.last.owner
    ((select_prefix raw c sp.first.ordinal).trans sp.first.rank)
    ((select_prefix raw c sp.last.ordinal).trans sp.last.rank) rest

private theorem coord_values (own : Fin M → Fin C) (ref : Fin M → Reference N E)
    (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ) (c : Fin C) :
    ((Schema.coords M).filter (fun r => decide (own r.1 = c))).map
      (fun r => ((ref r.1).fields fit dest H r.2).eval oper) =
    ((List.finRange M).filter (fun i => decide (own i = c))).flatMap
      (fun i => (ref i).values fit dest H oper) := by
  unfold Schema.coords
  generalize List.finRange M = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases eqn : own a = c <;>
      simp [eqn,Reference.values,List.ofFn_succ,ih]


/-- Stable selection in the descriptor bank yields the three evaluated fields of every
selected chunk, including all explicitly reserved blank rows. -/
theorem descriptorSection (fit : C+N+C ≤ 2^p)
    (space : C+(Schema.coords M).length+C ≤ 2^d) (dest H : ℕ)
    (own : Fin M → Fin C) (ref : Fin M → Reference N E) (c : Fin C) (op : E ⊕ Fin (2^p) → ℕ) :
    let down := fun q : Fin (Schema.coords M).length => own ((Schema.coords M)[q.val]).1
    let key := fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val)
    let value := fun i : Fin (2^d) => (Schema.expression C d fit dest H ref i).eval op
    (inside key (Markers.start space c) (Markers.stop space c)).map value =
      (((List.finRange M).filter fun i => decide (own i=c)).map ref).flatMap (Reference.values fit dest H op) := by
  intro down key value
  let data := fun q : Fin (Schema.coords M).length =>
    let z := (Schema.coords M)[q.val]
    ((ref z.1).fields fit dest H z.2).eval op
  have hv (i) : value i = Markers.word data (Markers.row C (Schema.coords M).length i.val) := by
    dsimp only [value,Schema.expression]
    cases Markers.row C (Schema.coords M).length i.val <;> rfl
  rw [funext hv]
  rw [show key = fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val) from rfl,
    Markers.inside_words]
  have lists := get_filter (Schema.coords M) (fun z => decide (own z.1=c))
    (fun z => ((ref z.1).fields fit dest H z.2).eval op)
  rw [lists,coord_values]
  rw [List.flatMap_map]

/-- The descriptor section has no unused triples. It is the native table for
the correctly linked original and public parts, in their canonical order. -/
theorem descriptorArray {Site : Type} (fit : C+N+C ≤ 2^p)
    (space : C+(Schema.coords M).length+C ≤ 2^d) (dest H : ℕ)
    (own : Fin M → Fin C) (owner : Fin N → Fin C) (ref : Fin M → Reference N E)
    (arg : E → ℕ) (slot : Site → ℕ) (fs : Site → List CellSparse.Factor)
    (c : Fin C) (parts : List (CellSparse.Packet.Source.Part Site))
    (linked : Links owner c arg slot 0 parts (((List.finRange M).filter fun i => decide (own i=c)).map ref))
    (π : Equiv.Perm (Fin (2^p)))
    (rank : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^p+(π i).val) :
    let down := fun q : Fin (Schema.coords M).length => own ((Schema.coords M)[q.val]).1
    let key := fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val)
    let value := fun i : Fin (2^d) => (Schema.expression C d fit dest H ref i).eval (Sum.elim arg (fun j => (π.symm j).val))
    (inside key (Markers.start space c) (Markers.stop space c)).map value =
      descriptors (CellSparse.Packet.Source.chunks slot H fs (dest+(π.symm (Markers.start fit c)).val+1) parts) := by
  exact (descriptorSection fit space dest H own ref c _).trans (by
    simpa only [Nat.add_zero] using linked.descriptors fit dest H fs π rank)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end
