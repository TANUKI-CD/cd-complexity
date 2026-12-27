-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PrivatePlacementProof
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.PackedGridRepeat
import OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.DiagonalReportOrder
import OAI.Computability.BorderVNP.RoutingISATypedBudget
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.CellPacketSourceSize
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.CellCQFListMapCost
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows

-- OAI/Computability/BorderVNP/CubeLabelProducerClock.lean
section

/-! # Counting all source slots, including holes, in the public label clock

The terminal internal cable array contains the reserved bands and bank templates at
every shortening step. The exterior layout reserves up to four intervals per original
team/site pair. Deliveries are the compacted nonempty candidates. The cost uses the
original grid size even when many terminal cells are empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open Crossing Shortening Shortening.PublicCapacity Packing TeamScales Filter

/-- A repeated directed Cayley grid uses a single public edge slot per neighbor
and site. Copy multiplicity enlarges widths inside these slots. -/
def gridShape (sites directions : ℕ) : Shape := ⟨sites,sites*directions⟩

/-- Exact site and cable rectangle sizes for the actual initial repeated host. -/
theorem gridShape_physical {D n : ℕ} {P G J : Type} [Group G] [Fintype G] [Fintype J]
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
    (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G) (bits : P → ℕ)
    (slots : ℕ) (room : n ≤ slots) (s h b : ℕ) :
    let N := (GridPlacement.publicGridSlots position step input order bits slots room s h).repeatGrid b
    gridShape (Fintype.card G) (Fintype.card J) = ⟨Fintype.card N.Site,Fintype.card N.Edge⟩ := by
  change gridShape (Fintype.card G) (Fintype.card J) = Shape.mk (Fintype.card G) (Fintype.card (G×J))
  simp [gridShape,Fintype.card_prod]

/-- Static public descriptors of one full producer configuration. The count is in
terms of initial tiles, not the number of occupied terminal cells. -/
theorem producer_count {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (fan rounds extra dirs bins T V : ℕ) (hf : 1 ≤ fan) (seeds : ℕ → ℕ → ℕ)
    (seed : ∀ t j, seeds t j ≤ V*bins) (d : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (hb : 0 < d.block) (fields : d.fields ≤ 2) (room : d.processors*d.literal ≤ d.sites*d.block)
    (sites : d.processors ≤ d.sites) (entries : d.entries ≤ d.teams*d.sites) (grid : d.sites = V)
    (l : Layout) (cells : l.cells ≤ V) (ext : ℕ) (extBound : ext ≤ 4*d.teams*V)
    (cableRows : l.cableCount ≤ (epochRows e fan rounds extra seeds (gridShape V dirs) T).edges + ext)
    (del : l.deliveryCount = (d.directory pp lp).length) :
    let M := max ((epochFactor e fan rounds extra bins)^T) d.teams
    1+l.cells+l.cableCount+l.deliveryCount ≤ (dirs+16)*(V+1)*(M+1) := by
  intro M
  have hi := epochRows_le e hf rounds extra V bins seeds seed (gridShape V dirs) T
  have dat := (d.directory_length_le pp lp).trans (d.candidates_le hb fields room sites entries)
  rw [grid,← del] at dat
  let G := epochFactor e fan rounds extra bins
  have gM : G^T ≤ M := le_max_left ..
  have dM : d.teams ≤ M := le_max_right ..
  have hV : (gridShape V dirs).volume V ≤ (dirs+3)*(V+1) := by
    dsimp [gridShape,Shape.volume]; nlinarith
  have edges : (epochRows e fan rounds extra seeds (gridShape V dirs) T).edges ≤ M*((dirs+3)*(V+1)) :=
    (show _ ≤ (epochRows e fan rounds extra seeds (gridShape V dirs) T).volume V by
      unfold Shape.volume; omega).trans (hi.trans (Nat.mul_le_mul gM hV))
  have traffic : d.teams*V ≤ M*V := Nat.mul_le_mul_right V dM
  have all : 1+l.cells+l.cableCount+l.deliveryCount ≤ 1+V+M*((dirs+3)*(V+1))+12*(M*V) := by
    rw [Nat.mul_assoc 4] at extBound
    omega
  apply all.trans
  nlinarith only [Nat.zero_le M,Nat.zero_le V,Nat.zero_le dirs,Nat.zero_le (dirs*V)]

/-- A clock with global rectangle count charged against the *initial* grid,
allowing for compacted or vacant terminal cells. -/
theorem directoryTicks_le_initial (l : Layout) (m : ℕ → ℕ) (z B V M : ℕ) (hz : l.labels = z+1)
    (h : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1)) :
    directoryTicks l z m ≤ MeanChoice.scanEnvelope (600*B) V M l.labels := by
  apply (directoryTicks_le l m z hz).trans
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 600 h)
    (Nat.pow_le_pow_right (show 0 < l.labels+1 by omega) (show 3 ≤ 6 by decide))
  simpa only [MeanChoice.scanEnvelope,Nat.mul_assoc] using hh

/-- The maximal fixed-slot multiplicity per original tile obeys the sparse
power bound, for both shortening templates and exterior team copies. -/
theorem multiplicity_le {α τ : ℝ} {G K n : ℕ} (hn : 1 ≤ n) (hτ : 0 ≤ τ)
    (hα : α ≤ 1/1000) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ((max (G^epochs τ n) (teams α τ K n) : ℕ) : ℝ) ≤ (n:ℝ)^(1/100 : ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have g := epoch_growth_le (show 1 ≤ (G:ℝ) by exact_mod_cast hG) hn hτ growth
  have k := teams_le hK hn hτ fan
  rw [Nat.cast_max]
  apply max_le
  · exact_mod_cast g.trans (Real.rpow_le_rpow_of_exponent_le hn' (show α/10 ≤ 1/100 by linarith))
  · exact k.trans (Real.rpow_le_rpow_of_exponent_le hn' (show 2*α ≤ 1/100 by linarith))

/-- The native clock of the rectangular source arrays, even before hole
compaction, is eventually strictly below the public §8.1 clock. -/
theorem eventually_producer_clock {α τ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hα' : α ≤ 1/1000) (hτ : 0 ≤ τ) (G K B : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V z : ℕ) (l : Layout) (m : ℕ → ℕ), 1 ≤ r →
      (V:ℝ) ≤ r*(n:ℝ)^(9/10 : ℝ) → l.labels = labelCount α a n → l.labels = z+1 →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(max (G^epochs τ n) (teams α τ K n)+1) →
      (directoryTicks l z m : ℝ) < r*(n:ℝ)^(95/100 : ℝ) := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small (600*B) 1,eventually_ge_atTop 1] with n clk hn
  intro r V z l m hr hV Z hz h
  have b := directoryTicks_le_initial l m z B V _ hz h
  rw [Z] at b
  have top := clk r V _ hr (by simpa only [Nat.cast_one,one_mul] using hV)
    (multiplicity_le hn hτ hα' hG hK growth fan)
  apply lt_of_le_of_lt _ top
  exact_mod_cast b

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelScratch.lean
section

/-! # Allocation and word room for the complete contiguous chooser scratch region -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open TeamScales MeanChoice Filter

/-- Lay out labels, heads, paired nodes, demand and both mean arrays consecutively
starting at `base`, above the geometry and delivery producers. -/
def Layout.placed (l : Layout) (base : ℕ) : Layout :=
  let heads := base+l.cells
  let nodes := heads+l.cells
  let data := nodes+8*l.cableCount
  let cableMean := data+l.cells
  {l with heads,nodes,data,cableMean,dataMean := cableMean+l.labels^2}

/-- One-past-end address of the six arrays, including the output labels. -/
def scratchEnd (l : Layout) (base : ℕ) :=
  base+3*l.cells+8*l.cableCount+l.labels^2+l.labels

/-- Contiguous placement satisfies each disjointness requirement of the native initializer. -/
theorem Layout.allocated_placed (l : Layout) (base : ℕ) (cab : l.cables+l.cableCount*3 ≤ base)
    (del : l.deliveries+l.deliveryCount*7 ≤ base) : Allocated (l.placed base) := by
  constructor <;> dsimp only [Layout.placed] <;> (try rw [pow_two]) <;> omega

/-- Word address immediately following the final populated mean array. -/
theorem Layout.placed_end (l : Layout) (base : ℕ) :
    (l.placed base).dataMean+l.labels = scratchEnd l base := by
  unfold placed scratchEnd; ring

/-- Allocation never needs more words than the initializer's clock allowance. -/
theorem scratchEnd_le_init (l : Layout) (base : ℕ) : scratchEnd l base ≤ base+initTicks l := by
  unfold scratchEnd initTicks
  omega

/-- On the manuscript clock the whole chooser region occupies at most `nr` words
after the geometry and input-array high-water address. -/
theorem scratchEnd_le_polynomial (l : Layout) (base d n r z : ℕ) (m : ℕ → ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (old : base ≤ (2*n*r)^d)
    (clock : (directoryTicks l z m : ℝ) < r*(n:ℝ)^(95/100 : ℝ)) :
    scratchEnd l base ≤ (2*n*r)^(d+2) := by
  let X := 2*n*r
  have two : 2 ≤ X := by
    have hp : 0 < n*r := Nat.mul_pos hn hr
    dsimp [X]; rw [Nat.mul_assoc]; omega
  have hnr : n*r ≤ X := by dsimp [X]; rw [Nat.mul_assoc]; omega
  have pow : (n:ℝ)^(95/100 : ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
      (show (95/100 : ℝ) ≤ 1 by norm_num)
  have cl := clock.le.trans (mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg r))
  have max : directoryTicks l z m ≤ n*r := by rw [mul_comm] at cl; exact_mod_cast cl
  have budget : initTicks l ≤ directoryTicks l z m := Nat.le_add_right ..
  have h₁ : base ≤ X^(d+1) := old.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have h₂ : n*r ≤ X^(d+1) := hnr.trans (Nat.le_self_pow (by omega) _)
  calc
    scratchEnd l base ≤ base+initTicks l := scratchEnd_le_init ..
    _ ≤ X^(d+1)+X^(d+1) := Nat.add_le_add h₁ ((budget.trans max).trans h₂)
    _ = X^(d+1)*2 := by omega
    _ ≤ X^(d+1)*X := Nat.mul_le_mul_left _ two
    _ = _ := (pow_succ X (d+1)).symm

/-- All allocated addresses and all volume and score words fit simultaneously
from a polynomial producer base and the actual clock and volume bounds. -/
theorem eventually_scratch_word {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hξ : 0 ≤ ξ) (B d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r R w base z (l : Layout) (m : ℕ → ℕ),
      1 ≤ r → R ≤ n → logWidth r n^2 ≤ w → base ≤ (2*n*r)^d → l.labels = labelCount α a n →
      (directoryTicks l z m : ℝ) < r*(n:ℝ)^(95/100 : ℝ) →
      inputWidth l m ≤ B*(exterior ξ r n*R+1) →
      scratchEnd l base + wordEnvelope l.labels (inputWidth l m) < 2^w := by
  filter_upwards [eventually_envelope hα a small hξ B (d+2),eventually_ge_atTop 1] with n word hn
  intro r R w base z l m hr hR hw old Z clock volume
  rw [Z]
  exact word r R w _ _ hr hR hw (scratchEnd_le_polynomial l base d n r z m hn hr old clock) volume

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClock.lean
section

/-! # Physical clock of the public grouping passes of Section 8

All cable and delivery rows are charged, including the vacant rows in the
producer's rectangle. Only the compact declaration reader and its installer
depend on the binary word widths. The threshold for the entire grouping
stage is independent of the number of processors and of the stored words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Filter TeamScales

/-- Charges for the descriptor scans in `scheduleGroups`, in native execution
order, excluding the two compact binary header passes. -/
def descriptorTicks (l : LabelIndex.Layout) (m : ℕ → ℕ) (z axes : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) :=
  LabelIndex.directoryTicks l z m +
    (NativeIntervals.setup.slots+(4*l.labels^2+2)+(2+l.cableCount*(NativeIntervals.cableStep.slots+1))) +
    (16+5*axes) +
    (CubeLengths.minSetup.slots+CubeLengths.pivot.slots+axes*(CubeLengths.minBody.slots+1)+2) +
    GroupWeights.checkedTicks g t + (CellBanks.setup.slots+l.cells*15+1) +
    (30+(l.labels*l.labels)*(24+27*axes)) +
    (Transmission.DataWriter.setup.slots+l.deliveryCount*(Transmission.DataWriter.step.slots+1)+5) +
    SharedRows.budget g.groups

/-- The native scalar header installer, compact field decoder and dense column
totals use these two binary widths of the physical header. -/
def declarationTicks (p : HeaderDecode.Layout) (dimension selectorBits : ℕ) :=
  (95+dimension+selectorBits+4*p.cw+4*p.rw) +
    (HeaderDecode.cost p+HeaderTotals.cost p.a (p.d*p.d))

/-- The entire descriptor charge is bounded at the original grid size. The
argument only needs the total number of reserved source rows, even when many
final cells are empty. -/
theorem descriptorTicks_le_envelope (l : LabelIndex.Layout) (m : ℕ → ℕ) (z a B V M : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) (hz : l.labels=z+1)
    (cells : g.cells=l.cells) (groups : t.groups=g.groups) (teams : t.r+1 ≤ g.groups)
    (alphabet : g.groups ≤ l.labels) (rows : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1)) :
    descriptorTicks l m z a g t ≤ MeanChoice.scanEnvelope (2048*(a+1)*B) V M l.labels := by
  let N := 1+l.cells+l.cableCount+l.deliveryCount
  let P := (l.labels+1)^6
  let H := (a+1)*N*P
  have np : 1 ≤ N := by dsimp [N]; omega
  have pp : 1 ≤ P := pow_pos (Nat.zero_lt_succ _) _
  have base : N*P ≤ H := by dsimp [H]; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have nH : N ≤ H := (Nat.le_mul_of_pos_right _ pp).trans base
  have pH : P ≤ H := (Nat.le_mul_of_pos_left _ np).trans base
  have sq : (l.labels+1)^2 ≤ P := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have cube : (l.labels+1)^3 ≤ P := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have lsq : l.labels*l.labels ≤ P := (Nat.mul_self_le_mul_self (Nat.le_succ _)).trans (by simpa only [pow_two] using sq)
  have gsq : g.groups*g.groups ≤ H := (Nat.mul_self_le_mul_self alphabet).trans (lsq.trans pH)
  have gteam : g.groups*(t.r+1) ≤ H := (Nat.mul_le_mul_left _ teams).trans gsq
  have gd : g.groups ≤ H := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans gteam
  have td := teams.trans gd
  have one := np.trans nH
  have ap : (a+1)*P ≤ H := by
    dsimp only [H]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ np)
  have aH : a ≤ H := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pp).trans ap)
  have pA : l.labels*l.labels*a ≤ H := by
    rw [Nat.mul_comm _ a]
    exact (Nat.mul_le_mul (Nat.le_succ _) lsq).trans ap
  have label := (LabelIndex.directoryTicks_le l m z hz).trans
    ((Nat.mul_le_mul_right _ (Nat.le_refl (600*N))).trans (Nat.mul_le_mul_left (600*N) cube))
  have labH : LabelIndex.directoryTicks l z m ≤ 600*H := by
    rw [Nat.mul_assoc] at label
    exact label.trans (Nat.mul_le_mul_left 600 base)
  have sh := SharedRows.budget_le g.groups
  change SharedRows.budget g.groups ≤ 91*(g.groups+1)^2 at sh
  have shH := sh.trans (Nat.mul_le_mul_left 91 ((Nat.pow_le_pow_left (Nat.succ_le_succ alphabet) 2).trans (sq.trans pH)))
  have lc : l.cells ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have le : l.cableCount ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have ld : l.deliveryCount ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have ls := lsq.trans pH
  unfold descriptorTicks
  rw [GroupWeights.checkedTicks_eq _ _ groups,cells,pow_two]
  change LabelIndex.directoryTicks l z m + (28+(4*(l.labels*l.labels)+2)+(2+l.cableCount*23)) +
    (16+5*a)+(24+2+a*11+2)+
    (124+13*g.groups+21*(g.groups*g.groups)+13*l.cells+13*(t.r+1)+12*(g.groups*(t.r+1)))+
    (52+l.cells*15+1)+(30+(l.labels*l.labels)*(24+27*a))+(41+l.deliveryCount*43+5)+
    SharedRows.budget g.groups ≤ _
  have expand : (l.labels*l.labels)*(24+27*a) = 24*(l.labels*l.labels)+27*(l.labels*l.labels*a) := by ring
  rw [expand]
  calc
    _ ≤ 2048*H := by omega
    _ ≤ MeanChoice.scanEnvelope (2048*(a+1)*B) V M l.labels := by
      unfold H MeanChoice.scanEnvelope
      have h := Nat.mul_le_mul_left (2048*(a+1)) (Nat.mul_le_mul_right P rows)
      dsimp only [N,P]
      simpa only [Nat.mul_assoc] using h

/-- Binary work is linear in the installed field width and quadratic in the
symbol alphabet, including every lower-triangle padding cell. -/
theorem declarationTicks_le (p : HeaderDecode.Layout) (n bits w : ℕ) (hn : n ≤ p.a)
    (cw : p.cw ≤ w) (rw : p.rw ≤ w) :
    declarationTicks p n bits ≤ 256*(p.a+bits+1)*(p.d+1)^2*(w+1) := by
  change 95+n+bits+4*p.cw+4*p.rw+
    (77+(4+p.cw*12+1+3+(4+((p.d*p.d*p.a)*(3+(4+p.rw*12+1+3+1+1)+3+1)+1)))+
      (3+p.a*(7*(p.d*p.d)+7))) ≤ _
  calc
    _ ≤ 95+p.a+bits+4*w+4*w+
      (77+(4+w*12+1+3+(4+((p.d*p.d*p.a)*(3+(4+w*12+1+3+1+1)+3+1)+1)))+
        (3+p.a*(7*(p.d*p.d)+7))) := by gcongr
    _ ≤ _ := by
      simp only [pow_two]
      ring_nf
      omega

/-- Simultaneous public and word-dependent bounds. Each term is the sum of
actual native pass allowances. The public part uses the original tile and
reserved-row counts and the local part uses the width of the machine word. -/
theorem eventually_scheduleTicks {α ξ : ℝ} (hα : 0 < α) (a bits B C D : ℕ) (small : α*a < 1/10^6) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V M z w : ℕ) (l : LabelIndex.Layout) (m : ℕ → ℕ)
      (g : GroupWeights.Layout) (t : TeamNative.Layout) (p : HeaderDecode.Layout),
      1 ≤ r → 1 ≤ R → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) → (M:ℝ) ≤ (n:ℝ)^(1/100:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) →
      l.labels=Routing.labelCount a α n → l.labels=z+1 → g.cells=l.cells → t.groups=g.groups →
      t.r+1 ≤ g.groups → g.groups ≤ l.labels → p.d=g.groups → p.a=a →
      p.cw ≤ w → p.rw ≤ w → w ≤ logWidth r n ^ D →
      (descriptorTicks l m z a g t:ℝ) ≤ publicWork a α r n R ∧
      (declarationTicks p (a-1) bits:ℝ) ≤ (512*(a+bits+1):ℕ)*localWork a D α ξ r n R := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small (2048*(a+1)*B) C,eventually_ge_atTop 1] with n bound hn
  intro r R V M z w l m g t p hr hR Vcap Mcap rows Z hz cells groups teams alph d axes cw rw width
  constructor
  · have h := descriptorTicks_le_envelope l m z a B V M g t hz cells groups teams alph rows
    rw [Z] at h
    have cap := (Nat.cast_le (α:=ℝ)).mpr h |>.trans (bound r V M hr Vcap Mcap).le
    unfold publicWork
    norm_num1 at cap ⊢
    linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  · have cap := declarationTicks_le p (a-1) bits w (by omega) cw rw
    let L := logWidth r n^D
    have lp : 1 ≤ L := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
    have wp : w+1 ≤ 2*L := by change w ≤ L at width; omega
    have dz : p.d+1 ≤ Routing.labelCount a α n+R := by omega
    have pos : 1 ≤ Routing.labelCount a α n+R := by omega
    have top := (Nat.pow_le_pow_left dz 2).trans (Nat.pow_le_pow_right pos (by decide : 2≤10))
    have b := cap.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ top) wp)
    rw [axes] at b
    have cast := (Nat.cast_le (α:=ℝ)).mpr b
    push_cast at cast ⊢
    unfold localWork
    dsimp only [L] at cast
    push_cast at cast
    nlinarith only [cast,show 0 ≤ ((512:ℝ)*(a+bits+1))*(exterior ξ r n:ℝ)*(logWidth r n:ℝ)^D by positivity]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedTaskPackets.lean
section

/-! # Typed packet rows from sorted descriptor markers and external bit banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellPacketGeometry
open scoped Classical

variable {Site : Type} (l : Layout) (mem : ℕ → ℕ) (p : ℕ → CellPacket.Placed Site)

/-- The current placed cell with the actual runtime addresses used by the task builder.
The public compact rows and original private box sources retain the geometry sort's order. -/
def Layout.atCell (c : ℕ) : CellPacket.Placed Site :=
  { p c with
    descriptorBase := l.sorted+mem (l.sorted+l.padded+c)+1
    externalBase := mem (l.banks+2*c+1)
    scratchBase := l.scratch+l.scratchStride*c
    burstBase := l.bursts+l.burstStride*c }

/-- The seven-word initializer task of one compact local row. -/
noncomputable def Layout.task (j : ℕ) : TypedBatch.Task :=
  let c := globalCell l mem j
  ⟨(l.atCell mem p c).task,l.call c⟩

/-- The returned sorted interval contains exactly the three words per placed chunk.
The supplied bit extent is the canonical wire extent plus the actual use/count tail. -/
structure Layout.Contents : Prop where
  /-- Stable marker order also holds for a cell with an empty section. -/
  order : ∀ c < l.cells, mem (l.sorted+l.padded+c) < mem (l.sorted+l.padded+(l.stops+c))
  /-- The exact true descriptor section length. -/
  chunks : ∀ c < l.cells, mem (l.sorted+l.padded+(l.stops+c))-mem (l.sorted+l.padded+c)-1 =
    3*(p c).task.chunks.length
  /-- The actual contiguous supplied bank, with its optional real tail and no reserved gap bits. -/
  external : ∀ c < l.cells, mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length

/-- The real inverse-sort section range supplies the chunk count used by the task builder. -/
theorem Layout.Contents.from_sections {b : ℕ} (pad : l.padded=2^b)
    (lo hi : Fin l.cells → Fin (2^b)) (ls : ∀ c, (lo c).val=c.val) (hs : ∀ c, (hi c).val=l.stops+c.val)
    (rank : ∀ c, mem (l.sorted+(2^b+(lo c).val)) < mem (l.sorted+(2^b+(hi c).val)))
    (span : ∀ c, (sectionRange mem l.sorted (lo c) (hi c)).2=3*(p c.val).task.chunks.length)
    (external : ∀ c < l.cells, mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length) :
    l.Contents mem p := by
  refine ⟨fun c hc => ?_,fun c hc => ?_,external⟩
  · simpa [ls,hs,pad,Nat.add_assoc] using rank ⟨c,hc⟩
  · simpa [sectionRange,ls,hs,pad,Nat.add_assoc] using span ⟨c,hc⟩

/-- Seven natural operand words of a typed task row in its native ABI order. -/
def parameters (t : TypedBatch.Task) : List ℕ :=
  [t.cell.descriptorBase,t.cell.descriptorBase+3*t.cell.chunks.length,t.cell.externalBase,t.cell.external.length,
    t.cell.scratchBase,t.cell.burstBase,t.callRow]

private theorem row_parameters (ok : l.Contents mem p) {c : ℕ} (hc : c < l.cells) :
    l.row mem c = parameters ⟨(l.atCell mem p c).task,l.call c⟩ := by
  have span := ok.chunks c hc
  have ord := ok.order c hc
  have ext := ok.external c hc
  have stop : l.sorted+mem (l.sorted+l.padded+(l.stops+c)) =
      l.sorted+mem (l.sorted+l.padded+c)+1+3*(p c).task.chunks.length := by omega
  simp only [Layout.row,parameters,Layout.atCell,CellPacket.Placed.task,stop,ext]
  rfl

/-- Every scalar frame input preceding the published task count survives the producer. -/
theorem Layout.published_field {w : ℕ} (room : l.Room mem w) {k : ℕ} (hn : k ≠ 90)
    (hc : k < 112) : l.published mem (l.frame+k)=mem (l.frame+k) := by
  rw [Layout.published,Function.update_of_ne (by omega : l.frame+k ≠ l.frame+90)]
  apply l.image_outside mem _ le_rfl
  have := room.outputs
  rintro (ha|⟨c,_,ha⟩|ha)
  · omega
  · unfold Layout.call at ha; omega
  · omega

/-- The owner in each global call row is the actual loaded placement owner. -/
theorem Layout.published_owner {w : ℕ} (room : l.Room mem w) {c : ℕ} (hc : c < l.cells) :
    l.published mem (l.call c)=l.owner mem c := by
  have := room.outputs.1
  rw [Layout.published,Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.frame+90)]
  exact l.image_owner mem room hc le_rfl

/-- Any actual typed initializer with these seven scalar fields receives the emitted row. -/
theorem stored_parameters {w : ℕ} (room : l.Room mem w) (after : Memory w)
    (hafter : readings after=l.published mem) {j : ℕ} (hj : j < l.before mem l.cells)
    (t : TypedBatch.Task) (hs : l.row mem (globalCell l mem j)=parameters t) :
    t.Stored after l.tasks j := by
  let c := globalCell l mem j
  obtain ⟨hc,ho,hj'⟩ := global_spec l mem hj
  have fields (b : Fin 7) :
      readings after (l.tasks+7*j+b.val) = (parameters t)[b.val]'(by exact b.isLt) := by
    have hword := l.image_word mem room hc le_rfl ho b
    have ha : l.tasks+7*j+b.val ≠ l.frame+90 := by have := room.outputs.2; omega
    rw [hafter,Layout.published,Function.update_of_ne ha,← hj']
    rw [hword]
    exact List.getElem_of_eq hs (by exact b.isLt)
  have a := fields 0
  have b := fields 1
  have c := fields 2
  have d := fields 3
  have e := fields 4
  have f := fields 5
  have g := fields 6
  simp (config := {decide:=true}) only [Fin.val_zero,Nat.add_zero,parameters,readings,List.getElem_cons_zero] at a
  exact ⟨a,b,c,d,e,f,g⟩

/-- Every word of a genuine placed typed row was stored by the native producer. -/
theorem stored {w : ℕ} (room : l.Room mem w) (ok : l.Contents mem p) (after : Memory w)
    (hafter : readings after=l.published mem) {j : ℕ} (hj : j < l.before mem l.cells) :
    (l.task mem p j).Stored after l.tasks j :=
  stored_parameters l mem room after hafter hj _ (row_parameters l mem p ok (global_spec l mem hj).1)

/-- The three global dispatch fields are preserved after building the compact local tasks. -/
theorem dispatch_frame {w : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hp : (pub 0).val=l.frame) (fields : l.Fields mem) (room : l.Room mem w)
    (hafter : readings after=l.published mem) :
    CellDispatch.Frame.ofMemory pub after = ⟨l.team,l.calls,l.cells⟩ := by
  have keep (k : ℕ) (hk : k < 90) : readings after (l.frame+k)=mem (l.frame+k) := by
    rw [hafter,l.published_field mem room (by omega) (by omega)]
  unfold CellDispatch.Frame.ofMemory
  rw [hp]
  congr 1
  · simpa only [readings,Nat.add_zero] using (keep 0 (by decide)).trans fields.outer.1
  · exact (keep 14 (by decide)).trans fields.outer.2.2.1
  · exact (keep 15 (by decide)).trans fields.outer.2.2.2.1

/-- The owner-indexed dispatch condition is discharged for all globally owned cells by
the true row-to-cell bijection. Only the numeric burst cap remains as a parameter. -/
theorem placedRows {w n : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hp : (pub 0).val=l.frame) (fields : l.Fields mem) (room : l.Room mem w)
    (hafter : readings after=l.published mem)
    (cap : ∀ j < l.before mem l.cells, ((l.task mem p j).cell.burst w).length ≤ TeamScales.width n (1/2)) :
    TypedBatch.PlacedRows pub after (l.task mem p) (l.before mem l.cells) n
      (fun c => TypedBatch.cellInput (l.atCell mem p c)) := by
  apply TypedBatch.PlacedRows.of_placed (l.atCell mem p) _ cap
  rw [dispatch_frame l mem pub after hp fields room hafter]
  intro c hc own
  have ha : (CellDispatch.Frame.mk l.team l.calls l.cells).address c=l.call c := by
    simp [CellDispatch.Frame.address,Layout.call,Nat.add_comm,Nat.mul_comm]
  change readings after ((CellDispatch.Frame.mk l.team l.calls l.cells).address c)=l.team at own
  rw [ha,hafter,l.published_owner mem room hc] at own
  refine ⟨l.before mem c,l.before_strict mem hc own,?_⟩
  simp only [Layout.task,global_at l mem hc own,ha,and_self]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedTaskSupplement.lean
section

/-! # Owned task rows for the actual sidecar-augmented private directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellSparse CellPacket CompactMachine

variable {Site : Type} (l : Layout) (mem : ℕ → ℕ) (p : ℕ → Placed Site)
variable (supp : ℕ → Supplement.Layout) (geom : ℕ → ℕ) (extra : ℕ → List Record)

/-- The actual typed task, after the four reserved descriptors have been patched. -/
noncomputable def augmented (j : ℕ) : TypedBatch.Task :=
  let c := globalCell l mem j
  ⟨Supplement.task (supp c) (l.atCell mem p c) (geom c) (extra c),l.call c⟩

/-- The private macro input includes exactly the genuine supplemental row list. -/
def augmentedInput (c : ℕ) : CellInput :=
  let q := l.atCell mem p c
  ⟨{q.directory with records := q.rows++extra c},q.privateWires,q.external⟩

private theorem supplemented_length (q : Placed Site) (a : Supplement.Layout) (g : ℕ) (xs : List Record) :
    (Supplement.task a q g xs).chunks.length=q.parts.length+3 := by
  simp only [Supplement.task,List.length_append,Supplement.prefixChunks,Packet.Source.chunks_length,
    Supplement.prefixParts,Supplement.tailChunks,List.length_cons,List.length_map,List.length_nil,Placed.parts,
    Packet.Source.plan,List.length_append]

/-- The actual native seven-word task already has the right descriptor range for
the patched packet. The reserve is three descriptors beyond the ordinary plan. -/
theorem augmented_stored {w : ℕ} (room : l.Room mem w) (after : Memory w) (hout : readings after=l.published mem)
    {j : ℕ} (hj : j < l.before mem l.cells) :
    let c := globalCell l mem j
    mem (l.sorted+l.padded+c) < mem (l.sorted+l.padded+(l.stops+c)) →
    mem (l.sorted+l.padded+(l.stops+c))-mem (l.sorted+l.padded+c)-1 = 3*((p c).parts.length+3) →
    mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length →
    (augmented l mem p supp geom extra j).Stored after l.tasks j := by
  intro c ord len ext
  apply stored_parameters l mem room after hout hj
  have end' : l.sorted+mem (l.sorted+l.padded+(l.stops+c)) =
      l.sorted+mem (l.sorted+l.padded+c)+1+3*((p c).parts.length+3) := by omega
  change l.row mem c=parameters ⟨Supplement.task (supp c) (l.atCell mem p c) (geom c) (extra c),l.call c⟩
  simp only [Layout.row,parameters,end',ext]
  rw [supplemented_length]
  rfl

/-- After the genuine prepass each owned global call points to the packet for its
augmented directory. Argument shape and its equality with the typed generator input
come from the physical supplemental chunk construction. -/
theorem augmented_placedRows {w n : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hf : CellDispatch.Frame.ofMemory pub after=⟨l.team,l.calls,l.cells⟩)
    (owners : ∀ c < l.cells, readings after (l.call c)=l.owner mem c)
    (cap : ∀ j < l.before mem l.cells, ((augmented l mem p supp geom extra j).cell.burst w).length ≤ TeamScales.width n (1/2)) :
    TypedBatch.PlacedRows pub after (augmented l mem p supp geom extra) (l.before mem l.cells) n
      (augmentedInput l mem p extra) := by
  refine ⟨?_,cap⟩
  rw [hf]
  intro c hc own
  have ha : (CellDispatch.Frame.mk l.team l.calls l.cells).address c=l.call c := by
    simp [CellDispatch.Frame.address,Layout.call,Nat.add_comm,Nat.mul_comm]
  change readings after ((CellDispatch.Frame.mk l.team l.calls l.cells).address c)=l.team at own
  rw [ha,owners c hc] at own
  refine ⟨l.before mem c,l.before_strict mem hc own,?_⟩
  simp only [augmented,global_at l mem hc own,ha,true_and,augmentedInput]
  exact Supplement.payload_eq (supp c) _ (geom c) (extra c)

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketSupplementalProducerRows.lean
section

/-! # Both supplemental input tables name the same actual owned cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM TypedTaskBuilder CellSparse
open OAI.Computability.BorderVNP.RoutingISA.TypedTaskBuilder (supplemented_length)

variable {Site : Type} {w : ℕ} (l : CellControlRows.Layout)

/-- Four physical control scalars at the global cell number, together with the
address of the last four descriptor triples read from the sorted section markers. -/
def cellLayout (mem : ℕ → ℕ) (c : ℕ) : Supplement.Layout :=
  ⟨l.sorted+mem (l.sorted+l.padded+(l.stops+c))-12,l.supplemental+l.stride*c,
    l.counters+2*c,l.merged+c,l.reportWords⟩

/-- Select the cell in true compact owner order and use the physical sorted geometry,
external bit pointer, scratch and burst bases of the actual seven-word producer. -/
noncomputable def produced (mem : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ)
    (extra : ℕ → List Record) (j : ℕ) : Owned Site :=
  let c := globalCell l.toLayout mem j
  ⟨l.atCell mem p c,cellLayout l mem c,geom c,extra c,l.call c⟩

private theorem before_eq (orig next : ℕ → ℕ) (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    (k : ℕ) (hk : k ≤ l.cells) : l.before next k = l.before orig k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [TypedTaskBuilder.Layout.before,TypedTaskBuilder.Layout.before,ih (by omega),owners k (by omega)]

/-- Native owner compaction at two different stages returns the same original cell
when the two stages read the same ownership words. -/
theorem same_global (orig next : ℕ → ℕ) (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    {j : ℕ} (hj : j < l.before next l.cells) :
    globalCell l.toLayout next j = globalCell l.toLayout orig j := by
  let c := globalCell l.toLayout next j
  obtain ⟨hc,ho,rank⟩ := global_spec l.toLayout next hj
  have own : l.owner orig c=l.team := (owners c hc).symm.trans ho
  have idx : l.before orig c=j := (before_eq l orig next owners c hc.le).symm.trans rank
  exact (idx ▸ global_at l.toLayout orig hc own).symm

set_option maxRecDepth 3000 in
/-- The real compact control table and later seven-word task producer supply both
initial rows of the supplemental scanner. Only the intervening sidecar's preservation
of physical owner/control cells and numeric separation of the task-writer destinations
are needed. The placement's reserved descriptor prefix ends at the computed tail. -/
theorem producer_rows (orig next : ℕ → ℕ) (m : Memory w) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (controlFit : l.Room w) (taskFit : l.toLayout.Room next w)
    (physical : readings m = l.toLayout.published next)
    (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    (held : ∀ j < l.before orig l.cells, ∀ k < 4, next (l.four+4*j+k) = l.published orig (l.four+4*j+k))
    (apart : ∀ j < l.before next l.cells, ∀ k < 4, ¬ l.outputAt (l.four+4*j+k))
    {j : ℕ} (hj : j < l.before next l.cells) :
    let c := globalCell l.toLayout next j
    let o := produced l next p geom extra j
    next (l.sorted+l.padded+c) < next (l.sorted+l.padded+(l.stops+c)) →
    next (l.sorted+l.padded+(l.stops+c))-next (l.sorted+l.padded+c)-1 = 3*((p c).parts.length+3) →
    next (l.offsets+2*l.cables+c)+next (l.tails+c) = (p c).external.length →
    o.typed.Stored m l.tasks j ∧
      WordsAt (readings m) (l.four+4*j) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords] ∧
      o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length = o.layout.tail := by
  intro c o order span wires
  have row := augmented_stored l.toLayout next p (cellLayout l next) geom extra taskFit m physical hj order span wires
  have oldRank := hj.trans_eq (before_eq l orig next owners l.cells le_rfl)
  have ctrl := (CellControlRows.published_rows l orig controlFit oldRank).2
  have same := same_global l orig next owners hj
  rw [←same] at ctrl
  refine ⟨row,?_,?_⟩
  · change WordsAt (readings m) (l.four+4*j) (l.rowFour c)
    intro k
    have lt : k.val < 4 := k.isLt
    let a := l.four+4*j+k.val
    have clear := apart j hj k.val lt
    have frame : a ≠ l.frame+90 := fun eq => clear (.inr (.inr eq))
    rw [physical,TypedTaskBuilder.Layout.published,Function.update_of_ne frame,
      l.toLayout.image_outside next l.cells le_rfl a clear,held j oldRank k.val lt]
    exact ctrl k
  · let q := l.atCell next p c
    have chunks := supplemented_length q (cellLayout l next c) (geom c) (extra c)
    change (prefixChunks q++tailChunks (cellLayout l next c) q (geom c) (extra c)).length = (p c).parts.length+3 at chunks
    rw [List.length_append,show (tailChunks (cellLayout l next c) q (geom c) (extra c)).length = 4 from rfl] at chunks
    rw [CellPacket.descriptors_length]
    change l.sorted+next (l.sorted+l.padded+c)+1+3*(prefixChunks q).length = l.sorted+next (l.sorted+l.padded+(l.stops+c))-12
    omega

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTeamSupplementalClock.lean
section

/-! # Native clock of the complete owned supplemental task preparation and calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellDispatch CellSparse CellSparse.Packet CellMacro.Generator CompactMachine

variable {w count table controls : ℕ} {Site : Type}

/-- The true task data resulting from all the preceding owned supplemental writes. -/
theorem patchedSource (m : Memory w) (owned : ℕ → Owned Site) (frame : ℕ)
    (init : ∀ i < count, Initial (owned i) table controls i m) (alloc : Allocation frame table controls count w owned)
    (i : ℕ) (hi : i < count) : (owned i).typed.cell.Stored (written m (fun j => (owned j).cell) count) := by
  have h := init i hi
  exact typed_stored m (fun j => (owned j).cell) hi (owned i).placed (owned i).geometry
    (owned i).callRow (owned i).extra rfl h.report h.prefixEnd h.stored h.mergeRoom h.original
    h.separateCount (alloc.originals i hi) (alloc.patched i hi)

/-- The actual prepass, seven-word initializer and three-word call-directory allowances,
including the probes of the words published by the initializer. -/
def nativeCharge (owned : ℕ → Owned Site) (f : Frame) (mt : Memory w) (count : ℕ) :=
  17+62*count+TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
      (∑ j ∈ Finset.range count, TypedBatch.rowCharge (fun k => (owned k).typed.cell.cost w) j)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+
      ∑ j ∈ Finset.range count, ((owned j).typed.cell.burst w).length)

/-- The charge uses the initializer's actual source memory and the dispatch frame
read after initialization. This also applies when a native pass repoints the exterior. -/
theorem nativeCharge_of_stored (m : Memory w) (owned : ℕ → Owned Site) (description : ℕ)
    (f : Frame) (mt : Memory w) (hw : 0 < w) (stored : ∀ i < count, (owned i).typed.cell.Stored m)
    (body : ∀ i < count, ∀ j, (owned i).placed.headerWidth+(Source.boxBody ((owned i).placed.factors j)).length ≤ description) :
    nativeCharge owned f mt count ≤ 64+11*f.count+100*count+
      308*(∑ i ∈ Finset.range count, units (owned i).placed (owned i).extra w description) := by
  let q (i : ℕ) := ((owned i).typed.cell.burst w).length
  let charge (i : ℕ) := TypedBatch.rowCharge (fun k => (owned k).typed.cell.cost w) i
  have each (i : ℕ) (hi : i < count) :
      charge i+q i ≤ TypedBatch.fetch.slots+TypedBatch.publish.slots+2+308*units (owned i).placed (owned i).extra w description := by
    obtain ⟨c,_,b⟩ := limits (owned i).placed (owned i).layout (owned i).geometry (owned i).extra
      m description hw (stored i hi) (body i hi)
    have div := Nat.div_le_self (8*units (owned i).placed (owned i).extra w description) w
    change (owned i).typed.cell.cost w ≤ _ at c
    change q i ≤ _ at b
    dsimp only [charge,TypedBatch.rowCharge]
    omega
  have total := Finset.sum_le_sum (s:=Finset.range count) fun i hi => each i (Finset.mem_range.mp hi)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum] at total
  have length : (f.ownedRows mt 0 f.count).length ≤ f.count := (List.length_filter_le ..).trans_eq (List.length_range' ..)
  change 17+62*count+TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+(∑ j ∈ Finset.range count,charge j)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+∑ j ∈ Finset.range count,q j) ≤ _
  norm_num [TypedBatch.loadDirectory,TypedBatch.setup,TypedBatch.fetch,TypedBatch.publish,Code.block,Code.slots,
    readFrame] at total ⊢
  omega

/-- Charge the true sized bursts resulting from the exclusive supplemental tail
patches, using the source image produced by that prepass. -/
theorem nativeCharge_le (m : Memory w) (owned : ℕ → Owned Site) (description frame : ℕ)
    (f : Frame) (mt : Memory w) (hw : 0 < w) (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation frame table controls count w owned)
    (body : ∀ i < count, ∀ j, (owned i).placed.headerWidth+(Source.boxBody ((owned i).placed.factors j)).length ≤ description) :
    nativeCharge owned f mt count ≤ 64+11*f.count+100*count+
      308*(∑ i ∈ Finset.range count, units (owned i).placed (owned i).extra w description) :=
  nativeCharge_of_stored (written m (fun j => (owned j).cell) count) owned description f mt hw
    (patchedSource m owned frame init alloc) body

/-- The true compact row order in the produced tasks charges precisely the same
sum as the all-cell filtered geometry bound. Absolute relocations do not affect lengths. -/
theorem produced_units (l : CellControlRows.Layout) (mem : ℕ → ℕ) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (w description : ℕ) :
    (∑ i ∈ Finset.range (l.before mem l.cells),
      units (produced l mem p geom extra i).placed (produced l mem p geom extra i).extra w description) =
    Cube.TeamRowClock.assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
      (fun c => units (p c.val) (extra c.val) w description) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact TypedTaskBuilder.sum_owned l.toLayout mem (fun c => units (p c) (extra c) w description)

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTeamPreparedPaths.lean
section

/-! # Live operand words and charged histories through the native private-cell stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellDispatch CompactMachine

variable {w count : ℕ} {Site : Type}

/-- The typed-task producer writes only its compact rows, the global call owner
column and its returned row count. -/
theorem task_published_outside (l : TypedTaskBuilder.Layout) (m : ℕ → ℕ) (a : ℕ) (clear : ¬ l.outputAt a) :
    l.published m a = m a := by
  have frame : a ≠ l.frame+90 := fun h => clear (.inr (.inr h))
  rw [TypedTaskBuilder.Layout.published,Function.update_of_ne frame,l.image_outside m l.cells le_rfl a clear]

/-- Read back any genuine live descriptor, reference, source field or guessed bit
that lies outside all three mutation regions. This holds for every private signed
call outcome and includes every intermediate store of the packet preparation. -/
theorem preserved_after_calls {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (l : TypedTaskBuilder.Layout) (m m₁ : Memory w) (owned : ℕ → Owned Site)
    (published : readings m₁=l.published (readings m)) (a : ℕ) (clear : ¬ l.outputAt a)
    (outside : ∀ i < count, (owned i).cell.Outside a ∧ (owned i).typed.Outside w a) :
    let patched := written m₁ (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched (fun i => (owned i).typed) count
    (pub 0).val+15 < 2^w →
    (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w →
    ∀ {s es t mf}, Runs pub mac callOwnedCells s mt es t mf → mf a=m a := by
  intro patched mt frame room s es t mf run
  obtain ⟨_,_,_,_,_,done⟩ := directory_decode frame room run
  rw [done]
  have typed : mt a=patched a :=
    TypedBatch.preserve patched (fun i => (owned i).typed) (i:=0) (Nat.zero_le count) a
      (fun i _ hi => (outside i hi).2)
  have patch : patched a=m₁ a :=
    preserve m₁ (fun i => (owned i).cell) (i:=0) (Nat.zero_le count) a (fun i _ hi => (outside i hi).1)
  rw [typed,patch]
  apply Fin.ext
  change readings m₁ a=readings m a
  rw [published,task_published_outside l _ a clear]

/-- Accepted histories of the combined supplemental prepass, real typed initializer
and signed directory calls fit the actual accumulated sparse charge. The private
tape clock and probe width apply separately to every instruction. -/
theorem within_prepared {table controls n : ℕ} {pub : Arg → Word w}
    (routines : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (owned : ℕ → Owned Site)
    (cells : ℕ → CellInput) (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (width : readings m ((pub 0).val+30)=w) (len : readings m ((pub 0).val+90)=count)
    (base : readings m ((pub 0).val+89)=table) (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls)
    (taskFit : table+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation (pub 0).val table controls count w owned) :
    let rows := fun i => (owned i).typed
    let patched := written m (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched rows count
    let f := Frame.ofMemory pub patched
    let mac := install TypedBatch.cellDriver n routines
    TypedBatch.PlacedRows pub patched rows count n cells → TypedBatch.ControlLayout pub patched rows count →
    f.base+3*f.count ≤ 2^w →
    ∀ bits es, TeamRAM.execute ((prepareArguments.seq callOwnedCells).program.fetch pub mac) ⟨0,s⟩ m bits = some es →
      TeamContraction.Within (nativeCharge owned f mt count) (TeamScales.width n (1/2)) (n^25) es := by
  intro rows patched mt f mac placed control space bits es returned
  obtain ⟨pre,t,prep,cost,flags,_⟩ := prepareArguments_run (pub:=pub) (mac:=mac) s m owned frame pointer width len
    base ctrl taskFit controlFit init alloc
  have ff : Frame.ofMemory pub mt=f := control.survives.1
  have fit : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ space
  have mem := ((CompactBatch.mem_prepared_iff_of (by decide) (by decide) prep
    (mem_choices TypedBatch.cellDriver n routines) (by omega) fit).mp returned).1
  rw [ff] at mem
  obtain ⟨post,hpost,rfl⟩ := Finset.mem_map.mp mem
  have bounded := TypedBatch.directory_within TypedBatch.cellDriver routines placed alloc.typed
    (fun i hi => (init i hi).typedRoom.2) control post hpost
  have ordinary (e : TeamRAM.Event w) (he : e ∈ pre) : e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    have zero := prep.deterministic_extra (by decide) e he
    rw [(flags e he).1]
    exact ⟨by omega,Nat.zero_le _⟩
  change TeamContraction.Within _ _ _ (pre++post)
  refine ⟨?_,fun e he => (List.mem_append.mp he).elim (fun hp => (ordinary e hp).1) (bounded.length e),
    fun e he => (List.mem_append.mp he).elim (fun hp => (ordinary e hp).2) (bounded.choices e)⟩
  rw [VPVNP.RAMBuckets.cost_append]
  exact Nat.add_le_add cost bounded.cost

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorSupplementalCost.lean
section

/-! # Charging the supplemental initializer after native exterior compression -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellSparse Cube.TeamRowClock

variable {Site : Type} {w : ℕ}

/-- The cell placement used by the initializer after the sparse pass publishes
the address and length of its encoded field. -/
def Owned.placed (o : Owned) (l : Layout) (p : Placed Site) : Placed Site :=
  { p with externalBase := o.dest l, external := o.field.bytes }

/-- Updating the exterior preserves the typed public and original-site parts. -/
theorem Owned.placed_parts (o : Owned) (l : Layout) (p : Placed Site) :
    (o.placed l p).parts = p.parts := rfl

/-- The compressed placements still describe the cells in the live geometry sort. -/
theorem supplemental_shape {S : Type} {C : ℕ} {D : CellPacketGeometry.SiteWords.Directory S Site C}
    (l : Layout) (o : Fin C → Owned) (p : Fin C → Placed Site) (shape : TypedBatch.SourceShape p D) :
    TypedBatch.SourceShape (fun c => (o c).placed l (p c)) D :=
  ⟨shape.privateWires,shape.boxes,shape.records,shape.reports⟩

/-- The supplemental task in the same compact slot after publishing its sparse field. -/
def Owned.supplemental (o : Owned) (l : Layout) (src : Supplement.Batch.Owned Site) :
    Supplement.Batch.Owned Site :=
  { src with placed := o.placed l src.placed }

/-- Its seven-word initializer is exactly the task whose row and sources were
established by the native sparse writer. -/
theorem Owned.supplemental_typed (o : Owned) (l : Layout) (src : Supplement.Batch.Owned Site) :
    (o.supplemental l src).typed = o.typed l src.typed := rfl

/-- The compact ordinal selects both the true original supplemental task and
the exterior encoded for its global cell. -/
noncomputable def supplementalRow (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (i : ℕ) : Supplement.Batch.Owned Site :=
  (cells (TypedTaskBuilder.globalCell l.toLayout mem i)).supplemental sl
    (Supplement.Batch.produced l mem p geom extra i)

/-- Read the compact task row, encoded bytes, and original chunk sources from the
native sparse pass's output. The prepass only supplies the old row and its geometry. -/
theorem produced_stored_after (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (before after : Memory w) (i : ℕ) (hi : i < sl.count) :
    let owned := fun j => cells (TypedTaskBuilder.globalCell l.toLayout mem j)
    let tasks := fun j => (Supplement.Batch.produced l mem p geom extra j).typed
    readings after = written sl owned (readings before) sl.count →
      Protected sl owned tasks →
      (tasks i).Stored before sl.tasks i →
      WordsAt (readings before) (tasks i).cell.descriptorBase (descriptors (tasks i).cell.chunks) →
      (∀ c ∈ (tasks i).cell.chunks, c.Stored (readings before)) →
      let task := (supplementalRow l mem sl cells p geom extra i).typed
      task.Stored after sl.tasks i ∧ task.cell.Stored after := by
  intro owned tasks post safe row desc chunks
  exact stored_after sl owned tasks before after post safe i hi row desc chunks

/-- Sum the compressed task units in their physical row order. Relocation of the
descriptor, scratch, and burst addresses does not affect the global cell charge. -/
theorem produced_units (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (w description : ℕ) :
    let rows := supplementalRow l mem sl cells p geom extra
    (∑ i ∈ Finset.range (l.before mem l.cells), Supplement.units (rows i).placed (rows i).extra w description) =
      assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
        (fun c => Supplement.units ((cells c.val).placed sl (p c.val)) (extra c.val) w description) := by
  intro rows
  rw [←Fin.sum_univ_eq_sum_range]
  exact TypedTaskBuilder.sum_owned l.toLayout mem
    (fun c => Supplement.units ((cells c).placed sl (p c)) (extra c) w description)

/-- Bound the supplemental prepass, typed initializer, and dispatch using the
stored sources of the compressed cells and the exact global owner-indexed sum. -/
theorem produced_nativeCharge_le (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (description : ℕ) (f : CellDispatch.Frame) (m mt : Memory w) (hw : 0<w)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells p geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (p c).headerWidth+(Packet.Source.boxBody ((p c).factors j)).length ≤ description) :
    Supplement.Batch.nativeCharge (supplementalRow l mem sl cells p geom extra) f mt (l.before mem l.cells) ≤
      64+11*f.count+100*(l.before mem l.cells)+308*(assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
        (fun c => Supplement.units ((cells c.val).placed sl (p c.val)) (extra c.val) w description)) := by
  rw [←produced_units l mem sl cells p geom extra w description]
  apply Supplement.Batch.nativeCharge_of_stored m _ description f mt hw stored
  intro i hi
  obtain ⟨hc,ho,_⟩ := TypedTaskBuilder.global_spec l.toLayout mem hi
  exact body _ hc ho

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedTaskAllocation.lean
section

/-! # Allocated scratch, burst and source intervals of the owned task scan

Scratch and burst addresses use fixed strides indexed by the original global
cell. Only the live spans are written. The proofs also apply to a packet whose
reserved descriptor rows are updated by the supplemental sidecar prepass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellDispatch

variable (l : Layout) (mem : ℕ → ℕ)

/-- The order of the compact local table is strictly increasing in the global cell ID. -/
theorem global_strict {i j : ℕ} (ij : i < j) (hj : j < l.before mem l.cells) :
    globalCell l mem i < globalCell l mem j := by
  obtain ⟨_,oi,bi⟩ := global_spec l mem (ij.trans hj)
  obtain ⟨_,oj,bj⟩ := global_spec l mem hj
  by_contra! h
  rcases h.eq_or_lt with eqn|lt
  · rw [eqn] at bj; omega
  · have := l.before_strict mem lt oj; omega

/-- An actual read-only source lies before the scratch arena and outside the call table. -/
structure Layout.SourceRange (base len : ℕ) : Prop where
  /-- End of the supplied input. -/
  end_le : base+len ≤ l.scratch
  /-- This source cannot coincide with a call's published pointer or count. -/
  calls : base+len ≤ l.calls ∨ l.calls+3*l.cells ≤ base

/-- Scalar allocation bounds sufficient for all tasks in their actual ownership order. -/
structure Layout.Arenas (w : ℕ) (tasks : ℕ → TypedBatch.Task) : Prop where
  /-- The global owner table fits below the first scratch word. -/
  calls : l.calls+3*l.cells ≤ l.scratch
  /-- The compact task headers fit below the first scratch word. -/
  table : l.tasks+7*l.cells ≤ l.scratch
  /-- All allocated scratch windows end before the retained bursts. -/
  scratch : l.scratch+l.scratchStride*l.cells ≤ l.bursts
  /-- The seven scalar words retain the allocated starts, including after a supplemental update. -/
  starts : ∀ j < l.before mem l.cells,
    (tasks j).callRow=l.call (globalCell l mem j) ∧
    (tasks j).cell.scratchBase=l.scratch+l.scratchStride*globalCell l mem j ∧
    (tasks j).cell.burstBase=l.bursts+l.burstStride*globalCell l mem j
  /-- Every descriptor range used by a real task. -/
  descriptors : ∀ j < l.before mem l.cells, l.SourceRange (tasks j).cell.descriptorBase (3*(tasks j).cell.chunks.length)
  /-- Every actual external input span, including its compact report/use suffix. -/
  external : ∀ j < l.before mem l.cells, l.SourceRange (tasks j).cell.externalBase (tasks j).cell.external.length
  /-- Actual public and private chunk source ranges. -/
  chunks : ∀ j < l.before mem l.cells, ∀ chunk ∈ (tasks j).cell.chunks,
    chunk.endSource ≤ l.scratch ∧ (chunk.endSource ≤ l.calls ∨ l.calls+3*l.cells ≤ chunk.base)
  /-- A sparse task writes only its actual bit length and actual packed word length. -/
  widths : ∀ j < l.before mem l.cells,
    (tasks j).cell.payload.length ≤ l.scratchStride ∧ ((tasks j).cell.burst w).length ≤ l.burstStride

variable {w : ℕ} {tasks : ℕ → TypedBatch.Task} (room : l.Room mem w) (ar : l.Arenas mem w tasks)

include ar in
/-- A source address below scratch and outside the call table survives every task. -/
theorem below {i a : ℕ} (hi : i < l.before mem l.cells) (ha : a < l.scratch)
    (call : a < l.calls ∨ l.calls+3*l.cells ≤ a) : (tasks i).Outside w a := by
  obtain ⟨cr,sr,br⟩ := ar.starts i hi
  have hc := (global_spec l mem hi).1
  have := ar.scratch
  simp only [TypedBatch.Task.Outside,cr,sr,br,Layout.call]
  rcases call with h|h <;> exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩

include ar room

/-- All reads of a later task survive every earlier packet, and all earlier published
output words survive every later task. No copies of unused stride cells are required. -/
theorem allocated : TypedBatch.Allocated w l.tasks (l.before mem l.cells) tasks := by
  have total := l.before_le mem l.cells
  constructor
  · intro i j hij hj a ha
    have hi := hij.trans hj
    rcases ha with h|h|h|⟨u,hu,h⟩
    · apply below l mem ar hi (by have := ar.table; omega)
      rcases room.ownerTasks with z|z
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · have src := ar.descriptors j hj
      apply below l mem ar hi (by have := src.end_le; omega)
      rcases src.calls with z|z <;> omega
    · have src := ar.external j hj
      apply below l mem ar hi (by have := src.end_le; omega)
      rcases src.calls with z|z <;> omega
    · obtain ⟨end',apart⟩ := ar.chunks j hj u hu
      apply below l mem ar hi (by omega)
      rcases apart with z|z <;> omega
  · intro i hi k hk
    obtain ⟨cr,_,br⟩ := ar.starts i hi
    have hc := (global_spec l mem hi).1
    have := ar.calls; have := ar.scratch
    rw [cr,br,Layout.call]
    omega
  · intro i j hij hj a ha
    obtain ⟨ci,si,bi⟩ := ar.starts i (hij.trans hj)
    obtain ⟨cj,sj,bj⟩ := ar.starts j hj
    have ord := global_strict l mem hij hj
    have ciFit := (global_spec l mem (hij.trans hj)).1
    have cjFit := (global_spec l mem hj).1
    have wi := (ar.widths i (hij.trans hj)).2
    have wj := (ar.widths j hj).1
    have sjFit := Nat.mul_le_mul_left l.scratchStride (show globalCell l mem j+1 ≤ l.cells from cjFit)
    have ordered := Nat.mul_le_mul_left l.burstStride (show globalCell l mem i+1 ≤ globalCell l mem j from ord)
    simp only [Nat.mul_succ] at sjFit ordered
    have := ar.scratch; have := ar.calls
    simp only [bi,ci,Layout.call] at ha
    simp only [TypedBatch.Task.Outside,sj,bj,cj,Layout.call]
    rcases ha with h|h|h
    · exact ⟨Or.inr (by omega),Or.inl (by omega),by omega,by omega⟩
    · exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩
    · exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩

/-- Each native initializer obeys its local memory room conditions. -/
theorem task_room {i : ℕ} (hi : i < l.before mem l.cells) : (tasks i).cell.Room w := by
  have hc := (global_spec l mem hi).1
  obtain ⟨_,sr,br⟩ := ar.starts i hi
  obtain ⟨hp,hb⟩ := ar.widths i hi
  have ext := (ar.external i hi).end_le
  have desc := (ar.descriptors i hi).end_le
  have sFit := Nat.mul_le_mul_left l.scratchStride (show globalCell l mem i+1 ≤ l.cells from hc)
  have bFit := Nat.mul_le_mul_left l.burstStride (show globalCell l mem i+1 ≤ l.cells from hc)
  simp only [Nat.mul_succ] at sFit bFit
  have := ar.scratch; have := room.scratch; have := room.bursts
  refine ⟨?_,fun u hu => (ar.chunks i hi u hu).1.trans (by rw [sr]; omega),desc.trans (by rw [sr]; omega),
    Or.inl (ext.trans (by rw [sr]; omega)),Or.inl (by rw [sr,br]; omega),by omega,by rw [sr]; omega,
    by rw [br]; omega,by omega⟩
  by_contra! hn; have hw := Nat.eq_zero_of_le_zero hn; subst w
  have := room.frame
  norm_num at this

/-- Private packet preparation preserves all dispatch fields and every global owner word. -/
theorem control {pub : Arg → Word w} {after : Memory w} (hp : (pub 0).val=l.frame)
    (f : CellDispatch.Frame.ofMemory pub after=⟨l.team,l.calls,l.cells⟩) :
    TypedBatch.ControlLayout pub after tasks (l.before mem l.cells) := by
  constructor
  · intro j hj k hk
    have small : k < 112 := by simp at hk; omega
    have := room.outputs.1
    apply below l mem ar hj (by rw [hp]; have := ar.calls; omega) (Or.inl (by rw [hp]; omega))
  · intro j hj i hi
    rw [f] at hi ⊢
    obtain ⟨cj,sj,bj⟩ := ar.starts j hj
    have hc := (global_spec l mem hj).1
    have := ar.calls; have := ar.scratch
    change i < l.cells at hi
    simp only [CellDispatch.Frame.address,TypedBatch.Task.Outside,sj,bj,cj,Layout.call]
    refine ⟨Or.inl (by omega),Or.inl (by omega),?_,?_⟩ <;> omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyPrivateCallSource.lean
section

/-! # Actual report operands survive the typed cell program and selected cube lookups -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation DiagonalTallyRAM DiagonalTallyMaterialize
open private supplied_unchanged from OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- The actual task-builder, four-word patch prepass, packet initializer and signed private
cell calls preserve the whole indirect input stream. The arithmetic checks use the physical
public descriptor tail, the merged-count allocation and the true per-cell task arena strides. -/
theorem ReportAllocation.supplied_after_calls {w : ℕ} {Site : Type}
    (h : ReportAllocation pre post banks l cs q) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (m m₁ : Memory w) (task : TypedTaskBuilder.Layout) (owned : ℕ → CellPacket.Supplement.Batch.Owned Site)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (published : readings m₁=task.published (readings m))
    (ar : task.Arenas (readings m) w fun i => (owned i).typed)
    (calls : pre.merged ≤ task.calls) (table : pre.merged ≤ task.tasks)
    (end_ : task.bursts+task.burstStride*task.cells ≤ post.start)
    (taskFrame : task.frame=l.frame)
    (supp : ∀ i < task.before (readings m) task.cells,
      pre.merged ≤ (owned i).layout.merged ∧ (owned i).layout.merged<post.start ∧ (owned i).layout.tail+12 ≤ banks.bankStart) :
    let count := task.before (readings m) task.cells
    let patched := CellPacket.Supplement.Batch.written m₁ (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched (fun i => (owned i).typed) count
    (pub 0).val+15<2^w → (CellDispatch.Frame.ofMemory pub mt).base+3*(CellDispatch.Frame.ofMemory pub mt).count ≤ 2^w →
    ∀ {s es t mf}, Runs pub mac callOwnedCells s mt es t mf →
      DiagonalTallyMaterialize.supplied mf (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  intro count patched mt fp room s es t mf run
  apply supplied_unchanged _ _ _ _ _ old
  intro a read
  obtain ⟨lo,middle,_⟩ := h.read_extent zeroLo zeroHi read
  have fpast := h.frameBefore
  have beforePacked : post.start ≤ post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have rc := ar.calls
  have rt := ar.table
  have rs := ar.scratch
  have clear : ¬task.outputAt a := by
    rintro (tasks|⟨c,hc,e⟩|e)
    · omega
    · change a=task.calls+3*c at e
      omega
    · rw [taskFrame] at e
      omega
  apply CellPacket.Supplement.Batch.preserved_after_calls task m m₁ owned published a clear _ fp room run
  intro i hi
  obtain ⟨mergedLo,mergedHi,tail⟩ := supp i hi
  have v := (TypedTaskBuilder.global_spec task (readings m) hi).1
  obtain ⟨c,sr,br⟩ := ar.starts i hi
  obtain ⟨ps,bs⟩ := ar.widths i hi
  have scratch := Nat.mul_le_mul_left task.scratchStride v
  have burst := Nat.mul_le_mul_left task.burstStride v
  rw [Nat.mul_succ] at scratch burst
  refine ⟨⟨by change a≠(owned i).layout.merged; omega,.inr (tail.trans lo)⟩,?_⟩
  simp only [TypedBatch.Task.Outside,sr,br,c,TypedTaskBuilder.Layout.call]
  omega

/-- The actual two-window preservation returned by the native selected-ID lookup keeps
all cell operands in place, even though they lie on both sides of its write region. -/
theorem ReportAllocation.supplied_after_lookup {w : ℕ}
    (h : ReportAllocation pre post banks l cs q) (m mt : Memory w) (count : ℕ)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (vertices : count ≤ post.bound.vertices)
    (preserved : ∀ a, a<post.lookupRows ∨ post.ids+count ≤ a → mt a=m a) :
    DiagonalTallyMaterialize.supplied mt (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  apply supplied_unchanged _ _ _ _ _ old
  intro a read
  obtain ⟨_,middle,_⟩ := h.read_extent zeroLo zeroHi read
  have limit : pre.merged ≤ pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  have gap := h.preBefore
  have ids := (post.lookup_separated vertices).2.2.1
  apply preserved
  change a<post.start ∨ post.ids+count ≤ a
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocatedSuffix.lean
section

/-! # Complete materializer input after appending the owned cube vertices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation DiagonalTallyRAM DiagonalTallyMaterialize

open private reads_ofFn from OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- The allocated descriptor count pays exactly one per cell gadget and weighted copy. -/
theorem cellOperand_count_exact {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cellOperands cs q).length=cs.length*l.gadgets+teamWeighted cs := by
  have end_ := (cells_fold_fields cs q).2.2
  rw [cellEnd_fold,cellEnd] at end_
  omega

theorem ReportAllocation.cellCount (h : ReportAllocation pre post banks l cs q) :
    (cellOperands cs q).length ≤ post.bound.cells*post.bound.gadgets+post.bound.uses := by
  have len : cs.length ≤ post.bound.cells := h.postCells ▸ h.owned_le
  rw [cellOperand_count_exact,h.gadgets]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ len) h.uses

/-- Every five-word descriptor of an owned vertex and every pointer it reaches lies
above the frame's tally pointers, including the slot-82 pointer to literal one. -/
theorem packet_reads_high (f : DiagonalTallyCubeSuffix.Frame)
    (dir trueAddr : ℕ) (ids : Fin f.count → ℕ) (p : ℕ)
    (idLo : dir+45 ≤ f.ids) (zeroLo : dir+45 ≤ f.zeroAddr) (oneLo : dir+45 ≤ trueAddr)
    (rowLo : dir+45 ≤ p) {a : ℕ} (read : operandReads p (f.packetOperands dir trueAddr ids) a) : dir+45 ≤ a := by
  have single {i : Fin f.count} {p' : ℕ} (pp : dir+45 ≤ p')
      (r : operandReads p' [packetOperand f.parameters (f.ids+i.val) f.zeroAddr (dir+82) trueAddr (ids i)] a) :
      dir+45 ≤ a := by
    simp only [operandReads,packetOperand,List.length_cons,List.length_nil,Nat.zero_add,List.mem_singleton,
      exists_eq_left,or_false] at r
    omega
  obtain ⟨i,r⟩ := reads_ofFn p a _ read
  exact single (by omega) r

/-- Read back the cell descriptors and the actual selected vertex IDs in the memory
returned by the native suffix program. Its terminal count fits the fixed alignment
reservation, and none of its source words is a frame pointer rewritten by allocation. -/
theorem ReportAllocation.fullSource {w : ℕ} (h : ReportAllocation pre post banks l cs q)
    (m mt : Memory w) (trueAddr : ℕ) {count : ℕ} (ids : Fin count → ℕ) (vertices : count ≤ post.bound.vertices)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (oneLo : banks.bankStart ≤ trueAddr) (oneHi : trueAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (literalPtr : (m (l.frame+82)).val=trueAddr) (zeroValue : (m l.zeroAddr).val=0)
    (trueValue : (m trueAddr).val=1) (selected : ∀ i : Fin count,(m (post.ids+i.val)).val=ids i)
    (coordFit : ∀ i, l.parameters+ids i<2^w) (wpos : 0<w)
    (image : readings mt=(post.suffixFrame (cellOperands cs q).length count l.zeroAddr l.parameters).image
      l.frame (readings m)) :
    let cells := cellOperands cs q
    let f := post.suffixFrame cells.length count l.zeroAddr l.parameters
    let os := cells++f.packetOperands l.frame trueAddr ids
    DiagonalTallyMaterialize.supplied mt post.fresh post.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ post.bound.operands ∧
      ∀ a, operandReads post.descriptors os a → outsidePointers l.frame a ∧ a≠l.frame+34 := by
  intro cells f os
  have row : q.descriptors=post.descriptors := h.initial ▸ rfl
  have start : f.start=cellEnd cs q := by simp [f,cells,DiagonalTallyCubeSuffix.Frame.start,AfterTasks.suffixFrame,cellEnd,row]
  have old' : DiagonalTallyMaterialize.supplied m f.start f.descriptors cells := by
    rw [start]
    change DiagonalTallyMaterialize.supplied m (cellEnd cs q) post.descriptors (cellOperands cs q)
    rwa [← row]
  have bef := h.frameBefore
  have ext := h.bankBefore
  have limit : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have middle := h.preBefore
  have dst : post.start ≤ f.ids := by
    simp only [f,AfterTasks.suffixFrame,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have ⟨space,sep⟩ := post.suffix_room h.cellCount vertices l.zeroAddr l.parameters
  change f.start+5*count<post.fresh at space
  change f.ids+count<f.start at sep
  have noRead {a : ℕ} (read : operandReads f.descriptors cells a) : banks.bankStart ≤ a :=
    (h.read_extent zeroLo zeroHi (by simpa [f,AfterTasks.suffixFrame,row] using read)).1
  obtain ⟨source,countRead⟩ := f.supplied_after_append m mt l.frame post.fresh trueAddr cells ids image rfl old'
    (fun _ read => by have := noRead read; omega) (by omega) (by omega) sep.le
    (by change l.zeroAddr<f.start; omega) (by omega) (by change l.zeroAddr≠l.frame+35; omega) (by omega)
    literalPtr zeroValue trueValue selected space.le coordFit wpos
  refine ⟨source,?_,?_,?_⟩
  · simpa only [os,List.length_append] using countRead
  · simp only [os,DiagonalTallyCubeSuffix.Frame.packetOperands,List.length_append,List.length_ofFn]
    exact Nat.add_le_add h.cellCount vertices
  · intro a read
    rw [reads_append] at read
    have high : l.frame+45 ≤ a := by
      rcases read with first|packet
      · have := noRead first
        omega
      · apply packet_reads_high f l.frame trueAddr ids (post.descriptors+5*cells.length) (by omega)
          (by change l.frame+45 ≤ l.zeroAddr; omega) (by omega) _ packet
        change l.frame+45 ≤ f.start
        omega
    simp only [outsidePointers]
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallySelectedOperands.lean
section

/-! # Native selection and materialization of all cell and cube operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyAllocation DiagonalTallyMaterialize
open DiagonalTallyPacketEmit DiagonalTallyRAM

/-- Exact bound for the consecutive finite cube lookup and the five-word suffix writer. -/
def selectedOperandsTicks (count width : ℕ) :=
  DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    count*(2*(descStep.slots+1)+11)+(count*width)*(refStep.slots+1+8)+
    (DiagonalTallyCubeSuffix.setup.slots+count*(DiagonalTallyCubeSuffix.step.slots+1)+1+
      (writeFrame 15 62 63 35).slots)

/-- From the real packet bits and owned-vertex triples, execute both consecutive native
programs. The source supplied to the allocator now contains the IDs of those very
selected cube table entries. All previously routed common fields below the fresh
lookup area survive except the designated runtime count. -/
theorem ReportAllocation.selectedOperands {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (a : ReportAllocation pre post banks l cs q) {w n b h K s count : ℕ} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w) (visits : Fin count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (D triples recipes trueAddr table : ℕ)
    (fp : (pub 0).val=l.frame) (vertices : count ≤ post.bound.vertices)
    (digits : argumentWidth n b h K s ≤ post.bound.cubeWidth)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (oneLo : banks.bankStart ≤ trueAddr) (oneHi : trueAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (frameRoom : l.frame+101<post.start) (room : post.fresh<2^w)
    (h47 : (m (l.frame+47)).val=table) (tableFit : table+2^argumentWidth n b h K s ≤ post.start)
    (tableRead : ∀ k<2^argumentWidth n b h K s,(m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (z : (m l.zeroAddr).val=0) (o : (m trueAddr).val=1)
    (banksAt : ∀ i,VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (sourceLo : ∀ i,∀ r∈recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base l.zeroAddr trueAddr<post.start)
    (wordFit : ∀ i,l.parameters+id ((visits i).entry D)<2^w) :
    let packet := {(post.packetFrame count triples recipes l.zeroAddr trueAddr (Fintype.card (Vertex (n+1))))
      with width := argumentWidth n b h K s}
    let cells := cellOperands cs q
    let suffix := post.suffixFrame cells.length count l.zeroAddr l.parameters
    let os := cells++suffix.packetOperands l.frame trueAddr (fun i => id ((visits i).entry D))
    packet.resident (readings pub) (readings m) → packet.Fits (readings m) w l.frame →
    packet.recipeAt (readings m) n b h K s →
    (∀ i, (visits i).tripleAt (readings m) (triples+3*i.val)) →
    suffix.resident l.frame (readings m) →
    ∃ es t mt, Runs pub mac (.seq producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands) bank m es t mt ∧
      traceCost es ≤ selectedOperandsTicks count (argumentWidth n b h K s) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      DiagonalTallyMaterialize.supplied mt post.fresh post.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ post.bound.operands ∧
      (∀ k,operandReads post.descriptors os k → outsidePointers l.frame k ∧ k≠l.frame+34) ∧
      ∀ k, k<post.start → k≠l.frame+35 → mt k=m k := by
  intro packet cells suffix os packetAt packetRoom recipeAt triplesAt suffixAt
  have ⟨_,gap,ids,packed,refs,desc⟩ := post.lookup_separated vertices
  have refRoom : post.lookupRefs+count*argumentWidth n b h K s ≤ post.ids :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left count digits) _).trans gap
  have lower : post.start ≤ post.ids := by simp only [AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have hw : 0<w := by
    by_contra! bad
    have eq : w=0 := by omega
    rw [eq,pow_zero] at room
    omega
  obtain ⟨first,u,mu,run₁,cost₁,selected,keep,tr₁⟩ := producePacketIDs_runs_separated pub mac bank m packet visits id
    table post.ids D packetAt (fp ▸ packetRoom) recipeAt triplesAt banksAt z o sourceLo (fp ▸ h47)
    (fp ▸ suffixAt.2.2.2.1) tableRead tableFit refRoom (by change post.ids+count<2^w; omega)
  have word (k : ℕ) (low : k<post.start) : readings mu k=readings m k :=
    congrArg Fin.val (keep k (.inl low))
  have suffixAt' : suffix.resident (pub 0).val (readings mu) := by
    rw [fp]
    simp only [DiagonalTallyCubeSuffix.Frame.resident,word _ (show l.frame+35<post.start by omega),
      word _ (show l.frame+46<post.start by omega),word _ (show l.frame+44<post.start by omega),
      word _ (show l.frame+71<post.start by omega),word _ (show l.frame+81<post.start by omega),
      word _ (show l.frame+95<post.start by omega)]
    exact suffixAt
  obtain ⟨bound,idSpace⟩ := post.suffix_room a.cellCount vertices l.zeroAddr l.parameters
  obtain ⟨last,t,mt,run₂,cost₂,image,tr₂⟩ := DiagonalTallyCubeSuffix.appendCubeOperands_runs suffix pub mac u mu
    suffixAt' (by rw [fp]; omega) (bound.trans room) (by change post.ids+count<2^w; omega)
  rw [fp] at image
  have prefit : pre.start ≤ post.start := by have := a.preBefore; rw [pre.footprint] at this; omega
  have ptr : (mu (l.frame+82)).val=trueAddr := by
    change readings mu (l.frame+82)=_
    rw [word _ (by omega)]
    have he := packetAt.2.2.2.2.2.2.1
    change (m ((pub 0).val+82)).val=trueAddr at he
    exact fp ▸ he
  have z' : (mu l.zeroAddr).val=0 := (word _ (by omega)).trans z
  have o' : (mu trueAddr).val=1 := (word _ (by omega)).trans o
  have old' := a.supplied_after_lookup m mu count zeroLo zeroHi old vertices keep
  obtain ⟨valid,total,capacity,sep⟩ := a.fullSource mu mt trueAddr (fun i => id ((visits i).entry D)) vertices
    zeroLo zeroHi oneLo oneHi old' ptr z' o' selected wordFit hw image
  refine ⟨first++last,t,mt,run₁.seq run₂,?_,?_,valid,total,capacity,sep,?_⟩
  · rw [show traceCost (first++last)=traceCost first+traceCost last from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add cost₁ cost₂
  · intro e he
    exact (List.mem_append.mp he).elim (tr₁ e) (tr₂ e)
  · intro k low off
    apply Fin.ext
    change readings mt k=readings m k
    rw [image,suffix.image_before _ _ _ off,word k low]
    change k<post.descriptors+5*cells.length
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
