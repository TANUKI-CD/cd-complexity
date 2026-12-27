-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.CubeTeamRowCoverage
import OAI.Computability.BorderVNP.CubeScatterPaddingBanksOutside
import OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.TransmissionChosenPacket
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.DiagonalCommonBranch
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.PrivatePlacementProof
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.RoutingMessages

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockCube.lean
section

/-! # Charging the local cube passes and the packet ID loop

The number of local gadget queries is the vertex count written by the
owned-group traversal. Each strict row emits at most one vertex per trial
scanned by that role. The sum over the executing team's owner fiber bounds
all ID, reference, and five-word increment writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Physical TeamRowClock Finset

private theorem strictVertices_le_trials (n d blocks : ℕ) :
    TeamRows.strictVertices n d blocks ≤ Physical.Owned.packetTrials n d blocks := by
  have bin : d.choose 2 * 2 ≤ d*d := by
    rw [Nat.choose_two_right]
    exact (Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  calc
    TeamRows.strictVertices n d blocks = (d.choose 2*2)^n*2*blocks := by
      unfold TeamRows.strictVertices
      rw [mul_pow]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left bin n))

private theorem trials_le_scan (n d blocks cb : ℕ) :
    Physical.Owned.packetTrials n d blocks ≤ packetScan n d blocks cb := by
  unfold packetScan
  have h := sum_le_sum (s := (univ : Finset (Fin (Physical.Owned.packetTrials n d blocks))))
    (fun i _ => show 1 ≤ 6*n+22+(if Physical.Owned.packetTrialValid i then cb else 1) by omega)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact h.trans (Nat.le_succ _)

/-- Number of physical triples emitted up to the end of the row scan. Its
local cost bound includes precisely the rows owned by the given team. -/
theorem vertexPrefix_le_roleTicks (dispatch : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (n blocks b h K s : ℕ) {d : ℕ} (hd : dispatch.d=d) (axis : Fin (n+1)) :
    TeamRows.vertexPrefix dispatch owner n blocks (dispatch.d*dispatch.d) ≤
      TeamRows.ticks dispatch owner (roleAt
        (physicalRoleTicks blocks b h K s axis : Fin d → Fin d → ℕ)) := by
  subst d
  let role : Fin dispatch.d → Fin dispatch.d → ℕ := physicalRoleTicks blocks b h K s axis
  unfold TeamRows.vertexPrefix TeamRows.ticks
  apply le_trans _ (Nat.le_succ _)
  apply le_trans _ (Nat.le_add_left ..)
  apply sum_le_sum
  intro q hq
  by_cases own : owner (q/dispatch.d)=dispatch.teamID
  · by_cases eq : q/dispatch.d=q%dispatch.d
    · simp [eq]
    · simp only [own,true_and,ite_true,ite_eq_left eq]
      apply le_trans _ (Nat.le_add_left ..)
      let k : Fin (dispatch.d*dispatch.d) := ⟨q,mem_range.mp hq⟩
      have unequal : k.divNat ≠ k.modNat := by
        intro h
        exact eq (congrArg Fin.val h)
      change TeamRows.strictVertices n dispatch.d blocks ≤ roleAt role q
      simp only [roleAt,dite_eq_left (mem_range.mp hq),finProdFinEquiv_symm_apply,role,physicalRoleTicks,checkedRoleTicks]
      apply le_trans _ (Nat.le_add_left ..)
      change TeamRows.strictVertices n dispatch.d blocks ≤ vertexTicks n dispatch.d blocks K h k.divNat k.modNat
      rw [vertexTicks,ite_eq_right unequal]
      exact (strictVertices_le_trials ..).trans (trials_le_scan ..)
  · simp [own]

/-- Charges of the physical reference emitter, selected ID lookup and cube
suffix appender for the number of triples in the actual directory. -/
def packetIDTicks (count width : ℕ) :=
  (DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    count*(2*(DiagonalTallyPacketEmit.descStep.slots+1)+11)+(count*width)*(DiagonalTallyPacketEmit.refStep.slots+1+8)) +
  (DiagonalTallyCubeSuffix.setup.slots+count*(DiagonalTallyCubeSuffix.step.slots+1)+1+(writeFrame 15 62 63 35).slots)

/-- Numeric packet charges include every traversed binary input address. -/
theorem packetIDTicks_eq (count width : ℕ) : packetIDTicks count width = 109+(43+33*width)*count := by
  change (43+19+4+count*(2*(8+1)+11)+(count*width)*(24+1+8))+
    (38+count*(13+1)+1+4) = _
  ring

/-- Constant for a fixed packet format and argument width, uniform in all
alphabet, ownership, packet, and cable counts. -/
def cubeCoefficient (n b h K s width : ℕ) :=
  (44+33*width)*physicalCoefficient n b h K s+100000000

/-- Costs of owned row roles, padding, host scatter and the actual gadget-ID
and tally suffix loops, including the scalar instructions that align the residue
arena. Only the single scan of the public cable list is outside the team
raw volume and the square product-alphabet term. -/
theorem cubeTicks_le {g : GroupWeights.Layout} {t : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
    {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (result : GroupWeights.ScheduleResult g t orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (t.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d=g.groups)
    (ht : dispatch.teamID=team.val) (X s width : ℕ) (positive : 0 < h*b) (alphabet : 0 < g.groups)
    (pass : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (pad : Padding.Layout) (padMem used : ℕ → ℕ)
    (tail : Padding.TailHeader D.1 (fun u : Fin g.groups => mem (t.owners+u.val))
      (Function.Embedding.refl ℕ) team.val pad padMem used blocks b h K s)
    (host : HostScatter.Layout) (hostMem : ℕ → ℕ) (hostTeam : host.team=team.val)
    (hostRows : host.ScheduledCables hostMem (blocks*(h*b)) D.1 (fun u : Fin g.groups => mem (t.owners+u.val))) :
    let owner (u : ℕ) := mem (t.owners+u)
    let count := TeamRows.vertexPrefix dispatch owner n blocks (dispatch.d*dispatch.d)
    let visits := TeamRows.ticks dispatch owner (roleAt (physicalRoleTicks blocks b h K s D.1 :
      Fin g.groups → Fin g.groups → ℕ))
    4+(visits+11)+pad.budget padMem+
      (HostScatter.setup.slots+HostScatter.traversalTicks host hostMem)+packetIDTicks count width+DiagonalTallyRAM.alignTallies.slots ≤
      82*host.count+cubeCoefficient n b h K s width*((g.groups^(n+1))^2+X+1) := by
  intro owner count visits
  let Z := (g.groups^(n+1))^2
  let C := physicalCoefficient n b h K s
  have rows : visits ≤ C*(Z+X) := checkedTeamTicks_le_sq result image team dispatch hd ht X s positive alphabet pass
  have vc : count ≤ visits := by
    exact vertexPrefix_le_roleTicks dispatch owner n blocks b h K s hd D.1
  have cap := (TeamBudget.Layout.le_teamLimit ⟨t.r+1,X,t.totals⟩ _).mp (pass.1 team.val team.isLt)
  have endpoints := host.incident_le_teamLimit hostMem result image team hostTeam hostRows X cap
  have raw := (ownedRaw_le_stored result image team).trans (pass.1 team.val team.isLt)
  have padBits := tail.assigned_le_raw
  have pt : pad.team = team.val := tail.site
  have bt : ∑ k ∈ range pad.count,(pad.assigned padMem k false+pad.assigned padMem k true) ≤
      2*(1000000*X/256) := by
    apply padBits.trans
    simpa only [Function.Embedding.refl_apply,pt,ownedRaw,TeamBudget.Layout.teamLimit,Nat.mul_comm X 1000000] using Nat.mul_le_mul_left 2 raw
  have pcount : pad.count = Z := by
    simp only [Padding.Layout.count,tail.alphabet.1,Z,pow_two]
  have fit : 1000000*X/256 ≤ 1000000*X := Nat.div_le_self ..
  have hpad : pad.budget padMem ≤ 66+130*Z+46000000*X := by
    change 64+2+pad.count*(2*64+2)+23*(∑ k ∈ range pad.count, _) ≤ _
    rw [← pcount]
    omega
  have hhost : HostScatter.setup.slots+HostScatter.traversalTicks host hostMem ≤
      68+82*host.count+44000000*X := by rw [HostScatter.program_ticks]; omega
  have vv := Nat.mul_le_mul_left (43+33*width) (vc.trans rows)
  rw [packetIDTicks_eq]
  have align : DiagonalTallyRAM.alignTallies.slots ≤ 32 := by decide
  change _ ≤ 82*host.count+((44+33*width)*C+100000000)*(Z+X+1)
  calc
    _ ≤ 4+(C*(Z+X)+11)+(66+130*Z+46000000*X)+(68+82*host.count+44000000*X)+
        (109+(43+33*width)*(C*(Z+X)))+32 := by gcongr
    _ ≤ _ := by ring_nf; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockRate.lean
section

/-! # Uniform physical grouping and cube clocks

The public cable sweep is charged to the same reserved cable rows as the
interval producer. The declaration and the owned vertex, padding, host and
query loops fit the word-dependent component of (8.3). All coefficients
and the threshold precede the batch, the frame, and the declaration.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP.BurstRAM

/-- A host-side cable sweep uses at most four times the descriptor charge
because the directed interval pass already spends 23 ticks on each cable. -/
theorem cableSweep_le (l : LabelIndex.Layout) (m : ℕ → ℕ) (z a : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) :
    82*l.cableCount ≤ 4*descriptorTicks l m z a g t := by
  have h : 23*l.cableCount ≤ descriptorTicks l m z a g t := by
    unfold descriptorTicks
    change 23*l.cableCount ≤ LabelIndex.directoryTicks l z m+(28+(4*l.labels^2+2)+(2+l.cableCount*23))+_
      +_+_+_+_+_+_
    omega
  omega

/-- The concrete square-label and exterior volume allowance is absorbed by
the local-work scale. The final one covers an empty assignment to a team. -/
theorem cubeUnits_le_localWork {a D n r R : ℕ} {α ξ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hR : 1 ≤ R) :
    ((Routing.labelCount a α n:ℝ)^2+(exterior ξ r n:ℝ)+1) ≤ 2*localWork a D α ξ r n R := by
  let Z : ℝ := Routing.labelCount a α n
  let X : ℝ := exterior ξ r n
  let L : ℝ := (logWidth r n:ℝ)^D
  have zp : 0 ≤ Z := by dsimp [Z]; positivity
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have rp : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have p : 1 ≤ Z+R := by linarith
  have ps := (pow_le_pow_left₀ zp (show Z ≤ Z+R by linarith) 2).trans
    (pow_le_pow_right₀ p (by decide : 2 ≤ 10))
  have q : 1 ≤ (Z+R)^10 := one_le_pow₀ p
  have lp : 1 ≤ L := one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1)
  have b : X+(Z+R)^10 ≤ (X+(Z+R)^10)*L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left lp (show 0 ≤ X+(Z+R)^10 by positivity)
  change Z^2+X+1 ≤ 2*((X+(Z+R)^10)*L)
  linarith only [ps,q,b,xp]

/-- Apply the producer's actual epoch multiplicity and degree rectangle to
all grouping and cube stages together. The frame-to-frame time estimate for
`scheduleGroups` and the row/ID/cable estimate share these two allowances. -/
theorem eventually_groupingAndCube {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (a bits B C D G K F : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hG : 1 ≤ G) (hK : 1 ≤ K) (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w : ℕ) (l : LabelIndex.Layout) (m : ℕ → ℕ)
      (g : GroupWeights.Layout) (t : TeamNative.Layout) (p : HeaderDecode.Layout),
      1 ≤ r → 1 ≤ R → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(max (G^epochs τ n) (teams α τ K n)+1) →
      l.labels=Routing.labelCount a α n → l.labels=z+1 → g.cells=l.cells → t.groups=g.groups →
      t.r+1 ≤ g.groups → g.groups ≤ l.labels → p.d=g.groups → p.a=a →
      p.cw ≤ w → p.rw ≤ w → w ≤ logWidth r n ^ D →
      ((descriptorTicks l m z a g t+82*l.cableCount:ℕ):ℝ) ≤ 5*publicWork a α r n R ∧
      ((declarationTicks p (a-1) bits + F*(l.labels^2+exterior ξ r n+1):ℕ):ℝ) ≤
        ((512*(a+bits+1)+2*F:ℕ):ℝ)*localWork a D α ξ r n R := by
  filter_upwards [eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,eventually_ge_atTop 1] with n rate hn
  intro r R V z w l m g t p hr hR hV rows Z hz cells groups team groupCount d axes cw rw width
  have hM := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨desc,decl⟩ := rate r R V _ z w l m g t p hr hR hV hM rows Z hz cells groups team groupCount d axes cw rw width
  have cables := Nat.cast_le (α:=ℝ) |>.mpr (cableSweep_le l m z a g t)
  have cube := mul_le_mul_of_nonneg_left (cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR) (Nat.cast_nonneg F)
  rw [← Z] at cube
  push_cast at cables decl ⊢
  constructor <;> linarith only [desc,cables,decl,cube]

/-- The fetched grouping fragment on a well-placed physical frame satisfies
(8.3) uniformly, with the exact trace semantics of the signed assembly. -/
theorem eventually_scheduleGroups_trace {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (a bits B C D G K : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hG : 1 ≤ G) (hK : 1 ≤ K) (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
      (p : Placements) (s t : Bank w) (m mt : Memory w) (es : List (TeamRAM.Event w)),
      let l := LabelIndex.layout (pub 0).val (readings m)
      let header := p.header.decoder p.broadcast
      1 ≤ r → 1 ≤ R → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(max (G^epochs τ n) (teams α τ K n)+1) →
      l.labels=Routing.labelCount a α n → l.labels=z+1 → p.groups.cells=l.cells → p.teams.groups=p.groups.groups →
      p.teams.r+1 ≤ p.groups.groups → p.groups.groups ≤ l.labels → p.header.d=p.groups.groups → p.header.a=a →
      header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n ^ D →
      AtEntries pub mac (passes pub mac z (a-1) bits m p) s m →
      Runs pub mac (scheduleGroups (a-1) bits) s m es t mt →
      (traceCost es:ℝ) ≤ publicWork a α r n R+((512*(a+bits+1):ℕ):ℝ)*localWork a D α ξ r n R := by
  filter_upwards [eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,eventually_ge_atTop 1] with n rate hn
  intro r R V z w pub mac p s t m mt es l header hr hR hV rows Z hz cells groups team groupCount d axes cw rw width ready run
  have hM := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨desc,decl⟩ := rate r R V _ z w l (readings m) p.groups p.teams header hr hR hV hM rows Z hz cells groups
    team groupCount d axes cw rw width
  have actual := Nat.cast_le (α:=ℝ) |>.mpr (scheduleGroups_traceCost pub mac z (a-1) bits p ready run)
  change (traceCost es:ℝ) ≤ ((descriptorTicks l (readings m) z p.header.a p.groups p.teams +
    declarationTicks header (a-1) bits:ℕ):ℝ) at actual
  rw [axes,Nat.cast_add] at actual
  exact actual.trans (add_le_add desc decl)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockTally.lean
section

/-! # Charging the aligned tally and final lead-team reader

Sparse work is counted on the physically emitted cell reports and owned
vertices. The remaining work processes the complete rectangular table of
team subtotals. Both that rectangle and the lead team's exact staged reader
fit one fixed polynomial in the chosen reader charge and the number of teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports
open ResidueRates DiagonalResidueRAM Filter

/-- Sparse, rectangular and fixed scalar charges of the complete aligned
arena. The count and the materializer's bit visits use the actual record list. -/
theorem alignedWork_le (a : Arena) {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pubWords powers w : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (count : a.count=(cellOperands cs q ++ List.ofFn record).length)
    (width : a.width ≤ w) :
    let os := cellOperands cs q ++ List.ofFn record
    alignTallies.slots+allocateTallies.slots+a.work w os ≤
      64*(pubWords+powers+vertices)+512*(a.teams+1)*(a.dim+1)*(w+1) := by
  intro os
  have mat := materialize_charge cs q vertices record cube pubWords powers countFields use
  have simple : a.count ≤ pubWords+powers+vertices := by
    rw [count,List.length_append,List.length_ofFn,(actual_operand_sizes cs q).1]
    rw [Nat.mul_add] at countFields
    omega
  change 16+21*os.length+8*(os.map fun o => o.digits.length).sum+1 ≤ 16+1+21*pubWords+29*(powers+vertices) at mat
  change 14+49+(16+21*os.length+8*(os.map fun o => o.digits.length).sum+1+(11+4*a.dim+1)+
    (19+22+20+18+(13*a.count+3)+(8*(a.teams*a.dim)*(a.width+1)+8)+(6*a.dim+1)+((5*a.teams+8)*a.dim+1))+
    19+10*(a.dim*w)+1) ≤ _
  calc
    _ ≤ 14+49+(17+21*pubWords+29*(powers+vertices)+(11+4*a.dim+1)+
      (19+22+20+18+(13*(pubWords+powers+vertices)+3)+(8*(a.teams*a.dim)*(w+1)+8)+(6*a.dim+1)+
      ((5*a.teams+8)*a.dim+1))+19+10*(a.dim*w)+1) := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- Aligned allocation and all tally stages execute on the emitted count/use
descriptors and vertex suffix. The serialized words are the exact natural
team sums. The sparse bound counts only occupied descriptors and bits. -/
theorem aligned_natural_run {w : ℕ} (a : Arena) {l : ReportLayout} (cs : List (ReportCell l))
    (q : ReportCursor) (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pubWords powers : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (ptr : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ) :
    let os := cellOperands cs q ++ List.ofFn record
    a.alignedSeed pub m ptr → ∀ fit : a.Fits w (pub 0).val, (pub 0).val+101 < 2^w →
    supplied m a.fresh ptr os →
    (∀ j, operandReads ptr os j → outsidePointers (pub 0).val j ∧ j≠(pub 0).val+34) →
    (∀ j, a.raw≤j → j<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val j ∧ j≠(pub 0).val+34) →
    os.length=a.count → (∀ o∈os,o.pair.1<a.dim) →
    DiagonalTallyBits.WordsAt m a.raw (broadcast a.width rows) →
    (∀ c,a.localRow os c.val=rows ⟨a.team,fit.team⟩ c) →
    (∀ i c,rows i c<2^a.width) → (∀ c,∑ i, rows i c<2^w) →
    ∃ es t m', Runs pub mac alignedAllocateAndEvaluate s m es t m' ∧
      traceCost es ≤ 64*(pubWords+powers+vertices)+512*(a.teams+1)*(a.dim+1)*(w+1) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j))=word w (((∑ i,rows i c).testBit j).toNat) := by
  intro os seed fit header ops opSep rawSep count coords bits localCounts rowFit sumFit
  obtain ⟨es,t,mt,run,cost,trace,out⟩ := alignedAllocateAndEvaluate_natural_runs a pub mac s m os ptr rows
    seed fit header ops opSep rawSep count coords bits localCounts rowFit sumFit
  exact ⟨es,t,mt,run,cost.trans (alignedWork_le a cs q vertices record cube pubWords powers w
    countFields use count.symm fit.width),trace,out⟩

/-- The exact lead-team staging and gate/guess scan fit the same charge as
the selected finite-field verifier. The other teams' seven instructions
fit the same upper bound. -/
theorem leadTicks_le (x : ReaderSizes) (k v : ℕ) (hv : v ≤ x.guessBits) :
    max 7 (6+(prepareTicks x.publicBits k x.word+ticks k v)) ≤ 7+x.stagedCharge k := by
  let B := x.publicBits+x.guessBits+k+x.word
  have h := staged_ticks_le (u:=x.publicBits) (k:=k) (v:=v) (w:=x.word) (B:=B)
    (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega)
  dsimp only [ReaderSizes.stagedCharge]
  dsimp only [B] at h
  omega

/-- For either physical team role, every returning actual lead fragment is
charged to its staged certificate. The word-room and source premises are
needed only for the reader invoked on team zero. -/
theorem lead_traceCost {w u v k : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (x : ReaderSizes) (hu : u=x.publicBits) (hw : w=x.word) (hv : v ≤ x.guessBits)
    (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : VPVNP.BooleanTranscript.Circuit (Fin u ⊕ Fin v) k) (bits : Fin u → Bool)
    (zero : mem (pub 0).val = 0 → DiagonalResidueRAM.Layout base start dense src v k w ∧ (pub 0).val+30<2^w ∧
      packFrame pub mem dense start (6+3*k+u) ∧
      DiagonalTallyBits.WordsAt mem dense ((payload w base start c src).map wordBits) ∧
      ∀ i, mem (src i)=wordBit w (bits i))
    {es t mt} (run : Runs pub mac leadEntry s mem es t mt) : traceCost es ≤ 7+x.stagedCharge k := by
  have bound := leadTicks_le x k v hv
  by_cases h : mem (pub 0).val = 0
  · obtain ⟨L,frameFit,pack,advice,source⟩ := zero h
    obtain ⟨_,_,_,cost,_⟩ := lead_zero_ticks pub mac s mem base start dense src c bits L frameFit pack advice source h run
    rw [cost,hu,hw]
    exact (le_max_right ..).trans bound
  · rw [(lead_other_ticks h run).1]
    exact (le_max_left ..).trans bound

/-- Actual rectangular word work and the final reader fit one polynomial of
the stage certificate. The public pin and count input widths cover every
local coordinate when the transmitted subtotal has at least one bit. -/
theorem readerRectangle_le (x : ReaderSizes) (k R : ℕ) (tally : 1 ≤ x.tally) :
    512*(R+1)*(x.h+x.labels+1)*(x.word+1) + (7+x.stagedCharge k) ≤
      1024*(R+1)*(x.stagedCharge k+1)^2 := by
  let C := x.stagedCharge k
  have dim0 : x.h+x.labels ≤ (x.h+x.labels)*x.tally := Nat.le_mul_of_pos_right _ tally
  have dim : x.h+x.labels ≤ C := by dsimp only [C,ReaderSizes.stagedCharge,ReaderSizes.publicBits]; omega
  have word : x.word ≤ C := by
    have sq := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+k+x.word+1)
    dsimp only [C,ReaderSizes.stagedCharge]
    omega
  have rect : 512*(R+1)*(x.h+x.labels+1)*(x.word+1) ≤ 512*(R+1)*(C+1)^2 := by
    rw [pow_two,← Nat.mul_assoc]
    gcongr
  change _ + (7+C) ≤ 1024*(R+1)*(C+1)^2
  calc
    _ ≤ 512*(R+1)*(C+1)^2+(7+C) := Nat.add_le_add_right rect _
    _ ≤ _ := by ring_nf; omega

/-- The geometric stretch absorbs all dense native tally work and the
lead-team entry call uniformly over the later chosen chart and layout. -/
theorem eventually_readerRectangle {σ ρ : ℝ} (positive : 0 < σ) (gap : σ<ρ)
    (ceiling : ℕ → ℕ) (poly : VPVNP.PolynomiallyBounded ceiling) (A C E J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : ReaderSizes) (k R : ℕ), let M := Diagonal.adviceScale σ ρ n
      R ≤ E*(M+1)^J → x.stagedCharge k ≤ A*(ceiling M+1)^C → 1 ≤ x.tally →
      512*(R+1)*(x.h+x.labels+1)*(x.word+1)+(7+x.stagedCharge k) < Diagonal.stretch ρ n := by
  let R (M : ℕ) := E*(M+1)^J
  let K (M : ℕ) := A*(ceiling M+1)^C
  let bound (M : ℕ) := 1024*(R M+1)*(K M+1)^2
  have r : VPVNP.PolynomiallyBounded R := (VPVNP.PolynomiallyBounded.const E).mul
    ((VPVNP.PolynomiallyBounded.id.add (.const 1)).pow J)
  have c : VPVNP.PolynomiallyBounded K := (VPVNP.PolynomiallyBounded.const A).mul ((poly.add (.const 1)).pow C)
  have b : VPVNP.PolynomiallyBounded bound := ((VPVNP.PolynomiallyBounded.const 1024).mul
    (r.add (.const 1))).mul ((c.add (.const 1)).pow 2)
  filter_upwards [Diagonal.polynomial_at_adviceScale_lt_batch positive gap b] with n room
  intro x k teams M teamSize entry tally
  apply (readerRectangle_le x k teams tally).trans_lt
  apply lt_of_le_of_lt _ room
  change _ ≤ 1024*(R M+1)*(K M+1)^2
  gcongr

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedProgram.lean
section

/-! # The fixed signed team program of Sections 8 and 11 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA
open private scan Indexing Indexing.lookup Indexing.advance ownerCode from OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm

private theorem mode_program_returns (xs : List Mode) : (program xs).withoutAccept = true := by
  have hc (a : Mode) : a.code.withoutAccept=true := by cases a <;> rfl
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [program,Code.withoutAccept,hc,ih,Bool.and_self]

private theorem scan_returns (key : Reg) (advance : Code) (ha : advance.withoutAccept=true)
    {k : ℕ} (branches : Fin k → Code) (hb : ∀ j,(branches j).withoutAccept=true) :
    (scan key advance branches).withoutAccept=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scan,Code.withoutAccept,hb,ha,ih (branches ∘ Fin.succ) (fun j ↦ hb j.succ),Bool.and_self]

private theorem lookup_returns (idx : Indexing) {k : ℕ} (branches : Fin k → Code)
    (hb : ∀ j,(branches j).withoutAccept=true) : (Indexing.lookup idx branches).withoutAccept=true := by
  have ha : (Indexing.advance idx).withoutAccept=true := by cases idx <;> rfl
  simp only [Indexing.lookup,Code.withoutAccept,scan_returns _ _ ha _ hb,Bool.and_self]

/-- Every compiled packet layout and the full selector dispatch return to the
enclosing group scan, including the final selector comparison. -/
theorem ownedPacket_returns (n b h K s : ℕ) : (ownedPacket n b h K s).withoutAccept=true := by
  have dp : (scatterPacket n b h K s).withoutAccept=true := by
    unfold scatterPacket dispatch
    apply lookup_returns
    intro k
    apply lookup_returns
    intro i
    simp only [ownerCode,Code.withoutAccept,mode_program_returns,Bool.and_self]
  simp only [ownedPacket,ownedPrefix,copySelectors,Code.withoutAccept,dp,mode_program_returns,
    show startPacket.withoutAccept=true by decide,show decodeOwner.withoutAccept=true by decide,Bool.and_self]

end Cube.Scatter

namespace Cube.TeamRows

open RoutingISA BorderVNP.Cube.Scatter
open private singleTail from OAI.Computability.BorderVNP.CubeISARowAccumDecoder

/-- The complete two-sided traversal contains only returning or rejecting
instructions, regardless of the dimension and the fixed finite cube tables. -/
theorem ownedGroups_returns (n b h K s : ℕ) : (ownedGroups n b h K s).withoutAccept=true := by
  have pf (k : ℕ) : (Owned.packetFilter k).withoutAccept=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && ((Owned.packetFilter k).withoutAccept && true))=true; rw [ih]; rfl
  have sf (k : ℕ) : (singleTail k).withoutAccept=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && (true && (singleTail k).withoutAccept))=true; rw [ih]; rfl
  have pc : (Owned.packetCandidate n).withoutAccept=true := by
    change (true && (Owned.packetFilter n).withoutAccept) = true
    rw [pf]; rfl
  have sc : (Owned.singleCandidate n).withoutAccept=true := by
    change (true && (true && (singleTail n).withoutAccept)) = true
    rw [sf]; rfl
  have lit (x : ℕ) : (Constants.literal (Constants.digits x)).withoutAccept=true :=
    (Constants.literal_unsigned _).2
  have pa : (OwnedRowSetup.parameters n b h K s).withoutAccept=true := by
    simp only [OwnedRowSetup.parameters,Code.block,Code.withoutAccept,lit,Bool.and_self]
  have ph (x : ℕ) : (LocalRow.pushLiteral x).withoutAccept=true := by
    simp only [LocalRow.pushLiteral,Code.withoutAccept,lit,show (LocalRow.push 58).withoutAccept=true by decide,Bool.and_self]
  simp only [ownedGroups,startVertices,finishVertices,scan,body,select,strictRole,diagonalRole,
    OwnedStages.strictSide,OwnedStages.diagonalSide,OwnedStages.strictScatter,OwnedStages.packetStage,
    OwnedStages.doubleStage,OwnedStages.singleStage,OwnedRowSetup.packet,OwnedVertex.vertexRow,
    Owned.rowLoop,LocalRow.strictChecked,LocalRow.diagonalChecked,LocalRow.setup,LocalRow.prime,LocalRow.metadata,
    DeclaredRow.strict,SingleTally.oriented,SingleTally.row,Code.block,Code.withoutAccept,pc,sc,pa,
    ownedPacket_returns,ph,Bool.and_self,Bool.and_true,Bool.true_and]
  rfl

end Cube.TeamRows

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- One fixed native signed team program for the given finite cube identity.
All tables depending on the input length are initialized from the ordinary
literal and broadcast streams or computed by its linked word instructions. -/
noncomputable def signedProgram {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) : Code :=
  signedAssembly id (TeamRows.ownedGroups n b h K s)

/-- Acceptance by the actual fetched word program is equivalent to a
normal return of the complete signed evaluator on the exact choice tape. -/
theorem signedProgram_execute_iff {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((signedProgram id).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (signedProgram id) bank m es t mt) ∧ es.map TeamRAM.Event.choices=bits :=
  signedAssembly_execute_iff id (TeamRows.ownedGroups_returns ..)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSignedTags.lean
section

/-! # The actual evaluation body and its ordinary memory probes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube BorderVNP.Cube.Tally VPVNP.BurstRAM

/-- The genuine residue-evaluation branch inside the fixed signed processor program. -/
noncomputable def signedBody {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) : Code :=
  evaluate epochPlacement (scheduleGroups n (selectorWidth n K h))
    (signedInputs id (TeamRows.ownedGroups n b h K s)) signedOccurrences

/-- The three startup fragments, broadcast and tag selection contain exactly the signed body. -/
theorem withStartup_signedBody {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    withStartup (signedBody id) = signedProgram id := rfl

/-- Acceptance occurs at the end of the whole fixed evaluation body. -/
theorem signedBody_withoutAccept {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    (signedBody id).withoutAccept = true := by
  have input := signedInputs_returns id (TeamRows.ownedGroups_returns n b h K s)
  simp only [signedBody,evaluate,Code.block,Code.withoutAccept,scheduleGroups_returns,input,
    show preparePins.withoutAccept = true by decide,show epochPlacement.withoutAccept = true by decide,
    show Packing.Directory.ISA.program.withoutAccept = true by decide,show route.withoutAccept = true by decide,
    show callOwnedCells.withoutAccept = true by decide,show signedOccurrences.withoutAccept = true by decide,
    show DiagonalTallyRAM.complete.withoutAccept = true by decide,show leadEntry.withoutAccept = true by decide,
    Bool.and_self]

/-- Every reported cube ID, materialization, counter initialization and occurrence scan is deterministic. -/
theorem signedOccurrences_deterministic : signedOccurrences.deterministic = true := by decide

private theorem header_native (n bits : ℕ) : (CubeHeaderInstall.install n bits).nativeOnly = true := by
  have rep (op : PrivateRAM.BinaryOp) (x y : Reg) (k : ℕ) :
      (CubeHeaderInstall.repeatOp op x y k).nativeOnly = true := by
    induction k <;> simp [CubeHeaderInstall.repeatOp,Code.nativeOnly, *]
  simp only [CubeHeaderInstall.install,CubeHeaderInstall.volumeCode,Code.nativeOnly,rep,
    show CubeHeaderInstall.setup.nativeOnly=true by decide,show HeaderInstall.width.nativeOnly=true by decide,
    show CubeHeaderInstall.nextWidth.nativeOnly=true by decide,
    show (Packing.Directory.ISA.pushWords CubeHeaderInstall.columns).nativeOnly=true by decide,Bool.and_self]

private theorem groups_native (n bits : ℕ) : (scheduleGroups n bits).nativeOnly = true := by
  simp only [scheduleGroups,Code.block,Code.nativeOnly,header_native,
    show LabelIndex.directoryProgram.nativeOnly = true by decide,show NativeIntervals.prepare.nativeOnly=true by decide,
    show CubePowers.install.nativeOnly=true by decide,show HeaderDecode.program.nativeOnly=true by decide,
    show CubeLengths.minimum.nativeOnly=true by decide,show GroupWeights.checkedSchedule.nativeOnly=true by decide,
    show CellBanks.install.nativeOnly=true by decide,show PairDirectory.directory.nativeOnly=true by decide,
    show Transmission.DataWriter.program.nativeOnly=true by decide,show SharedRows.program.nativeOnly=true by decide,
    Bool.and_self]

private theorem owned_native (n b h K s : ℕ) : (TeamRows.ownedGroups n b h K s).nativeOnly = true := by
  have strict := (LocalRow.strictChecked n b h K s).nativeOnly_of_unsigned (LocalRow.strictChecked_unsigned ..)
  have diag := (LocalRow.diagonalChecked n b h K s).nativeOnly_of_unsigned (LocalRow.diagonalChecked_unsigned ..)
  simp only [TeamRows.ownedGroups,TeamRows.scan,TeamRows.body,TeamRows.select,TeamRows.strictRole,TeamRows.diagonalRole,
    Code.block,Code.nativeOnly,OwnedStages.strictSide_nativeOnly,OwnedStages.diagonalSide,OwnedStages.singleStage_nativeOnly,
    strict,diag,Bool.and_self,Bool.true_and]
  rfl

/-- All preparations, even the binary selector and routing guesses, use no private bursts.
The only such bursts in the signed evaluator occur in the subsequent cell dispatcher. -/
theorem signedPrepare_nativeOnly {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    (prepareExpansion epochPlacement (scheduleGroups n (selectorWidth n K h))
      (signedInputs id (TeamRows.ownedGroups n b h K s))).nativeOnly = true := by
  have constants := (CubeConstants.install id).nativeOnly_of_unsigned (CubeConstants.install_unsigned id).1
  simp only [prepareExpansion,signedInputs,signedInputPrefix,List.cons_append,List.nil_append,Code.block,Code.nativeOnly,groups_native,constants,owned_native,
    show epochPlacement.nativeOnly = true by decide,show Packing.Directory.ISA.program.nativeOnly=true by decide,
    show route.nativeOnly=true by decide,show Padding.verify.nativeOnly=true by decide,
    show HostScatter.program.nativeOnly=true by decide,show Packing.BundleDirectory.program.nativeOnly=true by decide,
    show CellControlRows.program.nativeOnly=true by decide,show DiagonalTallyCellReports.prepareCellReports.nativeOnly=true by decide,
    show FragmentRows.program.nativeOnly=true by decide,show FragmentBucket.program.nativeOnly=true by decide,
    show TypedTaskBuilder.program.nativeOnly=true by decide,show CellPacket.Supplement.Batch.entry.nativeOnly=true by decide,
    show SparseExterior.prepare.nativeOnly=true by decide,
    show TypedBatch.entry.nativeOnly=true by decide,Bool.and_self]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSignedWindow.lean
section

/-! # The residual clock of the actual signed evaluator

Preparation, the physical cell directory, tally completion and the matrix reader
are charged on their own returned traces. Their finite enumerations therefore retain
the real private spellings after the startup and common-tag ticks have been spent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally
open scoped BigOperators Classical
variable {w dim box lanes selectors symbols : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
local notation "mac" => install gen n routines
local notation "groups" => scheduleGroups dim (selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)
local notation "prepare" => prepareExpansion epochPlacement groups args
local notation "expand" => expansionBody epochPlacement groups args signedOccurrences
local notation "finish" => finishExpansion signedOccurrences
variable {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)
/-- Returning public and private-input preparation for one actual guessed column. -/
abbrev SignedPreps (b : Fin k → Bool) := Returns prepare pub mac (pins b).val.2.1 (pins b).val.2.2
local notation "preps" => SignedPreps id pub routines gen n s m pins
/-- Returning preparation, owned private cells and checked tally for one guessed column. -/
abbrev SignedExpansions (b : Fin k → Bool) := Returns expand pub mac (pins b).val.2.1 (pins b).val.2.2
local notation "expansions" => SignedExpansions id pub routines gen n s m pins

/-- Actual tick charges needed by the public preparation, the native cell calls, the occurrence
scan and the final reader. The cell charge is determined by its physical directory. -/
structure SignedStageWindow (used limit : ℕ) where
  /-- The physical allowance for all post-cell occurrence and tally scans. -/
  tallyTicks : ℕ
  /-- The physical allowance for the final team's reader, including its guard. -/
  readerTicks : ℕ
  /-- Startup and all ordinary and private phases fit the available logical clock. -/
  fitted : ∀ b (p : preps b), used+traceCost (pins b).val.1+traceCost p.val.1+
    privateDirectoryTicks pub p.val.2.2+tallyTicks+readerTicks ≤ limit
  /-- Charge of a returning actual tally stage on a true post-call image. -/
  tally : ∀ b (p : preps b) (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
    (t : Returns finish pub mac c.val.2.1 c.val.2.2), traceCost t.val.1 ≤ tallyTicks
  /-- Charge of a returning actual lead/nonlead reader after the true expansion. -/
  reader : ∀ b (x : expansions b) (y : Returns leadEntry pub mac x.val.2.1 x.val.2.2),
    traceCost y.val.1 ≤ readerTicks

variable {used limit : ℕ} (A : SignedStageWindow id pub routines gen n s m pins used limit)

include A in
/-- The finite enumeration of true preparing prefixes includes those whose later checks reject. -/
theorem SignedStageWindow.preparationFinite (b : Fin k → Bool) : Finite (preps b) := by
  apply finiteReturns_of_within _ _ _ _ _ limit 0 1
  intro z
  have cost := A.fitted b z
  exact (z.property.nativeOnly_limits (signedPrepare_nativeOnly id)).mono (by omega) le_rfl le_rfl

/-- At the actual residual clock the signed evaluation program factors into the independently
guessed column, genuine packed owned cells and the checked residue reader. The bounded sum
itself supplies the finite indexing, without a global termination hypothesis on the program. -/
theorem signedBody_bounded_product (hn : 1 ≤ n) (burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (hf : (pub 0).val+15 < 2^w) (room : ∀ b (p : preps b), let f := Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    (C : ∀ b (p : preps b), GeneratedCells gen n pub p.val.2.2) :
    let (b : Fin k → Bool) := @Fintype.ofFinite (preps b) (A.preparationFinite id pub routines gen n s m pins b)
    boundedValue (signedBody id) pub mac s m (limit-used) burst (n^25) =
      ∑ b : Fin k → Bool, ∑ p : preps b, pathWeight p.val.1 *
        ((C b p).product * tallyValue pub mac (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2
          signedOccurrences signedOccurrences_deterministic) := by
  let (b : Fin k → Bool) := @Fintype.ofFinite (preps b) (A.preparationFinite id pub routines gen n s m pins b)
  have calls b (p : preps b) : Finite (Returns callOwnedCells pub mac p.val.2.1 p.val.2.2) :=
    Finite.of_equiv _ (cellHistoriesEquiv pub mac _ _ (mem_choices gen n routines) hf (room b p)).symm
  have tail b (p : preps b) (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2) :
      Finite (Returns finish pub mac c.val.2.1 c.val.2.2) :=
    finiteReturns_of_within _ _ _ _ _ A.tallyTicks 0 1 fun z =>
      (z.property.nativeOnly_limits (by decide)).mono (A.tally b p c z) le_rfl le_rfl
  let (b : Fin k → Bool) := @Fintype.ofFinite (expansions b)
    (Finite.of_equiv _ (expansionReturnEquiv pub mac _ _ epochPlacement groups args signedOccurrences))
  let (b : Fin k → Bool) (x : expansions b) := @Fintype.ofFinite (Returns leadEntry pub mac x.val.2.1 x.val.2.2)
    (finiteReturns_of_within _ _ _ _ _ A.readerTicks 0 1 fun z =>
      (z.property.nativeOnly_limits (by decide)).mono (A.reader b x z) le_rfl le_rfl)
  let e := evaluateReturnEquiv pub mac epochPlacement groups args signedOccurrences s m pins
  let : Fintype (Returns (evaluate epochPlacement groups args signedOccurrences) pub mac s m) := Fintype.ofEquiv _ e
  have clock : 1 ≤ n^25 := Nat.one_le_pow _ _ hn
  have budget (z : Returns (signedBody id) pub mac s m) : Within (limit-used) burst (n^25) z.val.1 := by
    obtain ⟨⟨b,x,y⟩,rfl⟩ := e.surjective z
    change Within _ _ _ ((pins b).val.1 ++ (x.val.1 ++ y.val.1))
    have yr := (y.property.nativeOnly_limits (by decide)).mono (A.reader b x y) (Nat.zero_le burst) clock
    obtain ⟨⟨p,c,z⟩,rfl⟩ := (expansionReturnEquiv pub mac (pins b).val.2.1 (pins b).val.2.2
      epochPlacement groups args signedOccurrences).surjective x
    have pr := (p.property.nativeOnly_limits (signedPrepare_nativeOnly id)).mono le_rfl (Nat.zero_le burst) clock
    have cr := ((C b p).within routines hf (room b p) c).mono le_rfl cap le_rfl
    have zr := (z.property.nativeOnly_limits (by decide)).mono (A.tally b p c z) (Nat.zero_le burst) clock
    have pin := ((pins b).property.nativeOnly_limits (by decide)).mono le_rfl (Nat.zero_le burst) clock
    have fit := A.fitted b p
    exact (pin.append ((pr.append (cr.append zr)).append yr)).mono (by omega) le_rfl le_rfl
  exact (boundedValue_eq_sum (evaluate epochPlacement groups args signedOccurrences) pub mac s m (limit-used) burst (n^25) budget).trans (evaluate_packed_product pub routines s m gen n
    epochPlacement groups args signedOccurrences pins signedOccurrences_deterministic hf room C)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeReaderClock.lean
section

/-! # The true lead-reader clock on the selected Fourier chart -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator
open scoped Classical BigOperators
variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
variable [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E] {teams r multBits tally W pin : ℕ}
local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- Actual gate, word, query and binary-guess counts bound both native staging and the subsequent
matrix reader. The charged team-number guard costs six more ordinary instructions. -/
theorem ChosenReader.stagedTicks_le (reader : ChosenReader chart teams r multBits tally W pin) :
    prepareTicks (Fintype.card query) reader.gates W + ticks reader.gates (Fintype.card (guess reader)) ≤ reader.charge := by
  let x : ReaderSizes := ⟨h,adviceGateBudget (2*(k+1)) k s,Fintype.card (G.Entry ⊕ ι),multBits,pin,tally,
    Module.finrank (ZMod R.p) chart.E,reader.gridRank,W,R.p,R.p^reader.power,chart.pinRadius teams r,
    (R.p^reader.power-1)*chart.degreeSum,reader.gridCard⟩
  have hp : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have hg : Fintype.card (guess reader) = x.guessBits := by
    simp [ReaderSizes.guessBits,ResidueEntryBudget.guessWidth,x]
  let B := x.publicBits + x.guessBits + reader.gates + W
  have ht := staged_ticks_le (B := B) (u := Fintype.card query) (v := Fintype.card (guess reader))
    (k := reader.gates) (w := W) (by dsimp [B]; omega) (by dsimp [B]; omega)
    (by dsimp [B]; omega) (by dsimp [B]; omega)
  change _ ≤ x.stagedCharge reader.gates
  apply ht.trans
  dsimp only [ReaderSizes.stagedCharge,B]
  change _ ≤ _ + 128*(x.publicBits+x.guessBits+reader.gates+W+1)^2
  omega

/-- All returning true lead-reader traces fit this chart's advertised reader charge. For a
nonlead team only the guard runs. On the lead team the circuit and every query word are read
from the delivered packet, pin and serialized exponent addresses. -/
theorem ChosenReader.leadTicks_le (reader : ChosenReader chart teams r multBits tally W pin)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (base start dense row col totals : ℕ) (extension : Fin 81 → Word W)
    (fit : mem (pub 0).val = 0 →
      DiagonalResidueRAM.Layout base start dense (sourceAddress row col totals ∘ (Fintype.equivFin query).symm)
        (Fintype.card (guess reader)) reader.gates W ∧
      (pub 0).val+30 < 2^W ∧ packFrame pub mem dense start (6+3*reader.gates+Fintype.card query) ∧
      DiagonalTallyBits.WordsAt mem dense ((reader.nativePacket base start row col totals extension).entry.map wordBits) ∧
      ∃ x : Fin (Fintype.card query) → Bool, ∀ i,
        mem (sourceAddress row col totals ((Fintype.equivFin query).symm i)) = wordBit W (x i))
    (z : Returns leadEntry pub mac bank mem) : traceCost z.val.1 ≤ 7+reader.charge := by
  by_cases team : mem (pub 0).val = 0
  · obtain ⟨layout,room,frame,payload,x,values⟩ := fit team
    let circuit := typedCircuit query (guess reader) reader.circuit
    obtain ⟨_,_,_,cost,_⟩ := lead_zero_ticks pub mac bank mem base start dense
      (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) circuit x layout room frame payload values team z.property
    rw [cost]
    have ht := reader.stagedTicks_le
    omega
  · have ht := (lead_other_ticks team z.property).1
    omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTeamSignedScales.lean
section

/-! # Absorbing true cell preparation and original unary occurrences into the team clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamScales VPVNP ParseTable CellPacketGeometry

/-- In the actual degree-`n` coefficient chart the number of batch/parameter pairs
fits the replication budget of the stretched sequence. -/
theorem chart_pairs_le (k s r R : ℕ) (teams : R ≤ k+1) (rep : (k+1+s+2)^24 ≤ r) :
    R*Branch.parameterCount (2*(k+1)) k s ≤ r := by
  let n := k+1
  let M := n+s+2
  have two : 2 ≤ M := by dsimp [M]; omega
  have small : n ≤ M := by dsimp [M]; omega
  have vars : 2*n+s+1 ≤ 2*M := by dsimp [M]; omega
  have par : Branch.parameterCount (2*n) k s ≤ (2*n+s+1)*(2*n) + n^2*(2*n+s+1)^3 := by
    simpa only [Branch.parameterCount,Fintype.card_fin] using parameter_count_le (Fin (2*n)) k s
  have deg : M^2 ≤ M^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have factor : 12 ≤ M^4 := (by decide : 12 ≤ 2^4).trans (Nat.pow_le_pow_left two 4)
  have coeff : Branch.parameterCount (2*n) k s ≤ 12*M^5 := calc
    _ ≤ (2*M)*(2*M)+M^2*(2*M)^3 := par.trans (by gcongr)
    _ ≤ _ := by nlinarith only [deg]
  calc
    R*Branch.parameterCount (2*(k+1)) k s ≤ M*(12*M^5) := Nat.mul_le_mul (teams.trans small) coeff
    _ ≤ M*(M^4*M^5) := Nat.mul_le_mul_left M (Nat.mul_le_mul_right _ factor)
    _ = M^10 := by ring
    _ ≤ M^24 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ r := rep

/-- The request-count bit width in Section 11 fits the true logarithmic address
scale. This includes the final `+1` inside the binary ceiling. -/
theorem request_bits_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Nat.clog 2 (r*(2*n-1)+1) ≤ logWidth r n := by
  have h : (2*n-1)+1=2*n := by omega
  have step : r*((2*n-1)+1)=r*(2*n-1)+r := by ring
  rw [h] at step
  have rep : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [rep]
  apply Nat.clog_mono_right
  rw [Nat.mul_comm (2*n)]
  omega

/-- The global number of potential expanded power positions is paid by one
logarithmic factor times the true batch length. -/
theorem chart_power_le (k s r R : ℕ) (hr : 1 ≤ r) (teams : R ≤ k+1) (rep : (k+1+s+2)^24 ≤ r) :
    R*(Branch.parameterCount (2*(k+1)) k s*Nat.clog 2 (r*(2*(k+1)-1)+1)) ≤ r*logWidth r (k+1) := by
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul (chart_pairs_le k s r R teams rep) (request_bits_le (by omega) hr)

/-- Summing the native prepared-call and report allowances from the physical
geometry, ownership, incoming bits and power-slot bounds. -/
theorem signed_cell_charge {p d w X R H B global localCount U prep reports : ℕ}
    (fit : global ≤ 2^p) (localFit : localCount ≤ global)
    (units : U ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+3*X+2*(1000000*X/256)+R*(H*B))
    (prepared : prep ≤ 64+11*global+100*localCount+308*U)
    (occurrence : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(H*B))) :
    prep+reports ≤ 1200*((w+1)*(2^p+2^d)) + 700000000*((w+1)*X) + 439*(R*(H*B)) := by
  have big := Nat.div_le_self (1000000*X) 256
  have pub : 2^p ≤ (w+1)*(2^p+2^d) := (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega))
  have one := Nat.one_le_two_pow (n:=p)
  have live : X ≤ (w+1)*X := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_assoc 2] at units
  rw [Nat.mul_assoc 18] at units
  omega

/-- Charge fixed multiples of the public geometry work, the live exterior bits and
the original parameter positions to the true logarithmic team scale. -/
theorem cell_scale (publicFactor liveFactor useFactor : ℕ) (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D)
    (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ publicFactor*((w+1)*(2^p+2^d)) + liveFactor*((w+1)*exterior ξ r n) + useFactor*positions) :
    (cost : ℝ) ≤ publicFactor*A*publicWork a α r n R+(liveFactor*L+useFactor)*localWork a D α ξ r n R := by
  let X : ℝ := exterior ξ r n
  let scale : ℝ := (logWidth r n:ℝ)^D
  have geot := TypedBatch.geometry_words_le_ticks p d k u b w bw ww
  have g : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ A*publicWork a α r n R :=
    (by exact_mod_cast geot : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ (GeometryAdviceRate.ticks k u (Total p d) b w:ℝ)).trans geo
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have oneWidth : 1 ≤ width n (1-ξ) :=
    Nat.le_floor (by simpa using Real.one_le_rpow npos (sub_nonneg.mpr hξ))
  have rx : (r:ℝ) ≤ X := by
    dsimp only [X]
    exact_mod_cast (Nat.le_mul_of_pos_right r oneWidth : r ≤ exterior ξ r n)
  have logs : 1 ≤ (logWidth r n:ℝ) := by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have pow : (logWidth r n:ℝ) ≤ scale := by simpa only [pow_one] using pow_le_pow_right₀ logs hD
  have locBound : X*scale ≤ localWork a D α ξ r n R := by
    unfold localWork
    change X*scale ≤ (X+((Routing.labelCount a α n:ℝ)+R)^10)*scale
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by dsimp [scale]; positivity)
  have charged : ((w:ℝ)+1)*X ≤ L*localWork a D α ξ r n R := calc
    _ ≤ (L*scale)*X := mul_le_mul_of_nonneg_right words xp
    _ = L*(X*scale) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left locBound hL
  have use : (positions:ℝ) ≤ localWork a D α ξ r n R := calc
    _ ≤ (r:ℝ)*(logWidth r n:ℝ) := by exact_mod_cast origin
    _ ≤ X*scale := mul_le_mul rx pow (by positivity) xp
    _ ≤ _ := locBound
  have h : (cost:ℝ) ≤ publicFactor*(((w+1)*(2^p+2^d):ℕ):ℝ)+liveFactor*(((w:ℝ)+1)*X)+useFactor*positions := by
    dsimp only [X]; exact_mod_cast physical
  have pbound := mul_le_mul_of_nonneg_left g (show 0 ≤ (publicFactor:ℝ) by positivity)
  have lbound := mul_le_mul_of_nonneg_left charged (show 0 ≤ (liveFactor:ℝ) by positivity)
  have ubound := mul_le_mul_of_nonneg_left use (show 0 ≤ (useFactor:ℝ) by positivity)
  linarith only [h,pbound,lbound,ubound]

/-- Applying the public geometry allowance and the logarithmic word-width bound to
the signed native cell clocks at the rounded exterior scale. -/
theorem signed_cell_scale (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D)
    (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ 1200*((w+1)*(2^p+2^d)) + 700000000*((w+1)*exterior ξ r n) + 439*positions) :
    (cost : ℝ) ≤ 1200*A*publicWork a α r n R+(700000000*L+439)*localWork a D α ξ r n R := by
  simpa using cell_scale 1200 700000000 439 p d k u b w a D n r R α ξ A L hL hn hr hξ hD bw ww
    geo words positions origin cost physical
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockTotal.lean
section

/-! # Combined rounded team clock for the signed evaluator

The sparse public preparations are charged by the original tile rectangle
and the physical geometry output. The local preparations use the emitted
descriptors and each team's true incidence and power slots. The dense
residue work uses the chart's separate batch allowance.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

/-- Exact ordinary allowances for private placement, demand generation,
six-word bottom bundle publication and the two owned task directory scans. -/
def directoryWork (R V entries cells bundles : ℕ) :=
  PrivatePlacement.setup.slots+entries*15+1+
    (Packing.Directory.ISA.setup.slots+(Packing.Directory.ISA.candidate.slots+19)*(8*(R*V))+8)+
    (Packing.BundleDirectory.setup.slots+16*cells+30*bundles+1)+
    (CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
      (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2))

/-- Only the reserved site/team rectangle and the actual geometry outputs
are scanned, including empty cells. -/
theorem directoryWork_le {R V entries cells bundles output : ℕ} (privateRows : entries ≤ R*V)
    (cellFit : cells ≤ output) (bundleFit : bundles ≤ output) :
    directoryWork R V entries cells bundles ≤ 1024*(R*V+output+1) := by
  have task := DiagonalTallyCellReports.header_task_charge cells
  unfold directoryWork
  change 37+entries*15+1+(67+(69+19)*(8*(R*V))+8)+(32+16*cells+30*bundles+1)+_ ≤ _
  omega

/-- The typed source rectangle and the bottom-bundle outputs are subarrays
of the true joint geometry emission. These charges come directly from its
stripe-read loop, regardless of the later contents of the words. -/
theorem geometrySubarrays_le {p d k u o b w : ℕ} (hw : 1 ≤ w) (hb : 1 ≤ b)
    (cells : Total p d ≤ o) :
    (w+1)*(2^p+2^d) ≤ GeometryAdviceRate.ticks k u o b w ∧ o ≤ GeometryAdviceRate.ticks k u o b w := by
  let words := GeometryAdviceRate.packetWords k u o b
  have out : o ≤ words := (Nat.le_mul_of_pos_right o hb).trans (by dsimp [words,GeometryAdviceRate.packetWords]; omega)
  have stripe : words*w ≤ GeometryAdviceRate.ticks k u o b w := by
    unfold GeometryAdviceRate.ticks
    change words*w ≤ GeometryAdvice.beginStripe.slots+words*w*(GeometryAdvice.copyStripeBit.slots+1)+1+_+_
    have factor : words*w ≤ words*w*(GeometryAdvice.copyStripeBit.slots+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have rect : 2*(2^p+2^d) ≤ o := by
    have shape : Total p d=2*(2^p+2^d) := by dsimp [Total]; ring
    rwa [←shape]
  have rw := Nat.mul_le_mul_right w (rect.trans out)
  have rpos := Nat.le_mul_of_pos_right (2^p+2^d) hw
  have left : (w+1)*(2^p+2^d) ≤ 2*(2^p+2^d)*w := by nlinarith only [rpos]
  exact ⟨left.trans (rw.trans stripe),out.trans ((Nat.le_mul_of_pos_right _ hw).trans stripe)⟩

/-- A returning evaluation is charged by the real core, public group
allowances, source and task directories, team-local cube work, true sparse
cell preparations, and aligned subtotal/reader work. The fixed code size
covers the four literal cube tables. -/
def completeAllowance (core geometry fixed R V entries cells bundles desc decl cables
    cubeUnits formatCoefficient vertexCoefficient w publicWords powerSlots exterior dense : ℕ) :=
  core + geometry + fixed + directoryWork R V entries cells bundles + desc+decl + 32*desc +
    (82*cables+formatCoefficient*cubeUnits) +
    (5000*((w+1)*publicWords)+700000000*((w+1)*exterior)+500*powerSlots) +
    (64*(publicWords+powerSlots+vertexCoefficient*cubeUnits)+dense)

/-- Passing from the two measured work scales to the rounded native clock
also works for arbitrary interleavings of public and local instructions. -/
theorem eventually_mixedClock (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (small : α*a < 1/10^6) (hξ : 0 < ξ) (hξ' : ξ<1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ n : ℕ in atTop, ∀ r R N core total : ℕ,
      1 ≤ r → 1 ≤ R → (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
      core ≤ 2048*(exterior ξ r n+(R+1)^3+N+r+1) → (N:ℝ) ≤ A*publicWork a α r n R →
      (total:ℝ) ≤ core+B*(publicWork a α r n R+localWork a D α ξ r n R) → total ≤ ticks ξ r n := by
  obtain ⟨ω,positive,h⟩ := eventually_eval_clock a D ha hα small hξ hξ'
  refine ⟨ω,positive,?_⟩
  intro A B hA hB
  filter_upwards [h A (B+1) hA (by linarith),eventually_ge_atTop 1] with n bound hn
  intro r R N core total hr hR batch teams cCap rowCap cost
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  have rp : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have nz : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have base : 1 ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) := one_le_mul_of_one_le_of_one_le rp (Real.one_le_rpow nz (by norm_num))
  have pp : 1 ≤ P := by dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have table : 1 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (Routing.labelCount a α n)])
  have lp : 1 ≤ L := by
    apply one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (exterior ξ r n)])
      (one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1))
  have ceil (x : ℝ) (hx : 1 ≤ x) : (⌈B*x⌉₊:ℝ) ≤ (B+1)*x := by
    have h0 := Nat.ceil_lt_add_one (mul_nonneg hB (zero_le_one.trans hx))
    linarith
  have c := bound r R N core ⌈B*P⌉₊ ⌈B*L⌉₊ hr hR batch teams cCap rowCap (ceil P pp) (ceil L lp)
  apply le_trans _ c
  have u := Nat.le_ceil (B*P)
  have v := Nat.le_ceil (B*L)
  change (total:ℝ) ≤ core+B*(P+L) at cost
  exact_mod_cast (show (total:ℝ) ≤ (core:ℝ)+(⌈B*P⌉₊:ℝ)+(⌈B*L⌉₊:ℝ) by linarith only [cost,u,v])

/-- Native allowances summed above fit the physical tick limit. The bound
on the geometry input counts concerns its gate/bit size; the time for the
physical interpreter is derived here. The dense count is bounded by
`eventually_readerRectangle` on the stretched §11 chart. -/
theorem eventually_completeAllowance (a D e bits B C fixed F H : ℕ) (ha : 1 ≤ a) (hD : 1 ≤ D)
    {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hξ : 0 < ξ) (hξ' : ξ < 1/25) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ (r R V z w g k u o b p d entries cells bundles core dense powers : ℕ)
        (l : LabelIndex.Layout) (mem : ℕ → ℕ) (groups : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      1 ≤ r → 1 ≤ R → (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) → R ≤ M →
      (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) → 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) →
      l.labels=Z → l.labels=z+1 → groups.cells=l.cells → t.groups=groups.groups →
      t.r+1 ≤ groups.groups → groups.groups ≤ l.labels → header.d=groups.groups → header.a=a →
      header.cw ≤ w → header.rw ≤ w → 1 ≤ w → w ≤ logWidth r n^D →
      1 ≤ b → k ≤ 4*g → ((g+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^e →
      Total p d ≤ o → entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → dense ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+groups.groups.choose 2)+r+1) →
      completeAllowance core (GeometryAdviceRate.ticks k u o b w) fixed R V entries cells bundles
        (descriptorTicks l mem z a groups t) (declarationTicks header (a-1) bits) l.cableCount
        (Z^2+X+1) F H w (2^p+2^d) powers X dense ≤ ticks ξ r n := by
  obtain ⟨ω,hω,clock⟩ := eventually_mixedClock a D ha hα.le small hξ hξ'
  obtain ⟨δ,hδ,geo⟩ := GeometryAdviceRate.eventually_fits e D (α:=α) (by linarith)
  refine ⟨min ω δ,lt_min hω hδ,?_⟩
  intro A hA
  let C₀ : ℝ := 2000000000+fixed+512*(a+bits+1)+2*(F+64*H)
  have pos : 0 ≤ C₀ := by dsimp [C₀]; positivity
  filter_upwards [clock 2 C₀ (by norm_num) pos,geo A 1 hA zero_le_one UniversalMachine.emptyProgram 0 0,
    eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,MeanChoice.eventually_scanEnvelope hα a small 1 C,
    eventually_ge_atTop 1] with n rounded geometry schedule rectangle hn
  intro r R V z w g k u o b p d entries cells bundles core dense powers l mem groups t header M Z X hr hR batch teamGrowth RM
    Vcap rows ZZ hz gc tg rg gz gd ga cw rw hw word bw gates graph output privateRows cellFit bundleFit source entry coreCap
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have smaller (v : ℝ) (ok : min ω δ ≤ v) : (r:ℝ) ≤ 2^((n:ℝ)^v) :=
    batch.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le npos ok))
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  let geoT := GeometryAdviceRate.ticks k u o b w
  let desc := descriptorTicks l mem z a groups t
  let decl := declarationTicks header (a-1) bits
  let U := Z^2+X+1
  let Q := logWidth r n^D
  have MCap := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨cd,ch⟩ := schedule r R V M z w l mem groups t header hr hR Vcap MCap rows ZZ hz gc tg rg gz gd ga cw rw word
  change (desc:ℝ) ≤ P at cd
  change (decl:ℝ) ≤ ((512*(a+bits+1):ℕ):ℝ)*L at ch
  have scalar : (w:ℝ) ≤ 1*(logWidth r n:ℝ)^D := by simpa using (Nat.cast_le (α:=ℝ)).mpr word
  have geot := (geometry r g k u o b w hr (smaller δ (min_le_right ..)) bw gates graph scalar).1
  have geomN : geoT ≤ r*width n (95/100:ℝ) := (Nat.le_add_right ..).trans geot
  have rp : (r:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ))) (zero_le_one.trans rpos)
  have pubBase : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ P := by dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have oneP := rpos.trans (rp.trans pubBase)
  have geomP : (geoT:ℝ) ≤ P := by
    have floor : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]; exact Nat.floor_le (by positivity)
    have gN := (Nat.cast_le (α:=ℝ)).mpr geomN
    rw [Nat.cast_mul] at gN
    exact gN.trans ((mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg _)).trans pubBase)
  obtain ⟨geomSlots,out⟩ := geometrySubarrays_le (k:=k) (u:=u) hw bw output
  have slotsP : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ P := ((Nat.cast_le (α:=ℝ)).mpr geomSlots).trans geomP
  have outP := ((Nat.cast_le (α:=ℝ)).mpr out).trans geomP
  have rv : (R*V:ℕ) ≤ MeanChoice.scanEnvelope 1 V M (Routing.labelCount a α n) := by
    have fit := Nat.mul_le_mul (RM.trans (Nat.le_succ _)) (Nat.le_succ V)
    have pos₁ : 1 ≤ (Routing.labelCount a α n+1)^6 := pow_pos (Nat.zero_lt_succ _) _
    simp only [MeanChoice.scanEnvelope,one_mul]
    rw [Nat.mul_comm (V+1)]
    exact fit.trans (Nat.le_mul_of_pos_right _ pos₁)
  have prodP : ((R*V:ℕ):ℝ) ≤ P := ((Nat.cast_le (α:=ℝ)).mpr rv).trans ((rectangle r V M hr Vcap MCap).le.trans (by
    norm_num1; exact pubBase))
  have dirs := (Nat.cast_le (α:=ℝ)).mpr (directoryWork_le privateRows cellFit bundleFit)
  have cables := (Nat.cast_le (α:=ℝ)).mpr (cableSweep_le l mem z a groups t)
  have Ucap : (U:ℝ) ≤ 2*L := by simpa [U,Z,X,L] using cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR
  have wp : 1 ≤ Q := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
  have widthBound : w+1 ≤ 2*Q := by change w≤Q at word; omega
  have xL : ((X*Q:ℕ):ℝ) ≤ L := by
    dsimp [Q,L,localWork,X]
    push_cast
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have rX : r ≤ X := Nat.le_mul_of_pos_right r (Nat.le_floor (by simpa using Real.one_le_rpow npos (show 0≤1-ξ by linarith)))
  have powerL : (powers:ℝ) ≤ L := by
    have logQ := Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths hr hn).1 hD
    rw [pow_one] at logQ
    exact ((Nat.cast_le (α:=ℝ)).mpr (source.trans (Nat.mul_le_mul rX logQ))).trans xL
  have wordX : (((w+1)*X:ℕ):ℝ) ≤ 2*L := by
    have bound : (w+1)*X ≤ 2*(X*Q) := by
      simpa [Nat.mul_assoc,Nat.mul_comm X Q] using Nat.mul_le_mul_right X widthBound
    calc
      _ ≤ 2*((X*Q:ℕ):ℝ) := by exact_mod_cast bound
      _ ≤ _ := mul_le_mul_of_nonneg_left xL (by norm_num)
  have denseP := ((Nat.cast_le (α:=ℝ)).mpr entry).trans (rp.trans pubBase)
  have pp := (Nat.cast_le (α:=ℝ)).mpr (Nat.le_mul_of_pos_left (2^p+2^d) (Nat.zero_lt_succ w))
  have pcap := pp.trans slotsP
  have hfix : (fixed:ℝ) ≤ fixed*P := by simpa using mul_le_mul_of_nonneg_left oneP (Nat.cast_nonneg fixed)
  have ncap : ((l.deliveryCount+groups.groups.choose 2:ℕ):ℝ) ≤ 2*P := by
    have data : l.deliveryCount ≤ desc := by dsimp [desc,descriptorTicks]; change _ ≤ _+(41+l.deliveryCount*43+5)+_; omega
    have sq : groups.groups.choose 2 ≤ l.labels^2 := by
      rw [Nat.choose_two_right,pow_two]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul gz ((Nat.sub_le ..).trans gz))
    have sqP : (l.labels:ℝ)^2 ≤ P := by
      have zR : (l.labels:ℝ) ≤ (Z:ℝ)+R := by rw [ZZ]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      have top := (pow_le_pow_left₀ (Nat.cast_nonneg _) zR 2).trans (pow_le_pow_right₀
        (show 1≤(Z:ℝ)+R by linarith [Nat.cast_nonneg (α:=ℝ) Z]) (by decide : 2≤10))
      exact top.trans (by dsimp [P,publicWork,Z]; linarith [show 0 ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) by positivity])
    have d' := ((Nat.cast_le (α:=ℝ)).mpr data).trans cd
    have s' := (Nat.cast_le (α:=ℝ)).mpr sq
    push_cast at s' ⊢
    linarith
  apply rounded r R _ core _ hr hR (smaller ω (min_le_left ..)) teamGrowth coreCap ncap
  change (completeAllowance core geoT fixed R V entries cells bundles desc decl l.cableCount U F H w (2^p+2^d) powers X dense:ℝ) ≤
    core+C₀*(P+L)
  unfold completeAllowance
  have lx : 0 ≤ L := by dsimp [L,localWork]; positivity
  have px : 0 ≤ P := zero_le_one.trans oneP
  have scaled f := mul_le_mul_of_nonneg_left Ucap (Nat.cast_nonneg f)
  have addP : 0 ≤ ((F:ℝ)+64*H+512*(a+bits+1))*P := by positivity
  have addL : 0 ≤ (fixed:ℝ)*L := by positivity
  have fU := scaled F
  have hU := scaled H
  dsimp only [C₀]
  push_cast at dirs cables wordX slotsP ch prodP pcap ⊢
  nlinarith only [dirs,cables,wordX,slotsP,ch,prodP,pcap,outP,cd,geomP,denseP,powerL,fU,hU,hfix,oneP,px,lx,addP,addL,
    show 0 ≤ ((F:ℝ)+64*H)*P by positivity]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockPhases.lean
section

/-! # Quantitative phase boundaries of the signed team execution

The private call budget is paired with the argument directory producing
those calls. The packet lookup following the calls has a separate bound
from the owned-group scan that generated its vertex count. This separation
works also when the individual maxima occur on different signed paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

/-- Length-only charges at the five boundaries of the signed evaluation
branch. The core covers the physical startup, branch, pins and routed data. -/
structure PhaseCharges where
  /-- Startup, pins, branch and route work combined. -/
  core : ℕ
  /-- Public geometry, demand directories and the grouping schedule. -/
  before : ℕ
  /-- Owned cube work, cell arguments, and the private call probes. -/
  argumentsCalls : ℕ
  /-- Post-call packet IDs and aligned tally work. -/
  finish : ℕ
  /-- Staged final matrix entry, including the lead-team test. -/
  reader : ℕ

/-- The initial placement and populated demand directory before routing. -/
def beforeDirectory (R V entries : ℕ) := PrivatePlacement.setup.slots+entries*15+1+
  (Packing.Directory.ISA.setup.slots+(Packing.Directory.ISA.candidate.slots+19)*(8*(R*V))+8)

/-- The six-word bundle, cell-control and typed-task directories after routing. -/
def argumentDirectory (cells bundles : ℕ) := Packing.BundleDirectory.setup.slots+16*cells+30*bundles+1+
  (CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
    (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2))

/-- The measured outer work of cell reports, supplemental placement, typed
packet staging and all private argument probes. -/
def cellWork (w publicWords powerSlots exterior : ℕ) :=
  5000*((w+1)*publicWords)+700000000*((w+1)*exterior)+500*powerSlots

/-- Split the finite allowances at the semantic cut points. Each of the
two independent cube windows can use its full fixed-format coefficient. -/
def phaseCharges (core geometry fixed R V entries cells bundles desc decl cables cubeUnits
    F H w publicWords powerSlots exterior rectangle reader : ℕ) : PhaseCharges :=
  ⟨core,geometry+beforeDirectory R V entries+desc+decl,
    fixed+argumentDirectory cells bundles+32*desc+(82*cables+F*cubeUnits)+cellWork w publicWords powerSlots exterior,
    F*cubeUnits+64*(publicWords+powerSlots+H*cubeUnits)+rectangle,reader⟩

/-- All windows fit the computed total bound, independently of which genuine
signed path attains each individual window. The factor two accounts for
charging both the pre-call cube loops and the later ID-emission window. -/
theorem sum_le_completeAllowance (core geometry fixed R V entries cells bundles desc decl cables cubeUnits
    F H w publicWords powerSlots exterior rectangle reader : ℕ) :
    let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
      publicWords powerSlots exterior rectangle reader
    c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤
      completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits (2*F) H w
        publicWords powerSlots exterior (rectangle+reader) := by
  dsimp [phaseCharges,completeAllowance,beforeDirectory,argumentDirectory,directoryWork,cellWork]
  exact le_of_eq (by ring)

/-- Once the group traversal has produced its real vertex count, the separate
ID and suffix budget fits the fixed-format local window regardless of the
number of public cable rows. -/
theorem packetID_window (n b h K s width vertices units : ℕ) (nonempty : 1 ≤ units)
    (visited : vertices ≤ BorderVNP.Cube.TeamRowClock.physicalCoefficient n b h K s * units) :
    packetIDTicks vertices width ≤ cubeCoefficient n b h K s width*units := by
  rw [packetIDTicks_eq]
  unfold cubeCoefficient
  have cost := Nat.mul_le_mul_left (43+33*width) visited
  have one := Nat.mul_le_mul_left 109 nonempty
  rw [mul_one] at one
  calc
    _ ≤ 109*units+(43+33*width)*(BorderVNP.Cube.TeamRowClock.physicalCoefficient n b h K s*units) :=
      Nat.add_le_add one cost
    _ ≤ _ := by ring_nf; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockWindows.lean
section

/-! # One set of integer phase windows shared by all evaluating histories

Rounding the uniform public and local scales before selecting a geometry
history allows the pre-call and post-call maxima to be reached on different
private choices. The resulting sum still fits the physical global clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open TeamScales Filter

/-- History-independent integer windows at the exact points used by the
signed body. The two uses of the batch-sized residue allowance bound the
rectangular tally work and the lead reader independently. -/
def uniformWindows (r R X P L K fixed F H : ℕ) : PhaseCharges :=
  ⟨2048*(X+(R+1)^3+2*P+r+1),
    4096*P+K*L,
    (8192+fixed)*P+(1400001000+2*F)*L,
    65*P+(64+2*F+128*H)*L+r,r⟩

/-- All five finite phase allowances of any one physical layout fit the
same five integer windows. The hypotheses bound the inputs, loops and
physical field counts and apply unchanged on other accepted layouts. -/
theorem phaseCharges_le_uniform {r R X P L K fixed F H : ℕ}
    {core geometry V entries cells bundles output desc decl cables U w words powers rectangle reader : ℕ}
    (publicPos : 1 ≤ P) (coreFit : core ≤ 2048*(X+(R+1)^3+2*P+r+1))
    (geometryFit : geometry ≤ P) (reserve : R*V ≤ P) (privateRows : entries ≤ R*V)
    (cellFit : cells ≤ output) (bundlesFit : bundles ≤ output) (outFit : output ≤ P)
    (descFit : desc ≤ P) (declFit : decl ≤ K*L) (cableFit : 82*cables ≤ 4*P)
    (cubeFit : U ≤ 2*L) (wordFit : (w+1)*words ≤ P) (exteriorFit : (w+1)*X ≤ 2*L)
    (powerFit : powers ≤ L) (rectFit : rectangle ≤ r) (readerFit : reader ≤ r) :
    let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables U F H w words powers X rectangle reader
    let u := uniformWindows r R X P L K fixed F H
    c.core ≤ u.core ∧ c.before ≤ u.before ∧ c.argumentsCalls ≤ u.argumentsCalls ∧ c.finish ≤ u.finish ∧ c.reader ≤ u.reader := by
  dsimp only [phaseCharges,uniformWindows]
  have h := directoryWork_le privateRows cellFit bundlesFit
  have split : directoryWork R V entries cells bundles =
      beforeDirectory R V entries+argumentDirectory cells bundles := by
    unfold directoryWork beforeDirectory argumentDirectory
    omega
  rw [split] at h
  have dir : beforeDirectory R V entries+argumentDirectory cells bundles ≤ 3072*P := by omega
  have base : words ≤ P := (show words ≤ (w+1)*words from Nat.le_mul_of_pos_left _ (by omega)).trans wordFit
  have const := Nat.le_mul_of_pos_right fixed publicPos
  have f := Nat.mul_le_mul_left F cubeFit
  have h' := Nat.mul_le_mul_left H cubeFit
  have ff : F*(2*L) = 2*F*L := by ring
  have hh : H*(2*L) = 2*H*L := by ring
  rw [ff] at f
  rw [hh] at h'
  unfold cellWork
  simp only [Nat.add_mul,Nat.mul_assoc,one_mul] at wordFit exteriorFit f h' ⊢
  omega

/-- The exact rounded windows precede the geometry, choice tape, and
per-cell inputs. Their sum fits the single tick bound uniformly in the
allowed batch and team counts. -/
theorem eventually_uniformWindows (a D K fixed F H : ℕ) (ha : 1 ≤ a) {α ξ : ℝ}
    (hα : 0 ≤ α) (small : α*a < 1/10^6) (hξ : 0 < ξ) (hξ' : ξ < 1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
      let c := uniformWindows r R (exterior ξ r n) ⌈publicWork a α r n R⌉₊
        ⌈localWork a D α ξ r n R⌉₊ K fixed F H
      c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ ticks ξ r n := by
  obtain ⟨ω,hω,h⟩ := eventually_mixedClock a D ha hα small hξ hξ'
  let C : ℝ := 3000000000+2*K+2*fixed+8*F+256*H
  refine ⟨ω,hω,?_⟩
  filter_upwards [h 4 C (by norm_num) (by dsimp [C]; positivity),eventually_ge_atTop 1] with n clock hn
  intro r R hr hR batch teams c
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have rP : (r:ℝ) ≤ P := by
    have b := mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ))) (Nat.cast_nonneg r)
    rw [mul_one] at b
    dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have oneP := rpos.trans rP
  have oneL : 1 ≤ L := by
    have table := one_le_pow₀ (n:=10) (show 1 ≤ (Routing.labelCount a α n:ℝ)+R by
      linarith [Nat.cast_nonneg (α:=ℝ) (Routing.labelCount a α n)])
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (exterior ξ r n)])
      (one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1))
  have ceil (x : ℝ) (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
    have b := Nat.ceil_lt_add_one (zero_le_one.trans hx); linarith
  have pcap := ceil P oneP
  have lcap := ceil L oneL
  let pC : ℝ := 4096+8192+fixed+65
  let lC : ℝ := K+(1400001000+2*F)+(64+2*F+128*H)
  have pc := mul_le_mul_of_nonneg_left pcap (show 0 ≤ pC by dsimp [pC]; positivity)
  have lc := mul_le_mul_of_nonneg_left lcap (show 0 ≤ lC by dsimp [lC]; positivity)
  apply clock r R (2*⌈P⌉₊) c.core _ hr hR batch teams (by rfl)
  · change ((2*⌈P⌉₊:ℕ):ℝ) ≤ 4*P
    push_cast; linarith
  · push_cast
    change (c.core+c.before+c.argumentsCalls+c.finish+c.reader:ℝ) ≤ c.core+C*(P+L)
    have shape : (c.before+c.argumentsCalls+c.finish+c.reader:ℝ) =
        pC*(⌈P⌉₊:ℝ)+lC*(⌈L⌉₊:ℝ)+2*r := by
      dsimp [c,uniformWindows,P,L,pC,lC]; push_cast; ring
    have pCoeff : 2*pC+2 ≤ C := by dsimp [pC,C]; linarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) F,Nat.cast_nonneg (α:=ℝ) H]
    have lCoeff : 2*lC ≤ C := by dsimp [lC,C]; linarith [Nat.cast_nonneg (α:=ℝ) fixed]
    have pMax := mul_le_mul_of_nonneg_right pCoeff (zero_le_one.trans oneP)
    have lMax := mul_le_mul_of_nonneg_right lCoeff (zero_le_one.trans oneL)
    linarith only [shape,pc,lc,rP,pMax,lMax]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedPhaseWindows.lean
section

/-! # One signed clock window on the physical team sequence before the stretch is chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing Cover Epoch PackedHistoryCircuit.Normalized TeamScales
open RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock

variable {D m : ℕ} [NeZero D] {L : Type*} [Field L] {e : PaidIdentity L D m} {S : SiteSchedule e}
    {a extra : ℕ} (s : EpochScales S a extra)

/-- The five signed phase windows at the actual team count and per-team batch size.
Each window is shared by all substitutions and profile branches at that length. -/
noncomputable def EpochScales.signedWindows (degree K fixed F H n r : ℕ) : PhaseCharges :=
  let R := teams s.α s.τ (epochCopies S) n
  let ξ := (s.τ:ℝ)/5
  uniformWindows r R (exterior ξ r n) ⌈publicWork a s.α r n R⌉₊
    ⌈localWork a degree s.α ξ r n R⌉₊ K fixed F H

/-- Choose the allowed interval of processor exponents before the candidate circuit or
the public geometry branches are supplied. It pays every phase of the signed evaluator
at the same physical length, batch size and team count. -/
theorem EpochScales.signed_clock_range (degree K fixed F H : ℕ) (ha : 1 ≤ a) :
    ∃ ν : ℝ, 0 < ν ∧ AdmissibleRange ν (fun n r =>
      let c := s.signedWindows degree K fixed F H n r
      c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ ticks ((s.τ:ℝ)/5) r n) := by
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  obtain ⟨ν,pos,windows⟩ := eventually_uniformWindows a degree K fixed F H ha hα.le s.alpha_cube
    (by positivity : 0 < (s.τ:ℝ)/5) (by linarith [s.tau_small,s.alpha_small])
  refine ⟨ν,pos,?_⟩
  filter_upwards [windows,eventually_many_teams hα (s.τ:ℝ) (epochCopies_pos S) 1,eventually_ge_atTop 1]
    with n fit enough hn
  intro r hr cap
  exact fit r _ hr enough cap (teams_le (epochCopies_pos S) hn ht.le s.copy_rate)

end Diagonal

end BorderVNP
end Computability
end OAI

end
