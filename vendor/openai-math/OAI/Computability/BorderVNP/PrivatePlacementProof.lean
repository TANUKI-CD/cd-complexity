-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeLabelISASelect
import Mathlib.Algebra.BigOperators.Intervals
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.CubeISAOwnedScan
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.LabelIndexAllocation
import OAI.Computability.BorderVNP.CubeLabelBinOrdinals
import OAI.Computability.BorderVNP.FragmentBucketLayout

-- OAI/Computability/BorderVNP/CubeLabelISAProgram.lean
section

/-! # Traversal and memory readback of the native cube-label program

Each cell first scans every label. It commits the winning trial's bin numerators,
stores the winning word at the cell's own address, and advances its ordinal.
Per-cell costs are summed over the remaining public ordinals, allowing the work
to depend on the individual incidence-list lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private def storeLabel : Code := .block [
  .binary .add 22 21 1, .store 22 17, .binary .add 1 1 20]

/-- Select the first minimum, commit its bin cache, and write the label to memory. -/
def step (candidate commit : Code) : Code :=
  .block [select candidate,.copy 2 17,commit,storeLabel]

/-- Iterate from the current cell ordinal in register 1 to the exclusive bound in 19. -/
def assign (candidate commit : Code) : Code := .whileLt 1 19 (step candidate commit)

/-- The surrounding cell traversal adds writes to the cell counter, address
scratch, cursor, and incumbents of the label selector. -/
theorem assign_keeps {a b : Code} {r : Reg} (ha : a.keeps r = true) (hb : b.keeps r = true)
    (h₁ : r ≠ 1) (h₂ : r ≠ 2) (h₁₇ : r ≠ 17) (h₁₈ : r ≠ 18) (h₂₂ : r ≠ 22) :
    (assign a b).keeps r = true := by
  simp [assign,step,storeLabel,Code.block,Code.keeps,select_keeps ha h₂ h₁₇ h₁₈,hb,h₁,h₂,h₂₂]

/-- Deterministic trial and commit code give a deterministic cell traversal. -/
theorem assign_deterministic {a b : Code} (ha : a.deterministic = true)
    (hb : b.deterministic = true) : (assign a b).deterministic = true := by
  simp [assign,step,storeLabel,Code.block,Code.deterministic,select_deterministic ha,hb]

variable {w z cells base : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {a b : Code} {trialCost commitCost : ℕ → ℕ} {f : ℕ → Fin (z+1) → ℕ}
  {Ready : Bank w → Prop} {Image Committed : ℕ → Memory w → Prop}

/-- Interface between the cell loop and the fitted scoring and cache fragments.
The two memory images describe the state before a cell and immediately after
committing its cache. Writing its selected label links the latter to the next cell. -/
structure AssignmentPass (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a b : Code) (cells base : ℕ) (trialCost commitCost : ℕ → ℕ) (f : ℕ → Fin (z+1) → ℕ)
    (Ready : Bank w → Prop) (Image Committed : ℕ → Memory w → Prop) : Prop where
  /-- Fixed bound, unit increment and base address of the label array. -/
  values : ∀ s, Ready s → (s 19).val = cells ∧ (s 20).val = 1 ∧ (s 21).val = base
  /-- Scratch assignments of the outer loop preserve the static parameters. -/
  write : ∀ s, Ready s → ∀ r : Reg, r = 1 ∨ r = 2 ∨ r = 22 → ∀ v, Ready (Function.update s r v)
  /-- Each label store fits in the word-addressed array. -/
  room : ∀ c < cells, base+c < 2^w
  /-- Every trial at the current physical cache computes the corresponding score. -/
  trial : ∀ c < cells, ∀ m, Image c m →
    SelectionTrial pub macros m a (trialCost c) (f c) (fun s => Ready s ∧ (s 1).val = c)
  /-- The bin commit leaves the current ordinal and winning label in place. -/
  keeps : b.keeps 1 = true ∧ b.keeps 17 = true
  /-- Committing the winner updates the cache and preserves already assigned label words. -/
  commit : ∀ c < cells, ∀ s m, Ready s → (s 1).val = c → Image c m →
    (s 2).val = (Cube.firstMinimum (f c)).val →
    ∃ es t mt, Runs pub macros b s m es t mt ∧ traceCost es ≤ commitCost c ∧
      Ready t ∧ Committed c mt ∧ ∀ j < c, mt (base+j) = m (base+j)
  /-- The single label store produces the next mathematical prefix and cache image. -/
  advance : ∀ c < cells, ∀ m, Committed c m → ∀ v : Word w, v.val = (Cube.firstMinimum (f c)).val →
    Image (c+1) (Function.update m (base+c) v)

/-- Prefix of the public labels already realized at their true word addresses. -/
def Prefix (base : ℕ) (f : ℕ → Fin (z+1) → ℕ) (c : ℕ) (m : Memory w) : Prop :=
  ∀ j < c, (m (base+j)).val = (Cube.firstMinimum (f j)).val

private theorem append_prefix {m m' : Memory w} {c : ℕ} (h : Prefix base f c m)
    (old : ∀ j < c, m' (base+j) = m (base+j)) {v : Word w}
    (hv : v.val = (Cube.firstMinimum (f c)).val) :
    Prefix base f (c+1) (Function.update m' (base+c) v) := by
  intro j hj
  by_cases he : j = c
  · simpa [he] using hv
  · have hl : j < c := by omega
    rw [Function.update_of_ne (show base+j ≠ base+c by omega),old j hl]
    exact h j hl

private theorem store_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c < cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) :
    ∃ es t, Runs pub macros storeLabel s m es t (Function.update m (base+c) (s 17)) ∧
      traceCost es = 3 ∧ Ready t ∧ (t 1).val = c+1 := by
  let addr := s 21 + s 1
  let u := Function.update s 22 addr
  have rv : Runs pub macros (.binary .add 22 21 1) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu : Ready u := ctx.write _ hr 22 (by simp) _
  have huaddr : (u 22).val = base+c := by
    simp only [u,Function.update_self,addr,Fin.val_add,(ctx.values s hr).2.2,h₁,
      Nat.mod_eq_of_lt (ctx.room c hc)]
  have huword : u 17 = s 17 := Function.update_of_ne (by decide) ..
  have sw := Runs.store pub macros 22 17 u m
  rw [huaddr,huword] at sw
  let t := Function.update u 1 (u 1 + u 20)
  let m' := Function.update m (base+c) (s 17)
  have inc : Runs pub macros (.binary .add 1 1 20) u m' [tick w] t m' := Runs.localStep m' rfl rfl
  have hu₁ : (u 1).val = c := by simpa (config := {decide := true}) [u] using h₁
  have fit : cells < 2^w := (ctx.values s hr).1 ▸ (s 19).isLt
  refine ⟨_,t,rv.seq (sw.seq inc),rfl,ctx.write _ hu 1 (by simp) _,?_⟩
  simp only [t,Function.update_self,Fin.val_add,hu₁,(ctx.values u hu).2.1,
    Nat.mod_eq_of_lt (show c+1 < 2^w by omega)]

/-- Tick allowance of one cell, including its loop guard. Only the incidence
costs for the current cell enter this expression. -/
def cellTicks (z : ℕ) (trialCost commitCost : ℕ → ℕ) (c : ℕ) : ℕ :=
  (z+1)*(trialCost c+5)+4 + commitCost c + 5

/-- One cell's native trace establishes the next cache image and the extended
prefix of least-minimum labels. The allowance includes its enclosing loop guard. -/
theorem step_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c < cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) (image : Image c m) (pre : Prefix base f c m) :
    ∃ es t mt, Runs pub macros (step a b) s m es t mt ∧
      1+traceCost es ≤ cellTicks z trialCost commitCost c ∧ Ready t ∧
      (t 1).val = c+1 ∧ Image (c+1) mt ∧ Prefix base f (c+1) mt := by
  obtain ⟨es,u,sel,et,⟨hu,hu₁⟩,hwin,_⟩ := select_run (ctx.trial c hc m image) s ⟨hr,h₁⟩
  let v := Function.update u 2 (u 17)
  have copy : Runs pub macros (.copy 2 17) u m [tick w] v m := Runs.localStep m rfl rfl
  have hv := ctx.write u hu 2 (by simp) (u 17)
  have hv₁ : (v 1).val = c := by simpa (config := {decide := true}) [v] using hu₁
  have hv₂ : (v 2).val = (Cube.firstMinimum (f c)).val := by simpa [v] using hwin
  obtain ⟨fs,p,mp,com,ft,hp,im',old⟩ := ctx.commit c hc v m hv hv₁ image hv₂
  have hp₁ := (congrArg Fin.val (com.keepsReg ctx.keeps.1)).trans hv₁
  have hp₁₇ : (p 17).val = (Cube.firstMinimum (f c)).val := by
    rw [com.keepsReg ctx.keeps.2]
    simpa (config := {decide := true}) [v] using hwin
  obtain ⟨gs,t,st,gt,ht,ht₁⟩ := store_run ctx hc p mp hp hp₁
  refine ⟨_,t,_,sel.seq (copy.seq (com.seq st)),?_,ht,ht₁,ctx.advance c hc mp im' _ hp₁₇,
    append_prefix pre old hp₁₇⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change 1+(traceCost es + (1+(traceCost fs + traceCost gs))) ≤ _
  unfold cellTicks
  omega

/-- The outer program returns after the last cell. Readback at each address is
exactly the first minimizing label for that stage's score, with the final cache
image present in the same memory. Its total work is the sum of the actual
per-cell allowances and the terminating guard. -/
theorem assign_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c ≤ cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) (image : Image c m) (pre : Prefix base f c m) :
    ∃ es t mt, Runs pub macros (assign a b) s m es t mt ∧
      traceCost es ≤ (∑ j ∈ Finset.Ico c cells, cellTicks z trialCost commitCost j)+1 ∧
      Ready t ∧ (t 1).val = cells ∧ Image cells mt ∧ Prefix base f cells mt := by
  by_cases live : c < cells
  · have guard : s 1 < s 19 := Fin.lt_def.mpr (by simpa only [h₁,(ctx.values s hr).1] using live)
    obtain ⟨es,u,mu,one,et,hu,hu₁,im',pre'⟩ := step_run ctx live s m hr h₁ image pre
    obtain ⟨fs,t,mt,rest,ft,ht,ht₁,im'',pre''⟩ := assign_run ctx live u mu hu hu₁ im' pre'
    refine ⟨_,t,mt,Runs.whileStep guard one rest,?_,ht,ht₁,im'',pre''⟩
    change 1+traceCost (es++fs) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,Finset.sum_eq_sum_Ico_succ_bot live]
    change 1+(traceCost es + traceCost fs) ≤ _
    change traceCost fs ≤ (∑ j ∈ Finset.Ico (c+1) cells, cellTicks z trialCost commitCost j)+1 at ft
    omega
  · obtain rfl : c = cells := by omega
    have guard : ¬ s 1 < s 19 := by simp only [Fin.lt_def,h₁,(ctx.values s hr).1,lt_self_iff_false,not_false_eq_true]
    exact ⟨_,s,m,Runs.whileDone guard,by simp; rfl,hr,h₁,image,pre⟩
termination_by cells-c

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelISATicks.lean
section

/-! # Closed sparse tick count for the public label pass

All terms involving the number of cable descriptors add over the incidence
lists. The remaining terms are charged once per cell or once for setup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Finset

/-- Allowance for scoring one candidate on the cache and its incident lists. -/
def scoreTicks (Z degree : ℕ) := (Z^2+Z)*(24*degree+18)+3

/-- Allowance for committing the least minimizing candidate on the same bins. -/
def commitTicks (Z degree : ℕ) := (Z^2+Z)*(24*degree+18)+2

/-- The fitted scoring and commit allowances in one complete iteration, including
its loop guard. The dependence on the number of incident descriptors is linear. -/
theorem cellTicks_exact (z c : ℕ) (degree : ℕ → ℕ) :
    cellTicks z (fun i => scoreTicks (z+1) (degree i)) (fun i => commitTicks (z+1) (degree i)) c =
      let Z := z+1
      let G := Z^2+Z
      24*(Z+1)*G*degree c + (18*(Z+1)*G+8*Z+11) := by
  dsimp [cellTicks,scoreTicks,commitTicks]
  ring

/-- Complete allowance for the setup, ordinal loop, and terminating guard. -/
def assignmentTicks (setupSlots z cells : ℕ) (degree : ℕ → ℕ) : ℕ :=
  setupSlots + ((∑ c ∈ Ico 0 cells,
    cellTicks z (fun i => scoreTicks (z+1) (degree i)) (fun i => commitTicks (z+1) (degree i)) c)+1)

/-- The loop's allowance is an explicit affine function of the number of cells
and the total number of incidences, with no maximal-degree replacement. -/
theorem assignmentTicks_exact (setupSlots z cells : ℕ) (degree : ℕ → ℕ) :
    assignmentTicks setupSlots z cells degree =
      let Z := z+1
      let G := Z^2+Z
      setupSlots+1 + 24*(Z+1)*G*(∑ c ∈ range cells, degree c) +
        (18*(Z+1)*G+8*Z+11)*cells := by
  simp only [assignmentTicks,cellTicks_exact,Nat.Ico_zero_eq_range,sum_add_distrib,
    ← mul_sum, sum_const,card_range,smul_eq_mul]
  ring

private theorem coefficients (Z : ℕ) :
    24*(Z+1)*(Z^2+Z) ≤ 200*(Z+1)^3 ∧ 18*(Z+1)*(Z^2+Z)+8*Z+11 ≤ 200*(Z+1)^3 := by
  constructor <;> nlinarith only [Nat.zero_le (Z^3), Nat.zero_le (Z^2), Nat.zero_le Z]

/-- A fixed setup of fewer than 200 slots and the sparse public scan together
fit a cubic alphabet factor times one plus the cell and incidence counts. -/
theorem assignmentTicks_le {setupSlots : ℕ} (hs : setupSlots < 200) (z cells : ℕ) (degree : ℕ → ℕ) :
    assignmentTicks setupSlots z cells degree ≤
      200*(1+cells+(∑ c ∈ range cells, degree c))*((z+1)+1)^3 := by
  rw [assignmentTicks_exact]
  let Z := z+1
  let D := ∑ c ∈ range cells, degree c
  have hz : 1 ≤ (Z+1)^3 := Nat.one_le_pow _ _ (by omega)
  have hsetup : setupSlots+1 ≤ 200*(Z+1)^3 := Nat.le_trans hs (Nat.le_mul_of_pos_right _ hz)
  obtain ⟨hd,hc⟩ := coefficients Z
  calc
    _ ≤ 200*(Z+1)^3 + 200*(Z+1)^3*D + 200*(Z+1)^3*cells :=
      Nat.add_le_add (Nat.add_le_add hsetup (Nat.mul_le_mul_right _ hd)) (Nat.mul_le_mul_right _ hc)
    _ = _ := by dsimp [Z,D]; ring

/-- The same complete program fits the manuscript's previously established
asymptotic clock when all degrees are bounded by the indicated sparse cap. -/
theorem assignmentTicks_le_scanEnvelope {setupSlots : ℕ} (hs : setupSlots < 200) (z cells cap : ℕ)
    (degree : ℕ → ℕ) (bounded : ∀ c < cells, degree c ≤ cap) :
    assignmentTicks setupSlots z cells degree ≤ Cube.MeanChoice.scanEnvelope 200 cells cap (z+1) := by
  have total : (∑ c ∈ range cells, degree c) ≤ cells*cap := by
    calc
      _ ≤ ∑ _c ∈ range cells, cap := sum_le_sum fun c hc => bounded c (mem_range.mp hc)
      _ = _ := by simp
  apply (assignmentTicks_le hs z cells degree).trans
  unfold Cube.MeanChoice.scanEnvelope
  have rows : 1+cells+(∑ c ∈ range cells, degree c) ≤ (cells+1)*(cap+1) := by
    rw [Nat.add_mul,Nat.mul_add,one_mul]
    omega
  calc
    _ ≤ 200*((cells+1)*(cap+1))*((z+1)+1)^6 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ rows) (Nat.pow_le_pow_right (by omega) (by decide))
    _ = _ := by ring

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelISAChooser.lean
section

/-! # Public frame, score, and reference images for the native label chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Load the alphabet, arrays and cell count, and start at cell zero. -/
def setup : Code := .block [
  readFrame 0 62 63 56, readFrame 19 62 63 11, readFrame 21 62 63 48,
  readFrame 28 62 63 49, readFrame 29 62 63 50, readFrame 34 62 63 51,
  readFrame 35 62 63 52, readFrame 36 62 63 53, .constant 1 0, .constant 23 0,
  .constant 20 1, .constant 30 4, .binary .mul 38 0 0, .binary .add 39 38 0]

/-- Score one candidate, including a fresh zero accumulator. -/
def candidate : Code := .seq (.constant 16 0) (pass false binContrib)

/-- Commit the winning candidate by replacing each scaled cache word. -/
def commit : Code := pass true binContrib

/-- Complete finite instruction table after the linked incidence index has been built. -/
def program : Code := .seq setup (assign candidate commit)

/-- The fixed label program contains only ordinary deterministic operations. -/
theorem program_deterministic : program.deterministic = true := by decide

set_option maxHeartbeats 600000 in
/-- Loading the allocated frame preserves shared memory and produces every static
parameter of the chooser. Only the last frame address and the bin count need room. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hf : (pub 0).val + 56 < 2^w)
    (hz : let p := Frame.decode (pub 0).val (readings m); p.Z^2+p.Z < 2^w) :
    let p := Frame.decode (pub 0).val (readings m)
    ∃ tr t, Runs pub macros setup s m tr t m ∧ traceCost tr ≤ setup.slots ∧
      p.loaded (.ofWords t m) ∧ (t 1).val = 0 := by
  intro p
  let z := NatState.ofWords s m
  have fs (d : Reg) (f : Word 8) (z' : NatState) (h : f.val ≤ 56) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z' :=
    readFrame_fixedSafe d f _ _ w (by change (pub 0).val+f.val < _; omega)
  have safe : setup.fixedSafe w (readings pub) z := by
    change (readings m ((pub 0).val+56))^2 + readings m ((pub 0).val+56) < 2^w at hz
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,fs,z,
      NatState.ofWords,readings,pow_two] at hz ⊢
    have hw : w ≠ 0 := by rintro rfl; simp at hf
    simp_all
    omega
  obtain ⟨tr,t,mt,r,hcost,he⟩ := setup.runFixed pub macros s m safe
  have eqmem : mt = m := funext fun a => Fin.ext (congrFun (congrArg NatState.mem he) a)
  subst mt
  refine ⟨_,t,r,hcost,?_,?_⟩
  · intro k hk
    rw [he]
    simp only [params,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        readFrame_fixedEval,Frame.param,Frame.decode,p,addressOp,NatState.ofWords,readings,pow_two]
  · change (NatState.ofWords t m).reg 1 = 0
    rw [he]
    simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval]

/-- Score computed from the true old means and the new incident contributions. -/
def Frame.score (p : Frame) (c : ℕ) (m : ℕ → ℕ) (rows : List Incident) (v : ℕ) :=
  (p.bins c v m rows).score m (p.Z^2+p.Z)

/-- The first minimizing label in public numeric order. -/
def Frame.winner (p : Frame) (z c : ℕ) (m : ℕ → ℕ) (rows : List Incident) : Fin (z+1) :=
  Cube.firstMinimum (fun v => p.score c m rows v.val)

/-- Full committed mean table before writing the cell label. -/
def Frame.updated (p : Frame) (z c : ℕ) (m : ℕ → ℕ) (rows : List Incident) : ℕ → ℕ :=
  (p.bins c (p.winner z c m rows).val m rows).image m (p.Z^2+p.Z)

/-- The mathematical memory image after the first `c` decisions. The recurrence
takes its minimizer over unbounded natural scores. -/
def Frame.prefix (p : Frame) (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | c+1 => let t := p.prefix z rows m c
           Function.update (p.updated z c t (rows c)) (p.labels+c) (p.winner z c t (rows c)).val

/-- Conditions on physical addresses and natural arithmetic at the bin probes of a pass. -/
structure PassRoom (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (rows : List Incident) (change : Bool) : Prop where
  /-- The incidence links are valid and all of their address computations fit. -/
  room : ∀ i < p.Z^2+p.Z, p.room w c v i ((p.bins c v m rows).memory change m i) rows
  /-- Earlier cache writes preserve the row data and labels used by this bin. -/
  same : ∀ i < p.Z^2+p.Z, p.incident c v i ((p.bins c v m rows).memory change m i) rows =
    p.incident c v i m rows
  /-- Each visited bin and the accumulated integer score fit the selected word width. -/
  fit : ∀ i < p.Z^2+p.Z, (p.bins c v m rows).fits change w m 0 i

/-- Native cost of one whole pass excluding the optional score-accumulator reset. -/
def Frame.passTicks (p : Frame) (rows : List Incident) :=
  (p.Z^2+p.Z)*(24*rows.length+18)+2

/-- Static register invariant independent of memory. -/
def Frame.registers {w : ℕ} (p : Frame) (s : Bank w) := ∀ k ∈ params, (s k).val = p.param k.val

/-- Assigning a scratch register preserves the fixed layout parameters. -/
theorem Frame.registers_update {w : ℕ} {p : Frame} {s : Bank w} (h : p.registers s)
    {r : Reg} (off : r ∉ params) (u : Word w) : p.registers (Function.update s r u) := by
  intro k hk
  have ne : k ≠ r := by rintro rfl; exact off hk
  rw [Function.update_of_ne ne]
  exact h k hk

/-- A run that does not overwrite any layout parameter preserves the static frame. -/
theorem Frame.registers_run {w : ℕ} {p : Frame} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m c tr t mt} (h : p.registers s) (r : Runs pub macros c s m tr t mt)
    (kept : ∀ k ∈ params, c.keeps k = true) : p.registers t := by
  intro k hk
  rw [r.keepsReg (kept k hk)]
  exact h k hk

/-- The fitted native trial fragment computes its score from the physical old means
and all incident-after sums, leaving shared memory unchanged. -/
theorem candidate_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (rows : List Incident)
    (h : p.registers s) (hc : (s 1).val = c) (hv : (s 2).val = v)
    (room : PassRoom p w c v (readings m) rows false) :
    ∃ tr t, Runs pub macros candidate s m tr t m ∧ traceCost tr ≤ p.passTicks rows+1 ∧
      p.registers t ∧ (t 1).val = c ∧ (t 16).val = p.score c (readings m) rows v := by
  let u := Function.update s 16 (0 : Word w)
  have init : Runs pub macros (.constant 16 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu := p.registers_update h (r := 16) (by decide) (0 : Word w)
  have u16 : (u 16).val = 0 := by simp [u]
  obtain ⟨fs,t,mt,run,cost,_,score,mem⟩ := framePass_run pub macros false p c v u m rows hu
    (by simpa (config := {decide := true}) [u] using hc)
    (by simpa (config := {decide := true}) [u] using hv) room.room room.same
    (by simpa only [u16] using room.fit)
  have mt' : mt = m := funext fun j => Fin.ext (congrFun mem j)
  subst mt
  have rr : Runs pub macros candidate s m _ t m := init.seq run
  refine ⟨_,_,rr,?_,p.registers_run h rr (by decide),?_,?_⟩
  · change 1+traceCost fs ≤ _; unfold Frame.passTicks; omega
  · rw [rr.keepsReg (k := 1) (by decide)]; exact hc
  · simpa only [PassBins.total,u16,Frame.score,Bool.false_eq_true,ite_false,Nat.zero_add] using score

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelISARealization.lean
section

/-! # Physical execution of the complete sparse label scan

The hypotheses refer only to the decoded frame, incidence lists, and the unbounded
natural memory images. The conclusion runs the single fixed instruction table with
arbitrary initial registers and reads back every chosen label and final bin word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Natural-word room for the reachable label and mean tables, including separation
of the output label array from all cache writes. -/
structure Frame.Fitted (p : Frame) (w z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) : Prop where
  /-- Number of legal labels. -/
  alphabet : p.Z = z+1
  /-- Last counted bin ordinal fits in a word. -/
  count : p.Z^2+p.Z < 2^w
  /-- Addresses of the final chosen labels. -/
  labels : ∀ c < p.cells, p.labels+c < 2^w
  /-- The label array is disjoint from the conditional-mean cache. -/
  distinct : ∀ c < p.cells, ∀ i < p.Z^2+p.Z, p.labels+c ≠ p.cacheAddr i
  /-- All candidate queries are safe on the natural prefix image. -/
  trials : ∀ c < p.cells, ∀ v : Fin (z+1),
    PassRoom p w c v.val (p.prefix z rows m c) (rows c) false
  /-- Updating the winning cache preserves its own incident input arrays. -/
  commits : ∀ c < p.cells, let t := p.prefix z rows m c
    PassRoom p w c (p.winner z c t (rows c)).val t (rows c) true

private theorem commit_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (rows : List Incident)
    (h : p.registers s) (hc : (s 1).val = c) (hv : (s 2).val = v)
    (room : PassRoom p w c v (readings m) rows true) :
    ∃ tr t mt, Runs pub macros commit s m tr t mt ∧ traceCost tr ≤ p.passTicks rows ∧
      p.registers t ∧ readings mt = (p.bins c v (readings m) rows).image (readings m) (p.Z^2+p.Z) := by
  obtain ⟨tr,t,mt,run,cost,_,_,mem⟩ := framePass_run pub macros true p c v s m rows h hc hv
    room.room room.same room.fit
  exact ⟨_,_,_,run,cost,p.registers_run h run (by decide),mem⟩

private theorem readings_update {w : ℕ} (m : Memory w) (k : ℕ) (v : Word w) :
    readings (Function.update m k v) = Function.update (readings m) k v.val := by
  funext j
  by_cases eq : j = k <;> simp [readings,eq]

private theorem assignment {w z : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (rows : ℕ → List Incident) (m₀ : ℕ → ℕ) (fit : p.Fitted w z rows m₀) :
    let pref := p.prefix z rows m₀
    let score := fun c (v : Fin (z+1)) => p.score c (pref c) (rows c) v.val
    AssignmentPass pub macros candidate commit p.cells p.labels
      (fun c => p.passTicks (rows c)+1) (fun c => p.passTicks (rows c)) score p.registers
      (fun c m => readings m = pref c) (fun c m => readings m = p.updated z c (pref c) (rows c)) := by
  intro pref score
  refine ⟨fun s h => ⟨h 19 (by decide), h 20 (by decide), h 21 (by decide)⟩,?_,fit.labels,?_,
    by decide,?_,?_⟩
  · intro s h k hk u
    apply p.registers_update h
    rcases hk with rfl|rfl|rfl <;> decide
  · intro c hc m image
    refine ⟨fun s h => ⟨(h.1 0 (by decide)).trans fit.alphabet, h.1 20 (by decide),h.1 23 (by decide)⟩,
      ?_,?_,?_⟩
    · intro s hs k hk u
      have off : k ∉ params := by rcases hk with rfl|rfl|rfl <;> decide
      have ne : (1 : Reg) ≠ k := by rcases hk with rfl|rfl|rfl <;> decide
      exact ⟨p.registers_update hs.1 off u,by rw [Function.update_of_ne ne]; exact hs.2⟩
    · intro k hk
      rcases hk with rfl|rfl|rfl <;> decide
    · intro v s hs hv
      obtain ⟨tr,t,run,cost,ht,cell,result⟩ := candidate_run pub macros p c v s m (rows c)
        hs.1 hs.2 hv (image ▸ fit.trials c hc v)
      rw [image] at result
      exact ⟨_,_,run,cost,⟨ht,cell⟩,result⟩
  · intro c hc s m hs cell image hv
    let v := p.winner z c (pref c) (rows c)
    change (s 2).val = v.val at hv
    obtain ⟨tr,t,mt,run,cost,ht,mem⟩ := commit_run pub macros p c v s m (rows c) hs cell hv
      (image ▸ fit.commits c hc)
    refine ⟨_,_,_,run,cost,ht,by simpa only [image,Frame.updated,v] using mem,?_⟩
    intro j hj
    apply Fin.ext
    change readings mt (p.labels+j) = readings m (p.labels+j)
    rw [mem]
    exact PassBins.image_off _ _ _ _ (fun i hi => fit.distinct j (hj.trans hc) i hi)
  · intro c _ m after v hv
    rw [readings_update,after,hv]
    rfl

/-- The actual native table returns the complete memory image, including the same first
minimizer as the unbounded natural calculation for each visited cell. The upper bound
counts the linked visits, arithmetic, all trials and commits, and frame reads. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (rows : ℕ → List Incident) (s : Bank w) (m : Memory w)
    (hf : (pub 0).val+56 < 2^w)
    (fit : (Frame.decode (pub 0).val (readings m)).Fitted w z rows (readings m)) :
    let p := Frame.decode (pub 0).val (readings m)
    let pref := p.prefix z rows (readings m)
    ∃ tr t mt, Runs pub macros program s m tr t mt ∧
      traceCost tr ≤ assignmentTicks setup.slots z p.cells (fun c => (rows c).length) ∧
      (t 1).val = p.cells ∧ readings mt = pref p.cells ∧
      ∀ c < p.cells, (mt (p.labels+c)).val = (p.winner z c (pref c) (rows c)).val := by
  intro p pref
  obtain ⟨gs,b,load,setupCost,params,zero⟩ := setup_run pub macros s m hf fit.count
  have ctx := assignment pub macros p rows (readings m) fit
  obtain ⟨fs,t,mt,run,cost,_,cells,mem,labels⟩ := assign_run ctx (c := 0) (Nat.zero_le _)
    b m params zero rfl (fun _ hj => (Nat.not_lt_zero _ hj).elim)
  refine ⟨_,t,mt,load.seq run,?_,cells,mem,labels⟩
  unfold assignmentTicks
  apply (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add setupCost ?_)
  have hz : p.Z = z+1 := fit.alphabet
  simpa only [Frame.passTicks,hz,scoreTicks,commitTicks,Nat.add_assoc] using cost

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelISAPassRoom.lean
section

/-! # Word and address bounds for the complete label pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- The scored partial sums increase with the number of visited bins. -/
theorem PassBins.score_mono (b : PassBins) (m : ℕ → ℕ) : Monotone (b.score m) :=
  monotone_nat_of_le_succ fun i => by rw [b.score_succ]; omega

/-- The trial's full score bounds every intermediate score and each multiplication. -/
theorem PassRoom.trial (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (initial : ∀ i < p.Z^2+p.Z, p.room w c v i m es)
    (cap : p.score c m es v < 2^w) : PassRoom p w c v m es false := by
  refine ⟨initial,fun _ _ => rfl,?_⟩
  intro i hi
  let b := p.bins c v m es
  change 0 + b.score m i + m (b.addr i) * b.after i < 2^w
  rw [Nat.zero_add, ← b.score_succ]
  exact (b.score_mono m (Nat.succ_le_of_lt hi)).trans_lt cap

/-- Disjoint cache segments assign a unique physical address to every bin ordinal. -/
theorem Frame.cacheAddr_inj (p : Frame)
    (segments : p.cables+p.Z^2 ≤ p.data ∨ p.data+p.Z ≤ p.cables)
    {i j : ℕ} (hi : i < p.Z^2+p.Z) (hj : j < p.Z^2+p.Z) (eq : p.cacheAddr i = p.cacheAddr j) :
    i = j := by
  unfold cacheAddr at eq
  split at eq <;> split at eq <;> omega

/-- A commit can use initial fit bounds at every bin, since earlier writes touch
distinct cache addresses and leave the scanner's input words intact. -/
theorem PassRoom.commit (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (initial : ∀ i < p.Z^2+p.Z, p.room w c v i m es)
    (segments : p.cables+p.Z^2 ≤ p.data ∨ p.data+p.Z ≤ p.cables)
    (off : ∀ a ∈ p.probes c m es, ∀ j < p.Z^2+p.Z, a ≠ p.cacheAddr j)
    (safe : ∀ i < p.Z^2+p.Z,
      let b := p.bins c v m es
      b.before i ≤ m (b.addr i) ∧ m (b.addr i) - b.before i + b.after i < 2^w) :
    PassRoom p w c v m es true := by
  let b := p.bins c v m es
  have transport (i : ℕ) (hi : i < p.Z^2+p.Z) := p.pass_room true w c v i m es (initial i hi)
    (fun a ha j hj => off a ha j (hj.trans hi))
  refine ⟨fun i hi => (transport i hi).1,fun i hi => (transport i hi).2,?_⟩
  intro i hi
  have orig : b.image m i (b.addr i) = m (b.addr i) := b.image_off m i (b.addr i) (by
    intro j hj eq
    exact (Nat.ne_of_gt hj) (p.cacheAddr_inj segments hi (hj.trans hi) eq))
  change b.before i ≤ b.image m i (b.addr i) ∧ b.image m i (b.addr i)-b.before i+b.after i < 2^w
  rw [orig]
  exact safe i hi

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelDirectoryProgram.lean
section

/-! # One fixed RAM program constructing the sparse directory and choosing all labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- The complete public label routine, including its own directory initialization. -/
def directoryProgram : Code := .seq program LabelTrial.program

/-- Initialization and choice use only deterministic team instructions. -/
theorem directoryProgram_deterministic : directoryProgram.deterministic = true := by decide

/-- Exact bound for initialization from the occupied source and destination arrays. -/
def initTicks (l : Layout) := 63+6*l.cells+40*l.cableCount+13*l.deliveryCount+4*l.labels^2+5*l.labels

/-- The constants in the initialization bound count actual row slots and both loop ends. -/
theorem initTicks_eq (l : Layout) : initTicks l = setup.slots + (Phase.clear.ticks l +
    (Phase.cable.ticks l + (Phase.delivery.ticks l + (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))) := by
  change initTicks l = 53 + (l.cells*6+2+(l.cableCount*40+2+(l.deliveryCount*13+2+
    (l.labels*l.labels*4+2+(l.labels*5+2)))))
  unfold initTicks
  ring

/-- Clearing and construction take linear time in the cells, descriptors and mean bins. -/
theorem initTicks_le (l : Layout) :
    initTicks l ≤ 63*(l.cells+l.cableCount+l.deliveryCount+l.labels^2+1) := by
  have leq : l.labels ≤ l.labels^2 := Nat.le_self_pow (by decide) _
  unfold initTicks
  omega

/-- Per-cell incident lists extracted from the actual initial cable triples. -/
def directoryRows (l : Layout) (m : ℕ → ℕ) (c : ℕ) : List LabelTrial.Incident :=
  incidents (cableAt l m) c l.cableCount

/-- From the original frame, with arbitrary starting registers, the combined
native execution returns the chooser's full memory image and the winning label
word at every cell. Its tick count includes both initialization and all scans. -/
theorem directoryProgram_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let l := layout (pub 0).val before
    let p := LabelTrial.Frame.decode (pub 0).val before
    let rows := directoryRows l before
    let initial := (image l before).mem
    let pref := p.prefix z rows initial
    (pub 0).val+56 < l.heads → (pub 0).val+56 < 2^w →
    Allocated l → Endpoints l before → Fits l w before → p.Fitted w z rows initial →
    ∃ tr t mt, Runs pub macros directoryProgram s m tr t mt ∧
      traceCost tr ≤ initTicks l + LabelTrial.assignmentTicks LabelTrial.setup.slots z l.cells
        (fun c => (rows c).length) ∧
      (t 1).val = l.cells ∧ readings mt = pref l.cells ∧
      ∀ c < l.cells, (mt (p.labels+c)).val = (p.winner z c (pref c) (rows c)).val := by
  intro before l p rows initial pref frame hf al ep fit chooser
  have hz : l.labels*l.labels < 2^w := by
    have count := chooser.count
    change l.labels^2+l.labels < 2^w at count
    rw [pow_two] at count
    omega
  obtain ⟨es,u,mu,build,bc,ready⟩ := program_runs pub macros s m hf hz (room_of_fits l before w al ep fit)
  have mem : readings mu = initial := ready.2.2.2
  have untouched := (image_view l before al ep).input
  have field (k : ℕ) (hk : k ≤ 56) : readings mu ((pub 0).val+k) = before ((pub 0).val+k) := by
    rw [mem]; exact untouched _ (by omega)
  have eq : LabelTrial.Frame.decode (pub 0).val (readings mu) = p := by
    dsimp only [p,LabelTrial.Frame.decode]
    simp only [field _ (by decide : 56 ≤ 56),field _ (by decide : 11 ≤ 56),
      field _ (by decide : 48 ≤ 56),field _ (by decide : 49 ≤ 56),field _ (by decide : 50 ≤ 56),
      field _ (by decide : 51 ≤ 56),field _ (by decide : 52 ≤ 56),field _ (by decide : 53 ≤ 56)]
  obtain ⟨fs,t,mt,choose,fc,endCell,table,win⟩ := LabelTrial.program_run pub macros z rows u mu hf
    (by rw [eq,mem]; exact chooser)
  rw [eq] at fc endCell table win
  rw [mem] at table win
  refine ⟨es++fs,t,mt,build.seq choose,?_,endCell,table,win⟩
  rw [initTicks_eq]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add bc fc)

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelDirectoryTicks.lean
section

/-! # Sparse end-to-end cost of constructing and traversing the label directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Finset
open scoped BigOperators

/-- Adding a live oriented cable increases the degree only at its two endpoints. -/
theorem Cable.prepend_length (e : Cable) (c : ℕ) (xs : List Incident) :
    (e.prepend c xs).length ≤ xs.length + (if c=e.src then 1 else 0) + (if c=e.dst then 1 else 0) := by
  unfold Cable.prepend
  split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- The total number of linked visits across the cells is at most twice the number
of physical cable descriptors, even with parallel cables and absorbed rows. -/
theorem incidence_count_le (rows : ℕ → Cable) (cells n : ℕ) :
    (∑ c ∈ range cells, (incidents rows c n).length) ≤ 2*n := by
  induction n with
  | zero => simp [incidents]
  | succ i ih =>
    have h := sum_le_sum (s := range cells) (fun c _ => (rows i).prepend_length c (incidents rows c i))
    change (∑ c ∈ range cells, ((rows i).prepend c (incidents rows c i)).length) ≤ _
    apply h.trans
    rw [sum_add_distrib,sum_add_distrib]
    simp only [sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega

/-- Total cost of the fixed initializer followed by all candidate and commit passes. -/
def directoryTicks (l : Layout) (z : ℕ) (m : ℕ → ℕ) :=
  initTicks l + assignmentTicks RoutingISA.LabelTrial.setup.slots z l.cells
    (fun c => (directoryRows l m c).length)

/-- The complete machine is linear in the actual cell and descriptor counts and
uses a cubic factor in the number of labels. -/
theorem directoryTicks_le (l : Layout) (m : ℕ → ℕ) (z : ℕ) (hz : l.labels = z+1) :
    directoryTicks l z m ≤ 600*(1+l.cells+l.cableCount+l.deliveryCount)*(l.labels+1)^3 := by
  let n := 1+l.cells+l.cableCount+l.deliveryCount
  let k := (l.labels+1)^3
  have pos : 0 < n := by dsimp [n]; omega
  have one : 0 < k := by dsimp [k]; positivity
  have sq : l.labels^2 ≤ k := by
    dsimp [k]
    nlinarith only [Nat.zero_le (l.labels^3), Nat.zero_le (l.labels^2), Nat.zero_le l.labels]
  have count : (∑ c ∈ range l.cells, (directoryRows l m c).length) ≤ 2*l.cableCount :=
    incidence_count_le _ _ _
  have scan := assignmentTicks_le (setupSlots := RoutingISA.LabelTrial.setup.slots) (by decide) z l.cells
    (fun c => (directoryRows l m c).length)
  rw [← hz] at scan
  have nn := Nat.le_mul_of_pos_right n one
  have kk := Nat.le_mul_of_pos_left k pos
  have init := initTicks_le l
  have a : initTicks l ≤ 126*(n*k) := by have hn : n = 1+l.cells+l.cableCount+l.deliveryCount := rfl; omega
  have c : 1+l.cells+(∑ i ∈ range l.cells, (directoryRows l m i).length) ≤ 2*n := by dsimp [n]; omega
  have b := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 200 c))
  change directoryTicks l z m ≤ 600*n*k
  unfold directoryTicks
  calc
    _ ≤ 126*(n*k)+(200*(2*n))*k := Nat.add_le_add a (scan.trans b)
    _ = 526*(n*k) := by ring
    _ ≤ 600*n*k := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

/-- The physical rate obeys the manuscript's scan envelope for sparse descriptor counts. -/
theorem directoryTicks_le_envelope (l : Layout) (m : ℕ → ℕ) (z B degree : ℕ) (hz : l.labels = z+1)
    (counts : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(l.cells+1)*(degree+1)) :
    directoryTicks l z m ≤ MeanChoice.scanEnvelope (600*B) l.cells degree l.labels := by
  apply (directoryTicks_le l m z hz).trans
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 600 counts)
    (Nat.pow_le_pow_right (show 0 < l.labels+1 by omega) (show 3 ≤ 6 by decide))
  simpa only [MeanChoice.scanEnvelope,Nat.mul_assoc] using h

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/LabelIndexChooserSpace.lean
section

/-! # Static words of the indexed label chooser at every cell and bin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- Completed cell decisions alter only cache words and the labels already assigned. -/
theorem Frame.prefix_off (p : Frame) (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) (c a : ℕ)
    (cache : ∀ i < p.Z^2+p.Z, a ≠ p.cacheAddr i) (lab : ∀ j < c, a ≠ p.labels+j) :
    p.prefix z rows m c a = m a := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Frame.prefix,Function.update_of_ne (lab c (Nat.lt_succ_self _))]
    unfold Frame.updated
    rw [PassBins.image_off _ _ _ a cache]
    exact ih fun j hj => lab j (Nat.lt_succ_of_lt hj)

private theorem sums_congr (q : Query) (m n : ℕ → ℕ) (es : List Incident)
    (labels : ∀ e ∈ es, m (q.labels+e.other) = n (q.labels+e.other)) : q.sums m es = q.sums n es := by
  have eq : es.map (q.weights m) = es.map (q.weights n) := List.map_congr_left fun e he =>
    by simp only [Query.weights,labels e he]
  simpa only [Query.sums,List.map_map,Function.comp_def] using congrArg (fun xs : List (ℕ×ℕ) =>
    ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)) eq

/-- Numerators are functions only of the incident endpoint labels and the cell's own demand. -/
theorem Frame.incident_congr (p : Frame) (c v i : ℕ) (m n : ℕ → ℕ) (es : List Incident)
    (labs : ∀ e ∈ es, m (p.labels+e.other) = n (p.labels+e.other))
    (data : m (p.demands+c) = n (p.demands+c)) :
    p.incident c v i m es = p.incident c v i n es := by
  unfold incident
  split
  · exact sums_congr _ m n es labs
  · rw [data]

end RoutingISA.LabelTrial

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- A cache word always belongs to one of the two allocated bin segments. -/
theorem cache_between (l : Layout) (al : Allocated l) (lab i : ℕ) (hi : i < l.labels^2+l.labels) :
    l.cableMean ≤ (l.trialFrame lab).cacheAddr i ∧ (l.trialFrame lab).cacheAddr i < l.dataMean+l.labels := by
  have sep := al.cableMean
  rw [← pow_two] at sep
  change l.cableMean ≤ (if i < l.labels^2 then l.cableMean+i else l.dataMean+(i-l.labels^2)) ∧ _
  dsimp only [Layout.trialFrame,Frame.cacheAddr]
  split <;> omega

/-- The output label array can be placed before the heads or after the final cache. -/
def LabelSegment (l : Layout) (lab : ℕ) : Prop :=
  lab+l.cells ≤ l.heads ∨ l.dataMean+l.labels ≤ lab

/-- The endpoint label of any real cell is outside the whole bin cache. -/
theorem LabelSegment.off_cache {l : Layout} {lab : ℕ} (placement : LabelSegment l lab)
    (al : Allocated l) {c i : ℕ} (hc : c < l.cells) (hi : i < l.labels^2+l.labels) :
    lab+c ≠ (l.trialFrame lab).cacheAddr i := by
  have bounds := cache_between l al lab i hi
  have heads := al.heads
  have nodes := al.nodes
  have data := al.data
  unfold LabelSegment at placement
  omega

/-- Words between the heads and the first cache survive every completed cell. -/
theorem prefix_directory {l : Layout} (al : Allocated l) {lab : ℕ} (placement : LabelSegment l lab)
    (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) (c a : ℕ) (hc : c ≤ l.cells)
    (lo : l.heads ≤ a) (hi : a < l.cableMean) :
    (l.trialFrame lab).prefix z rows m c a = m a := by
  apply Frame.prefix_off
  · intro i h
    have bounds := cache_between l al lab i h
    omega
  · intro j hj
    change a ≠ lab+j
    have sep := al.cableMean
    unfold LabelSegment at placement
    omega

/-- Public word bounds for the source directory and its cable and demand sums. -/
structure ChooserSpace (l : Layout) (m : ℕ → ℕ) (lab w : ℕ) : Prop where
  /-- The final cache segment fits in the word address space. -/
  endAddr : l.dataMean+l.labels ≤ 2^w
  /-- All label words fit in the same address space. -/
  labelAddr : lab+l.cells ≤ 2^w
  /-- All cable subtotals, scaled by the common denominator, fit. -/
  cableCap : sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w
  /-- All scaled demand subtotals fit. -/
  dataCap : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w

/-- Native scan guards and numerators on a partially written bin pass agree with those on
the current prefix. The addresses come from the initialized sparse directory. -/
theorem indexed_pass_space {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) {lab w : ℕ} (placement : LabelSegment l lab)
    (space : ChooserSpace l m lab w) (z c v i : ℕ) (commit : Bool)
    (hz : 0 < l.labels) (hc : c < l.cells) (hi : i < l.labels^2+l.labels) :
    let p := l.trialFrame lab
    let rows := fun j => incidents (cableAt l m) j l.cableCount
    let t := p.prefix z rows a.mem c
    let cur := (p.bins c v t (rows c)).memory commit t i
    p.room w c v i cur (rows c) ∧ p.incident c v i cur (rows c) = p.incident c v i t (rows c) := by
  intro p rows t cur
  have untouched (x : ℕ) (off : ∀ j < i, x ≠ p.cacheAddr j) : cur x = t x := by
    cases commit with
    | false => rfl
    | true => exact (p.bins c v t (rows c)).image_off t i x off
  have prev (x : ℕ) (lo : l.heads ≤ x) (high : x < l.cableMean) : cur x = a.mem x := by
    rw [untouched x (fun j hj eq => by have hlow : l.cableMean ≤ p.cacheAddr j := (cache_between l al lab j (hj.trans hi)).1; omega)]
    exact prefix_directory al placement z rows a.mem c x hc.le lo high
  have heads := al.heads
  have nodes := al.nodes
  have data := al.data
  have de := untouched (l.data+c) (fun j hj eq => by
    have hlow : l.cableMean ≤ p.cacheAddr j := (cache_between l al lab j (hj.trans hi)).1; omega)
  refine ⟨frame_room view al ep cur lab w c v i hz hc hi (prev _ (by omega) (by omega))
    (fun x lo high => prev x (by omega) (by omega)) (prev _ (by omega) (by omega))
    space.endAddr space.labelAddr space.cableCap space.dataCap, p.incident_congr c v i cur t (rows c) ?_ de⟩
  intro e he
  have hb := (incidents_bounded l m ep c le_rfl).1 e he
  exact untouched _ (fun j hj => placement.off_cache al hb (hj.trans hi))

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelResources.lean
section

/-! # A common word envelope for initialization and all public label trials -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Cube.MeanChoice TeamScales Filter

/-- Aggregate compressed widths before self-cables are absorbed. -/
def inputWidth (l : Layout) (m : ℕ → ℕ) := sumWidth (Cable.width ∘ cableAt l m) l.cableCount +
  sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount

/-- Dropping absorbed self-cables only decreases the volume used by the chooser. -/
theorem totalWidth_le_inputWidth (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    totalWidth (fromTables l m ep) ≤ inputWidth l m := by
  rw [totalWidth_tables]
  exact Nat.add_le_add_right (sumWidth_le le_rfl fun _ _ => by
    simp only [Function.comp_apply, liveWidth]; split <;> omega) _

/-- A single polynomial bound covers the number of bins, each incident sum, and
the entire accumulated trial score, also for empty source arrays. -/
def wordEnvelope (Z volume : ℕ) := 4*(volume+1)^2*(Z+1)^6

/-- Numerical capacities required by the row and cache proof. -/
theorem wordCaps (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (w : ℕ)
    (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) :
    l.labels^2+l.labels < 2^w ∧
    sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w ∧
    sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w ∧
    totalWidth (fromTables l m ep)*l.labels^2 < 2^w ∧
    2*l.labels^6*(totalWidth (fromTables l m ep))^2 < 2^w := by
  let D := inputWidth l m
  let Z := l.labels
  have hz : Z^2 ≤ (Z+1)^6 := (Nat.pow_le_pow_left (Nat.le_succ Z) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hd : D ≤ (D+1)^2 := (Nat.le_succ D).trans (Nat.le_self_pow (by decide) _)
  have hC : sumWidth (Cable.width ∘ cableAt l m) l.cableCount ≤ D := Nat.le_add_right ..
  have hD : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount ≤ D := Nat.le_add_left ..
  have hL : totalWidth (fromTables l m ep) ≤ D := totalWidth_le_inputWidth l m ep
  have hscaled : D*Z^2 < 2^w := calc
    _ ≤ (D+1)^2*(Z+1)^6 := Nat.mul_le_mul hd hz
    _ ≤ 4*(D+1)^2*(Z+1)^6 := by gcongr; exact Nat.le_mul_of_pos_left _ (by decide)
    _ < _ := cap
  refine ⟨?_,(Nat.mul_le_mul_right _ hC).trans_lt hscaled,
    (Nat.mul_le_mul_right _ hD).trans_lt hscaled,(Nat.mul_le_mul_right _ hL).trans_lt hscaled,?_⟩
  · have base : Z^2+Z ≤ (Z+1)^2 := by nlinarith
    have hs : (Z+1)^2 ≤ (Z+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
    exact ((base.trans hs).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*(D+1)^2))).trans_lt cap
  · have bound : 2*Z^6*(totalWidth (fromTables l m ep))^2 ≤ 4*(D+1)^2*(Z+1)^6 := calc
      _ ≤ 4*(Z+1)^6*(D+1)^2 := by gcongr <;> omega
      _ = _ := by ring
    exact bound.trans_lt cap

/-- The common envelope also covers the constructor's raw, unscaled and
single-label-scaled input volumes. -/
theorem Fits.of_envelope (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (w : ℕ)
    (hz : 0 < l.labels) (addresses : l.dataMean+l.labels ≤ 2^w)
    (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) : Fits l w m := by
  obtain ⟨_,cab,dat,_,_⟩ := wordCaps l m ep w cap
  have pos : 0 < l.labels^2 := pow_pos hz 2
  refine ⟨addresses,(Nat.le_mul_of_pos_right _ pos).trans_lt cab,
    (Nat.le_mul_of_pos_right _ pos).trans_lt dat,?_⟩
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans_lt dat

/-- For the paper's alphabet and traffic volume, the complete word envelope and all
polynomial base addresses fit one team word, uniformly in the number of processors. -/
theorem eventually_envelope {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hξ : 0 ≤ ξ) (B d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r R w base volume : ℕ, 1 ≤ r → R ≤ n →
    logWidth r n^2 ≤ w → base ≤ (2*n*r)^d → volume ≤ B*(exterior ξ r n*R+1) →
    base + wordEnvelope (labelCount α a n) volume < 2^w := by
  filter_upwards [eventually_label_word hα a small hξ (4*(B+1)^2) d] with n bound
  intro r R w base volume hr hR hw hb hv
  let W := exterior ξ r n * R
  have hvol : volume+1 ≤ (B+1)*(W+1) := by change volume ≤ B*(W+1) at hv; rw [Nat.add_mul]; omega
  apply lt_of_le_of_lt _ (bound r R w base hr hR hw hb)
  apply Nat.add_le_add_left
  unfold wordEnvelope
  rw [show 4*(B+1)^2*(W+1)^2 = 4*((B+1)*(W+1))^2 by ring]
  gcongr

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/LabelIndexChooserFit.lean
section

/-! # Fit of the complete label program on the indexed traffic table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial MeanChoice

/-- At each trial the old cache and both incident subtotals are the scaled means for
the original traffic table. The pinned set and label map can vary with the cell. -/
def IndexedBinMeans (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (lab z : ℕ) (initial : ℕ → ℕ) : Prop :=
  ∀ (c : Fin l.cells) (v : Fin (z+1)),
    let p := l.trialFrame lab
    let rows := fun j => incidents (cableAt l m) j l.cableCount
    let t := p.prefix z rows initial c.val
    let b := p.bins c.val v.val t (rows c.val)
    let traffic := fromTables l m ep
    ∃ (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)),
      (∀ j, t (b.addr (binOrdinal z j).val) = cache traffic s x j) ∧
      (∀ j, b.before (binOrdinal z j).val = incidentSum traffic c s x j) ∧
      (∀ j, b.after (binOrdinal z j).val =
        incidentSum traffic c (insert c s) (Function.update x c v) j)

/-- All native cell and bin passes fit the allocated address space and selected word
width. The hypotheses bound only the public layout, raw volumes and mathematical means. -/
theorem indexed_frame_fitted {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) {lab w z : ℕ} (placement : LabelSegment l lab)
    (space : ChooserSpace l m lab w) (hz : l.labels = z+1)
    (count : l.labels^2+l.labels < 2^w)
    (cacheCap : totalWidth (fromTables l m ep)*(z+1)^2 < 2^w)
    (scoreCap : 2*(z+1)^6*(totalWidth (fromTables l m ep))^2 < 2^w)
    (model : IndexedBinMeans l m ep lab z a.mem) :
    (l.trialFrame lab).Fitted w z (fun j => incidents (cableAt l m) j l.cableCount) a.mem := by
  let p := l.trialFrame lab
  let rows j := incidents (cableAt l m) j l.cableCount
  have labels := space.labelAddr
  have sep : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using al.cableMean
  have both (c : Fin l.cells) (v : Fin (z+1)) (change : Bool) :
      PassRoom p w c.val v.val (p.prefix z rows a.mem c.val) (rows c.val) change := by
    have src (i : ℕ) (hi : i < p.Z^2+p.Z) :=
      indexed_pass_space view al ep placement space z c.val v.val i change
        (hz ▸ Nat.zero_lt_succ _) c.isLt hi
    refine ⟨fun i hi => (src i hi).1,fun i hi => (src i hi).2,?_⟩
    intro i hi
    let t := p.prefix z rows a.mem c.val
    let b := p.bins c.val v.val t (rows c.val)
    obtain ⟨s,x,means,old,new⟩ := model c v
    have small : i < (z+1)^2+(z+1) := by simpa only [p,Layout.trialFrame,hz] using hi
    cases change
    · exact trial_fits (fromTables l m ep) s x c v b t means new 0
        (by simpa only [Nat.zero_add] using scoreCap) i small
    · exact commit_fits (fromTables l m ep) s x c v b t means old new cacheCap i 0 small
        fun j hj eq => (Nat.ne_of_gt hj) (p.cacheAddr_injective sep eq)
  refine ⟨hz,count,fun c hc => ?_,fun _ hc _ hi => placement.off_cache al hc hi,?_,?_⟩
  · change lab+c < 2^w
    change c < l.cells at hc
    omega
  · intro c hc v
    exact both ⟨c,hc⟩ v false
  · intro c hc
    exact both ⟨c,hc⟩ (p.winner z c (p.prefix z rows a.mem c) (rows c)) true

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelTrialTables.lean
section

/-! # Trial arithmetic on the linked rows agrees with the traffic-table minimizer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset
open scoped BigOperators

/-- The two outputs of the native incident scan are the semantic before and after subtotals
of the sparse traffic tables, with both types of bins in their actual public order. -/
theorem Frame.incident_tables {z : ℕ} (p : Frame) (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before)
    (m : ℕ → ℕ) (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v : Fin (z+1))
    (hz : p.Z = z+1) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (p.labels+o.val) = (x o).val)
    (demand : m (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount)
    (j : MeanChoice.Bins z) :
    p.incident c.val v.val (binOrdinal z j).val m (incidents (cableAt l before) c.val l.cableCount) =
      (incidentSum (fromTables l before ep) c s x j,
       incidentSum (fromTables l before ep) c (insert c s) (Function.update x c v) j) := by
  rcases j with ⟨u,t⟩|u
  · obtain ⟨hi,hu,ht⟩ := binOrdinal_cable_decode u t
    simp only [Frame.incident,Frame.query,hz,hi,ite_true,hu,ht]
    exact cable_subtotals l before ep m c s x v u t p.labels p.nodes prior read
  · obtain ⟨hi,hu⟩ := binOrdinal_data_decode u
    have hc := (prior c).not.mpr (lt_irrefl c)
    simp only [Frame.incident,hz,not_lt.mpr hi,ite_false,hu,demand,data_subtotal,factor,hc,
      mem_insert_self,Function.update_self,mul_one]
    by_cases h : v = u
    · simp only [h,ite_true]
    · have ne : v.val ≠ u.val := fun hv => h (Fin.ext hv)
      simp only [h,ne,ite_false,ite_true,mul_zero]

/-- A complete pass returns the exact natural score used to choose this cell's next label. -/
theorem Frame.score_tables {z : ℕ} (p : Frame) (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before)
    (m : ℕ → ℕ) (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v : Fin (z+1))
    (hz : p.Z = z+1) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (p.labels+o.val) = (x o).val)
    (demand : m (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount)
    (means : ∀ j, m (p.cacheAddr (binOrdinal z j).val) = cache (fromTables l before ep) s x j) :
    p.score c.val m (incidents (cableAt l before) c.val l.cableCount) v.val = scoreNat (fromTables l before ep) s x c v := by
  rw [Frame.score,hz]
  apply pass_score_eq _ _ _ _ _ _ _ means
  intro j; exact congrArg Prod.snd (p.incident_tables l before ep m c s x v hz prior read demand j)

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelStageCache.lean
section

/-! # Cache and chosen labels after each physical stage

Initialization establishes the empty conditioned means. At a fresh cell the read-only trial
computes its semantic score, and committing its least minimizer replaces every affected mean.
The label word is written after this commit, leaving the linked rows and all preceding labels
intact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset

/-- Memory readback for the assigned prefix and the current conditional means. -/
structure StageView (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (labelBase z k : ℕ)
    (initial current : ℕ → ℕ) : Prop where
  /-- Every label word below the native cursor is the corresponding selected label. -/
  labels : ∀ c : Fin l.cells, c.val < k → current (labelBase+c.val) = (stage (fromTables l before ep) z k c).val
  /-- Every cache word is the scaled conditional mean on exactly that prefix of cells. -/
  means : ∀ j, current ((l.trialFrame labelBase).cacheAddr (binOrdinal z j).val) =
    cache (fromTables l before ep) (cellsBefore l.cells k) (stage (fromTables l before ep) z k) j
  /-- Heads, linked rows, and per-cell demands retain their initialized values. -/
  inputs : ∀ a, l.heads ≤ a → a < l.cableMean → current a = initial a

private theorem first_stage {l : Layout} {before : ℕ → ℕ} (ep : Endpoints l before)
    (a : Acc) (view : View l before a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (labelBase z : ℕ) (hz : l.labels = z+1) : StageView l before ep labelBase z 0 a.mem a.mem := by
  constructor
  · intro c hc; omega
  · have empty : cellsBefore l.cells 0 = ∅ := by simp [cellsBefore]
    intro j
    rw [empty]
    rcases j with ⟨u,t⟩|u
    · obtain ⟨hi,_,_⟩ := binOrdinal_cable_decode u t
      rw [empty_cable_cache]
      change a.mem (if _ < l.labels^2 then l.cableMean+_ else l.dataMean+_) = _
      rw [hz,ite_eq_left hi]
      exact (view.pairs _ (by simpa [hz,pow_two] using hi)).trans view.cableTotal
    · obtain ⟨hi,hu⟩ := binOrdinal_data_decode u
      rw [empty_data_cache]
      change a.mem (if _ < l.labels^2 then l.cableMean+_ else l.dataMean+_) = _
      simp only [Layout.trialFrame,hz,not_lt.mpr hi,ite_false,hu]
      rw [view.bins u.val (by rw [hz]; exact u.isLt),view.dataTotal,hz]
  · exact fun _ _ _ => rfl

/-- The full prefix of the physical scoring and commit table agrees with the ascending
semantic minimizer after every stage, on both the chosen labels and the scaled mean cache. -/
theorem stage_cache (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (al : Allocated l)
    (a : Acc) (view : View l before a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (labelBase z : ℕ) (hz : l.labels = z+1) (separate : labelBase+l.cells ≤ l.heads)
    (k : ℕ) (hk : k ≤ l.cells) :
    StageView l before ep labelBase z k a.mem ((l.trialFrame labelBase).prefix z
      (fun c => incidents (cableAt l before) c l.cableCount) a.mem k) := by
  let p := l.trialFrame labelBase
  let es := fun c => incidents (cableAt l before) c l.cableCount
  let rows := fromTables l before ep
  have seg : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using al.cableMean
  induction k with
  | zero => exact first_stage ep a view labelBase z hz
  | succ k ih =>
    have ok : k < l.cells := hk
    let c : Fin l.cells := ⟨k,ok⟩
    let old := p.prefix z es a.mem k
    let s := cellsBefore l.cells k
    let x := stage rows z k
    let v := firstMinimum (scoreNat rows s x c)
    let pass := p.bins c.val v.val old (es k)
    let mid := pass.image old (p.Z^2+p.Z)
    have oldView : StageView l before ep labelBase z k a.mem old := ih ok.le
    have prior (o : Fin l.cells) : o ∈ s ↔ o < c := by simp [s,cellsBefore,Fin.lt_def,c]
    have read (o : Fin l.cells) (h : o < c) : old (p.labels+o.val) = (x o).val := oldView.labels o h
    have he := al.heads
    have hn := al.nodes
    have hd := al.data
    have demand : old (p.demands+c.val) = sumWidth
        (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount :=
      (oldView.inputs _ (by change l.heads ≤ l.data+k; omega) (by change l.data+k < l.cableMean; omega)).trans
        (view.data k ok)
    have chosen : p.winner z k old (es k) = v := congrArg firstMinimum (funext fun u =>
      p.score_tables l before ep old c s x u hz prior read demand oldView.means)
    have incident (j) := p.incident_tables l before ep old c s x v hz prior read demand j
    have off (addr : ℕ) (h : addr < l.cableMean) : mid addr = old addr := by
      apply pass.image_off
      intro j _ eq
      have low := p.cacheAddr_lower seg j
      change p.cables ≤ p.cacheAddr j at low
      change addr = p.cacheAddr j at eq
      change addr < p.cables at h; omega
    have writes : p.prefix z es a.mem (k+1) = Function.update mid (labelBase+k) v.val := by
      change Function.update (p.updated z k old (es k)) (labelBase+k) (p.winner z k old (es k)).val = _
      rw [Frame.updated,chosen]
    have semantic : stage rows z (k+1) = Function.update x c v := by rw [stage,dite_eq_left ok]
    have fixed : cellsBefore l.cells (k+1) = insert c s := cellsBefore_succ ok
    change StageView l before ep labelBase z (k+1) a.mem (p.prefix z es a.mem (k+1))
    rw [writes]
    constructor
    · intro o h
      change Function.update mid (labelBase+k) v.val (labelBase+o.val) = (stage rows z (k+1) o).val
      rw [semantic]
      by_cases same : o = c
      · subst o; simp [c]
      · have hn : o.val ≠ k := fun hv => same (Fin.ext hv)
        rw [Function.update_of_ne (show labelBase+o.val ≠ labelBase+k by omega),Function.update_of_ne same,
          off _ (by omega)]
        exact oldView.labels o (by omega)
    · intro j
      change Function.update mid (labelBase+k) v.val (p.cacheAddr (binOrdinal z j).val) =
        cache rows (cellsBefore l.cells (k+1)) (stage rows z (k+1)) j
      have low := p.cacheAddr_lower seg (binOrdinal z j).val
      change l.cableMean ≤ _ at low
      rw [Function.update_of_ne (show p.cacheAddr (binOrdinal z j).val ≠ labelBase+k by omega),semantic,fixed]
      change pass.image old (p.Z^2+p.Z) (pass.addr (binOrdinal z j).val) = _
      rw [show p.Z = z+1 from hz]
      exact commit_image_cache rows s x c v pass old oldView.means
        (fun b => congrArg Prod.fst (incident b)) (fun b => congrArg Prod.snd (incident b))
        (fun _ _ eq => p.cacheAddr_injective seg eq) j
    · intro addr h₁ h₂
      rw [Function.update_of_ne (show addr ≠ labelBase+k by omega),off addr h₂]
      exact oldView.inputs addr h₁ h₂

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedFiniteScan.lean
section

/-! # Checking precisely the selected finite row indices

This form of the native row iterator takes predicates and address readouts
on the actual finite candidate set. Only the callback supplied for a selected
index may write memory; classification preserves the low loop registers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Finset

/-- Natural row invariants that survive candidate calculation in high scratch registers. -/
def stableLow (I : ℕ → NatState → Prop) : Prop :=
  ∀ k z y, I k z → (∀ j : Reg, j.val < 24 → y.reg j = z.reg j) → y.mem = z.mem → I k y

/-- The fixed local scan runs each selected callback and returns exactly when
all of its tests pass. The callback receives the concrete readout at its
finite index, with the loop state retained. -/
theorem finiteRow_run {w N : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (candidate body : Code) (prep : ℕ) (cost : Fin N → ℕ) (selected good : Fin N → Prop)
    [DecidablePred selected] (read : Fin N → NatState → Prop) (I : ℕ → NatState → Prop)
    (fit : N < 2^w) (stable : stableLow I)
    (regs : ∀ k z, I k z → z.reg 1 = 1 ∧ z.reg 18 = k ∧ z.reg 19 = N)
    (prepare : ∀ (t : Fin N) s m, I t.val (.ofWords s m) →
      BoundedRun pub macros candidate s m prep (fun z =>
        read t z ∧ z.reg 40 = (if selected t then 1 else 0) ∧
        (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧ z.mem = readings m))
    (det : candidate.deterministic = true)
    (visit : ∀ t, selected t → ∀ s m, I t.val (.ofWords s m) → read t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t, ¬ selected t → ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop candidate body) s m
      ((∑ t : Fin N, (prep+3 + if selected t then cost t else 1))+1)
      (∀ t, selected t → good t) (I N) := by
  let pick (k : ℕ) := if h : k < N then decide (selected ⟨k,h⟩) else false
  let v (k : ℕ) := if h : k < N then cost ⟨k,h⟩ else 0
  let pass (k : ℕ) := ∀ h : k < N, good ⟨k,h⟩
  let P (k : ℕ) (z : NatState) := I k z ∧ z.reg 40 = (pick k).toNat ∧ ∀ h : k < N, read ⟨k,h⟩ z
  have front k (hk : k < N) u mu (hi : I k (.ofWords u mu)) :
      TestRun pub macros candidate u mu prep True (P k) := by
    apply ((prepare ⟨k,hk⟩ u mu hi).mono le_rfl ?_).asTest det
    rintro z ⟨hr,hflag,hl,hm⟩
    refine ⟨stable k _ z hi hl hm, ?_, fun _ => hr⟩
    by_cases h : selected ⟨k,hk⟩ <;> simpa [pick, hk,h] using hflag
  have callback k (hk : k < N) (he : pick k = true) u mu (hp : P k (.ofWords u mu)) :
      TestRun pub macros body u mu (v k) (pass k) (nextAt I 18 k) := by
    have sel : selected ⟨k,hk⟩ := by simpa [pick,hk] using he
    simpa [v,hk,pass] using visit ⟨k,hk⟩ sel u mu hp.1 (hp.2.2 hk)
  have bypass k (hk : k < N) (he : pick k = false) z (hp : P k z) : nextAt I 18 k z := by
    have ns : ¬selected ⟨k,hk⟩ := by simpa [pick,hk] using he
    obtain ⟨unit,cursor,_⟩ := regs k z hp.1
    exact ⟨unit,cursor,skip ⟨k,hk⟩ ns z hp.1⟩
  have run := rowLoop_run candidate body N prep v pick pass I P fit (fun k z h => (regs k z h).2)
    front (fun k z h => ⟨(regs k z h.1).1,h.2.1⟩) callback bypass s m start
  apply run.mono ?_ ?_ (fun _ h => h)
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro t _
    simp [pick,v,t.isLt]
  · constructor
    · intro h t hs
      exact h t.val t.isLt (by simp [pick,t.isLt,hs]) t.isLt
    · intro h k hk hp _
      exact h ⟨k,hk⟩ (by simpa [pick,hk] using hp)

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PrivatePlacementProof.lean
section

/-! # Native execution and cost of the original-site placement pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open VPVNP.BurstRAM

private def ready (l : Layout) (z : NatState) : Prop :=
  z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ z.reg 3 = l.raw ∧ z.reg 4 = l.entries ∧ z.reg 5 = l.desc ∧
    z.reg 6 = l.supplied ∧ z.reg 7 = l.scratch ∧ z.reg 9 = l.gap

private def state (l : Layout) (before : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop :=
  ready l z ∧ z.reg 10 = i ∧ l.Image before i z.mem

set_option maxHeartbeats 1200000 in
private theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (frame : (pub 0).val = l.frame) (h : l.Fields (readings m))
    (zero : ∀ c < l.cells, readings m (l.scratch+c) = 0) :
    BoundedRun pub macros setup s m setup.slots (state l (readings m) 0) := by
  have hp : readings pub 0 = l.frame := frame
  have read (d : Reg) (f : Word 8) (z : NatState) (small : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := fit.frame; omega)
  obtain ⟨⟨hraw,hn,hd⟩,⟨hinc,hc,hm⟩,hgap⟩ := h
  have hcap := fit.base
  dsimp only [Layout.scratch,Layout.supplied] at hcap
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,hp,addressOpFits,addressOp,hinc,hc,hm,
      read _ _ _ (by decide : (64 : Word 8).val ≤ 92),read _ _ _ (by decide : (66 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (69 : Word 8).val ≤ 92),read _ _ _ (by decide : (87 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (92 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (11 : Word 8).val ≤ 92),read _ _ _ (by decide : (7 : Word 8).val ≤ 92)]
    have := fit.control
    have := fit.frame
    have hw : w ≠ 0 := by rintro rfl; simp at this
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  have img : l.Image (readings m) 0 (readings m) := ⟨by simpa [prefixCounts] using zero,by simp,by simp⟩
  simpa (config := {decide := true}) [state,ready,setup,Code.block,Code.fixedEval,Code.evalNat,
    readFrame_fixedEval,NatState.ofWords,hp,addressOp,hraw,hn,hd,hinc,hc,hm,hgap,Layout.scratch,Layout.supplied] using img

set_option maxHeartbeats 1200000 in
private theorem run_step {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.entries)
    (s : Bank w) (m : Memory w) (hs : state l before i (.ofWords s m)) :
    BoundedRun pub macros step s m step.slots (state l before (i+1)) := by
  let z := NatState.ofWords s m
  change state l before i z at hs
  obtain ⟨hr,idx,img⟩ := hs
  obtain ⟨one,two,raw,entries,desc,supplied,scratch,gap⟩ := hr
  let c := l.owner before i
  let n := prefixCounts (l.owner before) l.desc i c
  have owner : z.mem (l.raw+2*i) = c := img.owner_eq fit hi
  have hc : c < l.cells := fit.owners i hi
  have total : z.mem (l.supplied+c) = before (l.supplied+c) := img.supplied_eq fit hi.le hc
  have seen : z.mem (l.scratch+c) = n := img.counters c hc
  obtain ⟨slotFit,nextFit⟩ := fit.values i hi
  change before (l.supplied+c)+l.gap+n < 2^w at slotFit
  change n+l.desc < 2^w at nextFit
  have rawFit := fit.raw
  have countsFit := fit.counts
  have totalFit : l.supplied+c < 2^w := by dsimp only [Layout.scratch] at countsFit; omega
  have safe : step.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,one,two,raw,desc,supplied,scratch,gap,idx,owner,total,seen]
    omega
  apply (step.runFixed pub macros s m safe).mono le_rfl
  rintro u rfl
  have stable (r : Reg) (h : r.val < 10) := step.fixedEval_protected (readings pub) z (by decide) r h
  refine ⟨?_,?_,?_⟩
  · exact ⟨(stable 1 (by decide)).trans one,(stable 2 (by decide)).trans two,
      (stable 3 (by decide)).trans raw,(stable 4 (by decide)).trans entries,
      (stable 5 (by decide)).trans desc,(stable 6 (by decide)).trans supplied,
      (stable 7 (by decide)).trans scratch,(stable 9 (by decide)).trans gap⟩
  · change (step.fixedEval (readings pub) z).reg 10 = i+1
    simp (config := {decide := true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,one,idx]
  · change l.Image before (i+1) (step.fixedEval (readings pub) z).mem
    simpa (config := {decide := true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      one,two,raw,desc,supplied,scratch,gap,idx,owner,total,seen] using img.step fit hi

/-- Starting at an arbitrary register bank with the geometry publisher's zero counters,
the actual pass writes the complete ordered private placement and returns within a
fixed setup charge plus fifteen ticks per original site and the exit guard. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (frame : (pub 0).val = l.frame) (fields : l.Fields (readings m))
    (zero : ∀ c < l.cells, readings m (l.scratch+c) = 0) :
    BoundedRun pub macros program s m (setup.slots + (l.entries*15+1))
      (fun z => l.Image (readings m) l.entries z.mem) := by
  apply (run_setup pub macros l s m fit frame fields zero).seq
  intro u mu init
  apply (run_counted_loop pub macros 10 4 step l.entries step.slots (state l (readings m))
    (fun _ _ h => ⟨h.2.1,h.1.2.2.2.1⟩) (fun _ hi b v h => run_step pub macros l _ fit hi b v h)
    0 (Nat.zero_le _) u mu init).mono
  · simp only [Nat.sub_zero]; exact le_rfl
  · exact fun _ h => h.2.2

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI

end
