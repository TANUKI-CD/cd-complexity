-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.LabelIndexAllocation
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.CubeLabelISAPassImage
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.CubeLabelBinOrdinals
import OAI.Computability.BorderVNP.CubeLabelISAEdgeRows
import Mathlib.Tactic.IntervalCases
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.RoutingISAAddress

-- OAI/Computability/BorderVNP/LabelIndexTrialRoom.lean
section

/-! # Space and width bounds for all linked scans of the sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Scoring and committing consume exactly the arrays constructed by initialization. -/
def Layout.trialFrame (l : Layout) (labels : ℕ) : Frame :=
  ⟨l.labels,l.cells,labels,l.heads,l.nodes,l.data,l.cableMean,l.dataMean⟩

/-- The frame decoders for the constructor and consumer agree definitionally. -/
theorem trialFrame_decode (b : ℕ) (m : ℕ → ℕ) :
    (layout b m).trialFrame (m (b+48)) = Frame.decode b m := rfl

/-- Every opposite endpoint in the scan is a cell and the sum of the widths at
a cell is bounded by the sum of the original cable widths. -/
theorem incidents_bounded (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (c : ℕ)
    {j : ℕ} (hj : j ≤ l.cableCount) :
    let es := incidents (cableAt l m) c j
    (∀ e ∈ es, e.other < l.cells) ∧ (es.map Incident.width).sum ≤ sumWidth (Cable.width ∘ cableAt l m) j := by
  induction j with
  | zero => simp [incidents,sumWidth]
  | succ j ih =>
    have old := ih (Nat.le_of_succ_le hj)
    have ⟨hs,hd⟩ := ep.cables j hj
    dsimp only at old ⊢
    by_cases eq : (cableAt l m j).src = (cableAt l m j).dst
    · simp only [incidents,Cable.prepend,ite_eq_left eq,sumWidth,Function.comp_apply]
      exact ⟨old.1,old.2.trans (Nat.le_add_right ..)⟩
    · by_cases src : c = (cableAt l m j).src <;> by_cases dst : c = (cableAt l m j).dst
      · exact (eq (src.symm.trans dst)).elim
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_left src,ite_eq_right dst,
          List.forall_mem_cons,List.map_cons,List.sum_cons,sumWidth,Function.comp_apply]
        exact ⟨⟨hd,old.1⟩,by omega⟩
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_right src,ite_eq_left dst,
          List.forall_mem_cons,List.map_cons,List.sum_cons,sumWidth,Function.comp_apply]
        exact ⟨⟨hs,old.1⟩,by omega⟩
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_right src,ite_eq_right dst,sumWidth]
        exact ⟨old.1,old.2.trans (Nat.le_add_right ..)⟩

private theorem weight_bounds (q : Query) (m : ℕ → ℕ) (e : Incident) (hz : 0 < q.Z) :
    (q.weights m e).1 ≤ e.width*q.Z^2 ∧ (q.weights m e).2 ≤ e.width*q.Z^2 := by
  let f := if e.dir = 0 then q.dst else q.src
  let old := edgeBefore q.Z q.cell e.other (m (q.labels+e.other)) f e.width
  have lo : old ≤ e.width*q.Z := by
    dsimp [old,edgeBefore]
    split
    · split <;> first | exact Nat.zero_le _ | exact le_rfl
    · exact Nat.le_mul_of_pos_right _ hz
  have bigger := Nat.le_mul_of_pos_right (e.width*q.Z) hz
  rw [pow_two, ← Nat.mul_assoc]
  refine ⟨lo.trans bigger,?_⟩
  change edgeAfter q.Z q.cand _ old ≤ _
  unfold edgeAfter
  split_ifs <;> first | exact Nat.mul_le_mul_right _ lo | exact Nat.zero_le _

/-- Every prefix and full incidence sum fits once the width sum scaled by `Z²` fits. -/
theorem sums_le (q : Query) (m : ℕ → ℕ) (es : List Incident) (hz : 0 < q.Z) :
    (q.sums m es).1 ≤ (es.map Incident.width).sum*q.Z^2 ∧
    (q.sums m es).2 ≤ (es.map Incident.width).sum*q.Z^2 := by
  induction es with
  | nil => simp [Query.sums]
  | cons e es ih =>
    simp only [Query.sums,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    have both := weight_bounds q m e hz
    exact ⟨Nat.add_le_add both.1 ih.1,Nat.add_le_add both.2 ih.2⟩

/-- All native probes and row products along a linked list fit the allocated word. -/
theorem Linked.queryRoom {m : ℕ → ℕ} (q : Query) {bound ptr : ℕ} {es : List Incident}
    (h : Linked m q.nodes bound ptr es) (w cells : ℕ) (nodes : q.nodes+4*bound ≤ 2^w)
    (labels : q.labels+cells ≤ 2^w) (other : ∀ e ∈ es, e.other < cells)
    (width : (es.map Incident.width).sum*q.Z^2 < 2^w) : q.room w m ptr es := by
  induction es generalizing ptr with
  | nil => trivial
  | cons e es ih =>
    have own := other e (by simp)
    have cap := h.2.1
    have live := h.1
    simp only [List.map_cons,List.sum_cons,Nat.add_mul] at width
    refine ⟨?_,by omega,by omega,ih h.2.2.2.2.2 (fun b hb => other b (by simp [hb])) (by omega)⟩
    unfold nodeAddr; omega

/-- Across arbitrary trials and commits the label and mean words can change.
Agreement on the heads, linked nodes and per-cell delivery widths is sufficient
for all remaining address and overflow guards. -/
theorem frame_room {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) (t : ℕ → ℕ) (labelBase w c v i : ℕ)
    (hz : 0 < l.labels) (hc : c < l.cells) (hi : i < l.labels^2+l.labels)
    (heads : t (l.heads+c) = a.mem (l.heads+c))
    (nodes : ∀ x, l.nodes ≤ x → x < l.nodes+8*l.cableCount → t x = a.mem x)
    (data : t (l.data+c) = a.mem (l.data+c)) (addr : l.dataMean+l.labels ≤ 2^w)
    (labs : labelBase+l.cells ≤ 2^w)
    (cw : sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w)
    (dw : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w) :
    (l.trialFrame labelBase).room w c v i t (incidents (cableAt l m) c l.cableCount) := by
  let es := incidents (cableAt l m) c l.cableCount
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  have hb := al.cableMean
  have link : Linked t l.nodes (2*l.cableCount) (t (l.heads+c)) es := by
    rw [heads]; exact (view.lists c hc).copy le_rfl (fun x hx hy => nodes x hx (by omega))
  obtain ⟨other,widths⟩ := incidents_bounded l m ep c le_rfl
  have mass := (Nat.mul_le_mul_right (l.labels^2) widths).trans_lt cw
  have de := view.data c hc
  have demand := sumWidth_le (f := fun j => if (deliveryAt l m j).1 = c then (deliveryAt l m j).2 else 0)
    (g := Prod.snd ∘ deliveryAt l m) (i := l.deliveryCount) le_rfl
    (fun _ _ => by simp only [Function.comp_apply]; split <;> omega)
  let p := l.trialFrame labelBase
  let q := p.query c v i
  change p.room w c v i t es
  have square : l.labels*l.labels = l.labels^2 := (pow_two _).symm
  refine ⟨hz,?_,?_⟩
  · change (if i < l.labels^2 then l.cableMean+i else l.dataMean+(i-l.labels^2)) < 2^w
    split <;> omega
  · change if i < l.labels^2 then l.heads+c < 2^w ∧ Chain t l.nodes (t (l.heads+c)) es ∧
      q.room w t (t (l.heads+c)) es ∧ (q.sums t es).1 < 2^w ∧ (q.sums t es).2 < 2^w
      else l.data+c < 2^w ∧ t (l.data+c)*l.labels^2 < 2^w
    split
    · have sum := sums_le q t es hz
      exact ⟨by omega,link.chain,link.queryRoom q w l.cells (show l.nodes+4*(2*l.cableCount) ≤ 2^w by omega)
        labs other mass,sum.1.trans_lt mass,sum.2.trans_lt mass⟩
    · rw [data,de]
      exact ⟨by omega,(Nat.mul_le_mul_right _ demand).trans_lt dw⟩

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelISAPass.lean
section

/-! # Scoring and committing a label by traversing the physical bin directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- After a bin query, consume its old and new contributions in registers 26 and 27
and the cache address in register 31. Register 9 is scratch and 37 is the cursor. -/
def passUpdate : Bool → Code
  | false => .block [.load 9 31, .binary .mul 9 9 27, .binary .add 16 16 9,
      .binary .add 37 37 20]
  | true => .block [.load 9 31, .binary .sub 9 9 26, .binary .add 9 9 27,
      .store 31 9, .binary .add 37 37 20]

/-- Reset the bin ordinal and traverse exactly the directory size in register 39. -/
def pass (commit : Bool) (bin : Code) : Code := .seq (.constant 37 0)
  (.whileLt 37 39 (.seq bin (passUpdate commit)))

/-- Prefix memory is the input cache on a trial and the updated cache on a commit. -/
def PassBins.memory (b : PassBins) (commit : Bool) (m : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  if commit then b.image m i else m

/-- Register 16 accumulates the trial sum and is preserved during commit. -/
def PassBins.total (b : PassBins) (commit : Bool) (m : ℕ → ℕ) (score i : ℕ) : ℕ :=
  if commit then score else score + b.score m i

/-- Arithmetic requirements of the cache-update instructions at the current bin. -/
def PassBins.fits (b : PassBins) (commit : Bool) (w : ℕ) (m : ℕ → ℕ) (score i : ℕ) : Prop :=
  if commit then
    b.before i ≤ b.image m i (b.addr i) ∧
      b.image m i (b.addr i) - b.before i + b.after i < 2^w
  else score + b.score m i + m (b.addr i) * b.after i < 2^w

private theorem update_result (b : PassBins) (commit : Bool) (env : Arg → ℕ)
    (m : ℕ → ℕ) (z : NatState) (w score i : ℕ)
    (hm : z.mem = b.memory commit m i) (hs : z.reg 16 = b.total commit m score i)
    (hi : z.reg 37 = i) (ho : z.reg 20 = 1) (ha : z.reg 31 = b.addr i)
    (hb : z.reg 26 = b.before i) (hn : z.reg 27 = b.after i)
    (fit : b.fits commit w m score i) (inc : i+1 < 2^w) :
    (passUpdate commit).fixedSafe w env z ∧
    let out := (passUpdate commit).fixedEval env z
    out.reg 37 = i+1 ∧ out.reg 16 = b.total commit m score (i+1) ∧
      out.mem = b.memory commit m (i+1) := by
  cases commit <;> simp only [PassBins.fits, PassBins.total, PassBins.memory,
    Bool.false_eq_true, ite_false, ite_true] at hm hs fit ⊢
  · have prod : m (b.addr i) * b.after i < 2^w := by omega
    simp (config := {decide := true}) [passUpdate, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, hm,hs,hi,ho,ha,hn,fit,inc,
      prod,PassBins.score_succ,← Nat.add_assoc]
  · simp (config := {decide := true}) [passUpdate, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, hm,hs,hi,ho,ha,hn,hb,
      fit.1,fit.2,inc,PassBins.image]

private theorem pass_kept (commit : Bool) (bin : Code) (k : Reg) (keep : (pass commit bin).keeps k) :
    k ≠ 37 ∧ bin.keeps k = true ∧ (passUpdate commit).keeps k = true := by
  simpa [pass,Code.keeps] using keep

/-- Register 20 supplies one and register 39 supplies the directory length. -/
theorem pass_control_keeps (commit : Bool) (bin : Code) (k : Reg)
    (which : k = 20 ∨ k = 39) (hb : bin.keeps k = true) : (pass commit bin).keeps k = true := by
  rcases which with rfl | rfl <;> cases commit <;> simp (config := {decide := true})
    [pass,passUpdate,Code.block,Code.keeps,hb]

/-- Execute the physical bin pass from a word bank. The bin evaluator is invoked only
with the actual memory image of the previously visited ordinals. -/
theorem pass_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (commit : Bool) (bin : Code) (b : PassBins) (s : Bank w) (m : Memory w)
    (G cost : ℕ) (bound : (s 39).val = G) (one : (s 20).val = 1)
    (control : ∀ k ∈ ([16,20,37,39] : List Reg), bin.keeps k = true)
    (kernel : ∀ i < G, ∀ (t : Bank w) (mt : Memory w),
      (∀ k, (pass commit bin).keeps k = true → t k = s k) →
      (t 37).val = i → readings mt = b.memory commit (readings m) i →
      ∃ es u, Runs pub macros bin t mt es u mt ∧ traceCost es ≤ cost ∧
        (u 26).val = b.before i ∧ (u 27).val = b.after i ∧ (u 31).val = b.addr i)
    (fit : ∀ i < G, b.fits commit w (readings m) (s 16).val i) :
    ∃ es t mt, Runs pub macros (pass commit bin) s m es t mt ∧
      traceCost es ≤ G*(cost+6)+2 ∧ (t 37).val = G ∧
      (t 16).val = b.total commit (readings m) (s 16).val G ∧
      readings mt = b.memory commit (readings m) G := by
  let P i (z : NatState) := (∀ k, (pass commit bin).keeps k = true → z.reg k = (s k).val) ∧
    z.reg 37 = i ∧ z.reg 16 = b.total commit (readings m) (s 16).val i ∧
    z.mem = b.memory commit (readings m) i
  have regs i z (h : P i z) : z.reg 37 = i ∧ z.reg 39 = G :=
    ⟨h.2.1,(h.1 39 (pass_control_keeps commit bin _ (by simp) (control _ (by decide)))).trans bound⟩
  let body := Code.seq bin (passUpdate commit)
  have step (i : ℕ) (hi : i < G) (t : Bank w) (mt : Memory w) (h : P i (.ofWords t mt)) :
      BoundedRun pub macros body t mt (cost+5) (P (i+1)) := by
    obtain ⟨es,u,ru,cu,ub,un,ua⟩ := kernel i hi t mt (fun k hk => Fin.ext (h.1 k hk)) h.2.1 h.2.2.2
    have kept (k : Reg) (hk : k ∈ ([16,20,37,39] : List Reg)) : u k = t k :=
      ru.keepsReg (control k hk)
    have tOne := (h.1 20 (pass_control_keeps commit bin _ (by simp) (control _ (by decide)))).trans one
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (bound ▸ (s 39).isLt)
    obtain ⟨safe,next⟩ := update_result b commit (readings pub) (readings m) (.ofWords u mt) w (s 16).val i
      h.2.2.2 ((congrArg Fin.val (kept 16 (by decide))).trans h.2.2.1)
      ((congrArg Fin.val (kept 37 (by decide))).trans h.2.1)
      ((congrArg Fin.val (kept 20 (by decide))).trans tOne) ua ub un (fit i hi) inc
    obtain ⟨fs,v,mv,rv,cv,ev⟩ := (passUpdate commit).runFixed pub macros u mt safe
    have rr : Runs pub macros body t mt (es++fs) v mv := ru.seq rv
    refine ⟨_,v,mv,rr,?_,?_,?_⟩
    · have slots : (passUpdate commit).slots ≤ 5 := by cases commit <;> decide
      exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cu (cv.trans slots))
    · intro k hk
      have keep := pass_kept commit bin k hk
      exact (congrArg Fin.val (rr.keepsReg (Bool.and_eq_true_iff.mpr keep.2))).trans (h.1 k hk)
    · rw [ev]
      exact next
  let init := Function.update s (37 : Reg) (0 : Word w)
  have initRun : Runs pub macros (.constant 37 0) s m [tick w] init m := Runs.localStep m rfl rfl
  have initState : P 0 (.ofWords init m) := by
    refine ⟨fun k hk => congrArg Fin.val (Function.update_of_ne (pass_kept commit bin k hk).1 ..),?_,?_,?_⟩
    · simp [init,NatState.ofWords,readings]
    · cases commit <;> simp (config := {decide := true})
        [init,NatState.ofWords,readings,PassBins.total,PassBins.score]
    · cases commit <;> rfl
  obtain ⟨es,t,mt,run,hc,h⟩ := run_counted_loop pub macros 37 39 body G (cost+5)
    P regs step 0 (Nat.zero_le _) init m initState
  refine ⟨_,t,mt,initRun.seq run,?_,h.2⟩
  change 1 + traceCost es ≤ _
  simp only [Nat.sub_zero] at hc
  change traceCost es ≤ G*(cost+6)+1 at hc
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelISAFramePass.lean
section

/-! # Running the bin-directory pass with the actual incident-chain scanner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Cache coordinates and per-bin changes for the candidate at the current cell. -/
def Frame.bins (p : Frame) (c v : ℕ) (m : ℕ → ℕ) (es : List Incident) : PassBins where
  addr := p.cacheAddr
  before i := (p.incident c v i m es).1
  after i := (p.incident c v i m es).2

/-- Neither pass changes the fixed parameters, cell, candidate or incumbent. -/
theorem framePass_keeps (commit : Bool) :
    ∀ k ∈ params ++ [1,2,17,18], (pass commit binContrib).keeps k = true := by
  cases commit <;> decide

/-- All scored and committed bins follow a deterministic instruction sequence. -/
theorem framePass_deterministic (commit : Bool) :
    (pass commit binContrib).deterministic = true := by cases commit <;> decide

/-- The native scanner and cache updater process the ordered cable and delivery bins
using a bounded number of passes over the incidence list of this cell. -/
theorem framePass_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (commit : Bool) (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (es : List Incident)
    (loaded : p.loaded (.ofWords s m)) (cell : (s 1).val = c) (cand : (s 2).val = v)
    (room : ∀ i < p.Z^2+p.Z, p.room w c v i
      ((p.bins c v (readings m) es).memory commit (readings m) i) es)
    (agrees : ∀ i < p.Z^2+p.Z, p.incident c v i
      ((p.bins c v (readings m) es).memory commit (readings m) i) es = p.incident c v i (readings m) es)
    (fit : ∀ i < p.Z^2+p.Z, (p.bins c v (readings m) es).fits commit w (readings m) (s 16).val i) :
    let b := p.bins c v (readings m) es
    let G := p.Z^2+p.Z
    ∃ tr t mt, Runs pub macros (pass commit binContrib) s m tr t mt ∧
      traceCost tr ≤ G*(24*es.length+18)+2 ∧ (t 37).val = G ∧
      (t 16).val = b.total commit (readings m) (s 16).val G ∧
      readings mt = b.memory commit (readings m) G := by
  let b := p.bins c v (readings m) es
  apply pass_run pub macros commit binContrib b s m (p.Z^2+p.Z) (24*es.length+12)
    (loaded 39 (by decide)) (loaded 20 (by decide)) (by decide) _ fit
  intro i hi t mt kept idx memory
  have ready : p.ready c v i (.ofWords t mt) := by
    refine ⟨fun k hk => (congrArg Fin.val (kept k (framePass_keeps commit k
      (List.mem_append_left _ hk)))).trans (loaded k hk),?_,?_,idx⟩
    · exact (congrArg Fin.val (kept 1 (framePass_keeps commit 1 (by decide)))).trans cell
    · exact (congrArg Fin.val (kept 2 (framePass_keeps commit 2 (by decide)))).trans cand
  obtain ⟨tr,u,ru,cost,addr,old,new⟩ := binContrib_run pub macros p c v i t mt es ready
    (memory ▸ room i hi)
  rw [memory, agrees i hi] at old new
  exact ⟨tr,u,ru,cost,old,new,addr⟩

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelISAPassFootprint.lean
section

/-! # Separation of the incident-directory inputs from the bin cache

The sparse memory hypothesis refers to the addresses of the cells actually read:
the head, the delivery total, five addresses per incidence, and the cache words.
It permits empty lists and any physical order of the incident nodes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- Probe addresses along the actual pointer chain, including the opposite-end labels. -/
def chainProbes (nodes labels : ℕ) (m : ℕ → ℕ) : ℕ → List Incident → List ℕ
  | _, [] => []
  | ptr, e :: es =>
    let a := nodeAddr nodes ptr
    [a,a+1,a+2,a+3,labels+e.other] ++ chainProbes nodes labels m (m a) es

/-- The input addresses used when scanning one cell in the cable and delivery bins. -/
def Frame.probes (p : Frame) (c : ℕ) (m : ℕ → ℕ) (es : List Incident) : List ℕ :=
  (p.heads+c) :: (p.demands+c) :: chainProbes p.nodes p.labels m (m (p.heads+c)) es

private theorem chain_transport (q : Query) (w : ℕ) (m n : ℕ → ℕ) (ptr : ℕ) (es : List Incident)
    (ch : Chain m q.nodes ptr es) (room : q.room w m ptr es)
    (same : ∀ a ∈ chainProbes q.nodes q.labels m ptr es, n a = m a) :
    Chain n q.nodes ptr es ∧ q.room w n ptr es ∧ q.sums n es = q.sums m es := by
  induction ch with
  | nil => exact ⟨.nil,trivial,rfl⟩
  | @cons ptr e es live dir other width tail ih =>
    let a := nodeAddr q.nodes ptr
    have word (j) (hj : j ∈ ([a,a+1,a+2,a+3,q.labels+e.other] : List ℕ)) : n j = m j :=
      same _ (List.mem_append_left _ hj)
    have next : n a = m a := word a (by simp)
    obtain ⟨ch',room',sums⟩ := ih room.2.2.2 fun j hj => same j (List.mem_append_right _ hj)
    have eEq : q.weights n e = q.weights m e := by
      simp only [Query.weights,word (q.labels+e.other) (by simp)]
    refine ⟨.cons live ((word _ (by simp [a])).trans dir) ((word _ (by simp [a])).trans other)
      ((word _ (by simp [a])).trans width) (next ▸ ch'),⟨room.1,room.2.1,room.2.2.1,next ▸ room'⟩,?_⟩
    have add (f : ℕ → ℕ) : q.sums f (e::es) =
        ((q.weights f e).1+(q.sums f es).1,(q.weights f e).2+(q.sums f es).2) := by
      simp [Query.sums]
    rw [add,add,eEq,sums]

/-- Matching words at the physical input addresses preserve the fit conditions and
both incident numerators, including those for a delivery bin. -/
theorem Frame.transport (p : Frame) (w c v i : ℕ) (m n : ℕ → ℕ) (es : List Incident)
    (room : p.room w c v i m es) (same : ∀ a ∈ p.probes c m es, n a = m a) :
    p.room w c v i n es ∧ p.incident c v i n es = p.incident c v i m es := by
  have head : n (p.heads+c) = m (p.heads+c) := same _ (by simp [probes])
  have demand : n (p.demands+c) = m (p.demands+c) := same _ (by simp [probes])
  rcases room with ⟨hz,cache,room⟩
  by_cases hi : i < p.Z^2
  · simp only [hi,ite_true] at room
    obtain ⟨fit,chain,safe,old,new⟩ := room
    obtain ⟨chain',safe',sums⟩ := chain_transport (p.query c v i) w m n _ es chain safe
      (fun a ha => same a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
    simp only [Frame.room, Frame.incident,hi,ite_true,head,sums]
    exact ⟨⟨hz,cache,fit,chain',safe',old,new⟩,trivial⟩
  · simp only [hi,ite_false] at room
    simp only [Frame.room, Frame.incident,hi,ite_false,demand]
    exact ⟨⟨hz,cache,room⟩,trivial⟩

/-- Disjoint input and cache addresses suffice for the scan hypotheses throughout a
pass. Only the preceding bins have been written at ordinal `i`. -/
theorem Frame.pass_room (p : Frame) (commit : Bool) (w c v i : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (room : p.room w c v i m es)
    (off : ∀ a ∈ p.probes c m es, ∀ j < i, a ≠ p.cacheAddr j) :
    let n := (p.bins c v m es).memory commit m i
    p.room w c v i n es ∧ p.incident c v i n es = p.incident c v i m es := by
  apply p.transport w c v i m _ es room
  intro a ha
  cases commit with
  | false => rfl
  | true => exact (p.bins c v m es).image_off m i a (off a ha)

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelPassFit.lean
section

/-! # The native trial and commit arithmetic from the semantic cache bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice Finset
open scoped BigOperators

/-- The contiguous cable and delivery caches assign distinct physical addresses to
all visited ordinal positions. -/
theorem Frame.cacheAddr_injective (p : Frame) (separate : p.cables+p.Z^2 ≤ p.data)
    {i j : ℕ} (eq : p.cacheAddr i = p.cacheAddr j) : i = j := by
  unfold cacheAddr at eq
  split at eq <;> split at eq <;> omega

/-- Every bin address follows the immutable incidence and demand directories. -/
theorem Frame.cacheAddr_lower (p : Frame) (separate : p.cables+p.Z^2 ≤ p.data)
    (i : ℕ) : p.cables ≤ p.cacheAddr i := by unfold cacheAddr; split <;> omega

/-- Commit and trial prefixes preserve all memory below the cache. -/
theorem prefix_below (p : Frame) (b : PassBins) (addr : b.addr = p.cacheAddr)
    (separate : p.cables+p.Z^2 ≤ p.data) (commit : Bool) (m : ℕ → ℕ) (i x : ℕ)
    (hx : x < p.cables) : b.memory commit m i x = m x := by
  cases commit
  · rfl
  · exact b.image_off m i x (fun k _ eq => by
      rw [addr] at eq; have := p.cacheAddr_lower separate k; omega)

/-- The unvisited position still contains its old mean on a partially written pass. -/
theorem PassBins.before_image (b : PassBins) (m : ℕ → ℕ) (i : ℕ)
    (distinct : ∀ j < i, b.addr i ≠ b.addr j) : b.image m i (b.addr i) = m (b.addr i) :=
  b.image_off m i _ distinct

/-- Componentwise correspondence with the source traffic tables yields both the
underflow check and the word-size bound for an updated mean. -/
theorem commit_fits {C I : Type*} [DecidableEq C] [Fintype I] {z w : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (before : ∀ j, b.before (binOrdinal z j).val = incidentSum rows c s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (cap : totalWidth rows*(z+1)^2 < 2^w) (i score : ℕ) (hi : i < (z+1)^2+(z+1))
    (distinct : ∀ j < i, b.addr i ≠ b.addr j) : b.fits true w m score i := by
  let j := (binOrdinal z).symm ⟨i,hi⟩
  have ord : (binOrdinal z j).val = i := congrArg Fin.val ((binOrdinal z).apply_symm_apply _)
  have cacheEq := means j
  have old := before j
  have new := after j
  rw [ord] at cacheEq old new
  change b.before i ≤ _ ∧ _ < _
  rw [b.before_image m i distinct,cacheEq,old,new]
  constructor
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  · change commit rows s x c v (cache rows s x) j < _
    rw [commit_cache]
    exact (cache_le ..).trans_lt cap

/-- Every trial prefix is a partial sum of the final nonnegative semantic score.
The final score bound therefore protects every multiply and add of the scan. -/
theorem trial_fits {C I : Type*} [DecidableEq C] [Fintype I] {z w : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (score : ℕ) (cap : score+2*(z+1)^6*(totalWidth rows)^2 < 2^w)
    (i : ℕ) (hi : i < (z+1)^2+(z+1)) : b.fits false w m score i := by
  change score+b.score m i + m (b.addr i)*b.after i < _
  rw [Nat.add_assoc,← b.score_succ]
  have leq : b.score m (i+1) ≤ b.score m ((z+1)^2+(z+1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi) fun _ _ _ => Nat.zero_le _
  rw [pass_score_eq rows s x c v b m means after] at leq
  exact (Nat.add_le_add_left (leq.trans (scoreNat_le ..)) score).trans_lt cap

/-- At the end of a commit, each native bin contains exactly the conditional
mean after fixing the chosen label. -/
theorem commit_image_cache {C I : Type*} [DecidableEq C] [Fintype I] {z : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (before : ∀ j, b.before (binOrdinal z j).val = incidentSum rows c s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (distinct : Function.Injective b.addr) (j : Bins z) :
    b.image m ((z+1)^2+(z+1)) (b.addr (binOrdinal z j).val) =
      cache rows (insert c s) (Function.update x c v) j := by
  rw [b.image_at _ _ _ (binOrdinal z j).isLt (fun _ _ _ _ he => distinct he),means,before,after]
  exact congrFun (commit_cache rows s x c v) j

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelTraffic.lean
section

/-! # Traffic rows and initial cache decoded from public memory

A row whose endpoints coincide was absorbed into its cell. It has zero live width in the
balancing calculation. This convention also represents empty slots in the public array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open MeanChoice RoutingISA.LabelTrial Finset
open scoped BigOperators

/-- Interpret a physical cable triple on the actual finite set of cells. -/
def Cable.traffic {n : ℕ} (e : Cable) (hs : e.src < n) (hd : e.dst < n) : Traffic (Fin n) :=
  .cable ⟨e.src,hs⟩ ⟨e.dst,hd⟩ (liveWidth e)

/-- The complete oriented traffic table, read from three-word cable and seven-word delivery rows. -/
def fromTables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    Fin l.cableCount ⊕ Fin l.deliveryCount → Traffic (Fin l.cells)
  | .inl i => (cableAt l m i).traffic (ep.cables i i.isLt).1 (ep.cables i i.isLt).2
  | .inr i => .delivery ⟨(deliveryAt l m i).1,ep.deliveries i i.isLt⟩ (deliveryAt l m i).2

/-- Prefix totals sum exactly the consecutive public ordinals. -/
theorem sumWidth_eq_fin (f : ℕ → ℕ) (n : ℕ) : sumWidth f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumWidth]
  | succ n ih => rw [sumWidth,ih,Fin.sum_univ_castSucc]; rfl

/-- Initialization writes the cache for the empty set of assigned cells at every cable bin. -/
theorem empty_cable_cache (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) {z : ℕ}
    (x : Fin l.cells → Fin (z+1)) (u v : Fin (z+1)) :
    cache (fromTables l m ep) ∅ x (.inl (u,v)) = sumWidth (liveWidth ∘ cableAt l m) l.cableCount := by
  simp [cache,Fintype.sum_sum_type,fromTables,Cable.traffic,rowNat,factor,sumWidth_eq_fin]

/-- Initialization uses the common denominator `Z²` also for each single-ended delivery bin. -/
theorem empty_data_cache (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) {z : ℕ}
    (x : Fin l.cells → Fin (z+1)) (u : Fin (z+1)) :
    cache (fromTables l m ep) ∅ x (.inr u) = sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*(z+1) := by
  simp [cache,Fintype.sum_sum_type,fromTables,Cable.traffic,rowNat,factor,sumWidth_eq_fin,Finset.sum_mul]

/-- The full volume used in the word bound counts exactly the live cable widths and incoming data. -/
theorem totalWidth_tables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    totalWidth (fromTables l m ep) = sumWidth (liveWidth ∘ cableAt l m) l.cableCount +
      sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount := by
  simp only [totalWidth,Fintype.sum_sum_type,fromTables,Cable.traffic,Traffic.width,sumWidth_eq_fin,Function.comp_apply]

/-- The contribution of one live triple at its source or destination. -/
def Cable.atCell (e : Cable) (c : ℕ) (f : Incident → ℕ) : ℕ :=
  if e.src = e.dst then 0 else
    (if c = e.src then f ⟨0,e.dst,e.width⟩ else 0) +
    (if c = e.dst then f ⟨1,e.src,e.width⟩ else 0)

private theorem Cable.prepend_sum (e : Cable) (c : ℕ) (xs : List Incident) (f : Incident → ℕ) :
    ((e.prepend c xs).map f).sum = (xs.map f).sum+e.atCell c f := by
  unfold prepend atCell
  split_ifs <;> simp_all [Nat.add_comm,Nat.add_assoc]

/-- Summing the actual linked rows is identical to summing the relevant incident contribution
from the original public triples, including missing and same-cell rows. -/
theorem incidents_sum (rows : ℕ → Cable) (c n : ℕ) (f : Incident → ℕ) :
    ((incidents rows c n).map f).sum = ∑ i : Fin n, (rows i).atCell c f := by
  induction n with
  | zero => simp [incidents]
  | succ n ih => rw [incidents,Cable.prepend_sum,ih,Fin.sum_univ_castSucc]; rfl

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelTrafficRead.lean
section

/-! # Reading the incident bin subtotals from the actual label directory

The native edge test consults an opposite cell's stored label precisely when it precedes the
current cell. Incoming data uses its aggregated cell word. The following identities account
for every affected row, in either cable orientation, with the common `Z²` denominator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset
open scoped BigOperators

variable {n z : ℕ}

private def side (after : Bool) (ab : ℕ × ℕ) := if after then ab.2 else ab.1

private def oneQuery (c : Fin n) (v u t : Fin (z+1)) (lab nodes : ℕ) : Query :=
  ⟨z+1,c.val,v.val,u.val,t.val,lab,nodes⟩

private theorem one_weight (s : Finset (Fin n)) (x : Fin n → Fin (z+1)) (c o : Fin n)
    (v u t : Fin (z+1)) (lab nodes dir w : ℕ) (m : ℕ → ℕ) (hc : c ∉ s) (ho : o ≠ c)
    (prior : o ∈ s ↔ o < c) (read : o < c → m (lab+o.val) = (x o).val) (after : Bool) :
    side after ((oneQuery c v u t lab nodes).weights m ⟨dir,o.val,w⟩) =
      rowNat (if after then insert c s else s) (if after then Function.update x c v else x)
        (.inl (u,t)) (orientedCable dir c o w) := by
  have h := edgeContrib_rows s x c o v u t dir w hc ho prior
  have old : edgeBefore (z+1) c.val o.val (m (lab+o.val)) (if dir = 0 then t.val else u.val) w =
      edgeBefore (z+1) c.val o.val (x o).val (if dir = 0 then t.val else u.val) w := by
    by_cases hp : o < c
    · rw [read hp]
    · simp only [edgeBefore,(show ¬o.val < c.val from hp),ite_false]
  cases after
  · simpa only [side,Bool.false_eq_true,ite_false,Query.weights,oneQuery,old] using h.1
  · simpa only [side,ite_true,Query.weights,oneQuery,old] using h.2

private theorem one_atCell (e : Cable) (hs : e.src < n) (hd : e.dst < n) (c : Fin n)
    (s : Finset (Fin n)) (x : Fin n → Fin (z+1)) (v u t : Fin (z+1)) (lab nodes : ℕ) (m : ℕ → ℕ)
    (prior : ∀ o, o ∈ s ↔ o < c) (read : ∀ o : Fin n, o < c → m (lab+o.val) = (x o).val)
    (after : Bool) :
    e.atCell c.val (fun i => side after ((oneQuery c v u t lab nodes).weights m i)) =
      if touches c (e.traffic hs hd) then
        rowNat (if after then insert c s else s) (if after then Function.update x c v else x)
          (.inl (u,t)) (e.traffic hs hd) else 0 := by
  let a : Fin n := ⟨e.src,hs⟩
  let b : Fin n := ⟨e.dst,hd⟩
  have hc : c ∉ s := (prior c).not.mpr (lt_irrefl c)
  by_cases hsame : e.src = e.dst
  · simp [Cable.atCell,Cable.traffic,liveWidth,hsame,rowNat]
  by_cases ha : a = c
  · subst c
    have hb : b ≠ a := fun h => hsame (congrArg Fin.val h).symm
    have h := one_weight s x a b v u t lab nodes 0 e.width m hc hb (prior b) (read b) after
    simpa [Cable.atCell,Cable.traffic,liveWidth,orientedCable,touches,a,b,hsame] using h
  by_cases hb : b = c
  · subst c
    have h := one_weight s x b a v u t lab nodes 1 e.width m hc ha (prior a) (read a) after
    simpa [Cable.atCell,Cable.traffic,liveWidth,orientedCable,touches,a,b,hsame,Ne.symm hsame] using h
  · have ha' : c.val ≠ e.src := fun h => ha (Fin.ext h.symm)
    have hb' : c.val ≠ e.dst := fun h => hb (Fin.ext h.symm)
    simp [Cable.atCell,hsame,ha',hb',Cable.traffic,touches,Fin.ext_iff,Ne.symm ha',Ne.symm hb']

private theorem cable_side (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (m : ℕ → ℕ)
    (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v u t : Fin (z+1))
    (lab nodes : ℕ) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (lab+o.val) = (x o).val) (after : Bool) :
    ((incidents (cableAt l before) c.val l.cableCount).map
      (fun i => side after ((oneQuery c v u t lab nodes).weights m i))).sum =
      incidentSum (fromTables l before ep) c (if after then insert c s else s)
        (if after then Function.update x c v else x) (.inl (u,t)) := by
  rw [incidents_sum,incidentSum,sum_filter,Fintype.sum_sum_type]
  conv_rhs => rhs; equals 0 =>
    apply sum_eq_zero
    intro j _
    split_ifs <;> rfl
  rw [add_zero]
  apply sum_congr rfl
  intro i _
  exact one_atCell (cableAt l before i) (ep.cables i i.isLt).1
    (ep.cables i i.isLt).2 c s x v u t lab nodes m prior read after

/-- Old and new cable subtotals from the actual indexed incident list. -/
theorem cable_subtotals (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (m : ℕ → ℕ)
    (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v u t : Fin (z+1))
    (lab nodes : ℕ) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (lab+o.val) = (x o).val) :
    (Query.mk (z+1) c.val v.val u.val t.val lab nodes).sums m (incidents (cableAt l before) c.val l.cableCount) =
      (incidentSum (fromTables l before ep) c s x (.inl (u,t)),
       incidentSum (fromTables l before ep) c (insert c s) (Function.update x c v) (.inl (u,t))) := by
  apply Prod.ext
  · exact cable_side l before ep m c s x v u t lab nodes prior read false
  · exact cable_side l before ep m c s x v u t lab nodes prior read true

/-- The summed delivery rows in one bin use exactly the per-cell data word written during indexing. -/
theorem data_subtotal (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (c : Fin l.cells)
    (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (u : Fin (z+1)) :
    incidentSum (fromTables l m ep) c s x (.inr u) =
      sumWidth (fun i => if (deliveryAt l m i).1 = c.val then (deliveryAt l m i).2 else 0) l.deliveryCount *
        (z+1)*factor s x c u := by
  rw [incidentSum,Finset.sum_filter,Fintype.sum_sum_type]
  conv_lhs => lhs; equals 0 =>
    apply sum_eq_zero
    intro i _
    split_ifs <;> rfl
  rw [zero_add,sumWidth_eq_fin,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  let a : Fin l.cells := ⟨(deliveryAt l m i).1,ep.deliveries i i.isLt⟩
  change (if a = c then (deliveryAt l m i).2*(z+1)*factor s x a u else 0) = _
  by_cases h : a = c
  · have e := congrArg Fin.val h
    change (deliveryAt l m i).1 = c.val at e
    rw [h,ite_eq_left rfl,ite_eq_left e]
  · have e : (deliveryAt l m i).1 ≠ c.val := fun eq => h (Fin.ext eq)
    rw [ite_eq_right h,ite_eq_right e]; simp

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePairDirectoryKernel.lean
section

/-! # Native digit scan for an ordered label pair

Each iteration reads the next two symbols by division and remainder, sorts
them, and updates the cube rank, vertex number, kind and orientation. The
loop advances both positional powers by one multiplication.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Running register interpretation after `i` low coordinates have been scanned. -/
structure Prefix (l : Layout) (q i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  ready : l.Ready z
  key : z.reg 9 = q
  axis : z.reg 20 = i
  place : z.reg 21 = l.d^i
  pairPlace : z.reg 22 = (l.d*l.d)^i
  vertexPlace : z.reg 23 = 2^(i-1)
  flag : z.reg 24 = kind l.d (q/l.Z) (q%l.Z) i
  rank : z.reg 25 = cubeRank l.d (q/l.Z) (q%l.Z) i
  orient : z.reg 26 = orientation l.d (q/l.Z) (q%l.Z) i
  vertex : z.reg 27 = vertexNo l.d (q/l.Z) (q%l.Z) i
  left : z.reg 28 = q/l.Z
  right : z.reg 29 = q%l.Z
  memory : z.mem = orig

/-- Initialize the local counters and decode source and destination from the row-major key. -/
def start : Code := .block [.copy 20 0,.copy 21 1,.copy 22 1,.copy 23 1,.copy 24 1,
  .copy 25 0,.copy 26 0,.copy 27 0,.binary .div 28 9 5,.binary .mod 29 9 5]

private def sortDigits : Code := .ifLt 31 30 (.block [.copy 32 31,.copy 33 30,.copy 34 1])
  (.block [.copy 32 30,.copy 33 31,.copy 34 0])

private def updateFlag : Code := .ifEq 30 31 (.copy 24 0) .nop

private def updateVertex : Code := .ifEq 20 0 (.copy 26 34)
  (.block [.binary .mul 35 34 23,.binary .add 27 27 35,.binary .add 23 23 23])

private def prepare : Code := .block [.binary .div 30 28 21,.binary .mod 30 30 3,
  .binary .div 31 29 21,.binary .mod 31 31 3,sortDigits,
  .binary .mul 32 32 3,.binary .add 32 32 33]

private def accumulate : Code := .block [updateFlag,.binary .mul 35 32 22,.binary .add 25 25 35,
  updateVertex,.binary .mul 22 22 10,.binary .mul 21 21 3,.binary .add 20 20 1]

/-- One complete native digit iteration. Registers 30 through 35 are temporary. -/
def body : Code := .seq prepare accumulate

/-- The complete digit scan, before writing the result to the output directory. -/
def kernel : Code := .seq start (.whileLt 20 4 body)

private theorem sort_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    sortDigits.evalNat p m r = Function.update (Function.update (Function.update r 32 (min (r 30) (r 31)))
      33 (max (r 30) (r 31))) 34 (if r 31 < r 30 then r 1 else r 0) := by
  by_cases h : r 31 < r 30
  · simp (disch := decide) [sortDigits,Code.block,Code.evalNat,h,min_eq_right h.le,max_eq_left h.le]
  · simp (disch := decide) [sortDigits,Code.block,Code.evalNat,h,min_eq_left (le_of_not_gt h),max_eq_right (le_of_not_gt h)]

private theorem flag_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    updateFlag.evalNat p m r = Function.update r 24 (if r 30 = r 31 then r 0 else r 24) := by
  by_cases h : r 30 = r 31 <;> simp [updateFlag,Code.evalNat,h]

private theorem vertex_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    updateVertex.evalNat p m r =
      Function.update (Function.update (Function.update (Function.update r
        26 (if r 20 = r 0 then r 34 else r 26))
        35 (if r 20 = r 0 then r 35 else r 34*r 23))
        27 (if r 20 = r 0 then r 27 else r 27+r 34*r 23))
        23 (if r 20 = r 0 then r 23 else r 23+r 23) := by
  funext j
  by_cases h : r 20 = r 0 <;> by_cases h26 : j=26 <;> by_cases h35 : j=35 <;>
    by_cases h27 : j=27 <;> by_cases h23 : j=23 <;>
    simp_all (config := {decide := true}) [updateVertex,Code.block,Code.evalNat,addressOp,Function.update]

private theorem accumulate_fields (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    let out := accumulate.evalNat p m s
    out 20 = s 20+s 1 ∧ out 21 = s 21*s 3 ∧ out 22 = s 22*s 10 ∧
    out 23 = (if s 20=s 0 then s 23 else s 23+s 23) ∧
    out 24 = (if s 30=s 31 then s 0 else s 24) ∧ out 25 = s 25+s 32*s 22 ∧
    out 26 = (if s 20=s 0 then s 34 else s 26) ∧
    out 27 = (if s 20=s 0 then s 27 else s 27+s 34*s 23) ∧ out 28 = s 28 ∧ out 29 = s 29 := by
  dsimp only
  simp only [accumulate,Code.block,Code.evalNat,flag_eval,vertex_eval,addressOp]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem sort_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    sortDigits.safeReadOnly w p m r := by
  simp [sortDigits,Code.block,Code.safeReadOnly]

private theorem flag_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    updateFlag.safeReadOnly w p m r := by simp [updateFlag,Code.safeReadOnly]

private theorem vertex_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    updateVertex.safeReadOnly w p m r ↔ r 20 ≠ r 0 →
      r 34*r 23 < 2^w ∧ r 27+r 34*r 23 < 2^w ∧ r 23+r 23 < 2^w := by
  by_cases h : r 20 = r 0 <;> simp (config := {decide := true}) [updateVertex,Code.block,
    Code.evalNat,addressOp,addressOpFits,Code.safeReadOnly,h,Function.update]

private theorem sumVertex_succ (d u v i : ℕ) (hi : i ≠ 0) :
    vertexNo d u v (i+1) = vertexNo d u v i + flip d u v i * 2^(i-1) := by
  simp [vertexNo,Finset.sum_range_succ,hi]

private theorem sumRank_succ (d u v i : ℕ) :
    cubeRank d u v (i+1) = cubeRank d u v i + pairDigit d u v i * (d*d)^i := by
  simp [cubeRank,Finset.sum_range_succ]

private theorem flip_eq (d u v i : ℕ) : flip d u v i = if digit d v i < digit d u i then 1 else 0 := by
  by_cases h : digit d v i < digit d u i <;> simp [flip,h]

private theorem vertexPlace_succ {i : ℕ} (h : i ≠ 0) : 2^(i-1)+2^(i-1) = 2^i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [pow_succ]
  simp; omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem body_spec (p : Arg → ℕ) (l : Layout) (q i : ℕ) (orig : ℕ → ℕ) (z : NatState)
    (st : Prefix l q i orig z) {w : ℕ} (fit : l.Fits w) (hi : i < l.axes) :
    body.safeReadOnly w p z.mem z.reg ∧ Prefix l q (i+1) orig ⟨body.evalNat p z.mem z.reg,z.mem⟩ := by
  let u := q/l.Z
  let v := q%l.Z
  have r0 : z.reg 0 = 0 := st.ready 0 (by decide) (by decide)
  have r1 : z.reg 1 = 1 := st.ready 1 (by decide) (by decide)
  have r3 : z.reg 3 = l.d := st.ready 3 (by decide) (by decide)
  have r10 : z.reg 10 = l.d*l.d := st.ready 10 (by decide) (by decide)
  have hp : 0 < l.d^i := pow_pos fit.positive _
  have hsq : (l.d*l.d)^(i+1) < 2^w := by
    apply (Nat.pow_le_pow_right (Nat.mul_pos fit.positive fit.positive) hi).trans_lt
    rw [l.radixPower]
    have := fit.directory
    omega
  have hplace : l.d^(i+1) < 2^w := by
    apply (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ fit.positive) (i+1)).trans_lt hsq
  have hrank := (cubeRank_lt l.d u v (i+1) fit.positive).trans hsq
  have hv' := (vertexNo_lt l.d u v (i+1)).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans_lt fit.vertices)
  have hpair := (pairDigit_lt l.d u v i fit.positive).trans fit.radix
  have hsucc := fit.axes
  have hsum : cubeRank l.d u v i + pairDigit l.d u v i * (l.d*l.d)^i < 2^w := sumRank_succ .. ▸ hrank
  have hterm : pairDigit l.d u v i * (l.d*l.d)^i < 2^w := (Nat.le_add_left ..).trans_lt hsum
  have hmin : min (digit l.d u i) (digit l.d v i)*l.d < 2^w := (Nat.le_add_right ..).trans_lt hpair
  have hplace' : l.d^i*l.d < 2^w := by simpa only [pow_succ] using hplace
  have hsq' : (l.d*l.d)^i*(l.d*l.d) < 2^w := by simpa only [pow_succ] using hsq
  have hincr : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt fit.axes
  have bits (h : i ≠ 0) : flip l.d u v i * 2^(i-1) < 2^w ∧
      vertexNo l.d u v i + flip l.d u v i * 2^(i-1) < 2^w ∧ 2^(i-1)+2^(i-1) < 2^w := by
    rw [sumVertex_succ _ _ _ _ h] at hv'
    exact ⟨(Nat.le_add_left ..).trans_lt hv', hv', (vertexPlace_succ h) ▸
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le).trans_lt fit.vertices⟩
  have deq (x : ℕ) : x / l.d^i % l.d = digit l.d x i := rfl
  have peq : min (digit l.d u i) (digit l.d v i) * l.d + max (digit l.d u i) (digit l.d v i) = pairDigit l.d u v i := rfl
  have keep := body.evalNat_protected p z.mem z.reg (lo := 20) (by decide)
  have or0 : orientation l.d u v (i+1) = if i=0 then flip l.d u v i else orientation l.d u v i := by
    by_cases h : i=0 <;> simp [orientation,h]
  have vnext : vertexNo l.d u v (i+1) = if i=0 then vertexNo l.d u v i else
      vertexNo l.d u v i + flip l.d u v i * 2^(i-1) := by
    by_cases h : i=0 <;> simp [vertexNo,Finset.sum_range_succ,h]
  let r := prepare.evalNat p z.mem z.reg
  have kept (j : Reg) (hj : j.val < 30) : r j = z.reg j := prepare.evalNat_protected _ _ _ (by decide) j hj
  have hl : z.reg 28 = u := st.left
  have hr : z.reg 29 = v := st.right
  have prepOK : prepare.safeReadOnly w p z.mem z.reg := by
    simp (disch := decide) only [prepare,Code.block,Code.safeReadOnly,Code.evalNat,sort_safe,sort_eval,
      Function.update_self,Function.update_of_ne,addressOpFits,addressOp,st.place,hl,hr,r3,deq,
      hp,fit.positive,hmin,peq,hpair,and_true]
  have r30 : r 30 = digit l.d u i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,r3,deq]
  have r31 : r 31 = digit l.d v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hr,r3,deq]
  have r32 : r 32 = pairDigit l.d u v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,hr,r3,deq,peq]
  have r34 : r 34 = flip l.d u v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,hr,r0,r1,r3,deq,flip_eq]
  change (prepare.safeReadOnly w p z.mem z.reg ∧ accumulate.safeReadOnly w p z.mem r) ∧
    Prefix l q (i+1) orig ⟨accumulate.evalNat p z.mem r,z.mem⟩
  have rf : r 24 = kind l.d u v i := (kept _ (by decide)).trans st.flag
  have rr : r 25 = cubeRank l.d u v i := (kept _ (by decide)).trans st.rank
  have ro : r 26 = orientation l.d u v i := (kept _ (by decide)).trans st.orient
  have rv : r 27 = vertexNo l.d u v i := (kept _ (by decide)).trans st.vertex
  have r20 := (kept 20 (by decide)).trans st.axis
  have r21 := (kept 21 (by decide)).trans st.place
  have r22 := (kept 22 (by decide)).trans st.pairPlace
  have r23 := (kept 23 (by decide)).trans st.vertexPlace
  have rr0 := (kept 0 (by decide)).trans r0
  have rr1 := (kept 1 (by decide)).trans r1
  have rr3 := (kept 3 (by decide)).trans r3
  have rr10 := (kept 10 (by decide)).trans r10
  constructor
  · refine ⟨prepOK,?_⟩
    simp (disch := decide) only [accumulate,Code.block,Code.evalNat,Code.safeReadOnly,flag_eval,vertex_eval,
      flag_safe,vertex_safe,addressOp,addressOpFits,Function.update_self,Function.update_of_ne,
      r20,r21,r22,r23,r32,r34,rr,rv,rr0,rr1,rr3,rr10,hterm,hsum,hsq',hplace',hincr,true_and,and_true]
    exact bits
  · obtain ⟨f20,f21,f22,f23,f24,f25,f26,f27,f28,f29⟩ := accumulate_fields p z.mem r
    refine ⟨fun j hj hj' => (keep j (by omega)).trans (st.ready j hj hj'),(keep 9 (by decide)).trans st.key,
      ?_,?_,?_,?_,?_,?_,?_,?_,f28.trans ((kept _ (by decide)).trans st.left),
      f29.trans ((kept _ (by decide)).trans st.right),st.memory⟩
    · simpa only [r20,rr1] using f20
    · simpa only [r21,rr3,pow_succ] using f21
    · simpa only [r22,rr10,pow_succ] using f22
    · rw [r20,rr0,r23] at f23
      by_cases e : i=0
      · simpa [e] using f23
      · simpa only [ite_eq_right e,vertexPlace_succ e,Nat.add_sub_cancel] using f23
    · simpa only [r30,r31,rr0,rf,kind] using f24
    · simpa only [rr,r32,r22,sumRank_succ] using f25
    · rw [r20,rr0,r34,ro] at f26
      exact f26.trans or0.symm
    · rw [r20,rr0,rv,r34,r23] at f27
      exact f27.trans vnext.symm

private theorem start_spec (p : Arg → ℕ) (l : Layout) (q : ℕ) (z : NatState)
    (ready : l.Ready z) (key : z.reg 9 = q) {w : ℕ} (fit : l.Fits w) :
    start.safeReadOnly w p z.mem z.reg ∧ Prefix l q 0 z.mem ⟨start.evalNat p z.mem z.reg,z.mem⟩ := by
  have r0 : z.reg 0 = 0 := ready 0 (by decide) (by decide)
  have r1 : z.reg 1 = 1 := ready 1 (by decide) (by decide)
  have r5 : z.reg 5 = l.Z := ready 5 (by decide) (by decide)
  have hp : 0 < l.Z := pow_pos fit.positive _
  have keep := start.evalNat_protected p z.mem z.reg (lo := 20) (by decide)
  constructor
  · simp (disch := decide) [start,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,r5,hp]
  · refine ⟨fun j hj hj' => (keep j (by omega)).trans (ready j hj hj'), (keep 9 (by decide)).trans key, ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
    all_goals simp (disch := decide) [start,Code.block,Code.evalNat,addressOp,cubeRank,vertexNo,kind,orientation,r0,r1,r5,key]

/-- The completed native scan returns the kind, cube rank, orientation and
vertex number, leaving every shared-memory word intact. -/
theorem run_kernel {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (ready : l.Ready (.ofWords s m))
    (key : readings s 9 = q) :
    BoundedRun pub mac kernel s m (start.slots+l.axes*(body.slots+1)+1)
      (Prefix l q l.axes (readings m)) := by
  obtain ⟨safe,out⟩ := start_spec (readings pub) l q (.ofWords s m) ready key fit
  obtain ⟨es,t,hr,hc,hread⟩ := start.runReadOnly pub mac m s safe
  have init : BoundedRun pub mac start s m start.slots (Prefix l q 0 (readings m)) :=
    ⟨es,t,m,hr,hc,by change Prefix l q 0 _ ⟨readings t,readings m⟩; rw [hread]; exact out⟩
  have step (i : ℕ) (hi : i < l.axes) (u : Bank w) (mu : Memory w) (st : Prefix l q i (readings m) (.ofWords u mu)) :
      BoundedRun pub mac body u mu body.slots (Prefix l q (i+1) (readings m)) := by
    obtain ⟨fits,hout⟩ := body_spec (readings pub) l q i (readings m) (.ofWords u mu) st fit hi
    obtain ⟨fs,y,run,hcap,hy⟩ := body.runReadOnly pub mac mu u fits
    exact ⟨fs,y,mu,run,hcap,by change Prefix l q (i+1) _ ⟨readings y,readings mu⟩; rw [hy]; exact hout⟩
  have loop (u : Bank w) (mu : Memory w) (st : Prefix l q 0 (readings m) (.ofWords u mu)) :=
    run_counted_loop pub mac 20 4 body l.axes body.slots (fun i => Prefix l q i (readings m))
      (fun _ _ h => ⟨h.axis,h.ready 4 (by decide) (by decide)⟩) step 0 (Nat.zero_le _) u mu st
  simpa only [kernel, Nat.sub_zero, Nat.add_assoc] using init.seq loop

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePairDirectoryPass.lean
section

/-! # Building the ordered label-pair directory by one native traversal

Each row uses the two labels decoded from the pair counter. Its three output
words are written consecutively, and the rest of the shared memory is retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private def storeFields : Code := .block [.constant 35 3,.binary .mul 36 9 35,.binary .add 36 7 36,
  .store 36 24,.binary .add 36 36 1,.binary .mul 35 25 2,.binary .add 35 35 26,
  .binary .mul 35 35 6,.store 36 35,.binary .add 36 36 1,.store 36 27]

/-- Store the kind, first packet ordinal and vertex ordinal, then increment the row counter. -/
def commit : Code := .seq storeFields (.binary .add 9 9 1)

/-- Complete native per-key operation. -/
def writeRow : Code := .seq kernel commit

/-- Directory construction, with exactly one digit scan for each ordered pair. -/
def pass : Code := .seq (.copy 9 0) (.whileLt 9 8 writeRow)

/-- Stable registers, row cursor, and exact RAM image at an outer-loop boundary. -/
structure RowState (l : Layout) (orig : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  ready : l.Ready z
  cursor : z.reg 9 = q
  image : Image l orig q z.mem

private def writeFields (l : Layout) (mem : ℕ → ℕ) (q : ℕ) : ℕ → ℕ :=
  let base := l.table+3*q
  Function.update (Function.update (Function.update mem base (l.entry q 0))
    (base+1) (l.entry q 1)) (base+2) (l.entry q 2)

private theorem image_write (l : Layout) (orig mem : ℕ → ℕ) (q : ℕ) (h : Image l orig q mem) :
    Image l orig (q+1) (writeFields l mem q) := by
  constructor
  · intro i hi f hf
    by_cases hit : i=q
    · subst i
      interval_cases f <;> simp (disch := omega) only [writeFields,Nat.add_zero,Function.update_self,Function.update_of_ne]
    · have h0 : l.table+3*i+f ≠ l.table+3*q := by omega
      have h1 : l.table+3*i+f ≠ l.table+3*q+1 := by omega
      have h2 : l.table+3*i+f ≠ l.table+3*q+2 := by omega
      simpa only [writeFields,Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
        using h.fields i (by omega) f hf
  · intro a ha
    have h0 : a ≠ l.table+3*q := by omega
    have h1 : a ≠ l.table+3*q+1 := by omega
    have h2 : a ≠ l.table+3*q+2 := by omega
    simpa only [writeFields,Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
      using h.outside a (by omega)

set_option maxRecDepth 5000 in
private theorem commit_spec (p : Arg → ℕ) (l : Layout) {w q : ℕ} (orig mem : ℕ → ℕ) (z : NatState)
    (st : Prefix l q l.axes mem z) (himg : Image l orig q mem) (fit : l.Fits w) (hq : q < l.count) :
    commit.fixedSafe w p z ∧ RowState l orig (q+1) (commit.fixedEval p z) := by
  let u := q/l.Z
  let v := q%l.Z
  have r1 : z.reg 1 = 1 := st.ready 1 (by decide) (by decide)
  have r2 : z.reg 2 = 2 := st.ready 2 (by decide) (by decide)
  have r6 : z.reg 6 = l.blocks := st.ready 6 (by decide) (by decide)
  have r7 : z.reg 7 = l.table := st.ready 7 (by decide) (by decide)
  have rank : z.reg 25 = cubeRank l.d u v l.axes := st.rank
  have orient : z.reg 26 = orientation l.d u v l.axes := st.orient
  have hr := cubeRank_lt l.d u v l.axes fit.positive
  rw [l.radixPower] at hr
  have ho : orientation l.d u v l.axes ≤ 1 := by unfold orientation; split; omega; exact Bool.toNat_le _
  have hi : cubeRank l.d u v l.axes*2 + orientation l.d u v l.axes ≤ 2*l.count := by omega
  have hsmall : 2*l.count < 2^w := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt fit.packets
  have hscale : (cubeRank l.d u v l.axes*2 + orientation l.d u v l.axes)*l.blocks < 2^w :=
    (Nat.mul_le_mul hi (Nat.le_succ _)).trans_lt fit.packets
  have ht := fit.directory
  have hw : 3 < 2^w := by omega
  have h0 : q*3 < 2^w := by omega
  have hbase : l.table+q*3 < 2^w := by omega
  have hnext : l.table+q*3+1 < 2^w := by omega
  have hend : l.table+q*3+1+1 < 2^w := by omega
  have hkey : q+1 < 2^w := by omega
  have ht0 : cubeRank l.d u v l.axes*2 < 2^w := by omega
  have ht1 := hi.trans_lt hsmall
  constructor
  · change (3 < 2^w ∧ z.reg 9*3 < 2^w ∧ z.reg 7+z.reg 9*3 < 2^w ∧ True ∧
      z.reg 7+z.reg 9*3+z.reg 1 < 2^w ∧ z.reg 25*z.reg 2 < 2^w ∧
      z.reg 25*z.reg 2+z.reg 26 < 2^w ∧ (z.reg 25*z.reg 2+z.reg 26)*z.reg 6 < 2^w ∧
      True ∧ z.reg 7+z.reg 9*3+z.reg 1+z.reg 1 < 2^w ∧ True) ∧ z.reg 9+z.reg 1 < 2^w
    rw [st.key,rank,orient,r1,r2,r6,r7]
    exact ⟨⟨hw,h0,hbase,trivial,hnext,ht0,ht1,hscale,trivial,hend,trivial⟩,hkey⟩
  · have keep (j : Reg) (hj : j.val ≤ 10) (hj9 : j.val ≠ 9) :
        (commit.fixedEval p z).reg j = z.reg j := by
      have ne9 : j ≠ 9 := fun h => hj9 (congrArg Fin.val h)
      exact (Function.update_of_ne ne9 ..).trans (storeFields.fixedEval_protected p z
        (lo := 35) (by decide) j (by omega))
    refine ⟨fun j hj h9 => (keep j hj h9).trans (st.ready j hj h9), ?_, ?_⟩
    · change z.reg 9+z.reg 1=q+1
      rw [st.key,r1]
    · have eqmem : (commit.fixedEval p z).mem = writeFields l mem q := by
        change Function.update (Function.update (Function.update z.mem (z.reg 7+z.reg 9*3) (z.reg 24))
          (z.reg 7+z.reg 9*3+z.reg 1) ((z.reg 25*z.reg 2+z.reg 26)*z.reg 6))
          (z.reg 7+z.reg 9*3+z.reg 1+z.reg 1) (z.reg 27) = writeFields l mem q
        rw [st.memory,st.key,st.flag,st.rank,st.orient,st.vertex,r1,r2,r6,r7,Nat.mul_comm q 3]
        rfl
      rw [eqmem]
      exact image_write l orig mem q himg

/-- A single row scan has a cost linear in the number of coordinates and gives
the next exact directory prefix. -/
theorem run_writeRow {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (orig : ℕ → ℕ) {q : ℕ} (s : Bank w) (m : Memory w) (fit : l.Fits w) (hq : q < l.count)
    (st : RowState l orig q (.ofWords s m)) :
    BoundedRun pub mac writeRow s m (start.slots+l.axes*(body.slots+1)+1+commit.slots)
      (RowState l orig (q+1)) := by
  apply (run_kernel pub mac l s m q fit st.ready st.cursor).seq
  intro t mt ht
  obtain ⟨safe, out⟩ := commit_spec (readings pub) l orig (readings m) (.ofWords t mt) ht st.image fit hq
  exact (commit.runFixed pub mac t mt safe).mono le_rfl (fun _ he => he ▸ out)

/-- The pass emits all `Z²` directory rows, with total work bounded by a fixed
linear function of the dimension times the number of pairs. -/
theorem run_pass {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (ready : l.Ready (.ofWords s m)) :
    BoundedRun pub mac pass s m (2+l.count*(start.slots+l.axes*(body.slots+1)+1+commit.slots+1))
      (RowState l (readings m) l.count) := by
  have init : BoundedRun pub mac (.copy 9 0) s m 1 (RowState l (readings m) 0) := by
    apply ((Code.copy 9 0).runFixed pub mac s m trivial).mono le_rfl
    rintro z rfl
    refine ⟨fun j hj hj9 => ?_, ready 0 (by decide) (by decide), ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩⟩
    exact (Function.update_of_ne (show j ≠ 9 from fun h => hj9 (congrArg Fin.val h)) ..).trans (ready j hj hj9)
  have loop (t : Bank w) (mt : Memory w) (ht : RowState l (readings m) 0 (.ofWords t mt)) :=
    run_counted_loop pub mac 9 8 writeRow l.count (start.slots+l.axes*(body.slots+1)+1+commit.slots)
      (RowState l (readings m)) (fun _ _ h => ⟨h.cursor,h.ready 8 (by decide) (by decide)⟩)
      (fun _ h t mt ht => run_writeRow pub mac l _ t mt fit h ht) 0 (Nat.zero_le _) t mt ht
  apply (init.seq loop).mono _ (fun _ => id)
  simp only [Nat.sub_zero]; omega

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePairDirectory.lean
section

/-! # Native frame-to-directory computation for ordered label pairs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The three actual memory loads for a particular source and destination label
recover exactly their kind, first packet index and vertex number. -/
theorem Image.lookup {l : Layout} {orig mem : ℕ → ℕ} (h : Image l orig l.count mem)
    (u v : ℕ) (hu : u < l.Z) (hv : v < l.Z) :
    let addr := l.table+3*(u*l.Z+v)
    mem addr = kind l.d u v l.axes ∧ mem (addr+1) = firstPacketIndex l.d u v l.axes l.blocks ∧
      mem (addr+2) = vertexNo l.d u v l.axes := by
  have hq : u*l.Z+v < l.count := by
    have hb := Nat.mul_le_mul_right l.Z hu
    rw [Nat.succ_mul] at hb
    exact (Nat.add_lt_add_left hv _).trans_le hb
  have hz := Nat.zero_lt_of_lt hv
  have hd : (u*l.Z+v)/l.Z = u := by
    rw [Nat.mul_comm u, Nat.mul_add_div hz, Nat.div_eq_of_lt hv,Nat.add_zero]
  have hm : (u*l.Z+v)%l.Z = v := by
    rw [Nat.mul_comm u,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hv]
  exact ⟨by simpa only [Layout.entry,hd,hm,Nat.add_zero] using h.fields _ hq 0 (by decide),
    by simpa only [Layout.entry,hd,hm] using h.fields _ hq 1 (by decide),
    by simpa only [Layout.entry,hd,hm] using h.fields _ hq 2 (by decide)⟩

/-- Load the declaration frame and construct the full public pair directory. -/
def directory : Code := .seq setup pass

/-- Every ordered pair has its three prescribed words in the table at frame
field 91. All memory outside the table agrees with the input memory. -/
theorem run_directory {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : (pub 0).val = l.frame)
    (fields : l.Fields (readings m)) :
    BoundedRun pub mac directory s m
      (setup.slots+(2+l.count*(start.slots+l.axes*(body.slots+1)+1+commit.slots+1)))
      (RowState l (readings m) l.count) := by
  apply (run_setup pub mac l s m fit hf fields).seq
  intro t mt h
  have same : readings mt = readings m := h.2
  simpa only [same] using run_pass pub mac l t mt fit h.1

/-- Every terminating execution from the loaded frame produces the same complete
directory. The fixed instruction counts give the explicit native work bound. -/
theorem directory_image_of_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    {s t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)} (fit : l.Fits w) (hf : (pub 0).val = l.frame)
    (fields : l.Fields (readings m)) (run : Runs pub mac directory s m es t mt) :
    traceCost es ≤ 30 + l.count*(24+27*l.axes) ∧ RowState l (readings m) l.count (.ofWords t mt) := by
  obtain ⟨fs,u,mu,good,cap,rows⟩ := run_directory pub mac l s m fit hf fields
  obtain ⟨rfl,rfl,rfl⟩ := good.unique_of_deterministic (by decide) run
  refine ⟨cap.trans_eq ?_,rows⟩
  change 28+(2+l.count*(10+l.axes*(26+1)+1+12+1)) = 30 + l.count*(24+27*l.axes)
  ring

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderInstallVolume.lean
section

/-! # Computing the oriented selector volume with fixed native arithmetic -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A fixed number of accumulator instructions. The second source is unchanged. -/
def repeatOp (op : BinaryOp) (x y : Reg) : ℕ → Code
  | 0 => .nop
  | k+1 => .seq (repeatOp op x y k) (.binary op x x y)

/-- Each repeated arithmetic instruction is deterministic. -/
theorem repeatOp_deterministic (op : BinaryOp) (x y : Reg) (k : ℕ) :
    (repeatOp op x y k).deterministic = true := by
  induction k <;> simp [repeatOp,Code.deterministic, *]

private theorem repeat_effect (w : ℕ) (pub : Arg → ℕ) (z : NatState) (op : BinaryOp) (x y : Reg)
    (sep : y ≠ x) (f : ℕ → ℕ) (start : f 0 = z.reg x) (step : ∀ i, f (i+1) = addressOp op (f i) (z.reg y))
    (k : ℕ) (fits : ∀ i < k, addressOpFits w op (f i) (z.reg y)) :
    (repeatOp op x y k).fixedSafe w pub z ∧
    (repeatOp op x y k).fixedEval pub z = ⟨Function.update z.reg x (f k), z.mem⟩ := by
  induction k with
  | zero => simp [repeatOp,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,start]
  | succ k ih =>
    obtain ⟨safe,out⟩ := ih (fun i hi => fits i (by omega))
    simp only [repeatOp,Code.fixedSafe,Code.fixedEval,out,safe,true_and,Code.safeReadOnly,
      Code.evalNat,Function.update_self,Function.update_of_ne sep,Function.update_idem,← step]
    exact ⟨fits k (by omega),trivial⟩

/-- The fixed unrolling realizes the accumulator recurrence with exactly its final
natural value, preserving every other register and all of memory. -/
theorem repeatOp_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (op : BinaryOp) (x y : Reg) (sep : y ≠ x) (k : ℕ)
    (f : ℕ → ℕ) (start : f 0 = readings s x)
    (step : ∀ i, f (i+1) = addressOp op (f i) (readings s y))
    (fits : ∀ i < k, addressOpFits w op (f i) (readings s y)) :
    BoundedRun pub mac (repeatOp op x y k) s m (k+1) (fun z =>
      z.reg = Function.update (readings s) x (f k) ∧ z.mem = readings m) := by
  obtain ⟨safe,out⟩ := repeat_effect w (readings pub) (.ofWords s m) op x y sep f start step k fits
  have slots (i : ℕ) : (repeatOp op x y i).slots = i+1 := by
    induction i with
    | zero => rfl
    | succ j ih => simp [repeatOp,Code.slots,ih]
  apply (Code.runFixed _ pub mac s m safe).mono (slots k).le
  rintro _ rfl
  rw [out]
  exact ⟨rfl,rfl⟩

/-- Power by the alphabet-pair radix followed by fixed selector-width scaling. -/
def volumeCode (n bits : ℕ) : Code := .seq (repeatOp .mul 40 36 n) (repeatOp .add 27 40 bits)

private theorem pow_le_max {i n : ℕ} (x : ℕ) (hi : i ≤ n) : x^i ≤ max 1 (x^n) := by
  by_cases hx : 0 < x
  · exact (pow_le_pow_right' hx hi).trans (le_max_right ..)
  · obtain rfl : x = 0 := by omega
    cases i <;> simp

/-- The fixed program returns the selector volume without a large immediate operand. -/
theorem volumeCode_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (fit : l.Fits w n bits (readings pub 0))
    (p40 : readings s 40 = 2*l.blocks) (p36 : readings s 36 = l.d.choose 2) (p27 : readings s 27 = 0) :
    BoundedRun pub mac (volumeCode n bits) s m ((n+1)+(bits+1)) (fun z =>
      z.reg 27 = l.volume n bits ∧ (∀ j : Reg, j ≠ 27 → j ≠ 40 → z.reg j = readings s j) ∧
      z.mem = readings m) := by
  let f (k : ℕ) := 2*l.blocks*(l.d.choose 2)^k
  have recur (i : ℕ) : f (i+1) = addressOp .mul (f i) (readings s 36) := by
    simp [f,p36,addressOp,pow_succ,Nat.mul_assoc]
  have prefixFit (i : ℕ) (hi : i < n) : addressOpFits w .mul (f i) (readings s 36) := by
    change addressOp .mul (f i) (readings s 36) < _
    rw [← recur]
    exact (Nat.mul_le_mul_left _ (pow_le_max _ hi)).trans_lt fit.packets
  have first := repeatOp_run pub mac s m .mul 40 36 (by decide) n f (by simp [f,p40]) recur prefixFit
  apply first.seq
  rintro t mt ⟨regs,mem⟩
  have t40 : readings t 40 = f n := by rw [show readings t = _ from regs,Function.update_self]
  have t27 : readings t 27 = 0 := by rw [show readings t = _ from regs,Function.update_of_ne (by decide : (27:Reg) ≠ 40),p27]
  let g (k : ℕ) := f n * k
  have recg (i : ℕ) : g (i+1) = addressOp .add (g i) (readings t 40) := by
    simp [g,t40,addressOp,Nat.mul_succ]
  have bound (i : ℕ) (hi : i < bits) : addressOpFits w .add (g i) (readings t 40) := by
    change addressOp .add (g i) (readings t 40) < _
    rw [← recg]
    exact (Nat.mul_le_mul_left _ hi).trans_lt fit.volume
  apply (repeatOp_run pub mac t mt .add 27 40 (by decide) bits g (by simp [g,t27]) recg bound).mono le_rfl
  rintro z ⟨rz,mz⟩
  refine ⟨by rw [rz,Function.update_self]; rfl,?_,mz.trans mem⟩
  intro j j27 j40
  rw [rz,Function.update_of_ne j27,show readings t = _ from regs,Function.update_of_ne j40]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedScan.lean
section

/-! # Native sparse iteration on one owned symbol row

Each counter position first prepares its physical address and computes a one-bit
flag. Only a set flag enters the supplied packet or singleton fragment. The
trace allowance charges the fragment only for the selected counter positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Finset

/-- Natural image of one unsigned cursor increment. -/
def increment (r : Reg) (z : NatState) : NatState :=
  ⟨Function.update z.reg r (z.reg r + 1), z.mem⟩

/-- The callback must preserve the cursor and its unit increment register
and establish the next invariant after the scanner advances. -/
def nextAt (I : ℕ → NatState → Prop) (r : Reg) (i : ℕ) (z : NatState) : Prop :=
  z.reg 1 = 1 ∧ z.reg r = i ∧ I (i+1) (increment r z)

/-- The scalar offset loop used inside one accepted singleton pair. -/
def bitLoop (body : Code) : Code :=
  .seq (.copy 20 0) (.whileLt 20 21 (.seq body (.binary .add 20 20 1)))

/-- Fixed-control scan of the candidate interval in registers 18 and 19.
The address calculation returns its `0`/`1` flag in register 40. -/
def rowLoop (candidate body : Code) : Code :=
  .whileLt 18 19 (.seq candidate (.seq (.ifEq 40 1 body .nop) (.binary .add 18 18 1)))

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem incrementTest {r : Reg} {i : ℕ} {I : ℕ → NatState → Prop}
    {s : Bank w} {m : Memory w} (h : nextAt I r i (.ofWords s m)) (fit : i+1 < 2^w) :
    TestRun pub macros (.binary .add r r 1) s m 1 True (I (i+1)) := by
  obtain ⟨unit, cursor, hn⟩ := h
  have safe : (Code.binary .add r r 1).fixedSafe w (readings pub) (.ofWords s m) := by
    change (NatState.ofWords s m).reg r + (NatState.ofWords s m).reg 1 < _
    rwa [unit,cursor]
  apply ((Code.runFixed _ pub macros s m safe).mono le_rfl ?_).asTest rfl
  intro z hz
  rw [hz]
  change I (i+1) ⟨Function.update _ r ((NatState.ofWords s m).reg r + (NatState.ofWords s m).reg 1),_⟩
  rw [unit]
  exact hn

private theorem branchTest {s : Bank w} {m : Memory w} {a b : Code} {v : ℕ} {ok : Prop}
    {P : NatState → Prop}
    (chosen : TestRun pub macros (if s 40 = s 1 then a else b) s m v ok P) :
    TestRun pub macros (.ifEq 40 1 a b) s m (1+v) ok P := by
  constructor
  · intro good
    obtain ⟨es,t,mt,run,cap,post⟩ := chosen.complete good
    exact ⟨_,t,mt,Runs.ifEq run,show 1+traceCost es ≤ _ from Nat.add_le_add_left cap _,post⟩
  · intro es t mt run
    obtain ⟨_,_,ht⟩ := CellDispatch.eq_split run
    exact chosen.sound ht

/-- Iterate over scalar bits only when a caller actually enters this fragment.
The callback receives each offset once and its test must pass at every offset. -/
theorem bitLoop_run (body : Code) (bits : ℕ) (cost : ℕ → ℕ) (good : ℕ → Prop)
    (I : ℕ → NatState → Prop) (fit : bits < 2^w)
    (regs : ∀ j z, I j z → z.reg 20 = j ∧ z.reg 21 = bits)
    (visit : ∀ j < bits, ∀ s m, I j (.ofWords s m) →
      TestRun pub macros body s m (cost j) (good j) (nextAt I 20 j))
    (s : Bank w) (m : Memory w) (hz : readings s 0 = 0)
    (start : I 0 ⟨Function.update (readings s) 20 0, readings m⟩) :
    TestRun pub macros (bitLoop body) s m (2 + ∑ j ∈ range bits, (cost j + 2))
      (∀ j < bits, good j) (I bits) := by
  have init := ((Code.copy 20 0).runFixed pub macros s m trivial).asTest rfl
  let visitCost j := cost j + 1
  have step j (hj : j < bits) s m (hi : I j (.ofWords s m)) :=
    ((visit j hj s m hi).seq (fun _ _ hh => incrementTest hh (Nat.lt_of_le_of_lt hj fit))).mono
      le_rfl (show good j ∧ True ↔ good j by simp) (fun _ hh => hh)
  have scan := init.seq (fun t mt ht => test_counted_loop 20 21 (.seq body (.binary .add 20 20 1))
    bits visitCost good I regs step 0 (Nat.zero_le _) t mt (by
      rw [ht]
      change I 0 ⟨Function.update (readings s) 20 (readings s 0), readings m⟩
      rwa [hz]))
  apply scan.mono ?_ ?_ (fun _ h => h)
  · simp only [Code.slots, visitCost, Nat.add_assoc, Nat.reduceAdd, Nat.Ico_zero_eq_range]
    omega
  · simp

/-- Checked execution of the native row iterator. Its exact loop allowance
includes address/filter work per candidate and callback work only at the
owned packet or singleton addresses which pass the physical digit test. -/
theorem rowLoop_run (candidate body : Code) (N prep : ℕ) (cost : ℕ → ℕ) (emit : ℕ → Bool)
    (good : ℕ → Prop) (I P : ℕ → NatState → Prop) (fit : N < 2^w)
    (regs : ∀ i z, I i z → z.reg 18 = i ∧ z.reg 19 = N)
    (prepare : ∀ i < N, ∀ s m, I i (.ofWords s m) →
      TestRun pub macros candidate s m prep True (P i))
    (flag : ∀ i z, P i z → z.reg 1 = 1 ∧ z.reg 40 = (emit i).toNat)
    (visit : ∀ i < N, emit i = true → ∀ s m, P i (.ofWords s m) →
      TestRun pub macros body s m (cost i) (good i) (nextAt I 18 i))
    (skip : ∀ i < N, emit i = false → ∀ z, P i z → nextAt I 18 i z)
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop candidate body) s m
      ((∑ i ∈ range N, (prep+3 + if emit i then cost i else 1))+1)
      (∀ i < N, emit i = true → good i) (I N) := by
  let v i := if emit i then cost i else 1
  have step i (hi : i < N) s m (hh : I i (.ofWords s m)) := by
    let g := emit i = true → good i
    have choose s m (p : P i (.ofWords s m)) :
        TestRun pub macros (.ifEq 40 1 body .nop) s m (1+v i) g (nextAt I 18 i) := by
      apply branchTest
      obtain ⟨h1,h40⟩ := flag i _ p
      cases he : emit i with
      | true =>
        have eqn : s 40 = s 1 := Fin.ext (h40.trans (he ▸ h1.symm))
        simpa [eqn, v, he, g] using visit i hi he s m p
      | false =>
        have ne : s 40 ≠ s 1 := by
          intro e
          have e' : (NatState.ofWords s m).reg 40 = (NatState.ofWords s m).reg 1 := congrArg Fin.val e
          simp [h1,h40,he] at e'
        have hn : TestRun pub macros .nop s m 1 True (nextAt I 18 i) := ((Code.nop.runFixed pub macros s m trivial).mono le_rfl
          (fun z eqn => by rw [eqn]; exact skip i hi he _ p)).asTest rfl
        simpa [ne,v,he,g] using hn
    have run := (prepare i hi s m hh).seq (fun t mt h =>
      (choose t mt h).seq (fun _ _ hnext => incrementTest hnext (Nat.lt_of_le_of_lt hi fit)))
    exact run.mono (Nat.le_refl _) (show True ∧ g ∧ True ↔ g by simp) (fun _ h => h)
  have run := test_counted_loop 18 19 _ N _ (fun i => emit i = true → good i) I
    regs step 0 (Nat.zero_le _) s m start
  apply run.mono ?_ ?_ (fun _ h => h)
  · rw [Nat.Ico_zero_eq_range]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro i _
    dsimp only [v]
    omega
  · simp

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end
