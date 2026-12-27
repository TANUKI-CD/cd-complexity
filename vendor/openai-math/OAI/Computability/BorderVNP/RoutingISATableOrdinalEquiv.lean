-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.CubeISALengthScan
import OAI.Computability.BorderVNP.TransmissionTableChoices

-- OAI/Computability/BorderVNP/RoutingISAOffsetControl.lean
section

/-! # Native cursor operations and the terminal store of an oriented leg -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {l : TableLayout} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

private theorem ready_update (st : NatState) (hd : l.ready st) {d : Reg} (h : 12 < d.val)
    (v : ℕ) (mem : ℕ → ℕ) : l.ready ⟨Function.update st.reg d v, mem⟩ := by
  intro j hj
  have hne : j ≠ d := fun he => by subst j; omega
  exact (Function.update_of_ne hne ..).trans (hd j hj)

/-- Reset a loop cursor using the protected zero register. -/
theorem reset_cursor (d : Reg) (hd : 12 < d.val) (s : Bank w) (m : Memory w)
    (h : l.ready (.ofWords s m)) :
    BoundedRun pub macros (.copy d 0) s m 1 (fun z =>
      l.ready z ∧ z.reg d = 0 ∧ (∀ i, i ≠ d → z.reg i = (readings s) i) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have h₀ : st.reg 0 = 0 := h 0 (by decide)
  apply ((Code.copy d 0).runFixed pub macros s m trivial).mono le_rfl
  intro z hz
  rw [hz]
  exact ⟨ready_update st h hd _ _, (Function.update_self ..).trans h₀,
    fun i hi => Function.update_of_ne hi .., rfl⟩

/-- Increment a loop cursor using the protected one register. -/
theorem advance_cursor (d : Reg) (hd : 12 < d.val) (s : Bank w) (m : Memory w) (i : ℕ)
    (h : l.ready (.ofWords s m)) (hi : (readings s) d = i) (hfit : i+1 < 2^w) :
    BoundedRun pub macros (.binary .add d d 1) s m 1 (fun z =>
      l.ready z ∧ z.reg d = i+1 ∧ (∀ j, j ≠ d → z.reg j = (readings s) j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have h₁ : st.reg 1 = 1 := h 1 (by decide)
  have hreg : st.reg d = i := hi
  have val : addressOp .add (st.reg d) (st.reg 1) = i+1 := by rw [hreg,h₁]; rfl
  have safe : (Code.binary .add d d 1).fixedSafe w (readings pub) st := by
    change st.reg d + st.reg 1 < 2^w
    simpa only [hreg,h₁] using hfit
  apply ((Code.binary .add d d 1).runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  exact ⟨ready_update st h hd _ _, (Function.update_self ..).trans val,
    fun j hj => Function.update_of_ne hj .., rfl⟩

/-- Compute the pair address, write the terminal prefix, and advance the relay cursor. -/
def legTail : Code := .block [pairAddress 25 21 22 3 10, .store 25 20, .binary .add 22 22 1]

/-- The terminal pair store of one complete partner scan. -/
theorem legTail_image (s : Bank w) (m : Memory w) {u v sum : ℕ}
    (h : l.ready (.ofWords s m)) (alloc : l.Allocated w) (hu : u < l.teams) (hv : v < l.teams)
    (h21 : (readings s) 21 = u) (h22 : (readings s) 22 = v) (h20 : (readings s) 20 = sum) :
    BoundedRun pub macros legTail s m legTail.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v+1 ∧
        z.mem = Function.update (readings m) (pairIndex l.used l.teams u v) sum) := by
  let st := NatState.ofWords s m
  have h3 : st.reg 3 = l.teams := h 3 (by decide)
  have h10 : st.reg 10 = l.used := h 10 (by decide)
  have h1 : st.reg 1 = 1 := h 1 (by decide)
  have h₂₁ : st.reg 21 = u := h21
  have h₂₂ : st.reg 22 = v := h22
  have h₂₀ : st.reg 20 = sum := h20
  have hp := alloc.address (used_contains hu hv)
  change u*l.teams+v+l.used < 2^w at hp
  have hs : v+1 < 2^w := (show v+1 ≤ l.teams from hv).trans_lt alloc.teamsFit
  have safe : legTail.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [legTail, Code.block, pairAddress, Code.fixedSafe,
      Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
      h₂₁,h₂₂,h3,h10,h1]
    omega
  apply (legTail.runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  constructor
  · intro j hj
    have h₂₅ : j ≠ 25 := fun he => by subst j; norm_num at hj
    have h₂₂' : j ≠ 22 := fun he => by subst j; norm_num at hj
    simpa (config := {decide := true}) only [legTail, Code.block, pairAddress, Code.fixedEval, Code.evalNat,
      Function.update_of_ne h₂₅, Function.update_of_ne h₂₂'] using h j hj
  · change (legTail.fixedEval (readings pub) st).reg 21 = _ ∧
      (legTail.fixedEval (readings pub) st).reg 22 = _ ∧ (legTail.fixedEval (readings pub) st).mem = _
    simp (config := {decide := true}) [legTail, Code.block, pairAddress, pairIndex, Code.fixedEval,
      Code.evalNat, addressOp, h₂₁,h₂₂,h₂₀,h3,h10,h1,st]
    rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISARelayLoops.lean
section

/-! # The triangular enumeration of the physical relay program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

/-- Registers and memory retained between adjacent endpoint pairs. -/
def RelayState (l : TableLayout) (mem : ℕ → ℕ) (relay u : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.mem = mem ∧ z.reg 21 = u ∧ z.reg 22 = relay

/-- The positive natural length used for each local quotient loop is computed
by the fixed scheduler code on the caller's own public width table. -/
def RelayLengthRuns {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (l : TableLayout)
    (mem : ℕ → ℕ) (relay : ℕ) (len : ℕ → ℕ → ℕ) : Prop :=
  ∀ u < l.teams, ∀ y < l.teams, ∀ s m, RelayState l mem relay u (.ofWords s m) → readings s 23 = y →
    BoundedRun pub macros scheduledLengthWord s m scheduledLengthWord.slots
      (fun z => RelayState l mem relay u z ∧ z.reg 23 = y ∧ z.reg 28 = len u y)

/-- Cost of one iteration at a pair of endpoints. -/
def relayPairCost (n : ℕ) : ℕ := scheduledLengthWord.slots + (n * (relayBody.slots+1) + 2) + 1

/-- Cost of processing all upper-triangular pairs with the same first endpoint. -/
def relayRowCost (R : ℕ) (len : ℕ → ℕ → ℕ) (u : ℕ) : ℕ :=
  1 + ((∑ y ∈ Ico (u+1) R, (relayPairCost (len u y) + 1)) + 1) + 1

/-- Physical trace allowance including setup, both endpoint counters, all loop
guards and the actual quotient comparisons. -/
def relayCheckCost (R : ℕ) (len : ℕ → ℕ → ℕ) : ℕ :=
  tableSetup.slots + 4 + 1 + ((∑ u ∈ Ico 0 R, (relayRowCost R len u + 1)) + 1)

/-- Occupied physical leg words of every unordered pair agree at this relay. -/
def RelayChecks (R : ℕ) (len : ℕ → ℕ → ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ u < R, ∀ y, u < y → y < R → ∀ q < len u y, RelayWordAgrees pub mem u v y q

/-- Space for the two addresses actually accessed at each occupied quotient. -/
def RelayRooms (w R : ℕ) (len : ℕ → ℕ → ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ u < R, ∀ y, u < y → y < R → ∀ q < len u y,
    LegRoom w pub mem u v y q ∧ LegRoom w pub mem y v u q

private def pairCheck : Code := .block [scheduledLengthWord,compareRelayPositions,.binary .add 23 23 1]
private def rowCheck : Code := .block [.binary .add 23 21 1,.whileLt 23 3 pairCheck,.binary .add 21 21 1]

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    {l : TableLayout} (al : l.Allocated w) {mem : ℕ → ℕ} {v : ℕ} {len : ℕ → ℕ → ℕ}
    (lengths : RelayLengthRuns pub macros l mem v len) (room : RelayRooms w l.teams len (readings pub) mem v)

include al lengths room

private theorem pair_test {u y : ℕ} (hu : u < l.teams) (hy : y < l.teams) (huy : u < y)
    (s : Bank w) (m : Memory w) (h : RelayState l mem v u (.ofWords s m)) (cur : readings s 23 = y) :
    TestRun pub macros pairCheck s m (relayPairCost (len u y))
      (∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (fun z => RelayState l mem v u z ∧ z.reg 23 = y+1) := by
  let Q z := RelayState l mem v u z ∧ z.reg 23 = y ∧ z.reg 28 = len u y
  have first := (lengths u hu y hy s m h cur).asTest (by decide)
  have next (t : Bank w) (mt : Memory w) (hs : Q (.ofWords t mt)) := by
    have r21 : (t 21).val = u := hs.1.2.2.1
    have r22 : (t 22).val = v := hs.1.2.2.2
    have r23 : (t 23).val = y := hs.2.1
    have r28 : (t 28).val = len u y := hs.2.2
    have mm : readings mt = mem := hs.1.2.1
    have fit : ∀ q < (t 28).val,
        LegRoom w (readings pub) (readings mt) (t 21).val (t 22).val (t 23).val q ∧
        LegRoom w (readings pub) (readings mt) (t 23).val (t 22).val (t 21).val q := by
      rw [r21,r22,r23,r28,mm]; exact room u hu y huy hy
    have test := compareRelayPositions_test pub macros t mt (hs.1.1 0 (by decide))
      (hs.1.1 1 (by decide)) (hs.1.1 2 (by decide)) fit
    refine test.mono (cost' := len u y * (relayBody.slots+1)+2)
      (ok' := ∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (Q := fun z => RelayState l mem v u z ∧ z.reg 23 = y) (by rw [r28]) (by rw [r28,r21,r22,r23,mm]) ?_
    intro z hz
    have unchanged (i : Reg) (hi : i.val ≤ 12) : z.reg i = readings t i := by
      apply hz.keep i (by omega) <;> rintro rfl <;> norm_num at hi
    exact ⟨⟨fun i hi => (unchanged i hi).trans (hs.1.1 i hi), hz.memory.trans mm,
      (hz.keep 21 (by decide) (by decide) (by decide) (by decide)).trans r21,
      (hz.keep 22 (by decide) (by decide) (by decide) (by decide)).trans r22⟩,
      (hz.keep 23 (by decide) (by decide) (by decide) (by decide)).trans r23⟩
  have inc (t : Bank w) (mt : Memory w) (hs : RelayState l mem v u (.ofWords t mt) ∧ readings t 23 = y) := by
    have step := (advance_cursor pub macros 23 (by decide) t mt y hs.1.1 hs.2 (Nat.lt_of_le_of_lt hy al.teamsFit)).asTest rfl
    refine step.mono (Q := fun z => RelayState l mem v u z ∧ z.reg 23 = y+1) le_rfl Iff.rfl ?_
    rintro z ⟨ready,cur,kept,hm⟩
    exact ⟨⟨ready,hm.trans hs.1.2.1,(kept 21 (by decide)).trans hs.1.2.2.1,
      (kept 22 (by decide)).trans hs.1.2.2.2⟩,cur⟩
  apply (first.seq fun t mt hp => (next t mt hp).seq inc).mono
  · simp [relayPairCost, Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

private theorem row_test {u : ℕ} (hu : u < l.teams) (s : Bank w) (m : Memory w)
    (h : RelayState l mem v u (.ofWords s m)) :
    TestRun pub macros rowCheck s m (relayRowCost l.teams len u)
      (∀ y, u < y → y < l.teams → ∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (RelayState l mem v (u+1)) := by
  let I (i : ℕ) (z : NatState) := (RelayState l mem v u z ∧ z.reg 23 = i) ∧ u < i
  let a := Code.binary .add 23 21 1
  have r21 : readings s 21 = u := h.2.2.1
  have r1 : readings s 1 = 1 := h.1 1 (by decide)
  have safe : a.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change readings s 21 + readings s 1 < 2^w
    rw [r21,r1]; exact Nat.lt_of_le_of_lt hu al.teamsFit
  obtain ⟨es,t,run,cap,vals⟩ := a.runReadOnly pub macros m s safe
  have first : BoundedRun pub macros a s m 1 (I (u+1)) := by
    have out := congrFun vals
    have keep (j : Reg) (hj : j ≠ 23) : readings t j = readings s j := by
      simpa [a,Code.evalNat,hj] using out j
    refine ⟨es,t,m,run,cap,⟨⟨⟨fun j hj => (keep j (by rintro rfl; norm_num at hj)).trans (h.1 j hj),
      h.2.1,(keep 21 (by decide)).trans r21,(keep 22 (by decide)).trans h.2.2.2⟩,?_⟩,Nat.lt_succ_self _⟩⟩
    change readings t 23 = u+1
    simpa [a,Code.evalNat,addressOp,r21,r1] using out 23
  have loop (z : Bank w) (mz : Memory w) (init : I (u+1) (.ofWords z mz)) :=
    test_counted_loop 23 3 pairCheck l.teams (fun j => relayPairCost (len u j))
      (fun j => ∀ q < len u j, RelayWordAgrees (readings pub) mem u v j q) I
      (fun _ _ hz => ⟨hz.1.2,hz.1.1.1 3 (by decide)⟩)
      (fun i hi z mz hz => (pair_test pub macros al lengths room hu hi hz.2 z mz hz.1.1 hz.1.2).mono le_rfl Iff.rfl
        (fun _ h => ⟨h,Nat.lt_succ_of_lt hz.2⟩))
      (u+1) hu z mz init
  have inc (z : Bank w) (mz : Memory w) (hz : I l.teams (.ofWords z mz)) := by
    have step := (advance_cursor pub macros 21 (by decide) z mz u hz.1.1.1 hz.1.1.2.2.1
      (Nat.lt_of_le_of_lt hu al.teamsFit)).asTest rfl
    refine step.mono (Q := RelayState l mem v (u+1)) le_rfl Iff.rfl ?_
    rintro t ⟨ready,cur,kept,hm⟩
    exact ⟨ready,hm.trans hz.1.1.2.1,cur,(kept 22 (by decide)).trans hz.1.1.2.2.2⟩
  apply ((first.asTest rfl).seq fun z mz hz => (loop z mz hz).seq inc).mono
  · simp [relayRowCost, Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

omit lengths room in
private theorem actualLengths (row : ℕ → TableRow) (fit : l.RowsFit w row) (hv : v < l.teams)
    (widths : ∀ i < l.teams^2, mem (l.widths+i) = l.pairWidth row l.count i) :
    RelayLengthRuns pub macros l mem v (fun u y => l.partnerLength row u v y) := by
  intro u hu y hy s m h cur
  have hm : readings m = mem := h.2.1
  obtain ⟨es,t,r,cap,ready,val,kept⟩ := scheduledLengthWord_run l row pub macros s m al fit h.1
    hu hv hy h.2.2.1 h.2.2.2 cur (by rwa [hm])
  exact ⟨es,t,m,r,cap,⟨ready,hm,(kept 21 (by decide)).trans h.2.2.1,
    (kept 22 (by decide)).trans h.2.2.2⟩,(kept 23 (by decide)).trans cur,val⟩

omit lengths room in
/-- The whole native relay test accepts exactly the physical comparisons for
all upper-triangular pairs. Its actual word-sized inner length is computed
from the real width array, before inspecting the two legs. -/
theorem checkRelays_test (row : ℕ → TableRow) (s : Bank w) (m : Memory w)
    (fit : l.RowsFit w row) (base : (pub 0).val = l.frame) (fields : l.frameFields (readings m))
    (localTeam : frameField (readings pub) (readings m) 0 = v) (hv : v < l.teams)
    (widths : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i)
    (space : RelayRooms w l.teams (fun u y => l.partnerLength row u v y) (readings pub) (readings m) v) :
    let len := fun u y => l.partnerLength row u v y
    TestRun pub macros checkRelays s m (relayCheckCost l.teams len)
      (RelayChecks l.teams len (readings pub) (readings m) v) (RelayState l (readings m) v l.teams) := by
  let len := fun u y => l.partnerLength row u v y
  have length := actualLengths pub macros al row fit hv widths
  let I := RelayState l (readings m) v
  have setup := (run_tableSetup pub macros s m l al base fields).asTest (by decide)
  have frame (t : Bank w) (mt : Memory w) (hp : l.ready (.ofWords t mt) ∧ readings mt = readings m) :
      BoundedRun pub macros (readFrame 22 62 63 0) t mt 4
        (fun z => l.ready z ∧ z.mem = readings m ∧ z.reg 22 = v) := by
    have hs : (readFrame 22 62 63 0).safeReadOnly w (readings pub) (readings mt) (readings t) := by
      have hb := (pub 0).isLt
      simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
        addressOpFits,readings,hb]
    obtain ⟨es,z,r,cap,out⟩ := (readFrame 22 62 63 0).runReadOnly pub macros mt t hs
    refine ⟨es,z,mt,r,cap,fun j hj => (congrFun out j).trans
      (((readFrame 22 62 63 0).evalNat_protected _ _ _ (lo := 13) (by decide) j (by omega)).trans
        (hp.1 j hj)),hp.2,?_⟩
    change readings z 22 = v
    rw [out,readFrameFixed,Function.update_self,hp.2]
    exact localTeam
  have init (t : Bank w) (mt : Memory w)
      (hp : l.ready (.ofWords t mt) ∧ readings mt = readings m ∧ readings t 22 = v) :
      BoundedRun pub macros (.copy 21 0) t mt 1 (I 0) := by
    apply (reset_cursor pub macros 21 (by decide) t mt hp.1).mono le_rfl
    rintro z ⟨ready,cur,kept,mm⟩
    exact ⟨ready,mm.trans hp.2.1,cur,(kept 22 (by decide)).trans hp.2.2⟩
  have loop (t : Bank w) (mt : Memory w) (hp : I 0 (.ofWords t mt)) :=
    test_counted_loop 21 3 rowCheck l.teams (relayRowCost l.teams len)
      (fun u => ∀ y, u < y → y < l.teams → ∀ q < len u y, RelayWordAgrees (readings pub) (readings m) u v y q)
      I (fun _ _ hz => ⟨hz.2.2.1,hz.1 3 (by decide)⟩)
      (fun i hi t mt hz => row_test pub macros al length space hi t mt hz)
      0 (Nat.zero_le _) t mt hp
  apply (setup.seq fun t mt hz => ((frame t mt hz).asTest (by decide)).seq fun z mz hz' =>
    ((init z mz hz').asTest rfl).seq loop).mono
  · simp [relayCheckCost,Nat.add_assoc,len]
    omega
  · simp [RelayChecks,len]
  · exact fun _ hp => hp

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAOffsetLoops.lean
section

/-! # Iterating the partner-prefix calculation over all three team coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The single-partner instruction fragment returns the next prefix and cursor and
writes precisely the prefix at the current triple address. -/
def PartnerKernel {w : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) : Prop :=
  ∀ (u v j : ℕ), u < l.teams → v < l.teams → j < l.teams → ∀ (s : Bank w) (m : Memory w),
    l.ready (.ofWords s m) → (∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) →
    readings s 21 = u → readings s 22 = v → readings s 23 = j →
    readings s 20 = l.legPrefix row u v j →
    BoundedRun pub macros tabulatePartner s m tabulatePartner.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j+1 ∧
        z.reg 20 = l.legPrefix row u v (j+1) ∧
        z.mem = Function.update (readings m) (tripleIndex l.offsets l.teams u v j) (l.legPrefix row u v j))

variable {w : ℕ} {l : TableLayout} {row : ℕ → TableRow} {old : ℕ → ℕ}
  {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private def Inner (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u v j : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j ∧ z.reg 20 = l.legPrefix row u v j ∧
    OffsetMemory l row old z.mem ((u*l.teams+v)*l.teams+j) (u*l.teams+v)

private def Middle (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u v : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧
    OffsetMemory l row old z.mem ((u*l.teams+v)*l.teams) (u*l.teams+v)

private def Outer (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ OffsetMemory l row old z.mem (u*l.teams*l.teams) (u*l.teams)

private theorem inner_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (s : Bank w) (m : Memory w) (h : Inner l row old u v 0 (.ofWords s m)) :
    BoundedRun pub macros (.whileLt 23 3 tabulatePartner) s m
      (l.teams*(tabulatePartner.slots+1)+1) (Inner l row old u v l.teams) := by
  have inc (j : ℕ) (hj : j < l.teams) (t : Bank w) (mt : Memory w)
      (inv : Inner l row old u v j (.ofWords t mt)) :
      BoundedRun pub macros tabulatePartner t mt tabulatePartner.slots (Inner l row old u v (j+1)) := by
    obtain ⟨hr,hr21,hr22,hr23,hr20,hm⟩ := inv
    have hw i hi := (hm.width ha hi).trans (hwidth i hi)
    apply (step u v j hu hv hj t mt hr hw hr21 hr22 hr23 hr20).mono le_rfl
    rintro z ⟨hready,h21,h22,h23,h20,hmem⟩
    refine ⟨hready,h21,h22,h23,h20,?_⟩
    rw [hmem]
    simpa only [NatState.ofWords, Nat.add_assoc] using hm.store_front hu hv hj ha
  exact run_counted_loop pub macros 23 3 _ l.teams tabulatePartner.slots (Inner l row old u v)
    (fun _ _ hi => ⟨hi.2.2.2.1, hi.1 3 (by decide)⟩) inc 0 (Nat.zero_le _) s m h

/-- Time allowance for processing one oriented pair of teams, including both loop resets. -/
def legCost (R : ℕ) := 1+(1+((R*(tabulatePartner.slots+1)+1)+legTail.slots))

private theorem leg_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (s : Bank w) (m : Memory w) (h : Middle l row old u v (.ofWords s m)) :
    BoundedRun pub macros tabulateLeg s m (legCost l.teams) (Middle l row old u (v+1)) := by
  obtain ⟨hr,h21,h22,hm⟩ := h
  apply (reset_cursor pub macros 20 (by decide) s m hr).seq
  rintro t mt ⟨hr',h20,p₁,m₁⟩
  apply (reset_cursor pub macros 23 (by decide) t mt hr').seq
  rintro t' mt' ⟨hr'',h23,p₂,m₂⟩
  have i21 := (p₂ 21 (by decide)).trans ((p₁ 21 (by decide)).trans h21)
  have i22 := (p₂ 22 (by decide)).trans ((p₁ 22 (by decide)).trans h22)
  have start : Inner l row old u v 0 (.ofWords t' mt') := by
    refine ⟨hr'',i21,i22,h23,?_,?_⟩
    · simpa [TableLayout.legPrefix] using (p₂ 20 (by decide)).trans h20
    · change OffsetMemory l row old (readings mt') _ _
      change readings mt' = readings mt at m₂
      change readings mt = readings m at m₁
      rw [Nat.add_zero, m₂, m₁]
      exact hm
  apply (inner_run ha hwidth step hu hv t' mt' start).seq
  rintro t₁ m₃ ⟨hr₁,h₂₁,h₂₂,_,h₂₀,hm₁⟩
  apply (legTail_image pub macros t₁ m₃ hr₁ ha hu hv h₂₁ h₂₂ h₂₀).mono le_rfl
  rintro z ⟨hrz,rz21,rz22,mz⟩
  refine ⟨hrz,rz21,rz22,?_⟩
  rw [mz, ← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
  exact hm₁.store_total hu hv ha

private def oneEndpoint : Code := .block [.copy 22 0, .whileLt 22 3 tabulateLeg, .binary .add 21 21 1]

/-- Tick allowance for completing all relays of one endpoint. -/
def endpointCost (R : ℕ) := 1+((R*(legCost R+1)+1)+1)

private theorem endpoint_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u : ℕ} (hu : u < l.teams)
    (s : Bank w) (m : Memory w) (h : Outer l row old u (.ofWords s m)) :
    BoundedRun pub macros oneEndpoint s m (endpointCost l.teams) (Outer l row old (u+1)) := by
  obtain ⟨hr,h21,hm⟩ := h
  apply (reset_cursor pub macros 22 (by decide) s m hr).seq
  rintro t mt ⟨hr',h22,p₁,m₁⟩
  have start : Middle l row old u 0 (.ofWords t mt) := by
    refine ⟨hr', (p₁ 21 (by decide)).trans h21, h22, ?_⟩
    change OffsetMemory l row old (readings mt) _ _
    change readings mt = readings m at m₁
    rw [m₁]
    simpa only [Nat.add_zero,NatState.ofWords] using hm
  have loop := run_counted_loop pub macros 22 3 tabulateLeg l.teams (legCost l.teams)
    (Middle l row old u) (fun _ _ z => ⟨z.2.2.1,z.1 3 (by decide)⟩)
    (fun _ hv _ _ z => leg_run ha hwidth step hu hv _ _ z) 0 (Nat.zero_le _) t mt start
  apply loop.seq
  rintro t' mt' ⟨hr'',h₂₁,_,hm'⟩
  apply (advance_cursor pub macros 21 (by decide) t' mt' u hr'' h₂₁
    (lt_of_le_of_lt (show u+1 ≤ l.teams from hu) ha.teamsFit)).mono le_rfl
  rintro z ⟨hrz,rz,_,mz⟩
  refine ⟨hrz,rz,?_⟩
  rw [mz,Nat.add_mul,Nat.one_mul]
  exact hm'

/-- End-to-end native iteration of the certified one-partner instruction block,
with both output tables complete and all other words preserved. -/
theorem offsetPass_of_partnerKernel (s : Bank w) (m : Memory w) (ha : l.Allocated w)
    (hready : l.ready (.ofWords s m))
    (hwidth : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) :
    BoundedRun pub macros offsetPass s m (128*(l.teams+1)^3) (fun z =>
      l.ready z ∧ (∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
        z.mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j) ∧
      (∀ u < l.teams, ∀ v < l.teams,
        z.mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams) ∧
      ∀ i, ¬l.contains .offsets i → ¬l.contains .used i → z.mem i = readings m i) := by
  let old := readings m
  have r := (reset_cursor pub macros 21 (by decide) s m hready).seq (Q := Outer l row old l.teams)
    (b := Code.whileLt 21 3 oneEndpoint) (t := l.teams*(endpointCost l.teams+1)+1) (by
      rintro t mt ⟨hr,h21,_,hm⟩
      have start : Outer l row old 0 (.ofWords t mt) := by
        refine ⟨hr,h21,?_⟩
        change OffsetMemory l row old (readings mt) _ _
        change readings mt = readings m at hm
        simpa [hm,old] using (OffsetMemory.empty (l := l) (row := row) (old := readings m))
      exact run_counted_loop pub macros 21 3 oneEndpoint l.teams (endpointCost l.teams)
        (Outer l row old) (fun _ _ z => ⟨z.2.1,z.1 3 (by decide)⟩)
        (fun _ hu _ _ z => endpoint_run ha hwidth step hu _ _ z) 0 (Nat.zero_le _) t mt start)
  apply r.mono
  · have hp : tabulatePartner.slots ≤ 100 := by decide
    have ht : legTail.slots ≤ 10 := by decide
    dsimp only [endpointCost,legCost]
    nlinarith only [Nat.mul_le_mul_left (l.teams^3) hp, Nat.mul_le_mul_left (l.teams^2) ht]
  · rintro z ⟨hr,_,hm⟩
    refine ⟨hr,fun u hu v hv j hj => hm.front u hu v hv j hj ?_,
      fun u hu v hv => hm.total u hu v hv ?_,hm.other⟩
    · simpa [pow_succ] using tripleKey_bound hu hv hj
    · simpa [pow_two] using pairKey_bound hu hv

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAOffsetPass.lean
section

/-! # Certified native construction of the complete partner-offset table

The body computes the row-major address, stores the current prefix, executes
the scheduled-length quotient, checks the next prefix, and advances the cursor.
The three counted loops then construct the two output tables in cubic time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {l : TableLayout} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

private theorem triple_calc (s : Bank w) (m : Memory w) (h : l.ready (.ofWords s m))
    (al : l.Allocated w) {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : readings s 21 = u) (h22 : readings s 22 = v) (h23 : readings s 23 = j) :
    BoundedRun pub macros (tripleAddress 24 21 22 23 3 9) s m (tripleAddress 24 21 22 23 3 9).slots
      (fun z => z.reg 24 = tripleIndex l.offsets l.teams u v j ∧
        (∀ i : Reg, i.val < 24 → z.reg i = readings s i) ∧ z.mem = readings m) := by
  let c := tripleAddress 24 21 22 23 3 9
  have h3 : readings s 3 = l.teams := h 3 (by decide)
  have h9 : readings s 9 = l.offsets := h 9 (by decide)
  have hbound := al.address (offset_contains hu hv hj)
  change (u*l.teams+v)*l.teams+j+l.offsets < 2^w at hbound
  have hsquare : u*l.teams+v < 2^w := (pairKey_bound hu hv).trans al.square
  have safe : c.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [c, tripleAddress, Code.block, Code.evalNat, Code.safeReadOnly,
      addressOpFits, addressOp, h3,h9,h21,h22,h23]
    omega
  obtain ⟨es,t,r,ht,he⟩ := c.runReadOnly pub macros m s safe
  refine ⟨es,t,m,r,ht,?_,fun i hi => (congrFun he i).trans (c.evalNat_protected _ _ _
    (lo := 24) (by decide) i hi),rfl⟩
  change readings t 24 = _
  rw [he]
  simp (config := {decide := true}) [c,tripleAddress,tripleIndex,Code.block,Code.evalNat,addressOp,
    h3,h9,h21,h22,h23]

private def partnerTail : Code := .block [
  .binary .add 29 20 28, .ifLt 29 20 .reject .nop, .copy 20 29, .binary .add 23 23 1]

private theorem partnerTail_run (s : Bank w) (m : Memory w) (h : l.ready (.ofWords s m))
    {u v j pre len : ℕ} (hj : j < l.teams) (al : l.Allocated w)
    (h20 : readings s 20 = pre) (h21 : readings s 21 = u) (h22 : readings s 22 = v)
    (h23 : readings s 23 = j) (h28 : readings s 28 = len) (hfits : pre+len < 2^w) :
    BoundedRun pub macros partnerTail s m partnerTail.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j+1 ∧ z.reg 20 = pre+len ∧
        z.mem = readings m) := by
  have h1 : readings s 1 = 1 := h 1 (by decide)
  have hfitj := lt_of_le_of_lt (show j+1 ≤ l.teams from hj) al.teamsFit
  have safe : partnerTail.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [partnerTail,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,h20,h23,h28,h1,hfits,hfitj]
  obtain ⟨es,t,r,ht,he⟩ := partnerTail.runReadOnly pub macros m s safe
  refine ⟨es,t,m,r,ht,?_,?_,?_,?_,?_,rfl⟩
  · intro i hi
    exact (congrFun he i).trans ((partnerTail.evalNat_protected _ _ _
      (lo := 13) (by decide) i (by omega)).trans (h i hi))
  all_goals change readings t _ = _
  all_goals rw [he]
  all_goals simp (config := {decide := true}) [partnerTail,Code.block,Code.evalNat,addressOp,
    h20,h21,h22,h23,h28,h1]

/-- The exact native triple-address store and prefix update for one partner. -/
theorem tabulatePartner_kernel (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row) :
    PartnerKernel l row pub macros := by
  intro u v j hu hv hj s m h hw h21 h22 h23 h20
  let off := tripleIndex l.offsets l.teams u v j
  let pre := l.legPrefix row u v j
  let len := l.partnerLength row u v j
  have hn : l.legPrefix row u v (j+1) = pre+len := Finset.sum_range_succ ..
  have hfit : pre+len < 2^w := by
    rw [← hn]
    exact ((l.legPrefix_mono row u v hj).trans (l.legPrefix_le_sum row hu v)).trans_lt fit.widths
  apply (triple_calc pub macros s m h al hu hv hj h21 h22 h23).seq
  rintro t mt ⟨haddr,hkeep,hm⟩
  change readings t 24 = off at haddr
  change readings mt = readings m at hm
  have hr : l.ready (.ofWords t mt) := fun i hi => (hkeep i (by omega)).trans (h i hi)
  have t21 := (hkeep 21 (by decide)).trans h21
  have t22 := (hkeep 22 (by decide)).trans h22
  have t23 := (hkeep 23 (by decide)).trans h23
  have t20 := (hkeep 20 (by decide)).trans h20
  change readings t 20 = pre at t20
  apply ((Code.store 24 20).runFixed pub macros t mt trivial).seq
  intro t' mt' he
  have bank : readings t' = readings t := congrArg NatState.reg he
  have mem : readings mt' = Function.update (readings m) off pre := by
    have hmem := congrArg NatState.mem he
    change readings mt' = Function.update (readings mt) (readings t 24) (readings t 20) at hmem
    exact hmem.trans (by rw [hm,haddr,t20])
  have hw' (i : ℕ) (hi : i < l.teams^2) : readings mt' (l.widths+i) = l.pairWidth row l.count i := by
    have hne : l.widths+i ≠ off := fun eq => al.separate .offsets .widths off (by decide)
      (offset_contains hu hv hj) (eq ▸ l.contains_offset (a := .widths) hi)
    rw [mem, Function.update_of_ne hne, hw i hi]
  have hr' : l.ready (.ofWords t' mt') := fun i hi => (congrFun bank i).trans (hr i hi)
  obtain ⟨es,t'',r,cost,hr'',hlen,keep⟩ := scheduledLengthWord_run l row pub macros t' mt'
    al fit hr' hu hv hj ((congrFun bank 21).trans t21) ((congrFun bank 22).trans t22)
    ((congrFun bank 23).trans t23) hw'
  obtain ⟨fs,z,mz,tail,tc,hrz,rz21,rz22,rz23,rz20,mz'⟩ :=
    partnerTail_run pub macros t'' mt' hr'' hj al
      ((keep 20 (by decide)).trans ((congrFun bank 20).trans t20))
      ((keep 21 (by decide)).trans ((congrFun bank 21).trans t21))
      ((keep 22 (by decide)).trans ((congrFun bank 22).trans t22))
      ((keep 23 (by decide)).trans ((congrFun bank 23).trans t23)) hlen hfit
  refine ⟨_,z,mz,r.seq tail,?_,hrz,rz21,rz22,rz23,rz20.trans hn.symm,mz'.trans mem⟩
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost tc)

/-- The native offset pass computes all partner prefixes and oriented totals in
at most `128*(teams+1)^3` ticks, preserving every address outside the two arrays. -/
theorem offsetPass_image (l : TableLayout) (row : ℕ → TableRow) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (fit : l.RowsFit w row) (hr : l.ready (.ofWords s m))
    (hw : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) :
    BoundedRun pub macros offsetPass s m (128*(l.teams+1)^3) (fun z =>
      l.ready z ∧ (∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
        z.mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j) ∧
      (∀ u < l.teams, ∀ v < l.teams,
        z.mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams) ∧
      ∀ i, ¬l.contains .offsets i → ¬l.contains .used i → z.mem i = readings m i) :=
  offsetPass_of_partnerKernel s m al hr hw (tabulatePartner_kernel pub macros row al fit)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATableAddressImage.lean
section

/-! # The scheduler's word image gives the abstract routing address tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- The unordered pair-width array as the matrix required by the round-robin layout. -/
def TableLayout.widthMatrix (l : TableLayout) (row : ℕ → TableRow) (u v : Fin l.teams) : ℕ :=
  l.pairWidth row l.count (u.val*l.teams+v.val)

/-- The word-level partner length equals the public schedule's list length. -/
theorem TableLayout.partnerLength_eq (l : TableLayout) (row : ℕ → TableRow) (u v j : Fin l.teams) :
    l.partnerLength row u v j = Routing.scheduledLength u j v (Routing.demand (l.widthMatrix row) u j) := by
  simp only [TableLayout.partnerLength, u.isLt, v.isLt, j.isLt, and_self, dite_true]
  by_cases h : u = j
  · subst j
    simp [Routing.scheduledLength]
  · rw [Routing.demand, ite_eq_right h]
    rfl

/-- Every word of the cubic prefix array equals its corresponding abstract base offset. -/
theorem TableLayout.legPrefix_eq_baseOffset (l : TableLayout) (row : ℕ → TableRow) (u v j : Fin l.teams) :
    l.legPrefix row u v j = Routing.baseOffset (l.widthMatrix row) u v j := by
  rw [TableLayout.legPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => l.partnerLength_eq row u v (Fin.castLE j.isLt.le i)

/-- The square array of used lengths agrees with the oriented load computed from actual
cyclic relay assignment. -/
theorem TableLayout.legPrefix_eq_legLoad (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (u v : Fin l.teams) : l.legPrefix row u v l.teams = Routing.legLoad hR (l.widthMatrix row) u v := by
  rw [TableLayout.legPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => (l.partnerLength_eq row u v j).trans (Routing.scheduledLength_eq ..)

/-- The four constructed arrays and the complement of their allocated workspace. -/
structure TableLayout.Image (l : TableLayout) (row : ℕ → TableRow) (before after : ℕ → ℕ) : Prop where
  /-- The square width table includes the unused lower triangle. -/
  widths : ∀ k < l.teams^2, after (l.widths+k) = l.pairWidth row l.count k
  /-- Record ordinals agree with the prefix before that record. -/
  ordinals : ∀ i < l.count, after (l.ordinals+i) = l.ordinal row i
  /-- Every oriented partner prefix is present. -/
  offsets : ∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
    after (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j
  /-- All oriented totals are present. -/
  totals : ∀ u < l.teams, ∀ v < l.teams,
    after (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams
  /-- No memory outside the four output arrays was written. -/
  outside : ∀ x, ¬ l.contains .widths x → ¬ l.contains .ordinals x →
    ¬ l.contains .offsets x → ¬ l.contains .used x → after x = before x

/-- The constructed physical arrays satisfy the frame-addressed `AddressTables`
predicate consumed by the endpoint and relay code. -/
theorem TableLayout.Image.addressTables {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before after : ℕ → ℕ} (image : l.Image row before after) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before) :
    AddressTables al.teamCount (l.widthMatrix row) pub after := by
  have frame (i : ℕ) (hi : i < 21) : frameField pub after i = before (l.frame+i) := by
    rw [frameField, hf]
    have inside := l.contains_offset (a := .frame) hi
    exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
      (al.separate .frame .ordinals _ (by decide) inside)
      (al.separate .frame .offsets _ (by decide) inside)
      (al.separate .frame .used _ (by decide) inside)
  obtain ⟨ht,_,_,_,ho,hu,_⟩ := loaded
  refine ⟨(frame 1 (by decide)).trans ht, fun u v j => ?_, fun u v => ?_⟩
  · rw [frame 17 (by decide), ho, image.offsets _ u.isLt _ v.isLt _ j.isLt]
    exact l.legPrefix_eq_baseOffset row u v j
  · rw [frame 18 (by decide), hu, image.totals _ u.isLt _ v.isLt]
    exact l.legPrefix_eq_legLoad row al.teamCount u v

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISARelayModel.lean
section

/-!
# Typed meaning and cost of the physical relay checks

The scheduled word loops only visit the increasing half of the endpoint-pair
matrix. They check both copies of every typed hop routed through this team.
The number of occupied iterations is bounded by the exterior demand budget
plus the incomplete rounds for all endpoint pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Either orientation of a pair checks the same Boolean agreement. -/
theorem RelayWordAgrees.swap {pub : Arg → ℕ} {mem : ℕ → ℕ} {u v y q : ℕ}
    (h : RelayWordAgrees pub mem u v y q) : RelayWordAgrees pub mem y v u q :=
  ⟨h.1.symm,h.1 ▸ h.2⟩

/-- The scheduler's increasing endpoint traversal checks exactly the two physical
legs for each hop of the unordered demand list. -/
theorem relayChecks_iff_hops (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (pub : Arg → ℕ) (mem : ℕ → ℕ) :
    RelayChecks l.teams (fun u j ↦ l.partnerLength row u v j) pub mem v ↔
      ∀ (u : Fin l.teams) (p : Routing.Hop hR (l.widthMatrix row) u v),
        RelayWordAgrees pub mem u v p.1 (p.2.val / (l.teams-2)) := by
  constructor
  · intro checks u p
    have ordered (x : Fin l.teams) (h : Routing.Hop hR (l.widthMatrix row) x v)
        (hx : x < h.1) : RelayWordAgrees pub mem x v h.1 (h.2.val / (l.teams-2)) := by
      apply checks x x.isLt h.1 hx h.1.isLt
      change h.2.val / (l.teams-2) < l.partnerLength row x v h.1
      rw [l.partnerLength_eq row x v h.1, ← Routing.ordinalEquiv_val hR x h.1 v _ h.2]
      exact (Routing.ordinalEquiv hR x h.1 v _ h.2).isLt
    rcases lt_trichotomy u p.1 with hl | he | hg
    · exact ordered u p hl
    · have hp := p.2.property
      simp only [Routing.pairBits, dite_eq_right (not_ne_iff.mpr he), notMem_empty] at hp
    · exact (ordered p.1 (Routing.otherHop hR (l.widthMatrix row) p) hg).swap
  · intro checks x hx y hxy hy q hq
    let u : Fin l.teams := ⟨x,hx⟩
    let j : Fin l.teams := ⟨y,hy⟩
    let e := Routing.ordinalEquiv hR u j v (Routing.demand (l.widthMatrix row) u j)
    let k : Fin (Routing.scheduledLength u j v (Routing.demand (l.widthMatrix row) u j)) :=
      ⟨q,(l.partnerLength_eq row u v j) ▸ hq⟩
    let p := e.symm k
    have eq := Routing.ordinalEquiv_val hR u j v _ p
    change (e (e.symm k)).val = p.val / (l.teams-2) at eq
    rw [e.apply_symm_apply] at eq
    change q = p.val / (l.teams-2) at eq
    rw [eq]
    exact checks u ⟨j,p⟩

/-- At a fixed relay the total number of occupied inner iterations is at most
the exterior budget plus one incomplete round per endpoint pair. -/
theorem relayIterations_le (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (X : ℕ)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ X / 64) :
    ∑ u ∈ Ico 0 l.teams, ∑ j ∈ Ico (u+1) l.teams, l.partnerLength row u v j ≤ X+l.teams^2 := by
  have one (u : Fin l.teams) :
      ∑ j ∈ Ico (u.val+1) l.teams, l.partnerLength row u v j ≤ X/(64*(l.teams-2))+l.teams := by
    calc
      _ ≤ ∑ j ∈ range l.teams, l.partnerLength row u v j := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2
        · exact fun _ _ _ ↦ Nat.zero_le _
      _ = Routing.legLoad hR (l.widthMatrix row) u v := l.legPrefix_eq_legLoad row hR u v
      _ ≤ X/(64*(l.teams-2))+l.teams := by
        rw [← Nat.div_div_eq_div_mul]
        exact (Routing.legLoad_le hR _ u v).trans (Nat.add_le_add_right
          (Nat.div_le_div_right (budget u)) _)
  have denom : l.teams ≤ 64*(l.teams-2) := by omega
  have prod : l.teams * (X/(64*(l.teams-2))) ≤ X :=
    (Nat.mul_le_mul_right _ denom).trans (Nat.mul_div_le X _)
  calc
    _ = ∑ u : Fin l.teams, ∑ j ∈ Ico (u.val+1) l.teams, l.partnerLength row u v j := by
      rw [Nat.Ico_zero_eq_range]
      exact (Fin.sum_univ_eq_sum_range (fun u ↦ ∑ j ∈ Ico (u+1) l.teams, l.partnerLength row u v j) _).symm
    _ ≤ ∑ _u : Fin l.teams, (X/(64*(l.teams-2))+l.teams) := sum_le_sum fun u _ ↦ one u
    _ = l.teams * (X/(64*(l.teams-2))) + l.teams^2 := by simp [Nat.mul_add,pow_two]
    _ ≤ X+l.teams^2 := Nat.add_le_add_right prod _

/-- A single team's physical relay scan uses O(X+R²) native ticks, including
all zero-length pair scans and all guard ticks. -/
theorem relayCheckCost_le (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (X : ℕ)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ X/64) :
    relayCheckCost l.teams (fun u j ↦ l.partnerLength row u v j) ≤
      tableSetup.slots+6+l.teams*4+l.teams^2*(scheduledLengthWord.slots+4)+
        (X+l.teams^2)*(relayBody.slots+1) := by
  let len := fun (u j : ℕ) ↦ l.partnerLength row u v j
  let K := scheduledLengthWord.slots+4
  let B := relayBody.slots+1
  have each (u : ℕ) :
      relayRowCost l.teams len u+1 ≤ 4 + l.teams*K +
        (∑ j ∈ Ico (u+1) l.teams, len u j)*B := by
    have eq (j : ℕ) : relayPairCost (len u j)+1 = K+len u j*B := by
      dsimp [relayPairCost,K,B]; omega
    simp only [relayRowCost,eq,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_id,←sum_mul]
    have bound := Nat.mul_le_mul_right K (Nat.sub_le l.teams (u+1))
    omega
  have bound := sum_le_sum (s := Ico 0 l.teams) (fun u _ ↦ each u)
  simp only [sum_add_distrib,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,Nat.cast_id,←sum_mul] at bound
  have prod := Nat.mul_le_mul_right B (relayIterations_le l row hR v X budget)
  unfold relayCheckCost
  change tableSetup.slots+4+1+((∑ u ∈ Ico 0 l.teams, (relayRowCost l.teams len u+1))+1) ≤
    tableSetup.slots+6+l.teams*4+l.teams^2*K+(X+l.teams^2)*B
  rw [pow_two, Nat.mul_assoc]
  change _ ≤ tableSetup.slots+6+l.teams*4+l.teams*(l.teams*K)+(X+l.teams*l.teams)*B
  rw [pow_two] at prod
  change (∑ u ∈ Ico 0 l.teams, ∑ j ∈ Ico (u+1) l.teams, len u j)*B ≤
    (X+l.teams*l.teams)*B at prod
  simp only [sum_add_distrib,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,Nat.cast_id,mul_one]
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATableOrdinalEquiv.lean
section

/-! # The physical ordinal table partitions each unordered demand list

Every bit of every nonlocal descriptor has exactly one position in its pair. Conversely,
every position below the stored pair width comes from one descriptor and one local bit.
Empty and co-located intervals contribute no positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- A bit of a nonlocal descriptor for the specified unordered team pair. -/
abbrev TableLayout.RecordBit (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :=
  {x : Fin l.count × ℕ // (row x.1).first ≠ (row x.1).second ∧
    l.pairKey (row x.1).first (row x.1).second = key ∧ x.2 < (row x.1).width}

private theorem covers_prefix (l : TableLayout) (row : ℕ → TableRow) (key n q : ℕ)
    (hq : q < l.pairWidth row n key) :
    ∃ i < n, (row i).first ≠ (row i).second ∧ l.pairKey (row i).first (row i).second = key ∧
      l.ordinal row i ≤ q ∧ q < l.ordinal row i+(row i).width := by
  induction n with
  | zero => simp [TableLayout.pairWidth] at hq
  | succ n ih =>
    by_cases hprev : q < l.pairWidth row n key
    · obtain ⟨i,hi,hr⟩ := ih hprev
      exact ⟨i, hi.trans (Nat.lt_succ_self _), hr⟩
    · have he : l.pairWidth row (n+1) key = l.pairWidth row n key +
          if (row n).first ≠ (row n).second ∧ l.pairKey (row n).first (row n).second = key then (row n).width else 0 :=
        Finset.sum_range_succ ..
      rw [he] at hq
      split at hq
      next h =>
        have ho : l.ordinal row n = l.pairWidth row n key := by simp [TableLayout.ordinal, h.1, h.2]
        exact ⟨n,Nat.lt_succ_self n,h.1,h.2,ho ▸ Nat.le_of_not_gt hprev,ho ▸ hq⟩
      next => omega

/-- Add the prefix before a descriptor to its local bit number. -/
def TableLayout.recordBitOrdinal (l : TableLayout) (row : ℕ → TableRow) (key : ℕ)
    (b : l.RecordBit row key) : Fin (l.pairWidth row l.count key) :=
  ⟨l.ordinal row b.val.1+b.val.2, (Nat.add_lt_add_left b.property.2.2 _).trans_le
    ((l.ordinal_add_width_le row b.val.1.isLt b.property.1).trans_eq
      (congrArg (l.pairWidth row l.count) b.property.2.1))⟩

/-- The half-open intervals from distinct records of the same unordered pair are disjoint. -/
theorem TableLayout.recordBitOrdinal_injective (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    Function.Injective (l.recordBitOrdinal row key) := by
  rintro ⟨⟨i,a⟩,hi⟩ ⟨⟨j,b⟩,hj⟩ eq
  have val := congrArg Fin.val eq
  change l.ordinal row i+a = l.ordinal row j+b at val
  have same : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have hsep := l.ordinal_order row h hi.1 hj.1 (hi.2.1.trans hj.2.1.symm)
      have ha : a < (row i).width := hi.2.2
      omega
    · exact h
    · have hsep := l.ordinal_order row h hj.1 hi.1 (hj.2.1.trans hi.2.1.symm)
      have hb : b < (row j).width := hj.2.2
      omega
  subst j
  exact Subtype.ext (Prod.ext rfl (Nat.add_left_cancel val))

/-- Every bit of a physically transmitted demand list belongs to an actual descriptor. -/
theorem TableLayout.recordBitOrdinal_surjective (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    Function.Surjective (l.recordBitOrdinal row key) := by
  intro q
  obtain ⟨i,hi,hne,hk,hle,hlt⟩ := covers_prefix l row key l.count q.val q.isLt
  refine ⟨⟨(⟨i,hi⟩,q.val-l.ordinal row i),hne,hk,by change q.val-l.ordinal row i < (row i).width; omega⟩,
    Fin.ext ?_⟩
  change l.ordinal row i + (q.val-l.ordinal row i) = q.val
  omega

/-- The exact bijection from nonlocal interval bits to the finite ordinal used for
round-robin relay assignment. Its forward map is the native prefix-plus-local-bit address. -/
noncomputable def TableLayout.recordBitsEquiv (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    l.RecordBit row key ≃ Fin (l.pairWidth row l.count key) :=
  Equiv.ofBijective (l.recordBitOrdinal row key) ⟨l.recordBitOrdinal_injective row key, l.recordBitOrdinal_surjective row key⟩

/-- In the final native table, reading a record's starting ordinal and adding its bit
offset gives the forward value of the descriptor bijection. -/
theorem TableLayout.Image.ordinal_read {l : TableLayout} {row : ℕ → TableRow} {before after : ℕ → ℕ}
    (image : l.Image row before after) (key : ℕ) (b : l.RecordBit row key) :
    after (l.ordinals+b.val.1)+b.val.2 = (l.recordBitsEquiv row key b).val :=
  congrArg (· + b.val.2) (image.ordinals _ b.val.1.isLt)

end RoutingISA

end BorderVNP
end Computability
end OAI

end
