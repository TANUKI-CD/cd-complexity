-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.BorderVNP.GeometryAdvicePrepareGather
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.RoutingISALoops
import OAI.Computability.BorderVNP.CubeFirstMinimum

-- OAI/Computability/BorderVNP/DiagonalTallyRAMCompare.lean
section

/-! # Native check of the team's claimed subtotal row

Each check reads the claimed broadcast word and the independently accumulated local
counter. It advances both pointers exactly once on equality and rejects on disagreement.
Neither the instruction table nor the number of registers depends on the array length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The current local word and the corresponding proposed broadcast word. -/
def readPair : Code := .block [.load 54 48, .load 55 50]

/-- Advance the local and broadcast cursors. Register 63 holds one. -/
def advancePair : Code := .block [.binary .add 48 48 63, .binary .add 50 50 63]

/-- One pair of word probes, followed by the equality guard. -/
def checkPair : Code := .seq readPair (.ifEq 54 55 advancePair .reject)

/-- Compare a contiguous local counter array to the team's row in the shared broadcast.
Registers 48,49 are the start and end of the local array, and 50 is the broadcast cursor. -/
def verifyRow : Code := .whileLt 48 49 checkPair

private theorem readPair_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m readPair
    e.bank 54 = m (s 48).val ∧ e.bank 55 = m (s 50).val ∧
    e.bank 48 = s 48 ∧ e.bank 49 = s 49 ∧ e.bank 50 = s 50 ∧ e.bank 63 = s 63 ∧
    e.mem = m ∧ TraceOK e.trace [] 2 := by
  simp [readPair, effect, Code.block, TraceOK, Function.update]

private theorem advancePair_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m advancePair
    e.bank 48 = s 48 + s 63 ∧ e.bank 49 = s 49 ∧ e.bank 50 = s 50 + s 63 ∧
    e.bank 63 = s 63 ∧ e.mem = m ∧ TraceOK e.trace [] 2 := by
  simp [advancePair, effect, Code.block, BinaryOp.eval, TraceOK, tick, Function.update]

private theorem checkPair_runs (s : Bank w) (m : Memory w) (hc : m (s 48).val = m (s 50).val) :
    ∃ es t, Runs pub macros checkPair s m es t m ∧ TraceOK es [] 5 ∧
      t 48 = s 48+s 63 ∧ t 49 = s 49 ∧ t 50 = s 50+s 63 ∧ t 63 = s 63 := by
  let e := effect false s m readPair
  let a := effect false e.bank m advancePair
  obtain ⟨h54,h55,h48,h49,h50,h63,hem,hTrace⟩ := readPair_effect s m
  obtain ⟨ha48,ha49,ha50,ha63,ham,haTrace⟩ := advancePair_effect e.bank m
  change e.mem = m at hem
  change a.mem = m at ham
  have read := effect_runs pub macros false s m readPair (by decide)
  change Runs pub macros readPair s m e.trace e.bank e.mem at read
  rw [hem] at read
  have inc := effect_runs pub macros false e.bank m advancePair (by decide)
  change Runs pub macros advancePair e.bank m a.trace a.bank a.mem at inc
  rw [ham] at inc
  have heq : e.bank 54 = e.bank 55 := h54.trans (hc.trans h55.symm)
  refine ⟨_,_, .seq read (.ifEq (by simpa only [heq, ite_true] using inc)), ?_, ?_⟩
  · simpa using hTrace.append haTrace.cons_tick
  · exact ⟨ha48.trans (congrArg₂ (·+·) h48 h63), ha49.trans h49,
      ha50.trans (congrArg₂ (·+·) h50 h63), ha63.trans h63⟩

/-- Equal arrays give an actual native returning path. Six ticks per coordinate suffice,
plus the final loop test. The check performs no guesses or stores. -/
theorem verifyRow_runs (len localAddr claimAddr : ℕ) (s : Bank w) (m : Memory w)
    (hlocal : localAddr+len < 2^w) (hclaim : claimAddr+len < 2^w)
    (hs : s 48 = word w localAddr) (he : s 49 = word w (localAddr+len))
    (hclaimreg : s 50 = word w claimAddr) (hone : s 63 = 1)
    (hmatch : ∀ i < len, m (localAddr+i) = m (claimAddr+i)) :
    ∃ es t, Runs pub macros verifyRow s m es t m ∧ TraceOK es [] (6*len+1) ∧
      t 48 = word w (localAddr+len) ∧ t 49 = s 49 ∧ t 50 = word w (claimAddr+len) ∧ t 63 = 1 := by
  induction len generalizing s localAddr claimAddr with
  | zero =>
    refine ⟨_,_, .whileDone (by rw [hs,he]; simp), ?_, ?_⟩
    · simp [TraceOK, tick]
    · exact ⟨hs, rfl, hclaimreg, hone⟩
  | succ len ih =>
    have hguard : s 48 < s 49 := by
      change (s 48).val < (s 49).val
      rw [hs,he,word_val _ _ (by omega),word_val _ _ hlocal]; omega
    have hm : m (s 48).val = m (s 50).val := by
      rw [hs,hclaimreg,word_val _ _ (by omega),word_val _ _ (by omega)]
      simpa using hmatch 0 (by omega)
    obtain ⟨es,t,hr,ht,h48,h49,h50,h63⟩ := checkPair_runs (pub := pub) (macros := macros) s m hm
    have h48' : t 48 = word w (localAddr+1) := by rw [h48,hs,hone,word_add,word_one]
    have h50' : t 50 = word w (claimAddr+1) := by rw [h50,hclaimreg,hone,word_add,word_one]
    obtain ⟨tail,z,hr',ht',hz48,hz49,hz50,hz63⟩ :=
      ih (localAddr+1) (claimAddr+1) t (by omega) (by omega) h48'
        (by rw [h49,he]; congr 1; omega) h50' (h63.trans hone)
        (fun i hi => by simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hmatch (i+1) (by omega))
    refine ⟨_,_,.whileStep hguard hr hr', ?_, ?_⟩
    · rw [show 6*(len+1)+1 = (5+(6*len+1))+1 by omega]
      exact (ht.append ht').cons_tick
    · refine ⟨?_, hz49.trans h49, ?_, hz63⟩
      · rw [hz48]; congr 1; omega
      · rw [hz50]; congr 1; omega

private theorem checkPair_necessary {s t : Bank w} {m mt : Memory w} {es}
    (hr : Runs pub macros checkPair s m es t mt) : m (s 48).val = m (s 50).val := by
  unfold checkPair at hr
  cases hr with
  | atom ha _ _ => cases ha
  | seq pre post =>
    let e := effect false s m readPair
    have he := effect_runs pub macros false s m readPair (by decide)
    obtain ⟨_, hbank, _⟩ := he.unique_of_deterministic (by decide) pre
    rw [← hbank] at post
    cases post with
    | atom ha _ _ => cases ha
    | ifEq run =>
      obtain ⟨h54,h55,_⟩ := readPair_effect s m
      by_contra hbad
      have hne : e.bank 54 ≠ e.bank 55 := fun eq => hbad (h54.symm.trans (eq.trans h55))
      rw [ite_eq_right hne] at run
      cases run with | atom ha _ _ => cases ha

/-- A normally returning check forces equality at every physical word.
The assertion holds for arbitrary claimed words and every genuine trace. -/
theorem verifyRow_sound (len localAddr claimAddr : ℕ) (s : Bank w) (m : Memory w)
    (hlocal : localAddr+len < 2^w) (hclaim : claimAddr+len < 2^w)
    (hs : s 48 = word w localAddr) (he : s 49 = word w (localAddr+len))
    (hclaimreg : s 50 = word w claimAddr) (hone : s 63 = 1)
    {t mt es} (hr : Runs pub macros verifyRow s m es t mt) :
    ∀ i < len, m (localAddr+i) = m (claimAddr+i) := by
  induction len generalizing s localAddr claimAddr es with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ len ih =>
    have hguard : s 48 < s 49 := by
      change (s 48).val < (s 49).val
      rw [hs,he,word_val _ _ (by omega),word_val _ _ hlocal]; omega
    unfold verifyRow at hr
    cases hr with
    | atom ha _ _ => cases ha
    | whileDone hg => contradiction
    | whileStep _ step loop =>
      have hm := checkPair_necessary step
      obtain ⟨fs,v,run,_,h48,h49,h50,h63⟩ := checkPair_runs (pub := pub) (macros := macros) s m hm
      obtain ⟨_, rfl, rfl⟩ := run.unique_of_deterministic (by decide) step
      intro i hi
      cases i with
      | zero => simpa [hs, hclaimreg, word_val _ _ (show localAddr < 2^w by omega),
          word_val _ _ (show claimAddr < 2^w by omega)] using hm
      | succ i =>
        have hx := ih (localAddr+1) (claimAddr+1) v (by omega) (by omega)
          (by rw [h48,hs,hone,word_add,word_one]) (by rw [h49,he]; congr 1; omega)
          (by rw [h50,hclaimreg,hone,word_add,word_one]) (h63.trans hone) loop i (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hx

/-- Every row check has at most one execution, including the old words at all probes. -/
theorem verifyRow_unique {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros verifyRow s m es t mt) (b : Runs pub macros verifyRow s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMSum.lean
section

/-! # Summing a column of team subtotals

The verified broadcast is team-major. The values for one fixed coordinate
therefore lie at a regular stride. This fixed table reads exactly those words and
accumulates their sum in a single register, leaving every input array untouched.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- One probe of the current team subtotal. Advance by one row's width. -/
def sumOne : Code := .block [.load 54 48, .binary .add 52 52 54,
  .binary .add 48 48 49, .binary .add 51 51 63]

/-- The column loop. Registers 48–52 carry the pointer, stride, team limit,
current team, and sum. Register 63 holds one. -/
def sumColumn : Code := .whileLt 51 50 sumOne

/-- Word sum of a finite strided sequence, read from the actual memory. -/
def stridedSum (m : Memory w) (stride : ℕ) (ptr : ℕ) : ℕ → Word w
  | 0 => 0
  | n+1 => m ptr + stridedSum m stride (ptr+stride) n

/-- The strided scan visits each broadcast subtotal exactly once. -/
theorem stridedSum_eq (m : Memory w) (stride ptr n : ℕ) :
    stridedSum m stride ptr n = ∑ i : Fin n, m (ptr+stride*i.val) := by
  induction n generalizing ptr with
  | zero => simp [stridedSum]
  | succ n ih =>
    rw [stridedSum, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.mul_succ]
    congr 1
    omega

/-- The registers outside the loop's four scratch destinations survive it. -/
def ColumnFrame (s t : Bank w) : Prop :=
  ∀ j : Reg, j ≠ 48 → j ≠ 51 → j ≠ 52 → j ≠ 54 → t j = s j

private theorem sumOne_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m sumOne
    e.bank 48 = s 48+s 49 ∧ e.bank 51 = s 51+s 63 ∧
    e.bank 52 = s 52+m (s 48).val ∧ ColumnFrame s e.bank ∧
    e.mem = m ∧ TraceOK e.trace [] 4 := by
  simp [sumOne, Code.block, effect, BinaryOp.eval, TraceOK, tick, ColumnFrame, Function.update]
  intro j ha hb hc hd
  simp [ha, hb, hc, hd]

/-- Native evaluation of a whole column. Its full trace has five ticks per
word and a final loop test. All accumulation takes place at word width. -/
theorem sumColumn_runs (len i ptr stride : ℕ) (s : Bank w) (m : Memory w)
    (hptr : ptr + stride*len < 2^w) (hidx : i+len < 2^w)
    (h48 : s 48 = word w ptr) (h49 : s 49 = word w stride)
    (h50 : s 50 = word w (i+len)) (h51 : s 51 = word w i) (h63 : s 63 = 1) :
    ∃ es t, Runs pub macros sumColumn s m es t m ∧ TraceOK es [] (5*len+1) ∧
      t 48 = word w (ptr+stride*len) ∧ t 51 = word w (i+len) ∧
      t 52 = s 52 + stridedSum m stride ptr len ∧ ColumnFrame s t := by
  induction len generalizing i ptr s with
  | zero =>
    refine ⟨_,_, .whileDone (by rw [h51,h50]; simp), ?_, ?_⟩
    · simp [TraceOK, tick]
    · simp [h48,h51,stridedSum,ColumnFrame]
  | succ len ih =>
    have hg : s 51 < s 50 := by
      change (s 51).val < (s 50).val
      rw [h51,h50,word_val _ _ (by omega),word_val _ _ hidx]; omega
    let e := effect false s m sumOne
    obtain ⟨hp,hj,hs,hframe,hm,ht⟩ := sumOne_effect s m
    have body := effect_runs pub macros false s m sumOne (by decide)
    change Runs pub macros sumOne s m e.trace e.bank e.mem at body
    change e.mem = m at hm
    rw [hm] at body
    have hp' : e.bank 48 = word w (ptr+stride) := by rw [hp,h48,h49,word_add]
    have hj' : e.bank 51 = word w (i+1) := by rw [hj,h51,h63,word_add,word_one]
    have h49' := (hframe 49 (by decide) (by decide) (by decide) (by decide)).trans h49
    have h50' := (hframe 50 (by decide) (by decide) (by decide) (by decide)).trans h50
    have h63' := (hframe 63 (by decide) (by decide) (by decide) (by decide)).trans h63
    have ptrEq : ptr+stride+stride*len = ptr+stride*(len+1) := by ring
    obtain ⟨fs,t,loop,ft,ep,ej,et,ef⟩ :=
      ih (i+1) (ptr+stride) e.bank (ptrEq ▸ hptr) (by omega) hp' h49'
        (by rw [h50']; congr 1; omega) hj' h63'
    refine ⟨_,_, .whileStep hg body loop, ?_, ep.trans (congrArg _ ptrEq), ?_, ?_, ?_⟩
    · rw [show 5*(len+1)+1 = (4+(5*len+1))+1 by omega]
      exact (ht.append ft).cons_tick
    · rw [ej]; congr 1; omega
    · rw [et, hs, h48, word_val _ _ (by omega), stridedSum, add_assoc]
    · intro j ha hb hc hd
      exact (ef j ha hb hc hd).trans (hframe j ha hb hc hd)

/-- Each valid column scan has at most one trace. -/
theorem sumColumn_unique {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros sumColumn s m es t mt) (b : Runs pub macros sumColumn s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMTotals.lean
section

/-! # Writing every global parameter and gadget total

The common broadcast stores teams in increasing order and the coordinates of each team
contiguously. This deterministic outer loop runs the strided scan once per coordinate.
Its output is an ordinary word array at distinct addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Select the current column and zero the accumulator and team counter. -/
def startColumn : Code := .block [.binary .add 48 59 56, .constant 51 0, .constant 52 0]

/-- Write the completed global sum at its own coordinate. -/
def finishColumn : Code := .block [.binary .add 54 58 56, .store 54 52, .binary .add 56 56 63]

/-- Scan one complete team column, store it and advance the coordinate index. -/
def columnBody : Code := .seq startColumn (.seq sumColumn finishColumn)

/-- Collect all parameter exponents and gadget multiplicities. -/
def aggregate : Code := .whileLt 56 49 columnBody

/-- Addresses and dimensions for a common broadcast and its totals. -/
structure TotalsFrame where
  /-- Number of parameter and gadget coordinates combined. -/
  dim : ℕ
  /-- Number of teams. -/
  teams : ℕ
  /-- Word address of the first decoded subtotal. -/
  claims : ℕ
  /-- Word address of the first global total. -/
  totals : ℕ

/-- The invariant registers for the aggregation loop. -/
def TotalsFrame.loaded (f : TotalsFrame) (s : Bank w) : Prop :=
  s 49 = word w f.dim ∧ s 50 = word w f.teams ∧ s 58 = word w f.totals ∧
    s 59 = word w f.claims ∧ s 63 = 1

/-- Addresses, counters, and post-loop pointer values fit in one machine word. -/
def TotalsFrame.fits (f : TotalsFrame) (w : ℕ) : Prop :=
  f.claims+f.dim*f.teams+f.dim < 2^w ∧ f.totals+f.dim < 2^w ∧ f.teams < 2^w

/-- The decoded broadcast in shared word memory. -/
def TotalsFrame.contains (f : TotalsFrame) (a : ℕ → ℕ → Word w) (m : Memory w) : Prop :=
  ∀ i < f.teams, ∀ j < f.dim, m (f.claims+j+f.dim*i) = a i j

private theorem startColumn_effect (f : TotalsFrame) (s : Bank w) (m : Memory w)
    (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) :
    let e := effect false s m startColumn
    f.loaded e.bank ∧ e.bank 56 = word w j ∧ e.bank 48 = word w (f.claims+j) ∧
    e.bank 51 = 0 ∧ e.bank 52 = 0 ∧ e.mem = m ∧ TraceOK e.trace [] 3 := by
  obtain ⟨h49,h50,h58,h59,h63⟩ := h
  simp [startColumn, Code.block, effect, BinaryOp.eval, TotalsFrame.loaded, Function.update,
    TraceOK, tick, h49,h50,h58,h59,h63,hj]

private theorem finishColumn_effect (f : TotalsFrame) (s : Bank w) (m : Memory w)
    (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) (haddr : f.totals+j < 2^w) :
    let e := effect false s m finishColumn
    f.loaded e.bank ∧ e.bank 56 = word w (j+1) ∧
    e.mem = Function.update m (f.totals+j) (s 52) ∧ TraceOK e.trace [] 3 := by
  obtain ⟨h49,h50,h58,h59,h63⟩ := h
  have hx : (word w f.totals+word w j).val = f.totals+j := by
    rw [← word_add,word_val _ _ haddr]
  simp [finishColumn, Code.block, effect, BinaryOp.eval, TotalsFrame.loaded, Function.update,
    TraceOK, tick,h49,h50,h58,h59,h63,hj,hx]

private theorem columnBody_runs (f : TotalsFrame) (hfit : f.fits w)
    (s : Bank w) (m : Memory w) (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) (hd : j < f.dim) :
    ∃ es t, Runs pub macros columnBody s m es t
      (Function.update m (f.totals+j) (stridedSum m f.dim (f.claims+j) f.teams)) ∧
      TraceOK es [] (5*f.teams+7) ∧ f.loaded t ∧ t 56 = word w (j+1) := by
  obtain ⟨hf₁,hf₂,hf₃⟩ := hfit
  let e := effect false s m startColumn
  obtain ⟨hl,hj',hptr,hctr,hacc,hm,hTrace⟩ := startColumn_effect f s m h hj
  have hs := effect_runs pub macros false s m startColumn (by decide)
  change Runs pub macros startColumn s m e.trace e.bank e.mem at hs
  change e.mem = m at hm
  rw [hm] at hs
  obtain ⟨fs,t,run,ft,_,_,h52,frame⟩ :=
    sumColumn_runs (pub := pub) (macros := macros) f.teams 0 (f.claims+j) f.dim e.bank m
      (by omega) (by simpa using hf₃) hptr hl.1 (by simpa using hl.2.1)
      (by simpa using hctr) hl.2.2.2.2
  have stable : f.loaded t :=
    ⟨(frame 49 (by decide) (by decide) (by decide) (by decide)).trans hl.1,
    (frame 50 (by decide) (by decide) (by decide) (by decide)).trans hl.2.1,
    (frame 58 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.1,
    (frame 59 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.2.1,
    (frame 63 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.2.2⟩
  have hjt := (frame 56 (by decide) (by decide) (by decide) (by decide)).trans hj'
  let z := effect false t m finishColumn
  obtain ⟨hz,hzj,hzm,hzt⟩ := finishColumn_effect f t m stable hjt (by omega)
  have hr := effect_runs pub macros false t m finishColumn (by decide)
  change Runs pub macros finishColumn t m z.trace z.bank z.mem at hr
  change z.mem = _ at hzm
  rw [hzm, h52,hacc,zero_add] at hr
  refine ⟨_,_,.seq hs (.seq run hr), ?_, hz, hzj⟩
  rw [show 5*f.teams+7 = 3+((5*f.teams+1)+3) by omega]
  exact hTrace.append (ft.append hzt)

/-- Memory obtained by writing the indicated slice of the sum array. -/
def writeTotals (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w) (j : ℕ) : ℕ → Memory w
  | 0 => m
  | len+1 => writeTotals f a (Function.update m (f.totals+j) (a j)) (j+1) len

/-- The complete aggregation has one actual returning run with a fixed linear tick bound
in the number of broadcast subtotals. It materializes their word sums coordinatewise. -/
theorem aggregate_runs (f : TotalsFrame) (hfit : f.fits w)
    (hsep : f.claims+f.dim*f.teams ≤ f.totals)
    (data : ℕ → ℕ → Word w) (j len : ℕ) (hjl : j+len = f.dim)
    (s : Bank w) (m : Memory w) (h : f.loaded s) (hj : s 56 = word w j)
    (ha : f.contains data m) :
    ∃ es t, Runs pub macros aggregate s m es t
      (writeTotals f (fun c => ∑ i : Fin f.teams, data i.val c) m j len) ∧
      TraceOK es [] ((5*f.teams+8)*len+1) ∧ f.loaded t ∧ t 56 = word w f.dim := by
  induction len generalizing j s m with
  | zero =>
    have hjd : j = f.dim := by omega
    refine ⟨_,_,.whileDone (by rw [hj,h.1,hjd]; simp), ?_, h, hjd ▸ hj⟩
    simp [TraceOK, tick]
  | succ len ih =>
    have hd : j < f.dim := by omega
    have hg : s 56 < s 49 := by
      change (s 56).val < (s 49).val
      rw [hj,h.1,word_val _ _ (by have := hfit.2.1; omega),
        word_val _ _ (by have := hfit.2.1; omega)]
      exact hd
    obtain ⟨es,t,hr,ht,hl,htj⟩ := columnBody_runs (pub := pub) (macros := macros) f hfit s m h hj hd
    have he : stridedSum m f.dim (f.claims+j) f.teams = ∑ i : Fin f.teams, data i.val j := by
      rw [stridedSum_eq]
      exact Finset.sum_congr rfl fun i _ => ha i i.isLt j hd
    rw [he] at hr
    let m' := Function.update m (f.totals+j) (∑ i : Fin f.teams, data i.val j)
    have ha' : f.contains data m' := by
      intro i hi c hc
      have hlt : f.claims+c+f.dim*i < f.totals+j := by
        have hh := Nat.mul_le_mul_left f.dim (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at hh
        omega
      exact (Function.update_of_ne hlt.ne ..).trans (ha i hi c hc)
    obtain ⟨fs,u,loop,ft,hu,uj⟩ := ih (j+1) (by omega) t m' hl htj ha'
    refine ⟨_,_, .whileStep hg hr loop, ?_, hu, uj⟩
    rw [show (5*f.teams+8)*(len+1)+1 =
      (5*f.teams+7+((5*f.teams+8)*len+1))+1 by ring]
    exact (ht.append ft).cons_tick

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMCode.lean
section

/-!
# The tally stage of the common team evaluator

The frame at public argument zero supplies the ten words in slots 32–41. The
routine first accumulates its verified local record stream, then decodes the
common bit broadcast, verifies the team's row, and writes all global totals.
The same finite table runs at every width and on every team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Slots 32–35 give the local tally base, dimension, record base and record count. -/
def scatterSetup : Code := .block [
  readFrame 48 60 61 32, readFrame 49 60 61 33, readFrame 50 60 61 34,
  readFrame 52 60 61 35, .binary .add 51 52 52, .binary .add 51 50 51,
  .constant 63 1]

/-- Slots 36–38,40 give the input bit address, decoded base, team count, and bit width. -/
def packSetup : Code := .block [
  readFrame 50 60 61 36, readFrame 53 60 61 37, readFrame 51 60 61 38,
  readFrame 54 60 61 33, .binary .mul 51 51 54, readFrame 52 60 61 40, .constant 63 1]

/-- Compute the beginning of the current team's row using its public number in slot 39. -/
def verifySetup : Code := .block [
  readFrame 48 60 61 32, readFrame 49 60 61 33, readFrame 50 60 61 37,
  readFrame 54 60 61 39, .binary .mul 54 54 49, .binary .add 50 50 54,
  .binary .add 49 48 49, .constant 63 1]

/-- Start the column scan at coordinate zero. The final output bank is in slot 41. -/
def aggregateSetup : Code := .block [
  readFrame 49 60 61 33, readFrame 50 60 61 38, readFrame 58 60 61 41,
  readFrame 59 60 61 37, .constant 56 0, .constant 63 1]

/-- The complete fixed native subprogram for the two subtotal vectors. -/
def stage : Code := .block [
  scatterSetup, DiagonalTallyScatter.scatter, packSetup, DiagonalTallyBits.pack,
  verifySetup, verifyRow, aggregateSetup, aggregate]

/-- All tally instructions are deterministic. -/
theorem stage_deterministic : stage.deterministic = true := by decide

/-- Each successful path returns to its caller, where the Fourier reader can use the
computed coordinates. No internal instruction accepts early. -/
theorem stage_withoutAccept : stage.withoutAccept = true := by decide

/-- Distinct RAM histories never multiply the contribution of a valid subtotal row. -/
theorem stage_unique {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros stage s m es t mt) (b : Runs pub macros stage s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic stage_deterministic b

/-- A run of the assembled table has exactly its recorded choice tape and trace. -/
theorem stage_execute_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es} (h : Runs pub macros stage s m es t mt)
    (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (stage.program.fetch pub macros) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := stage) stage_withoutAccept]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := stage_unique h run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMFrame.lean
section

/-! # The ten public frame words of the tally stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- The fixed directory positions supplying the tally kernels. -/
structure Frame extends TotalsFrame where
  /-- Base of this team's local count array. -/
  localBase : ℕ
  /-- Start of the sparse coordinate/increment record stream. -/
  records : ℕ
  /-- Number of sparse records. -/
  count : ℕ
  /-- First input bit of the subtotal part of the common prefix. -/
  rawBits : ℕ
  /-- Number of this team in the common team order. -/
  team : ℕ
  /-- Number of binary places in each broadcast subtotal. -/
  width : ℕ

/-- Public argument zero identifies the directory. Its ten physical words encode
the addresses and dimensions used by all four fixed fragments. -/
def Frame.resident (f : Frame) {w : ℕ} (pub : Arg → Word w) (m : Memory w) : Prop :=
  let a := (pub 0).val
  (m (a+32)).val = f.localBase ∧ (m (a+33)).val = f.dim ∧ (m (a+34)).val = f.records ∧
  (m (a+35)).val = f.count ∧ (m (a+36)).val = f.rawBits ∧ (m (a+37)).val = f.claims ∧
  (m (a+38)).val = f.teams ∧ (m (a+39)).val = f.team ∧ (m (a+40)).val = f.width ∧
  (m (a+41)).val = f.totals

/-- Sufficient word-address space for the finite directory and every array cursor,
including the one-past-the-end cursor used in a terminating test. -/
def Frame.addressesFit (f : Frame) (w base : ℕ) : Prop :=
  base+41 < 2^w ∧ f.localBase+f.dim < 2^w ∧ f.records+2*f.count < 2^w ∧
    f.rawBits+(f.teams*f.dim)*f.width < 2^w ∧
    f.claims+f.teams*f.dim+f.dim < 2^w ∧ f.totals+f.dim < 2^w ∧
    f.team < f.teams ∧ f.teams < 2^w ∧ f.width ≤ w

private theorem fit_index (f : Frame) {w a : ℕ} (hf : f.addressesFit w a) :
    f.team*f.dim < 2^w ∧ f.claims+f.team*f.dim < 2^w ∧
      f.claims+f.team*f.dim+f.dim < 2^w := by
  obtain ⟨_,_,_,_,hc,_,ht,_,_⟩ := hf
  have hh := Nat.mul_le_mul_right f.dim ht.le
  omega

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (m : Memory w)
  (s : Bank w) (f : Frame)

private abbrev safe (c : Code) (w : ℕ) (pub : Arg → Word w) (m : Memory w) (s : Bank w) :=
  c.safeReadOnly w (readings pub) (readings m) (readings s)

private abbrev result (c : Code) {w : ℕ} (pub : Arg → Word w) (m : Memory w) (s : Bank w) :=
  c.evalNat (readings pub) (readings m) (readings s)

set_option maxRecDepth 3000 in
private theorem scatterSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe scatterSetup w pub m s ∧
    let t := result scatterSetup pub m s
    t 48 = f.localBase ∧ t 49 = f.dim ∧ t 50 = f.records ∧ t 51 = f.records+2*f.count ∧ t 63 = 1 := by
  obtain ⟨h32,h33,h34,h35,_,_,_,_,_,_⟩ := hr
  obtain ⟨hdir,_,hstop,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,scatterSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h32,h33,h34,h35]; omega

/-- Read the directory, calculate the record end pointer, and load the scatter ABI. -/
theorem scatterSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac scatterSetup s m es t m ∧ traceCost es ≤ scatterSetup.slots ∧
      DiagonalTallyScatter.Loaded t f.localBase f.dim f.records (f.records+2*f.count) := by
  obtain ⟨safe, he⟩ := scatterSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly scatterSetup pub mac m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 48 = _ ∧ readings t 49 = _ ∧ readings t 50 = _ ∧ readings t 51 = _ ∧
    readings t 63 = _
  rw [ht]
  exact he

set_option maxRecDepth 3000 in
private theorem packSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe packSetup w pub m s ∧
    let t := result packSetup pub m s
    t 50 = f.rawBits ∧ t 51 = f.teams*f.dim ∧ t 52 = f.width ∧ t 53 = f.claims ∧ t 63 = 1 := by
  obtain ⟨_,h33,_,_,h36,h37,h38,_,h40,_⟩ := hr
  obtain ⟨hdir,_,_,_,hclaim,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,packSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h33,h36,h37,h38,h40]; omega

/-- Read the input and output cursors and the fixed-length broadcast encoding. -/
theorem packSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac packSetup s m es t m ∧ traceCost es ≤ packSetup.slots ∧
      (t 50).val = f.rawBits ∧ (t 51).val = f.teams*f.dim ∧ (t 52).val = f.width ∧
      (t 53).val = f.claims ∧ (t 63).val = 1 := by
  obtain ⟨safe, he⟩ := packSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly packSetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c,he⟩

set_option maxRecDepth 3000 in
private theorem verifySetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe verifySetup w pub m s ∧
    let t := result verifySetup pub m s
    t 48 = f.localBase ∧ t 49 = f.localBase+f.dim ∧ t 50 = f.claims+f.team*f.dim ∧ t 63 = 1 := by
  obtain ⟨h32,h33,_,_,_,h37,_,h39,_,_⟩ := hr
  have h := fit_index f hf
  obtain ⟨hdir,hlocal,_,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,verifySetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h32,h33,h37,h39]; omega

private theorem eq_word_of_val {n : ℕ} {v : Word w} (h : v.val = n) : v = word w n := by
  subst n
  exact Fin.ext (word_val _ _ v.isLt).symm

/-- The local verifier is positioned on the exact row selected by its public team number. -/
theorem verifySetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac verifySetup s m es t m ∧ traceCost es ≤ verifySetup.slots ∧
      t 48 = word w f.localBase ∧ t 49 = word w (f.localBase+f.dim) ∧
      t 50 = word w (f.claims+f.team*f.dim) ∧ t 63 = 1 := by
  obtain ⟨safe, he⟩ := verifySetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly verifySetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c, eq_word_of_val he.1, eq_word_of_val he.2.1,
    eq_word_of_val he.2.2.1, eq_word_of_val he.2.2.2⟩

set_option maxRecDepth 3000 in
private theorem aggregateSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe aggregateSetup w pub m s ∧
    let t := result aggregateSetup pub m s
    t 49 = f.dim ∧ t 50 = f.teams ∧ t 58 = f.totals ∧ t 59 = f.claims ∧ t 63 = 1 ∧ t 56 = 0 := by
  obtain ⟨_,h33,_,_,_,h37,h38,_,_,h41⟩ := hr
  obtain ⟨hdir,_,_,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,aggregateSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h33,h37,h38,h41]; omega

/-- The aggregation reads every team in the same order and stores into the public output bank. -/
theorem aggregateSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac aggregateSetup s m es t m ∧ traceCost es ≤ aggregateSetup.slots ∧
      f.toTotalsFrame.loaded t ∧ t 56 = 0 := by
  obtain ⟨safe, he⟩ := aggregateSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly aggregateSetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c, ⟨eq_word_of_val he.1, eq_word_of_val he.2.1, eq_word_of_val he.2.2.1,
    eq_word_of_val he.2.2.2.1, eq_word_of_val he.2.2.2.2.1⟩, eq_word_of_val he.2.2.2.2.2⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMTrace.lean
section

/-! # Ordinary ticks in the tally stage

Tally assembly uses neither signed returns, private calls nor branch guesses.
Consequently every genuine tick contributes one positive factor and costs exactly
one tick, including each individual shared word probe.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA

/-- Only ordinary deterministic operations occur on either side of every control branch. -/
def ordinary : Code → Bool
  | .sign _ | .call .. | .choose .. => false
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => ordinary a && ordinary b
  | .whileLt _ _ body => ordinary body
  | _ => true

private def ordinaryInstruction {w : ℕ} {S : Type*} : TeamRAM.Instr w S → Prop
  | .accept | .reject | .localStep _ .plus | .load .. | .store .. => True
  | _ => False

private theorem ordinary_atom {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {act bs words sign} (h : ordinary c = true)
    (ha : (c.atom pub mac s).action = some act)
    (hb : (c.atom pub mac s).advance bs words = some (t,sign)) :
    bs = [] ∧ sign = .plus ∧ act.extra = 0 := by
  have ok : ordinaryInstruction (c.atom pub mac s) := by
    cases c <;> try contradiction
    all_goals dsimp only [Code.atom]
    all_goals first | trivial | (split <;> trivial)
  generalize hh : c.atom pub mac s = i at ok ha hb
  cases i with
  | accept | reject => cases ha
  | call | choose => contradiction
  | localStep next z =>
    cases z <;> try contradiction
    cases ha
    cases bs <;> cases words <;> simp [TeamRAM.Instr.advance] at hb
    rcases hb with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  | load | store =>
    cases ha
    cases bs <;> cases words <;> simp [TeamRAM.Instr.advance] at hb
    all_goals rename_i tail; cases tail <;> simp at hb
    all_goals rcases hb with ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

/-- On any ordinary assembly run, every event costs one native tick and has sign +1. -/
theorem ordinary_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {m mt : Memory w} {es} (hc : ordinary c = true)
    (r : Runs pub mac c s m es t mt) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 := by
  induction r with
  | atom _ ha hb =>
    obtain ⟨rfl,rfl,hex⟩ := ordinary_atom hc ha hb
    simp [hex]
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    exact fun e he => (List.mem_append.mp he).elim (ih₁ h₁ e) (ih₂ h₂ e)
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    have hh := ih (by split <;> assumption)
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨rfl,rfl,rfl⟩
    · exact hh e h
  | choose => contradiction
  | whileDone => simp [tick,TeamTranscript.Action.extra]
  | whileStep _ _ _ ih₁ ih₂ =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨rfl,rfl,rfl⟩
    · exact (List.mem_append.mp h).elim (ih₁ hc e) (ih₂ hc e)

/-- The chronological trace length equals the full burst-accounting cost on such a run. -/
theorem ordinary_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {m mt : Memory w} {es} (hc : ordinary c = true)
    (r : Runs pub mac c s m es t mt) : traceCost es = es.length := by
  have h := ordinary_run hc r
  clear hc r
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := (h e List.mem_cons_self).2.2
    simp only [traceCost, VPVNP.RAMBuckets.cost, he, Nat.add_zero, List.length_cons]
    change 1+traceCost es = _
    rw [ih (fun x hx => h _ (.tail _ hx))]
    omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAChecked.lean
section

/-! # Reflection of read-only arithmetic and rejecting guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Erase only rejecting checks in the arithmetic-fit test. The original
fragment still executes its rejection instructions. -/
def Code.relaxReject : Code → Code
  | .reject => .nop
  | .seq a b => .seq a.relaxReject b.relaxReject
  | .ifEq x y a b => .ifEq x y a.relaxReject b.relaxReject
  | .ifLt x y a b => .ifLt x y a.relaxReject b.relaxReject
  | c => c

/-- Erasing a guard leaves the register updates of the natural evaluator unchanged. -/
theorem Code.evalNat_relaxReject (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    c.relaxReject.evalNat pub mem s = c.evalNat pub mem s := by
  induction c generalizing s <;> simp_all [Code.relaxReject, Code.evalNat]

/-- Successful executions of a fitted read-only fragment pass its actual
rejecting guards. The registers at every later guard are the registers reached
by the earlier physical instructions. -/
theorem Runs.checked {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt) (det : c.deterministic = true)
    (fit : c.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s)) :
    c.safeReadOnly w (readings pub) (readings m) (readings s) := by
  induction run with
  | @atom c s m a t sg bs atomic _ _ =>
    cases c <;> try contradiction
    all_goals exact fit
  | @seq a b s m es u mu fs t mt first second ih₁ ih₂ =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    have h₁ := ih₁ da fit.1
    obtain ⟨gs,z,rz,_,hz⟩ := a.runReadOnly pub macros m s h₁
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic da rz
    have h₂ := fit.2
    rw [Code.evalNat_relaxReject, ← hz] at h₂
    exact ⟨h₁,hz ▸ ih₂ db h₂⟩
  | @ifEq x y a b s m es t mt branch ih =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    by_cases h : s x = s y
    · have hn : readings s x = readings s y := congrArg Fin.val h
      simp only [h, ite_true] at ih
      simp only [Code.safeReadOnly, hn, ite_true]
      apply ih da
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_true] using fit
    · have hn : readings s x ≠ readings s y := fun e => h (Fin.ext e)
      simp only [h, ite_false] at ih
      simp only [Code.safeReadOnly, hn, ite_false]
      apply ih db
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_false] using fit
  | @ifLt x y a b s m es t mt branch ih =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    by_cases h : s x < s y
    · have hn : readings s x < readings s y := h
      simp only [h, ite_true] at ih
      simp only [Code.safeReadOnly, hn, ite_true]
      apply ih da
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_true] using fit
    · have hn : ¬ readings s x < readings s y := h
      simp only [h, ite_false] at ih
      simp only [Code.safeReadOnly, hn, ite_false]
      apply ih db
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_false] using fit
  | choose | whileDone | whileStep => exact fit.elim

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISARelayProof.lean
section

/-! # Native comparison of the two legs at a relay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- One iteration of the actual compiled relay comparison. -/
def relayBody : Code := .block [
  .copy 32 21, .copy 33 22, .copy 34 23, .copy 35 16, legAddress, .load 17 48,
  .copy 32 23, .copy 33 22, .copy 34 21, .copy 35 16, legAddress, .load 14 48,
  requireEq 17 14, requireLt 17 2, .binary .add 16 16 1]

/-- At this physical quotient, both addressed copies of the transmission are
Boolean and agree. -/
def RelayWordAgrees (pub : Arg → ℕ) (mem : ℕ → ℕ) (u v y q : ℕ) : Prop :=
  let x := mem (routedAddress pub mem u v y q)
  x = mem (routedAddress pub mem y v u q) ∧ x < 2

private theorem legLow (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (i : Reg) (hi : i.val < 30) :
    legAddress.evalNat pub mem s i = s i := legAddress.evalNat_protected _ _ _ (by decide) i hi

private theorem eval_requireEq (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat pub mem s = s := by simp [requireEq, Code.evalNat]
private theorem eval_requireLt (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireLt x y).evalNat pub mem s = s := by simp [requireLt, Code.evalNat]

/-- An iteration increments the quotient and preserves every other low register
except for the two actual loaded words. -/
theorem relayBody_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    relayBody.evalNat pub mem s 16 = s 16 + s 1 ∧
    ∀ i : Reg, i.val < 30 → i ≠ 14 → i ≠ 16 → i ≠ 17 → relayBody.evalNat pub mem s i = s i := by
  constructor
  · simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt,
      Code.evalNat, legLow, addressOp]
  · intro i hi h14 h16 h17
    have hn (j : Reg) (hj : 30 ≤ j.val) : i ≠ j := fun he => by subst i; omega
    simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt,
      Code.evalNat, hi, legLow, h14, h16, h17, hn 32 (by decide), hn 33 (by decide),
      hn 34 (by decide), hn 35 (by decide)]

private theorem relaxLeg : legAddress.relaxReject = legAddress := rfl

private theorem safe_requireEq {w : ℕ} (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w pub mem s ↔ s x = s y := by simp [requireEq, Code.safeReadOnly]
private theorem safe_requireLt {w : ℕ} (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireLt x y).safeReadOnly w pub mem s ↔ s x < s y := by simp [requireLt, Code.safeReadOnly]

private def relayReg (s : Reg → ℕ) (u v y q : ℕ) : Reg → ℕ :=
  Function.update (Function.update (Function.update (Function.update s 32 u) 33 v) 34 y) 35 q

private theorem legFit {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ} (s : Reg → ℕ)
    {u v y q : ℕ} (room : LegRoom w pub mem u v y q) :
    legAddress.safeReadOnly w pub mem (relayReg s u v y q) := by
  apply legAddress_safe
  simpa (config := {decide := true}) [relayReg] using room

private theorem relayBody_safeIff {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a : LegRoom w pub mem (s 21) (s 22) (s 23) (s 16))
    (b : LegRoom w pub mem (s 23) (s 22) (s 21) (s 16))
    (two : s 2 = 2) (inc : s 16 + s 1 < 2^w) :
    relayBody.safeReadOnly w pub mem s ↔ RelayWordAgrees pub mem (s 21) (s 22) (s 23) (s 16) := by
  simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt, safe_requireEq,
    safe_requireLt, Code.evalNat, Code.safeReadOnly, addressOpFits, legLow, legAddress_evalNat, inc, two,
    RelayWordAgrees]
  exact ⟨fun h => h.2.2, fun h => ⟨legFit _ a,legFit _ b,h⟩⟩

private theorem relayBody_room {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a : LegRoom w pub mem (s 21) (s 22) (s 23) (s 16))
    (b : LegRoom w pub mem (s 23) (s 22) (s 21) (s 16))
    (inc : s 16 + s 1 < 2^w) :
    relayBody.relaxReject.safeReadOnly w pub mem s := by
  have reqEq (t : Reg → ℕ) : (requireEq 17 14).relaxReject.safeReadOnly w pub mem t := by
    simp [requireEq, Code.relaxReject, Code.safeReadOnly]
  have reqLt (t : Reg → ℕ) : (requireLt 17 2).relaxReject.safeReadOnly w pub mem t := by
    simp [requireLt, Code.relaxReject, Code.safeReadOnly]
  simp (config := {decide := true}) [relayBody, Code.block, Code.relaxReject, relaxLeg,
    Code.evalNat_relaxReject, eval_requireEq, eval_requireLt, reqEq, reqLt,
    Code.evalNat, Code.safeReadOnly, addressOpFits, legLow, inc]
  exact ⟨legFit _ a,legFit _ b⟩

/-- The copy-check loop leaves its source table, low registers other than the
quotient and two loaded words, and the entire physical memory intact. -/
structure RelayScanState (bank : Reg → ℕ) (mem : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  /-- The two sides have been compared through every quotient smaller than the cursor. -/
  cursor : z.reg 16 = q
  /-- The shared memory has not been modified. -/
  memory : z.mem = mem
  /-- Registers used by the enclosing pair-table enumeration are preserved. -/
  keep (i : Reg) : i.val < 30 → i ≠ 14 → i ≠ 16 → i ≠ 17 → z.reg i = bank i

/-- Exact comparison and Booleanity test of every occupied position for this
endpoint pair and relay. The cost is constant per quotient, including both
nontrivial physical address calculations and the two loads. -/
theorem compareRelayPositions_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (zero : (s 0).val = 0) (one : (s 1).val = 1)
    (two : (s 2).val = 2)
    (room : ∀ q < (s 28).val,
      LegRoom w (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q ∧
      LegRoom w (readings pub) (readings m) (s 23).val (s 22).val (s 21).val q) :
    TestRun pub macros compareRelayPositions s m ((s 28).val * (relayBody.slots + 1) + 2)
      (∀ q < (s 28).val, RelayWordAgrees (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q)
      (RelayScanState (readings s) (readings m) (s 28).val) := by
  let I := RelayScanState (readings s) (readings m)
  let good q := RelayWordAgrees (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q
  have keep {i : ℕ} {z : NatState} (hz : I i z) (r : Reg) (h : r.val < 30) (h' : r ≠ 14)
      (h'' : r ≠ 16) (h''' : r ≠ 17) : z.reg r = (s r).val := hz.keep r h h' h'' h'''
  have regs : ∀ i z, I i z → z.reg 16 = i ∧ z.reg 28 = (s 28).val :=
    fun i z hz => ⟨hz.cursor,keep hz 28 (by decide) (by decide) (by decide) (by decide)⟩
  have step : ∀ i < (s 28).val, ∀ t mt, I i (.ofWords t mt) →
      TestRun pub macros relayBody t mt relayBody.slots (good i) (I (i+1)) := by
    intro i hi t mt h
    have mem : readings mt = readings m := h.memory
    have r16 : readings t 16 = i := h.cursor
    have r21 := keep h 21 (by decide) (by decide) (by decide) (by decide)
    have r22 := keep h 22 (by decide) (by decide) (by decide) (by decide)
    have r23 := keep h 23 (by decide) (by decide) (by decide) (by decide)
    change readings t 21 = (s 21).val at r21
    change readings t 22 = (s 22).val at r22
    change readings t 23 = (s 23).val at r23
    have r1 : readings t 1 = 1 := (keep h 1 (by decide) (by decide) (by decide) (by decide)).trans one
    have r2 : readings t 2 = 2 := (keep h 2 (by decide) (by decide) (by decide) (by decide)).trans two
    have inc : readings t 16 + readings t 1 < 2^w := by rw [r16,r1]; have := (s 28).isLt; omega
    have both := room i hi
    rw [← mem, ← r21, ← r22, ← r23, ← r16] at both
    have test : relayBody.safeReadOnly w (readings pub) (readings mt) (readings t) ↔ good i := by
      simpa only [good,mem,r16,r21,r22,r23] using relayBody_safeIff _ _ _ both.1 both.2 r2 inc
    have exec (hgood : good i) : BoundedRun pub macros relayBody t mt relayBody.slots (I (i+1)) := by
      obtain ⟨es,z,r,cap,vals⟩ := relayBody.runReadOnly pub macros mt t (test.mpr hgood)
      have ⟨cur,kept⟩ := relayBody_evalNat (readings pub) (readings mt) (readings t)
      refine ⟨_,z,mt,r,cap,⟨(congrFun vals 16).trans (cur.trans (by rw [r16,r1])),mem,?_⟩⟩
      intro k hlo h₁ h₂ h₃
      exact (congrFun vals k).trans ((kept k hlo h₁ h₂ h₃).trans (h.keep k hlo h₁ h₂ h₃))
    refine ⟨exec,?_⟩
    intro es z mz r
    have ok := test.mp (r.checked (by decide) (relayBody_room _ _ _ both.1 both.2 inc))
    exact ⟨ok,((exec ok).asTest (by decide)).sound r |>.2⟩
  let t := Function.update s (16 : Reg) (s 0)
  have copy : Runs pub macros (.copy 16 0) s m [tick w] t m := .localStep m rfl rfl
  have init : I 0 (.ofWords t m) := by
    refine ⟨by simpa [t, NatState.ofWords, readings] using zero,rfl,?_⟩
    intro i _ _ h _
    simp [t, NatState.ofWords, readings, h]
  have first : BoundedRun pub macros (.copy 16 0) s m 1 (I 0) := ⟨_,_,_,copy,le_rfl,init⟩
  have next t' mt (h : I 0 (.ofWords t' mt)) :=
    test_counted_loop 16 28 relayBody (s 28).val (fun _ => relayBody.slots) good I regs step
      0 (Nat.zero_le _) t' mt h
  apply ((first.asTest rfl).seq next).mono
  · simp [Finset.sum_const, Nat.add_comm]
    omega
  · simp [good]
  · exact fun _ h => h

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALengthCode.lean
section

/-! # Native row and coordinate checks for cube length declarations

Frame word 63 points to six secondary words, in order: the computed and declared
row-array bases, the number of entries, the column-total base, the number of
coordinates, and the declared coordinate. The two read-only scans use registers
56 through 63. All arithmetic is unsigned word arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM

/-- Layout read from the six words of the secondary header. -/
structure Layout where
  /-- Base of the row entries recomputed from the selectors. -/
  actual : ℕ
  /-- Base of the claimed row entries. -/
  claimed : ℕ
  /-- Number of row entries compared by this team. -/
  entries : ℕ
  /-- Base of the directional width totals. -/
  totals : ℕ
  /-- Number of coordinate directions. -/
  coordinates : ℕ
  /-- Raw decoded coordinate claim, prior to checking its range. -/
  chosen : ℕ

/-- Read the secondary header through the addressed primary frame. -/
def layout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let h := frameField pub mem 63
  ⟨mem (h+0), mem (h+1), mem (h+2), mem (h+3), mem (h+4), mem (h+5)⟩

/-- All physical header and array addresses used by the two scans fit the word width. -/
structure Fits (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Address of the primary pointer. -/
  primary : pub 0 + 63 < 2^w
  /-- Address of the last secondary word. -/
  header : frameField pub mem 63 + 5 < 2^w
  /-- Exclusive end of the computed row array. -/
  actual : (layout pub mem).actual + (layout pub mem).entries ≤ 2^w
  /-- Exclusive end of the declaration array. -/
  claimed : (layout pub mem).claimed + (layout pub mem).entries ≤ 2^w
  /-- Exclusive end of the column array. -/
  totals : (layout pub mem).totals + (layout pub mem).coordinates ≤ 2^w

/-- Read a secondary header field. The two scratch registers carry real addresses. -/
def field (dst : Reg) (offset : Word 8) : Code := .block [
  readFrame 62 62 63 63, .constant 63 offset, .binary .add 62 62 63, .load dst 62]

/-- Registers loaded at the start of the row-equality scan. -/
def rowSetup : Code := .block [field 58 0, field 59 1, field 57 2,
  .constant 56 0, .constant 60 1, .constant 61 0]

/-- Compare the two addressed entries and advance one position. -/
def rowBody : Code := .block [
  .binary .add 62 58 56, .load 62 62, .binary .add 63 59 56, .load 63 63,
  requireEq 62 63, .binary .add 56 56 60]

/-- Reject any difference in the computed and declared contiguous row entries. -/
def rows : Code := .seq rowSetup (.whileLt 56 57 rowBody)

/-- Read the base of the totals, the number of coordinates and the raw coordinate claim. -/
def minSetup : Code := .block [field 58 3, field 57 4, field 59 5,
  .constant 56 0, .constant 60 1, .constant 61 0]

/-- Load the candidate's width once after the range check. -/
def pivot : Code := .block [.binary .add 62 58 59, .load 61 62]

/-- The comparison at one coordinate, using a strict test only before the claimed index. -/
def minGuard : Code := .ifLt 56 59 (requireLt 61 62) (.ifLt 62 61 .reject .nop)

/-- Test strict minimality against all earlier indices and weak minimality against
the declared coordinate and later indices. -/
def minBody : Code := .block [
  .binary .add 62 58 56, .load 62 62,
  minGuard, .binary .add 56 56 60]

/-- Native coordinate verifier. An out-of-range claim rejects before the pivot load. -/
def minimum : Code := .seq minSetup
  (.ifLt 59 57 (.seq pivot (.whileLt 56 57 minBody)) .reject)

/-- Full row and coordinate test. Neither scan writes to memory. -/
def check : Code := .seq rows minimum

/-- The computed and declared row entries agree at every addressed position. -/
def RowsAgree (l : Layout) (mem : ℕ → ℕ) : Prop :=
  ∀ i < l.entries, mem (l.actual+i) = mem (l.claimed+i)

/-- The claim is in range and the width at every earlier position is strictly larger. -/
def Least (l : Layout) (mem : ℕ → ℕ) : Prop :=
  l.chosen < l.coordinates ∧ ∀ j < l.coordinates,
    if j < l.chosen then mem (l.totals+l.chosen) < mem (l.totals+j)
    else mem (l.totals+l.chosen) ≤ mem (l.totals+j)

/-- The native comparison rule picks precisely the manuscript's first minimizer. -/
theorem least_iff_first {n : ℕ} (l : Layout) (mem : ℕ → ℕ)
    (size : l.coordinates = n+1) :
    Least l mem ↔ l.chosen = (Cube.firstMinimum (fun i : Fin (n+1) => mem (l.totals+i.val))).val := by
  let widths (i : Fin (n+1)) := mem (l.totals+i.val)
  constructor
  · rintro ⟨valid,checkWidth⟩
    let i : Fin (n+1) := ⟨l.chosen, size ▸ valid⟩
    have he : Cube.firstMinimum widths = i := (Cube.firstMinimum_eq_iff_scan widths i).mpr
      ⟨fun j hj => by simpa [widths,i,show j.val < l.chosen from hj] using checkWidth j (by rw [size]; exact j.isLt),
       fun j hj => by simpa [widths,i,show ¬ j.val < l.chosen from hj.not_gt] using checkWidth j (by rw [size]; exact j.isLt)⟩
    exact (congrArg Fin.val he).symm
  · intro he
    let i := Cube.firstMinimum widths
    have hi : l.chosen = i.val := he
    refine ⟨by rw [size,hi]; exact i.isLt, ?_⟩
    intro j hj
    let k : Fin (n+1) := ⟨j,size ▸ hj⟩
    obtain ⟨le,first⟩ := (Cube.firstMinimum_eq_iff widths i).mp rfl
    rw [hi]
    split
    · exact lt_of_not_ge fun bad => (show k < i from ‹j < i.val›).not_ge (first k bad)
    · exact le k

/-- Caller-visible data preserved by both scans. -/
def Kept (regs : Reg → ℕ) (mem : ℕ → ℕ) (z : NatState) : Prop :=
  z.mem = mem ∧ ∀ i : Reg, i.val < 56 → z.reg i = regs i

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALengthScan.lean
section

/-! # Executing the read-only scans at finite word width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Reflect a fitted read-only guard, using its real execution and exact register image. -/
theorem readTest (c : Code) (s : Bank w) (m : Memory w)
    (ok : Prop) (P : NatState → Prop) (det : c.deterministic = true)
    (fit : c.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s))
    (guard : c.safeReadOnly w (readings pub) (readings m) (readings s) ↔ ok)
    (out : P ⟨c.evalNat (readings pub) (readings m) (readings s), readings m⟩) :
    TestRun pub mac c s m c.slots ok P := by
  have run (good : ok) : BoundedRun pub mac c s m c.slots P := by
    obtain ⟨es,t,r,cap,eq⟩ := c.runReadOnly pub mac m s (guard.mpr good)
    exact ⟨es,t,m,r,cap,show P ⟨readings t,readings m⟩ by rw [eq]; exact out⟩
  refine ⟨run,fun r => ?_⟩
  have pass := guard.mp (r.checked det fit)
  exact ⟨pass,((run pass).asTest det).sound r |>.2⟩

/-- The cursor, exclusive bound, two loop operands, increment and pivot, together with
the caller-visible values retained after each visited position. -/
structure ScanState (regs : Reg → ℕ) (mem : ℕ → ℕ) (N A B V i : ℕ) (z : NatState) : Prop where
  /-- All words and low registers survive. -/
  kept : Kept regs mem z
  /-- Current flat ordinal or coordinate. -/
  cursor : z.reg 56 = i
  /-- The loop's exclusive bound. -/
  limit : z.reg 57 = N
  /-- Computed row or column-total base. -/
  left : z.reg 58 = A
  /-- Declared row base or candidate coordinate. -/
  right : z.reg 59 = B
  /-- Increment operand. -/
  one : z.reg 60 = 1
  /-- Width of the candidate, or zero during row verification. -/
  value : z.reg 61 = V

private theorem frameSafe (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w p m s ↔ p 0+f.val < 2^w := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

/-- Both address additions of a secondary field read fit the runtime word. -/
theorem fieldSafe (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ)
    (hf : p 0+63 < 2^w) (hh : frameField p m 63+f.val < 2^w) :
    (field d f).safeReadOnly w p m s := by
  simp (config := {decide := true}) [field,Code.block,Code.safeReadOnly,frameSafe,readFrameFixed,
    Code.evalNat,addressOpFits,hf,hh]
  omega

/-- Natural register image of a secondary field read. -/
theorem fieldValue (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (field d f).evalNat p m s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (frameField p m 63 + f.val)) d
        (m (frameField p m 63 + f.val)) := by
  simp (config := {decide := true}) [field,Code.block,Code.evalNat,readFrameFixed,addressOp,
    Function.update_comm (by decide : (63 : Reg) ≠ 62)]

/-- Read-only execution preserves caller-visible state if all destinations are scratch. -/
theorem keptEval {regs : Reg → ℕ} {mem : ℕ → ℕ} {s : Bank w} {m : Memory w}
    (c : Code) (p : Arg → ℕ) (hc : c.protects 56 = true) (hk : Kept regs mem (.ofWords s m)) :
    Kept regs mem ⟨c.evalNat p (readings m) (readings s),readings m⟩ :=
  ⟨hk.1,fun j hj => (c.evalNat_protected _ _ _ hc j hj).trans (hk.2 j hj)⟩

private theorem setup (forRows : Bool) (s : Bank w) (m : Memory w)
    (h : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    let c := if forRows then rowSetup else minSetup
    TestRun pub mac c s m c.slots True (ScanState (readings s) (readings m)
      (if forRows then l.entries else l.coordinates)
      (if forRows then l.actual else l.totals) (if forRows then l.claimed else l.chosen) 0 0) := by
  have ok (d : Reg) (f : Word 8) (hf : f.val ≤ 5) (z : Reg → ℕ) :=
    fieldSafe d f (readings pub) (readings m) z h.primary (by have := h.header; omega)
  have hw : 1 < 2^w := by have := h.primary; omega
  have zero : 0 < 2^w := Nat.two_pow_pos _
  have init : Kept (readings s) (readings m) (.ofWords s m) := ⟨rfl, fun _ _ => rfl⟩
  have fits0 := ok 58 0 (by decide)
  have fits1 := ok 59 1 (by decide)
  have fits2 := ok 57 2 (by decide)
  have fits3 := ok 58 3 (by decide)
  have fits4 := ok 57 4 (by decide)
  have fits5 := ok 59 5 (by decide)
  cases forRows <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    apply readTest _ s m True _ (by decide)
  all_goals first
    | change rowSetup.safeReadOnly w (readings pub) (readings m) (readings s)
    | change minSetup.safeReadOnly w (readings pub) (readings m) (readings s)
    | skip
  all_goals first
    | solve | simp (config := {decide := true}) [minSetup,rowSetup,Code.block,Code.safeReadOnly,
          fits0,fits1,fits2,fits3,fits4,fits5,hw,zero]
    | refine ⟨keptEval _ _ (by decide) init,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [layout,minSetup,rowSetup,Code.block,Code.evalNat,fieldValue]

private theorem evalReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat p m s = s := by simp [requireEq,Code.evalNat]

private theorem safeReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w p m s ↔ s x = s y := by simp [requireEq,Code.safeReadOnly]

private theorem fitReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).relaxReject.safeReadOnly w p m s := by
  simp [requireEq,Code.relaxReject,Code.safeReadOnly]

/-- Native row-equality scan, starting at the beginning of both arrays. -/
theorem rows_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac rows s m (rowSetup.slots + l.entries*(rowBody.slots+1)+1)
      (RowsAgree l (readings m)) (Kept (readings s) (readings m)) := by
  let p := readings pub
  let mem := readings m
  let l := layout p mem
  let I := ScanState (readings s) mem l.entries l.actual l.claimed 0
  let good i := mem (l.actual+i) = mem (l.claimed+i)
  have step (i : ℕ) (hi : i < l.entries) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac rowBody t mt rowBody.slots (good i) (I (i+1)) := by
    have a : l.actual+i < 2^w := by have := fit.actual; change l.actual + l.entries ≤ _ at this; omega
    have b : l.claimed+i < 2^w := by have := fit.claimed; change l.claimed + l.entries ≤ _ at this; omega
    have count : l.entries < 2^w := (m (frameField p mem 63+2)).isLt
    have inc : i+1 < 2^w := by omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = l.actual := hs.left
    have h59 : readings t 59 = l.claimed := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, .binary .add 63 59 56,
        .load 63 63, (requireEq 62 63).relaxReject, .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        evalReqEq,fitReqEq,Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,a,b,inc]
    · simp (config := {decide := true}) [rowBody,Code.block,safeReqEq,Code.safeReadOnly,evalReqEq,
        Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,hm,a,b,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [rowBody,Code.block,evalReqEq,Code.evalNat,addressOp,
          h56,h58,h59,h60] <;> first | exact hs.limit | exact hs.value
  have init := setup (mac := mac) true s m fit
  apply (init.seq fun t mt hz => test_counted_loop 56 57 rowBody l.entries (fun _ => rowBody.slots)
      good I (fun _ _ hz => ⟨hz.cursor,hz.limit⟩) step 0 (Nat.zero_le _) t mt hz).mono
  · simp [Finset.sum_const,Nat.add_assoc,l,mem,p]
  · simp [RowsAgree,good,l,mem,p]
  · exact fun _ hz => hz.kept

private theorem minGuard_eval (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.evalNat p m s = s := by simp [minGuard,requireLt,Code.evalNat]

private theorem minGuard_safe (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.safeReadOnly w p m s ↔ if s 56 < s 59 then s 61 < s 62 else s 61 ≤ s 62 := by
  by_cases h : s 56 < s 59 <;> simp [minGuard,requireLt,Code.safeReadOnly,h]

private theorem minGuard_fit (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.relaxReject.safeReadOnly w p m s := by
  simp [minGuard,requireLt,Code.relaxReject,Code.safeReadOnly]

private theorem ifLtReject {x y : Reg} {body : Code} {s : Bank w} {m : Memory w}
    {good : Prop} {P : NatState → Prop} {cost : ℕ}
    (next : s x < s y → TestRun pub mac body s m cost good P) :
    TestRun pub mac (.ifLt x y body .reject) s m (cost+1) (s x < s y ∧ good) P := by
  constructor
  · rintro ⟨lt,g⟩
    obtain ⟨es,t,mt,r,cap,post⟩ := (next lt).complete g
    exact ⟨_,t,mt,Runs.ifLt (by simpa [lt] using r),
      show 1+traceCost es ≤ cost+1 by omega,post⟩
  · intro es t mt r
    cases r with
    | atom atomic _ _ => cases atomic
    | ifLt run =>
      by_cases lt : s x < s y
      · rw [ite_eq_left lt] at run
        obtain ⟨ok,post⟩ := (next lt).sound run
        exact ⟨⟨lt,ok⟩,post⟩
      · rw [ite_eq_right lt] at run
        cases run with | atom ha _ _ => cases ha

/-- Range-check the raw coordinate and certify its least-minimizer property against
the actual loaded totals. A bad tie or a surplus coordinate has no returning path. -/
theorem minimum_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac minimum s m (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2)
      (Least l (readings m)) (Kept (readings s) (readings m)) := by
  let mem := readings m
  let p := readings pub
  let l := layout p mem
  let V := mem (l.totals+l.chosen)
  let I := ScanState (readings s) mem l.coordinates l.totals l.chosen V
  let good j := if j < l.chosen then V < mem (l.totals+j) else V ≤ mem (l.totals+j)
  have step (i : ℕ) (hi : i < l.coordinates) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac minBody t mt minBody.slots (good i) (I (i+1)) := by
    have a : l.totals+i < 2^w := by have := fit.totals; change l.totals+l.coordinates ≤ _ at this; omega
    have count : l.coordinates < 2^w := (m (frameField p mem 63+4)).isLt
    have inc : i+1 < 2^w := by omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = l.totals := hs.left
    have h59 : readings t 59 = l.chosen := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have h61 : readings t 61 = V := hs.value
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, minGuard.relaxReject,
        .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        minGuard_eval,minGuard_fit,Code.evalNat,addressOp,addressOpFits,h56,h58,h60,a,inc]
    · simp (config := {decide := true}) [minBody,Code.block,minGuard_safe,Code.safeReadOnly,minGuard_eval,
        Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,h61,hm,a,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [minBody,Code.block,minGuard_eval,Code.evalNat,addressOp,
          h56,h58,h59,h60,h61]
      exact hs.limit
  have init := setup (mac := mac) false s m fit
  have tail (t : Bank w) (mt : Memory w)
      (hs : ScanState (readings s) mem l.coordinates l.totals l.chosen 0 0 (.ofWords t mt)) :
      TestRun pub mac (.ifLt 59 57 (.seq pivot (.whileLt 56 57 minBody)) .reject) t mt
        (pivot.slots+l.coordinates*(minBody.slots+1)+2)
        (Least l mem) (Kept (readings s) mem) := by
    have guard : t 59 < t 57 ↔ l.chosen < l.coordinates := by
      change readings t 59 < readings t 57 ↔ _
      rw [show readings t 59 = l.chosen from hs.right, show readings t 57 = l.coordinates from hs.limit]
    have next (valid : t 59 < t 57) :
        TestRun pub mac (.seq pivot (.whileLt 56 57 minBody)) t mt
          (pivot.slots + (l.coordinates*(minBody.slots+1)+1)) (∀ j < l.coordinates, good j)
          (Kept (readings s) mem) := by
      have range := guard.mp valid
      have a : l.totals+l.chosen < 2^w := by have := fit.totals; change l.totals+l.coordinates ≤ _ at this; omega
      have h58 : readings t 58 = l.totals := hs.left
      have h59 : readings t 59 = l.chosen := hs.right
      have hm : readings mt = mem := hs.kept.1
      have loadPivot : TestRun pub mac pivot t mt pivot.slots True (I 0) := by
        apply readTest _ t mt _ _ (by decide)
        · change pivot.safeReadOnly _ _ _ _
          simp [pivot,Code.block,Code.safeReadOnly,addressOpFits,h58,h59,a]
        · simp [pivot,Code.block,Code.safeReadOnly,addressOpFits,h58,h59,a]
        · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
            simp (config := {decide := true}) [pivot,Code.block,Code.evalNat,addressOp,h58,h59,hm,V] <;>
              first | exact hs.cursor | exact hs.limit | exact hs.one
      apply (loadPivot.seq fun z mz hz => test_counted_loop 56 57 minBody l.coordinates
          (fun _ => minBody.slots) good I (fun _ _ hz => ⟨hz.cursor,hz.limit⟩) step 0 (Nat.zero_le _)
          z mz hz).mono
      · simp
      · simp
      · exact fun _ hz => hz.kept
    exact (ifLtReject next).mono (by omega) (by rw [guard]; rfl) (fun _ hz => hz)
  apply (init.seq tail).mono (by simp [l,p,mem,Nat.add_assoc]) (by simp [l,p,mem]) (fun _ hz => hz)

/-- The fixed code returns exactly on matching row declarations and a correctly
tie-broken minimizing coordinate. Its cost is linear in the two scan lengths. -/
theorem check_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac check s m
      (rowSetup.slots + l.entries*(rowBody.slots+1)+1 +
       (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2))
      (RowsAgree l (readings m) ∧ Least l (readings m)) (Kept (readings s) (readings m)) := by
  have rowsPass := rows_run (mac := mac) s m fit
  apply rowsPass.seq
  intro t mt kept
  have hm : readings mt = readings m := kept.1
  have room : Fits w (readings pub) (readings mt) := hm ▸ fit
  have run := minimum_run (mac := mac) t mt room
  apply run.mono (by simp only [hm]; rfl) (by simp only [hm]) ?_
  intro z hz
  exact ⟨hz.1.trans hm,fun j hj => (hz.2 j hj).trans (kept.2 j hj)⟩

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end
