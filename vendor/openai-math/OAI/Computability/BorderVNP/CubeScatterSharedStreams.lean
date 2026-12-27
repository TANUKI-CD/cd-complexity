-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm
import OAI.Computability.BorderVNP.CubeScatterPaddingSetup
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.CubeLabelNetworkRun
import OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
import OAI.Computability.BorderVNP.CubeISAPacketTally
import OAI.Computability.BorderVNP.CubeGroupChargeBounds

-- OAI/Computability/BorderVNP/CubeScatterSingletonRun.lean
section

/-! # Complete singleton callback and uniqueness of the physical guess trace -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Positions in the actual bank interval, using the current row's group equality. -/
def singlePositions (same : Bool) (bs : List Bool) : List Position :=
  bs.map (if same then Position.localBit else Position.crossing)

/-- A diagonal singleton family consumes no routed crossing bits. An off-diagonal
family consumes its full width, in endpoint-label order. -/
theorem single_advance (same : Bool) (bs : List Bool) (c : Cursor) :
    advance (singlePositions same bs) c =
      ⟨c.selector,c.crossing+(if same then 0 else bs.length),c.dest+bs.length⟩ := by
  rw [advance_counts]
  cases same <;> induction bs with
    | nil => simp [singlePositions]
    | cons x xs ih =>
      simp [singlePositions] at ih
      simp [singlePositions,List.filterMap_cons,Position.selectorBit,Position.crossBit]

/-- Complete singleton execution, including two actual frame reads, destination
arithmetic, the public diagonal test and all guessed or copied bit stores. -/
theorem scatterSingle_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ) (bs : List Bool)
    (bank alphabet u v sel cross : ℕ) (r : Bank w) (m : Memory w)
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = bs.length)
    (rsel : r 36 = word w sel) (rcross : r 37 = word w cross)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet bs.length u v+bs.length < 2^w)
    (input : Prepared src (singlePositions (decide (r 14 = r 15)) bs)
      ⟨sel,cross,singleBase bank alphabet bs.length u v⟩ m) :
    let ps := singlePositions (decide (r 14 = r 15)) bs
    let c : Cursor := ⟨sel,cross,singleBase bank alphabet bs.length u v⟩
    ∃ t es, Runs pub mac scatterSingle r m es t (image ps c.dest m) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ startSingle.slots+5*bs.length+2 ∧ (advance ps c).loaded t ∧
      ∀ j : Reg, j ∉ ([36,37,38,55,56,57,59,60,62,63] : List Reg) → t j = r j := by
  intro ps c
  obtain ⟨pre,t0,run,cost,h38,h57,h59,keep⟩ :=
    startSingle_run pub mac r m bank alphabet bs.length u v ru rv rl alphabetAt bankAt frameFit keyFit destFit
  let ds := ps.map Position.digit
  let final := result ds t0 m
  let path := walkTrace ds t0 m
  have hc : c.loaded t0 := ⟨(keep 36 (by decide)).trans rsel,(keep 37 (by decide)).trans rcross,h38,h59⟩
  have modes : ds.map Digit.mode =
      List.replicate bs.length (if t0 14 = t0 15 then Mode.privateBit else Mode.crossing) := by
    rw [keep 14 (by decide),keep 15 (by decide)]
    by_cases eq : r 14 = r 15 <;> simp [ds,ps,singlePositions,eq,List.map_map,Function.comp_def,Position.digit,Digit.mode]
  obtain ⟨ready,img,regs⟩ := result_image src ps c t0 m hc input
  have body : Runs pub mac singleBody t0 m (tick w::path) final.bank final.mem :=
    (singleBody_iff bs.length c.dest t0 m h59 h38 h57 destFit).mpr ⟨ds,modes,rfl,rfl,rfl⟩
  have headEvents := run.unsigned_events (by decide)
  have head : TraceOK pre [] pre.length := ⟨rfl,by
    apply List.flatMap_eq_nil_iff.mpr
    exact fun e he => (headEvents e he).1, fun e he => (headEvents e he).2⟩
  obtain ⟨trace,bound⟩ := walk_cost ds t0 m
  have len : ds.length = bs.length := by simp [ds,ps,singlePositions]
  refine ⟨final.bank,pre++(tick w::path),img ▸ run.seq body,?_,?_,ready,?_⟩
  · simpa [path] using head.append trace.cons_tick
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre + (1+traceCost path) ≤ _
    change traceCost path ≤ 5*ds.length+1 at bound
    rw [len] at bound
    omega
  · intro j hj
    simp at hj
    exact (regs j (by simp [hj])).trans (keep j (by simp [hj]))

/-- Even for arbitrary returning runs, a fixed sequence of private bits fixes the
registers, memory and all probe events of the entire singleton callback. -/
theorem scatterSingle_unique {r : Bank w} {m : Memory w} {bank alphabet u v len : ℕ}
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) {es fs t mt t' mt'}
    (he : Runs pub mac scatterSingle r m es t mt) (hf : Runs pub mac scatterSingle r m fs t' mt')
    (choices : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨pre,t0,run,_,h38,h57,h59,_⟩ :=
    startSingle_run pub mac r m bank alphabet len u v ru rv rl alphabetAt bankAt frameFit keyFit destFit
  obtain ⟨_,_,_,_,rfl,p₁,b₁⟩ := Runs.seq_iff.mp he
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (by decide) p₁
  obtain ⟨_,_,_,_,rfl,p₂,b₂⟩ := Runs.seq_iff.mp hf
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (by decide) p₂
  obtain ⟨xs,hxs,rfl,rfl,rfl⟩ := (singleBody_iff len _ _ _ h59 h38 h57 destFit).mp b₁
  obtain ⟨ys,hys,rfl,rfl,rfl⟩ := (singleBody_iff len _ _ _ h59 h38 h57 destFit).mp b₂
  have a := (walk_cost xs t0 m).1.2.1
  have b := (walk_cost ys t0 m).1.2.1
  simp only [List.flatMap_append,List.flatMap_cons,List.append_cancel_left_eq] at choices
  have eq := choices_injective (hxs.trans hys.symm) (a.symm.trans (choices.trans b))
  subst ys
  exact ⟨rfl,rfl,rfl⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedSingleRowModel.lean
section

/-! # Exact source cursors and memory of a physical singleton row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

/-- A row of singleton trials fixes one ordered symbol pair and visits all remaining label digits.
Each pair that shares a coordinate has its own interval of singleton bits. -/
structure SingleRowData (n d len : ℕ) where
  /-- Coordinate at which the two symbols are fixed. -/
  axis : Fin (n+1)
  /-- Source symbol at the grouping coordinate. -/
  left : Fin d
  /-- Destination symbol at the grouping coordinate. -/
  right : Fin d
  /-- Absolute start of the global singleton reservation. -/
  bank : ℕ
  /-- Next selector address at entry. Singleton visits leave this cursor in place. -/
  selector : ℕ
  /-- Next address in the shared crossing stream at entry. -/
  crossing : ℕ
  /-- Prescribed bits at actual ordered endpoint labels. -/
  value : Label (n+1) d × Label (n+1) d → Fin len → Bool

namespace SingleRowData

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- A candidate is active precisely when the reconstructed endpoint labels share a coordinate. -/
abbrev selected (t : Fin (singlePairTrials n d)) := singleTrialValid D.axis D.left D.right t

/-- Actual endpoint labels of a candidate. -/
def pair (t : Fin (singlePairTrials n d)) : Label (n+1) d × Label (n+1) d :=
  (singleOrderedPairs D.axis D.left D.right t).val

/-- Consecutive bits at one endpoint pair, in the native ordinal order. -/
def bits (t : Fin (singlePairTrials n d)) := List.ofFn (D.value (D.pair t))

/-- Source mode of each singleton slot is determined by group equality. -/
def positions (t : Fin (singlePairTrials n d)) :=
  singlePositions (decide (D.left = D.right)) (D.bits t)

/-- Label codes returned by the physical candidate preparation. -/
def codes (t : Fin (singlePairTrials n d)) : ℕ × ℕ :=
  ((finFunctionFinEquiv (D.pair t).1).val,(finFunctionFinEquiv (D.pair t).2).val)

/-- Address of this candidate's interval in the complete ordered label-pair reservation. -/
def address (t : Fin (singlePairTrials n d)) :=
  singleBase D.bank (d^(n+1)) len (D.codes t).1 (D.codes t).2

/-- Number of shared crossing words consumed at a selected pair. -/
def crossWords := if D.left = D.right then 0 else len

/-- Crossing cursor and full memory after the first `k` trials of this ordered symbol row. -/
def before (m : Memory w) : ℕ → ℕ × Memory w
  | 0 => (D.crossing,m)
  | k+1 =>
    let prev := before m k
    if ht : k < singlePairTrials n d then
      let t := (⟨k,ht⟩ : Fin (singlePairTrials n d))
      if D.selected t then (prev.1+D.crossWords,image (D.positions t) (D.address t) prev.2)
      else prev
    else prev

/-- The step at a selected row index advances the shared stream by its width and performs
the actual local or copied stores. -/
theorem before_visit (m : Memory w) (t : Fin (singlePairTrials n d)) (h : D.selected t) :
    D.before m (t.val+1) = ((D.before m t.val).1+D.crossWords,
      image (D.positions t) (D.address t) (D.before m t.val).2) := by
  simp only [before,t.isLt,dite_true,Fin.eta,h,ite_true]

/-- A rejected candidate performs no stores and consumes no crossing word. -/
theorem before_skip (m : Memory w) (t : Fin (singlePairTrials n d)) (h : ¬D.selected t) :
    D.before m (t.val+1) = D.before m t.val := by
  simp only [before,t.isLt,dite_true,Fin.eta,h,ite_false]

/-- Initial routed input and address separation for all selected families. -/
def PreparedRow (src : Set ℕ) (m : Memory w) : Prop :=
  ∀ t, D.selected t → Prepared src (D.positions t)
    ⟨D.selector,(D.before m t.val).1,D.address t⟩ m

/-- Every prefix of the native stores preserves the routed input and the frame data in
the source region, including prefixes ending at rejected digit trials. -/
theorem before_source {src : Set ℕ} (m : Memory w) (prepared : D.PreparedRow src m) (k : ℕ) :
    ∀ j ∈ src, (D.before m k).2 j = m j := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro j hj
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        have ready := prepared_congr _ _ _ _ ih (prepared t yes)
        exact (ready.image_source hj).trans (ih j hj)
      · rw [D.before_skip m t yes]
        exact ih j hj
    · simpa only [before,hk,dite_false] using ih j hj

/-- The two label codes, their paired key and the exclusive end of their interval fit in the
full label-square allocation. This covers zero-length singleton intervals too. -/
theorem fits {limit : ℕ} (t : Fin (singlePairTrials n d))
    (keys : d^(n+1)*d^(n+1) ≤ limit) (allocation : D.bank+d^(n+1)*d^(n+1)*len < limit) :
    (D.codes t).1 < limit ∧ (D.codes t).2 < limit ∧
      (D.codes t).1*d^(n+1)+(D.codes t).2 < limit ∧ D.address t+len < limit := by
  let A := d^(n+1)
  let a := finFunctionFinEquiv (D.pair t).1
  let b := finFunctionFinEquiv (D.pair t).2
  have pos : 0 < A := pow_pos (Nat.zero_lt_of_lt D.left.isLt) _
  have key : a.val*A+b.val < A*A := by
    have hh := (finProdFinEquiv (a,b)).isLt
    change b.val+A*a.val < A*A at hh
    simpa only [Nat.add_comm,Nat.mul_comm] using hh
  have scale : A ≤ A*A := Nat.le_mul_of_pos_right A pos
  have last : (a.val*A+b.val+1)*len ≤ A*A*len := Nat.mul_le_mul_right len key
  change a.val < limit ∧ b.val < limit ∧ a.val*A+b.val < limit ∧ D.bank+(a.val*A+b.val)*len+len < limit
  change D.bank + A*A*len < limit at allocation
  rw [Nat.add_mul,Nat.one_mul] at last
  exact ⟨a.isLt.trans_le (scale.trans keys),b.isLt.trans_le (scale.trans keys),key.trans_le keys,by omega⟩

end SingleRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedScatterSingleRow.lean
section

/-! # Actual native scatter through the full singleton-candidate row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM Finset

variable {w n d len : ℕ} (D : SingleRowData n d len)

/-- Fixed ABI of the singleton-row loop on entry. -/
structure Entry (s : Bank w) : Prop where
  /-- Constant zero. -/
  zero : readings s 0 = 0
  /-- Unit word used by the trial counter. -/
  one : readings s 1 = 1
  /-- Symbol alphabet. -/
  radix : readings s 10 = d
  /-- Number of complete tails after fixing one coordinate. -/
  tails : readings s 11 = d^n
  /-- Place value of the grouping symbol. -/
  place : readings s 12 = d^D.axis.val
  /-- Ordered source symbol. -/
  left : readings s 14 = D.left.val
  /-- Ordered destination symbol. -/
  right : readings s 15 = D.right.val
  /-- Starting trial index. -/
  start : readings s 18 = 0
  /-- Number of ordered pair trials. -/
  bound : readings s 19 = singlePairTrials n d
  /-- Width of one singleton interval. -/
  width : readings s 21 = len
  /-- Routed selector cursor at row entry. -/
  selector : s 36 = word w D.selector
  /-- Routed crossing cursor at row entry. -/
  crossing : s 37 = word w D.crossing

/-- Physical state reached after the first `k` ordered label candidates. -/
structure At (initial : Bank w) (mem : Memory w) (k : ℕ) (s : Bank w) (m : Memory w) : Prop where
  /-- All persistent low registers survive except the actual trial counter. -/
  low : ∀ j : Reg, j.val < 24 → j ≠ 18 → s j = initial j
  /-- Word-sized trial cursor. -/
  trial : readings s 18 = k
  /-- The singleton scan consumes no selector words. -/
  selector : s 36 = word w D.selector
  /-- Crossing consumption of exactly the preceding selected off-diagonal intervals. -/
  crossing : s 37 = word w (D.before mem k).1
  /-- Exact sequence of writes from all prior accepted families. -/
  memory : m = (D.before mem k).2

private theorem bump {initial s : Bank w} {mem m : Memory w} {k : ℕ} (one : readings s 1 = 1)
    (trial : readings s 18 = k) (cap : k+1 < 2^w) (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → s j = initial j)
    (sel : s 36 = word w D.selector) (cross : s 37 = word w (D.before mem (k+1)).1)
    (hm : m = (D.before mem (k+1)).2) : D.At initial mem (k+1) (bumpBank s 18) m := by
  have fits : (s 18).val + (s 1).val < 2^w := by
    change readings s 18 + readings s 1 < _
    rwa [trial,one]
  refine ⟨fun j hj hn => (Function.update_of_ne hn ..).trans (low j hj hn),?_,sel,cross,hm⟩
  change ((Function.update s 18 (s 18 + s 1)) 18).val = k+1
  rw [Function.update_self,Fin.val_add_eq_of_add_lt fits]
  exact congrArg₂ Nat.add trial one

/-- Private bits consumed by one family: all its singleton bits on the diagonal, none across
distinct groups. -/
def localBits (t : Fin (singlePairTrials n d)) :=
  ((D.positions t).map Position.digit).flatMap Digit.choices

/-- Whole native singleton-row scan. Rejected candidates consume no private bit. Every selected
pair scatters the prescribed bits at its real mixed-radix address, advancing the shared stream
only for distinct groups. The complete bound charges the bit loop only at selected pairs. -/
theorem scatterRow_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (initial : Bank w) (m₀ : Memory w) (entry : D.Entry initial)
    (prepared : D.PreparedRow src m₀) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m₀ ((pub 0).val+56) = d^(n+1)) (bankAt : readings m₀ ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : d^(n+1)*d^(n+1) ≤ 2^w)
    (allocation : D.bank+d^(n+1)*d^(n+1)*len < 2^w) :
    TraceRun pub mac (rowLoop (singleCandidate n) scatterSingle) initial m₀
      (rowChoices D.selected D.localBits)
      ((∑ t : Fin (singlePairTrials n d), (6*n+17+3 + if D.selected t then startSingle.slots+5*len+2 else 1))+1)
      (D.At initial m₀ (singlePairTrials n d)) := by
  let N := singlePairTrials n d
  let I := D.At initial m₀
  let P (t : Fin N) (r : Bank w) (m : Memory w) := I t.val r m ∧
    readings r 24 = (D.codes t).1 ∧ readings r 25 = (D.codes t).2 ∧
    readings r 40 = if D.selected t then 1 else 0
  have cap : N < 2^w := by
    change singlePairTrials n d < _
    rw [← entry.bound]
    exact (initial 19).isLt
  have regs k r m (hi : I k r m) : readings r 18 = k ∧ readings r 19 = N :=
    ⟨hi.trial,(congrArg Fin.val (hi.low 19 (by decide) (by decide))).trans entry.bound⟩
  have prepare (t : Fin N) r m (hi : I t.val r m) :
      TraceRun pub mac (singleCandidate n) r m [] (6*n+17) (P t) := by
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    obtain ⟨fitL,fitR,_,_⟩ := D.fits t keys allocation
    obtain ⟨es,y,my,run,cost,addrL,addrR,flag,keep,unchanged⟩ := singleCandidate_run pub mac r m D.axis D.left D.right t
      ((low 0 (by decide) (by decide)).trans entry.zero) ((low 1 (by decide) (by decide)).trans entry.one)
      ((low 10 (by decide) (by decide)).trans entry.radix) ((low 11 (by decide) (by decide)).trans entry.tails)
      ((low 12 (by decide) (by decide)).trans entry.place) ((low 14 (by decide) (by decide)).trans entry.left)
      ((low 15 (by decide) (by decide)).trans entry.right) hi.trial fitL fitR
    have frame := singleCandidate_frame n
    have events := run.unsigned_events frame.1
    refine ⟨es,y,my,run,⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (events e he).1),
      fun e he => (events e he).2⟩,cost,?_,addrL,addrR,flag⟩
    exact ⟨fun j hj hn => (Fin.ext (keep j hj)).trans (hi.low j hj hn),(keep 18 (by decide)).trans hi.trial,
      (run.keepsReg frame.2.1).trans hi.selector,(run.keepsReg frame.2.2).trans hi.crossing,
      (funext fun j => Fin.ext (congrFun unchanged j)).trans hi.memory⟩
  have flag t r m (hp : P t r m) : r 40 = r 1 ↔ D.selected t := by
    obtain ⟨hi,_,_,flag⟩ := hp
    have unit : readings r 1 = 1 := (congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans entry.one
    rw [Fin.ext_iff]
    change readings r 40 = readings r 1 ↔ _
    by_cases h : D.selected t <;> simp [flag,unit,h]
  have visit (t : Fin N) (yes : D.selected t) r m (hp : P t r m) :
      TraceRun pub mac scatterSingle r m (D.localBits t) (startSingle.slots+5*len+2)
        (fun y my => I (t.val+1) (bumpBank y 18) my) := by
    obtain ⟨hi,left,right,_⟩ := hp
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have same : decide (r 14 = r 15) = decide (D.left = D.right) := by
      rw [decide_eq_decide,Fin.ext_iff,Fin.ext_iff]
      change readings r 14 = readings r 15 ↔ _
      rw [show readings r 14 = D.left.val from (low 14 (by decide) (by decide)).trans entry.left,
        show readings r 15 = D.right.val from (low 15 (by decide) (by decide)).trans entry.right]
    have width : (D.bits t).length = len := List.length_ofFn
    have source (j : ℕ) (hj : j ∈ src) : m j = m₀ j :=
      (congrFun hi.memory j).trans (D.before_source m₀ prepared t.val j hj)
    have ready := prepared_congr _ _ _ _ source (prepared t yes)
    obtain ⟨_,_,keyFit,allocFit⟩ := D.fits t keys allocation
    have destFit : singleBase D.bank (d^(n+1)) (D.bits t).length (D.codes t).1 (D.codes t).2+(D.bits t).length < 2^w := by
      simpa only [width,address] using allocFit
    have input : Prepared src (singlePositions (decide (r 14 = r 15)) (D.bits t))
        ⟨D.selector,(D.before m₀ t.val).1,singleBase D.bank (d^(n+1)) (D.bits t).length (D.codes t).1 (D.codes t).2⟩ m := by
      simpa only [same,width,positions,address] using ready
    obtain ⟨y,es,run,trace,cost,cursor,stable⟩ := scatterSingle_run pub mac src (D.bits t) D.bank (d^(n+1))
      (D.codes t).1 (D.codes t).2 D.selector (D.before m₀ t.val).1 r m left right
      ((low 21 (by decide) (by decide)).trans (entry.width.trans width.symm)) hi.selector hi.crossing
      ((congrArg Fin.val (source _ frameZ)).trans zAt) ((congrArg Fin.val (source _ frameBank)).trans bankAt)
      frameFit keyFit destFit input
    have keep (j : Reg) (hj : j.val < 24) : y j = r j :=
      stable j ((by decide : ∀ j : Reg, j.val < 24 → j ∉ ([36,37,38,55,56,57,59,60,62,63] : List Reg)) j hj)
    rw [single_advance,same,width] at cursor
    refine ⟨es,y,_,run,by simpa only [localBits,positions,same] using trace,by simpa only [width] using cost,?_⟩
    apply D.bump ((congrArg Fin.val (keep 1 (by decide))).trans ((low 1 (by decide) (by decide)).trans entry.one))
      ((congrArg Fin.val (keep 18 (by decide))).trans hi.trial) (Nat.succ_le_of_lt t.isLt |>.trans_lt cap)
      (fun j hj hn => (keep j hj).trans (hi.low j hj hn)) cursor.1
    · rw [D.before_visit m₀ t yes]
      simpa only [crossWords,decide_eq_true_eq] using cursor.2.1
    · rw [D.before_visit m₀ t yes]
      simp only [same,width,positions,address,hi.memory]
  have skip (t : Fin N) (no : ¬D.selected t) r m (hp : P t r m) : I (t.val+1) (bumpBank r 18) m := by
    have hi := hp.1
    apply D.bump ((congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans entry.one) hi.trial
      (Nat.succ_le_of_lt t.isLt |>.trans_lt cap) hi.low hi.selector
    · simpa only [D.before_skip m₀ t no] using hi.crossing
    · simpa only [D.before_skip m₀ t no] using hi.memory
  exact traceRow_run (singleCandidate n) scatterSingle (6*n+17) D.selected D.localBits
    (fun _ => startSingle.slots+5*len+2) I P regs prepare flag visit skip initial m₀
    ⟨fun _ _ _ => rfl,entry.start,entry.selector,entry.crossing,rfl⟩

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedStageFrame.lean
section

/-! # Transfer of the outer pair-loop state across an addressed scatter stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Owned

/-- Fixed control registers retained by every complete side of a pair, including
the two outer-loop registers and the growing vertex directory cursor. -/
abbrev Control (j : Reg) : Prop := j ∈ ([0,1,3,4,7,14,15,22,23] : List Reg)

/-- Word equality of all outer control registers. -/
def Keeps {w : ℕ} (u v : Bank w) : Prop := ∀ j, Control j → v j = u j

/-- Inputs whose actual addresses must remain resident between row stages. -/
structure Protected (l : OwnedRowSetup.Layout) (n frame : ℕ) (src : Set ℕ) : Prop where
  /-- Only the five primary scalar words actually loaded by the adapter. -/
  fields : ∀ j ∈ [59,60,61,62,63], frame+j ∈ src
  /-- The block count and packet-bank pointer of the secondary header. -/
  secondary : l.header+7 ∈ src ∧ l.header+8 ∈ src
  /-- Power entries for all possible chosen axes. -/
  powers : ∀ j ≤ n, l.power+j ∈ src

/-- The frame addresses remain loaded after any scatter retaining the protected words. -/
theorem Protected.loaded {w n : ℕ} {l : OwnedRowSetup.Layout} {pub : Arg → Word w} {src : Set ℕ}
    (protect : Protected l n (pub 0).val src) {m mu : Memory w}
    (h : l.Loaded n (readings pub) (readings m)) (keep : ∀ j ∈ src, mu j = m j) :
    l.Loaded n (readings pub) (readings mu) := by
  have field (j : ℕ) (hj : j ∈ [59,60,61,62,63]) :
      frameField (readings pub) (readings mu) j = frameField (readings pub) (readings m) j :=
    congrArg Fin.val (keep _ (protect.fields j hj))
  exact ⟨(field 59 (by decide)).trans h.d,(field 60 (by decide)).trans h.axes,
    (field 61 (by decide)).trans h.bc,(field 62 (by decide)).trans h.power,
    (field 63 (by decide)).trans h.header,(congrArg Fin.val (keep _ protect.secondary.1)).trans h.blocks,
    (congrArg Fin.val (keep _ protect.secondary.2)).trans h.bank,fun j hj =>
      (congrArg Fin.val (keep _ (protect.powers j hj))).trans (h.powers j hj)⟩

/-- Symbol and grouping inputs left by the outer pair scan. -/
structure Entry {w n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (r : Bank w) : Prop where
  /-- Zero word. -/
  zero : readings r 0 = 0
  /-- Unit word. -/
  one : readings r 1 = 1
  /-- Selected grouping coordinate. -/
  axis : readings r 4 = i.val
  /-- First symbol in this pass. -/
  left : readings r 14 = a.val
  /-- Second symbol in this pass. -/
  right : readings r 15 = b.val

/-- Restore the entry state from the actual persistent control words. -/
theorem Entry.keep {w n d : ℕ} {i : Fin (n+1)} {a b : Fin d} {r t : Bank w}
    (h : Entry i a b r) (keep : Keeps r t) : Entry i a b t :=
  ⟨(congrArg Fin.val (keep 0 (by decide))).trans h.zero,(congrArg Fin.val (keep 1 (by decide))).trans h.one,
    (congrArg Fin.val (keep 4 (by decide))).trans h.axis,(congrArg Fin.val (keep 14 (by decide))).trans h.left,
    (congrArg Fin.val (keep 15 (by decide))).trans h.right⟩

/-- Preserve the external control words through both a setup and a full native scatter loop. -/
theorem keeps_setup_loop {w : ℕ} {r u t : Bank w}
    (first : ∀ j, OwnedRowSetup.Held j → readings u j = readings r j)
    (second : ∀ j : Reg, j.val < 24 → j ≠ 18 → t j = u j) : Keeps r t := by
  intro j hj
  have props := (by decide : ∀ j : Reg, Control j → j.val < 24 ∧ j ≠ 18 ∧ OwnedRowSetup.Held j) j hj
  exact (second j props.1 props.2.1).trans (Fin.ext (first j props.2.2))

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedSingleStage.lean
section

/-! # One complete oriented singleton stage with its actual frame setup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- Addressed setup followed by the entire owned singleton pass. -/
def singleStage (n : ℕ) : Code := .seq OwnedRowSetup.single (rowLoop (singleCandidate n) scatterSingle)

/-- All private choices, memory and routed cursors of one oriented pass, as
returned from its actual scalar frame and current outer-loop control registers. -/
theorem singleStage_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.left D.right r)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (prepared : D.PreparedRow src m) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : D.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w) :
    TraceRun pub mac (singleStage n) r m (rowChoices D.selected D.localBits)
      (OwnedRowSetup.single.slots +
        ((∑ t : Fin (singlePairTrials n l.d), (6*n+20+if D.selected t then startSingle.slots+5*(l.blocks*l.bc)+2 else 1))+1))
      (fun t mt => Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w (D.before m (singlePairTrials n l.d)).1 ∧
        mt = (D.before m (singlePairTrials n l.d)).2) := by
  have first := traceRun_unsigned (OwnedRowSetup.single_run pub mac r m l D.axis D.left D.right
    loaded fit entry.zero entry.one entry.axis entry.left entry.right) (by decide)
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w D.selector ∧
    t 37 = word w (D.before m (singlePairTrials n l.d)).1 ∧ mt = (D.before m (singlePairTrials n l.d)).2
  have run := first.seq (Q := post) (fun u mu h => by
    obtain ⟨⟨r0,r1,r10,r11,r12,r14,r15,r18,r19⟩,_,r21,hold,hm⟩ := h
    have eqmem : mu = m := funext fun j => Fin.ext (congrFun hm j)
    subst mu
    have en : D.Entry u := ⟨r0,r1,r10,r11,r12,r14,r15,r18,r19,r21,
      (Fin.ext (hold 36 (by decide))).trans sel,(Fin.ext (hold 37 (by decide))).trans cross⟩
    apply (D.scatterRow_run pub mac src u m en prepared frameZ frameBank zAt bankAt frameFit keys allocation).mono le_rfl
    intro t mt h
    exact ⟨keeps_setup_loop hold h.low,h.selector,h.crossing,h.memory⟩)
  simpa only [singleStage,post,List.nil_append,show 6*n+17+3 = 6*n+20 by omega] using run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedDoubleStage.lean
section

/-! # Both oriented singleton scatters on an unordered group row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- Reverse the symbol registers for the second pass and restore them before returning to the
outer pair loop. -/
def doubleStage (n : ℕ) : Code := .seq (singleStage n) (.seq OwnedRowSetup.swap (.seq (singleStage n) OwnedRowSetup.swap))

/-- Tick allowance of one fully addressed singleton scatter stage. -/
def singleStageCost {n d len : ℕ} (D : SingleRowData n d len) :=
  OwnedRowSetup.single.slots +
    ((∑ t : Fin (singlePairTrials n d), (6*n+20+if D.selected t then startSingle.slots+5*len+2 else 1))+1)

private structure Reversed {w : ℕ} (r t : Bank w) : Prop where
  left : t 14 = r 15
  right : t 15 = r 14
  keep : ∀ j : Reg, j ≠ 14 → j ≠ 15 → j ≠ 54 → t j = r j

private theorem swapTrace {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) :
    TraceRun pub mac OwnedRowSetup.swap r m [] 3 (fun t mt => Reversed r t ∧ mt = m) := by
  apply (traceRun_unsigned (OwnedRowSetup.swap_run pub mac r m) (by decide)).mono le_rfl
  rintro t mt ⟨a,b,kept,mem⟩
  exact ⟨⟨Fin.ext a,Fin.ext b,fun j h1 h2 h3 => Fin.ext (kept j h1 h2 h3)⟩,
    funext fun j => Fin.ext (congrFun mem j)⟩

private theorem reverseEntry {w n d : ℕ} {i : Fin (n+1)} {a b : Fin d} {r t : Bank w}
    (entry : Entry i a b r) (rev : Reversed r t) : Entry i b a t :=
  ⟨(congrArg Fin.val (rev.keep 0 (by decide) (by decide) (by decide))).trans entry.zero,
    (congrArg Fin.val (rev.keep 1 (by decide) (by decide) (by decide))).trans entry.one,
    (congrArg Fin.val (rev.keep 4 (by decide) (by decide) (by decide))).trans entry.axis,
    (congrArg Fin.val rev.left).trans entry.right,(congrArg Fin.val rev.right).trans entry.left⟩

private theorem reverse_twice {w : ℕ} {r a b c t : Bank w}
    (first : Keeps r a) (swapA : Reversed a b) (second : Keeps b c) (swapB : Reversed c t) : Keeps r t := by
  intro j hj
  by_cases left : j = 14
  · subst j
    exact swapB.left.trans ((second 15 (by decide)).trans (swapA.right.trans (first 14 (by decide))))
  by_cases right : j = 15
  · subst j
    exact swapB.right.trans ((second 14 (by decide)).trans (swapA.left.trans (first 15 (by decide))))
  have scratch : j ≠ 54 := (by decide : ∀ j : Reg, Control j → j ≠ 54) j hj
  exact (swapB.keep j left right scratch).trans
    ((second j hj).trans ((swapA.keep j left right scratch).trans (first j hj)))

/-- Both orientations of one group-pair row, starting from its real frame and current physical
memory. The shared cursors pass directly from one stage to the next, all caller control words
are restored, and the ending memory is the two successive native scatter images. -/
theorem doubleStage_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (first second : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry first.axis first.left first.right r)
    (axis : second.axis = first.axis) (left : second.left = first.right) (right : second.right = first.left)
    (sameBank : second.bank = first.bank) (sameSel : second.selector = first.selector)
    (nextCross : second.crossing = (first.before m (singlePairTrials n l.d)).1)
    (sel : r 36 = word w first.selector) (cross : r 37 = word w first.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (protect : Protected l n (pub 0).val src)
    (preparedA : first.PreparedRow src m) (preparedB : second.PreparedRow src (first.before m (singlePairTrials n l.d)).2)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = first.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : first.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w) :
    let endA := first.before m (singlePairTrials n l.d)
    let endB := second.before endA.2 (singlePairTrials n l.d)
    TraceRun pub mac (doubleStage n) r m
      (rowChoices first.selected first.localBits ++ rowChoices second.selected second.localBits)
      (singleStageCost first + (3 + (singleStageCost second + 3)))
      (fun t mt => Keeps r t ∧ t 36 = word w first.selector ∧ t 37 = word w endB.1 ∧ mt = endB.2) := by
  intro endA endB
  let Q (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w first.selector ∧ t 37 = word w endB.1 ∧ mt = endB.2
  have source (j : ℕ) (hj : j ∈ src) : endA.2 j = m j := first.before_source m preparedA _ j hj
  have loadB := protect.loaded loaded source
  have zB := (congrArg Fin.val (source _ frameZ)).trans zAt
  have bankB := (congrArg Fin.val (source _ frameBank)).trans (bankAt.trans sameBank.symm)
  have allocB : second.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w := sameBank ▸ allocation
  have initial := singleStage_run pub mac l first src r m entry sel cross loaded fit preparedA frameZ frameBank
    zAt bankAt frameFit keys allocation
  have all := initial.seq (Q := Q) (cs := rowChoices second.selected second.localBits)
    (k := 3+(singleStageCost second+3)) (fun a ma ha => by
      obtain ⟨keepA,asel,across,memA⟩ := ha
      subst ma
      apply (swapTrace pub mac a endA.2).seq (cs := rowChoices second.selected second.localBits)
        (k := singleStageCost second+3)
      rintro b mb ⟨swA,rfl⟩
      have en : Entry second.axis second.left second.right b := by
        rw [axis,left,right]
        exact reverseEntry (entry.keep keepA) swA
      have bsel := (swA.keep 36 (by decide) (by decide) (by decide)).trans (asel.trans (congrArg (word w) sameSel.symm))
      have bcross := (swA.keep 37 (by decide) (by decide) (by decide)).trans (across.trans (congrArg (word w) nextCross.symm))
      have visitB := singleStage_run pub mac l second src b endA.2 en bsel bcross loadB fit preparedB frameZ frameBank
        zB bankB frameFit keys allocB
      have finish := visitB.seq (Q := Q) (cs := []) (k := 3) (fun c mc hc => by
        obtain ⟨keepB,csel,ccross,memB⟩ := hc
        apply (swapTrace pub mac c mc).mono le_rfl
        rintro t mt ⟨swB,rfl⟩
        exact ⟨reverse_twice keepA swA keepB swB,
          (swB.keep 36 (by decide) (by decide) (by decide)).trans (csel.trans (congrArg (word w) sameSel)),
          (swB.keep 37 (by decide) (by decide) (by decide)).trans ccross,memB⟩)
      simpa only [singleStageCost,List.append_nil] using finish)
  exact all

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterSingletonReadback.lean
section

/-! # Reading back the singleton banks after an owned row scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open Physical Physical.Owned RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

open scoped Classical

variable {n d len w : ℕ} (D : SingleRowData n d len)

private abbrev Pair (n d : ℕ) := Label (n+1) d × Label (n+1) d

private def key {n d : ℕ} (p : Pair n d) :=
  (finFunctionFinEquiv p.1).val*d^(n+1)+(finFunctionFinEquiv p.2).val

private theorem key_val {n d : ℕ} (p : Pair n d) :
    key p = (finProdFinEquiv (finFunctionFinEquiv p.1,finFunctionFinEquiv p.2)).val := by
  dsimp [key,finProdFinEquiv]
  ac_rfl

private theorem key_inj {n d : ℕ} : Function.Injective (key (n := n) (d := d)) := by
  intro p q he
  rw [key_val,key_val] at he
  have h := finProdFinEquiv.injective (Fin.ext he)
  exact Prod.ext (finFunctionFinEquiv.injective (congrArg Prod.fst h))
    (finFunctionFinEquiv.injective (congrArg Prod.snd h))

/-- Native word address of a particular bit in the singleton bank of an ordered pair of labels. -/
def slotAddress (p : Label (n+1) d × Label (n+1) d) (j : Fin len) : ℕ :=
  singleBase D.bank (d^(n+1)) len (finFunctionFinEquiv p.1).val (finFunctionFinEquiv p.2).val+j.val

private theorem positions_len (t : Fin (singlePairTrials n d)) : (D.positions t).length = len := by
  simp [positions,singlePositions,bits]

private theorem one_slot (m : Memory w) (t : Fin (singlePairTrials n d)) (j : Fin len) :
    image (D.positions t) (D.address t) m (D.slotAddress (D.pair t) j) =
      wordBit w (D.value (D.pair t) j) := by
  let k : Fin (D.positions t).length := ⟨j.val,(D.positions_len t).symm ▸ j.isLt⟩
  apply image_at _ _ _ k
  by_cases same : D.left = D.right <;>
    simp [k,positions,singlePositions,bits,same,Position.value]

private theorem other_slot (t : Fin (singlePairTrials n d)) (p : Pair n d) (j : Fin len)
    (ne : D.pair t ≠ p) :
    D.slotAddress p j < D.address t ∨ D.address t+(D.positions t).length ≤ D.slotAddress p j := by
  rw [D.positions_len]
  change D.bank+key p*len+j.val < D.bank+key (D.pair t)*len ∨
    D.bank+key (D.pair t)*len+len ≤ D.bank+key p*len+j.val
  rcases lt_or_gt_of_ne (key_inj.ne ne) with h | h
  · have le := Nat.mul_le_mul_right len h
    rw [Nat.succ_mul] at le
    omega
  · have le := Nat.mul_le_mul_right len h
    rw [Nat.succ_mul] at le
    have := j.isLt
    omega

private def visited (k : ℕ) (p : Pair n d) : Prop :=
  ∃ t : Fin (singlePairTrials n d), t.val < k ∧ D.selected t ∧ D.pair t = p

private theorem visited_next (t : Fin (singlePairTrials n d)) (p : Pair n d) :
    D.visited (t.val+1) p ↔ D.visited t.val p ∨ (D.selected t ∧ D.pair t = p) := by
  constructor
  · rintro ⟨u,hu,hs,he⟩
    by_cases eq : u = t
    · subst u; exact Or.inr ⟨hs,he⟩
    · exact Or.inl ⟨u,by have := Fin.val_ne_of_ne eq; omega,hs,he⟩
  · rintro (⟨u,hu,hs,he⟩|⟨hs,he⟩)
    · exact ⟨u,by omega,hs,he⟩
    · exact ⟨t,Nat.lt_succ_self _,hs,he⟩

private theorem prefix_slot (m : Memory w) (k : ℕ) (hk : k ≤ singlePairTrials n d)
    (p : Pair n d) (j : Fin len) :
    (D.before m k).2 (D.slotAddress p j) = if D.visited k p then wordBit w (D.value p j)
      else m (D.slotAddress p j) := by
  classical
  induction k with
  | zero => simp [before,visited]
  | succ k ih =>
    let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
    change (D.before m (t.val+1)).2 _ = if D.visited (t.val+1) p then _ else _
    rw [D.visited_next]
    by_cases selected : D.selected t
    · rw [D.before_visit m t selected]
      by_cases same : D.pair t = p
      · subst p
        simpa only [selected,and_self,eq_self,true_and,or_true,ite_true] using D.one_slot (D.before m k).2 t j
      · dsimp only
        rw [image_outside _ _ _ (D.other_slot t p j same)]
        simpa only [same,and_false,or_false] using ih (by omega)
    · rw [D.before_skip m t selected]
      simpa only [selected,false_and,or_false] using ih (by omega)

/-- Every actual singleton whose two grouping symbols agree with this ordered row
has its prescribed word in the final bank, whether routed or locally guessed. -/
theorem final_slot {blocks width : ℕ} (D : SingleRowData n d (blocks*width)) (m : Memory w)
    (z : SingleSlot n d blocks width) (left : z.1.val.1 D.axis = D.left) (right : z.1.val.2 D.axis = D.right) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress z.1.val z.2) = wordBit w (D.value z.1.val z.2) := by
  let e := singleOrderedPairs D.axis D.left D.right
  let p : {p : Pair n d // p.1 D.axis = D.left ∧ p.2 D.axis = D.right} := ⟨z.1.val,left,right⟩
  let t := e.symm p
  have he : D.pair t = z.1.val := congrArg Subtype.val (e.apply_symm_apply p)
  have yes : D.selected t := by
    change ¬∀ i, (D.pair t).1 i ≠ (D.pair t).2 i
    rw [he]
    exact z.1.property
  rw [D.prefix_slot m _ le_rfl,ite_eq_left ⟨t,t.isLt,yes,he⟩]

/-- Another oriented grouping row leaves this singleton word exactly as it was. -/
theorem final_unrelated (m : Memory w) (p : Label (n+1) d × Label (n+1) d) (j : Fin len)
    (other : ¬(p.1 D.axis = D.left ∧ p.2 D.axis = D.right)) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress p j) = m (D.slotAddress p j) := by
  rw [D.prefix_slot m _ le_rfl,ite_eq_right]
  rintro ⟨t,_,_,rfl⟩
  exact other ((singleOrderedPairs D.axis D.left D.right t).property)

/-- Any already correct word survives another row scan, including a rescan of the same row. -/
theorem final_preserves_correct (m : Memory w) (p : Label (n+1) d × Label (n+1) d) (j : Fin len)
    (correct : m (D.slotAddress p j) = wordBit w (D.value p j)) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress p j) = wordBit w (D.value p j) := by
  rw [D.prefix_slot m _ le_rfl,correct]
  simp

/-- Every address outside the global ordered-pair singleton reservation retains
its original word, throughout the row and at the final memory. -/
theorem final_outside (m : Memory w) (k a : ℕ)
    (outside : a < D.bank ∨ D.bank+d^(n+1)*d^(n+1)*len ≤ a) : (D.before m k).2 a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        apply (image_outside _ _ _ ?_).trans ih
        rw [D.positions_len]
        change a < D.bank + key (D.pair t)*len ∨ D.bank + key (D.pair t)*len + len ≤ a
        have hk' : key (D.pair t) < d^(n+1)*d^(n+1) := by
          rw [key_val]
          exact Fin.isLt _
        have lim := Nat.mul_le_mul_right len hk'
        rw [Nat.succ_mul] at lim
        omega
      · rw [D.before_skip m t yes]; exact ih
    · simpa only [before,hk,dite_false] using ih

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPacketStreams.lean
section

/-! # The actual per-packet words shared by both incident groups

Private demand ends and within-group edges never enter the crossing suffix.
Changing the owned side, or its private bits, leaves the crossing stream
identical in every position. Prefix slices therefore feed each physical cursor
from one common ordered label-pair list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {n b h K s w : ℕ}

/-- Little-endian selector digits physically copied from a label-pair prefix. -/
def selectorStream (u : Selector n K h) : List Bool :=
  List.ofFn fun j : Fin (selectorWidth n K h) =>
    VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j

/-- The two routed streams consumed by the actual selector-prefix copy. -/
theorem selector_streams (u : Selector n K h) :
    (selectorPositions u).filterMap Position.selectorBit = selectorStream u ∧
      (selectorPositions u).filterMap Position.crossBit = [] := by
  have eq : selectorPositions u = (selectorStream u).map Position.selector := by
    simp [selectorStream,selectorPositions,Function.comp_def]
  rw [eq]
  generalize selectorStream u = xs
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih => simp [List.filterMap_cons,Position.selectorBit,Position.crossBit,ih]

/-- The prefix has the fixed native selector width. -/
theorem selectorStream_length (u : Selector n K h) : (selectorStream u).length = selectorWidth n K h :=
  List.length_ofFn

/-- Actual packet crossing bits in the common bank order of its two owned views. -/
def crossingStream (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : List Bool :=
  (bodyPositions (b := b) u i false (fun _ _ => false) z).filterMap Position.crossBit

/-- The copied crossing positions have the same bits in the same order for either owner. -/
theorem body_cross_stream (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (bodyPositions u i bit x z).filterMap Position.crossBit = crossingStream b u i z := by
  let slots := List.ofFn fun k => (bodyOrder n b h s).symm k
  have fmt (bit : Bool) (x : Ends n → Fin (h*b) → Bool) :
      bodyPositions u i bit x z = slots.map (ownedPosition u i bit x z) := by
    simp [slots,bodyPositions,Function.comp_def]
  rw [crossingStream,fmt,fmt,List.filterMap_map,List.filterMap_map]
  apply List.filterMap_congr
  intro p _
  cases p with
  | inl q => rcases q with ⟨e,j⟩; simp only [Function.comp_def,ownedPosition]; split_ifs <;> rfl
  | inr q => rcases q with ⟨e,j⟩; simp only [Function.comp_def,ownedPosition]; split_ifs <;> rfl

/-- The crossing words in the physical pair bank have exactly the packet's declared directional length. -/
theorem crossingStream_length (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (crossingStream b u i z).length = ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i) :=
  body_cross_length ..

/-- A contiguous sublist of a delivered stream is available at its actual pointer plus the prefix length. -/
theorem BitsAt.slice {m : Memory w} {base : ℕ} (pre own post : List Bool)
    (h : BitsAt m base (pre++own++post)) : BitsAt m (base+pre.length) own := by
  intro k
  let j : Fin (pre++own++post).length := ⟨pre.length+k.val,by simp; omega⟩
  have eq := h j
  simp only [Fin.getElem_fin] at eq ⊢
  dsimp only [j] at eq
  have left : pre.length+k.val < (pre++own).length := by simp
  simpa only [Nat.add_assoc,List.getElem_append_left left,List.getElem_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left] using eq

/-- A complete routed stream simultaneously supplies each bit in every constituent interval. -/
theorem BitsAt.append {m : Memory w} {base : ℕ} {xs ys : List Bool}
    (hx : BitsAt m base xs) (hy : BitsAt m (base+xs.length) ys) : BitsAt m base (xs++ys) := by
  intro k
  simp only [Fin.getElem_fin]
  by_cases hk : k.val < xs.length
  · rw [List.getElem_append_left hk]
    exact hx ⟨k.val,hk⟩
  · have hi : k.val-xs.length < ys.length := by have := k.isLt; simp at this; omega
    rw [List.getElem_append_right (Nat.le_of_not_gt hk)]
    have eq := hy ⟨k.val-xs.length,hi⟩
    simpa only [Fin.getElem_fin,Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_gt hk)] using eq

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTrialPrefix.lean
section

/-! # Resident slices before and at a physical row trial -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open VPVNP.BurstRAM

/-- The data emitted by the first `k` trials, including the empty contributions
of rejected candidates. -/
def trialPrefix {α : Type*} {N : ℕ} (emit : Fin N → List α) (k : ℕ) : List α :=
  ((List.finRange N).take k).flatMap emit

/-- Including one more finite trial appends its whole local contribution. -/
theorem trialPrefix_step {α : Type*} {N : ℕ} (emit : Fin N → List α) (t : Fin N) :
    trialPrefix emit (t.val+1) = trialPrefix emit t.val ++ emit t := by
  simp only [trialPrefix,List.take_succ_eq_append_getElem (i := t.val) (l := List.finRange N) (by simp),
    List.getElem_finRange,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

/-- At the final counter the prefix contains the complete ordered stream. -/
theorem trialPrefix_full {α : Type*} {N : ℕ} (emit : Fin N → List α) :
    trialPrefix emit N = (List.finRange N).flatMap emit := by
  rw [trialPrefix,List.take_of_length_le (by simp)]

/-- The exact split at the native trial, with rejected trials contributing an empty list. -/
theorem trialPrefix_split {α : Type*} {N : ℕ} (emit : Fin N → List α) (t : Fin N) :
    (List.finRange N).flatMap emit = trialPrefix emit t.val ++ emit t ++ ((List.finRange N).drop (t.val+1)).flatMap emit := by
  rw [← trialPrefix_step,trialPrefix,← List.flatMap_append,List.take_append_drop]

/-- Bits at their concrete shared-memory addresses, with all reads inside the
protected source region and representable in the actual word width. -/
structure Resident {w : ℕ} (src : Set ℕ) (m : Memory w) (base : ℕ) (xs : List Bool) : Prop where
  bits : BitsAt m base xs
  addresses : ∀ j < xs.length, base+j ∈ src ∧ base+j < 2^w

/-- The empty interval needs no memory reads. -/
theorem Resident.nil {w : ℕ} (src : Set ℕ) (m : Memory w) (base : ℕ) : Resident src m base [] :=
  ⟨fun j => Fin.elim0 j,fun _ h => (Nat.not_lt_zero _ h).elim⟩

/-- A constituent interval retains both its actual bits and the address bounds. -/
theorem Resident.slice {w : ℕ} {src : Set ℕ} {m : Memory w} {base : ℕ} (pre own post : List Bool)
    (h : Resident src m base (pre++own++post)) : Resident src m (base+pre.length) own := by
  refine ⟨BitsAt.slice pre own post h.bits,?_⟩
  intro j hj
  simpa only [Nat.add_assoc] using h.addresses (pre.length+j) (by simp; omega)

/-- Protected source words remain resident in every memory agreeing there. -/
theorem Resident.congr {w : ℕ} {src : Set ℕ} {m mt : Memory w} {base : ℕ} {xs : List Bool}
    (h : Resident src m base xs) (same : ∀ j ∈ src, mt j = m j) : Resident src mt base xs :=
  ⟨fun j => (same _ (h.addresses j.val j.isLt).1).trans (h.bits j),h.addresses⟩

/-- The trial at `t` is resident precisely at the base plus the length of all preceding emitted bits. -/
theorem Resident.atTrial {w N : ℕ} {src : Set ℕ} {m : Memory w} {base : ℕ}
    (emit : Fin N → List Bool) (t : Fin N) (h : Resident src m base ((List.finRange N).flatMap emit)) :
    Resident src m (base+(trialPrefix emit t.val).length) (emit t) :=
  Resident.slice _ _ _ ((trialPrefix_split emit t) ▸ h)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRowSelectors.lean
section

/-! # Reading packet selectors after the packet and singleton scatters

Distinct packets occupy disjoint consecutive banks at their global indices.
The singleton array is a separate reservation. Thus the vertex-directory
pass can validate the actual stored selectors after all three scatter passes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM Tally
open RoutingISA.OwnedVertex (bankAt)

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem visit_other (p q : Packet n d blocks) (different : p ≠ q) (z : State w)
    (stride : bankWidth n b h K s ≤ D.stride) (j : Fin (selectorWidth n K h)) :
    (D.visit q z).mem (bankAt D.base D.stride p+j.val) = z.mem (bankAt D.base D.stride p+j.val) := by
  let addr := bankAt D.base D.stride p+j.val
  let dst := bankAt D.base D.stride q
  have len : (D.body q).length = bodyWidth n b h s := List.length_ofFn
  have span : selectorWidth n K h+bodyWidth n b h s ≤ D.stride := by
    simpa [bankWidth,supplyBase,bodyWidth,Nat.add_assoc] using stride
  have out : addr < dst ∨ dst+selectorWidth n K h+bodyWidth n b h s ≤ addr := by
    have ne : packetIndex p ≠ packetIndex q := fun e => different (packetIndex_injective e)
    rcases lt_or_gt_of_ne ne with low | high
    · have step := Nat.mul_le_mul_right D.stride low
      change (packetIndex p+1)*D.stride ≤ _ at step
      rw [Nat.add_mul,one_mul] at step
      dsimp only [addr,dst,bankAt]
      exact Or.inl (by have := j.isLt; omega)
    · have step := Nat.mul_le_mul_right D.stride high
      change (packetIndex q+1)*D.stride ≤ _ at step
      rw [Nat.add_mul,one_mul] at step
      dsimp only [addr,dst,bankAt]
      exact Or.inr (by omega)
  change image (D.body q) (dst+selectorWidth n K h) (image (selectorPositions (D.select q)) dst z.mem)
    addr = z.mem addr
  rw [image_outside _ _ _ (by rw [len]; omega)]
  apply image_outside
  have length : (selectorPositions (D.select q)).length = selectorWidth n K h := List.length_ofFn
  rw [length]; omega

/-- The final packet-bank prefix holds each physical selector after all other
packets have written their (disjoint) data rectangles. -/
theorem final_stored (m : Memory w) (positive : 1 < 2^w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings (D.before m (packetTrials n d blocks)).mem)
      (bankAt D.base D.stride p) (D.select p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
  have he : D.packet t.val t.property = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  let base := bankAt D.base D.stride p
  have initial : SelectorRead.Stored (readings (D.before m (t.val.val+1)).mem) base (D.select p) := by
    rw [D.before_visit m t.val t.property,he]
    intro j
    have original := selectorImage_stored (D.before m t.val.val).mem base (D.select p) positive j
    have lower : base+j.val < base+selectorWidth n K h := Nat.add_lt_add_left j.isLt _
    change (image (D.body p) (base+selectorWidth n K h)
      (image (selectorPositions (D.select p)) base (D.before m t.val.val).mem) (base+j.val)).val = _
    rw [image_outside _ _ _ (.inl lower)]
    exact original
  have keep {k : ℕ} (lo : t.val.val+1 ≤ k) (hi : k ≤ packetTrials n d blocks) :
      SelectorRead.Stored (readings (D.before m k).mem) base (D.select p) := by
    induction lo with
    | refl => exact initial
    | @step l prev ih =>
      let u : Fin (packetTrials n d blocks) := ⟨l,hi⟩
      by_cases ok : packetTrialValid u
      · rw [D.before_visit m u ok]
        have diff : p ≠ D.packet u ok := by
          intro eqn
          have er : packetRowEquiv D.axis D.pair t = packetRowEquiv D.axis D.pair ⟨u,ok⟩ :=
            Subtype.ext (he.trans eqn)
          have ev := congrArg (fun x : {t : Fin (packetTrials n d blocks) // packetTrialValid t} => x.val.val)
            ((packetRowEquiv D.axis D.pair).injective er)
          change t.val.val = l at ev
          exact Nat.not_succ_le_self l (ev ▸ prev)
        intro j
        exact (congrArg Fin.val (D.visit_other p _ diff _ stride j)).trans (ih (by omega) j)
      · rw [D.before_skip m u ok]
        exact ih (by omega)
  exact keep t.val.isLt le_rfl

end PacketRowData

namespace SingleRowData

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- Singleton writes leave every earlier-addressed packet word unchanged, at
every intermediate trial as well as at the end of the oriented row. -/
theorem before_below_bank (m : Memory w) (k addr : ℕ) (below : addr < D.bank) :
    (D.before m k).2 addr = m addr := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        exact (image_outside _ _ _ (.inl (below.trans_le (Nat.le_add_right _ _)))).trans ih
      · rw [D.before_skip m t yes]
        exact ih
    · simpa only [before,hk,dite_false] using ih

end SingleRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPacketPrepared.lean
section

/-! # Feeding every native packet trial from the common row streams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Actual bits emitted by this candidate, or the empty list when it is rejected. -/
def trialWords (f : Packet n d blocks → List Bool) (t : Fin (packetTrials n d blocks)) : List Bool :=
  (packetTrial D.axis D.pair t).toList.flatMap f

/-- Concatenating all trial words preserves the order of the accepted packet visits. -/
theorem all_words (f : Packet n d blocks → List Bool) :
    (List.finRange (packetTrials n d blocks)).flatMap (D.trialWords f) =
      (packetVisits blocks D.axis D.pair).flatMap f := by
  simp only [packetVisits,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  rfl

/-- The actual native cursors after any prefix equal their starting addresses
plus the lengths of the selector and crossing streams emitted by precisely those trials. -/
theorem before_cursors (m : Memory w) (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    (D.before m k).sel = D.selector+(trialPrefix (D.trialWords (selectorStream ∘ D.select)) k).length ∧
    (D.before m k).cross = D.crossing+(trialPrefix (D.trialWords (fun p => crossingStream b (D.select p) D.axis (D.supply p))) k).length := by
  induction k with
  | zero => simp [before,trialPrefix]
  | succ k ih =>
    let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
    have tv : t.val = k := rfl
    obtain ⟨hsel,hcross⟩ := ih (by omega)
    by_cases ok : packetTrialValid t
    · rw [D.before_visit m t ok,trialPrefix_step _ t,trialPrefix_step _ t]
      simp only [visit,trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.length_append,Function.comp_apply,selectorStream_length,
        crossingStream_length,tv,hsel,hcross,crossLength,Nat.add_assoc,true_and]
    · rw [D.before_skip m t ok,trialPrefix_step _ t,trialPrefix_step _ t]
      simpa only [trialWords,packetTrial,dite_eq_right ok,Option.toList_none,List.flatMap_nil,List.append_nil] using ⟨hsel,hcross⟩

/-- At row exit the crossing cursor is the actual entry address for the first
singleton orientation. The selector cursor has consumed the entire selector prefix. -/
theorem final_cursors (m : Memory w) :
    (D.before m (packetTrials n d blocks)).sel = D.selector+((packetVisits blocks D.axis D.pair).flatMap (selectorStream ∘ D.select)).length ∧
    (D.before m (packetTrials n d blocks)).cross = D.crossing+((packetVisits blocks D.axis D.pair).flatMap
      (fun p => crossingStream b (D.select p) D.axis (D.supply p))).length := by
  simpa only [trialPrefix_full,all_words] using D.before_cursors m _ le_rfl

/-- Complete resident input lists and separated packet banks prepare every valid
trial, including trials after skipped candidates and after earlier packet writes. -/
theorem preparedRow_of_streams (src : Set ℕ) (m : Memory w)
    (sels : Resident src m D.selector ((packetVisits blocks D.axis D.pair).flatMap (selectorStream ∘ D.select)))
    (cross : Resident src m D.crossing ((packetVisits blocks D.axis D.pair).flatMap
      (fun p => crossingStream b (D.select p) D.axis (D.supply p))))
    (dest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
      RoutingISA.OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ RoutingISA.OwnedVertex.bankAt D.base D.stride p+j < 2^w) :
    D.PreparedRow src m := by
  rw [← D.all_words] at sels cross
  intro t ok
  let p := D.packet t ok
  let c := D.cursor p (D.before m t.val)
  let ps := selectorPositions (D.select p) ++ D.body p
  have psel : ps.filterMap Position.selectorBit = selectorStream (D.select p) := by
    simp only [ps,List.filterMap_append,(selector_streams _).1,body,body_selector_nil,List.append_nil]
  have pcross : ps.filterMap Position.crossBit = crossingStream b (D.select p) D.axis (D.supply p) := by
    simp only [ps,List.filterMap_append,(selector_streams _).2,body,body_cross_stream,List.nil_append]
  have plen : ps.length = bankWidth n b h K s := by
    simp only [ps,List.length_append,selectorPositions,body,bodyPositions,List.length_ofFn,bodyWidth,
      bankWidth,supplyBase,Nat.add_assoc]
  obtain ⟨csel,ccross⟩ := D.before_cursors m t.val t.isLt.le
  have selAt : Resident src m c.selector (ps.filterMap Position.selectorBit) := by
    change Resident src m (D.before m t.val).sel _
    rw [psel,csel]
    simpa only [trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,Function.comp_apply] using Resident.atTrial _ t sels
  have crossAt : Resident src m c.crossing (ps.filterMap Position.crossBit) := by
    change Resident src m (D.before m t.val).cross _
    rw [pcross,ccross]
    simpa only [trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil] using Resident.atTrial _ t cross
  exact prepared_of_streams src ps c m selAt.bits crossAt.bits selAt.addresses crossAt.addresses
    (fun j hj => dest p (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property j (plen ▸ hj))

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterSinglePrepared.lean
section

/-! # Feeding native singleton trials from their ordered row interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM

variable {w n d blocks width : ℕ} (D : SingleRowData n d (blocks*width))

/-- Total label-indexed input for the singleton row machine obtained from an
assignment on the genuine singleton slots. Only pairs with an equal coordinate
reach a singleton visit. -/
def extendSlots (single : SingleSlot n d blocks width → Bool) (uv : Label (n+1) d × Label (n+1) d)
    (j : Fin (blocks*width)) : Bool :=
  if h : ¬∀ i, uv.1 i ≠ uv.2 i then single (⟨uv,h⟩,j) else false

/-- Restricting the extended bits to a physical singleton recovers its exact input word. -/
theorem extendSlots_apply (single : SingleSlot n d blocks width → Bool) (z : SingleSlot n d blocks width) :
    extendSlots single z.1.val z.2 = single z := by
  simp only [extendSlots,dite_eq_left z.1.property]

/-- The prescribed bit of one genuine singleton slot. -/
def slotBit (z : SingleSlot n d blocks width) : Bool := D.value z.1.val z.2

/-- The crossing words consumed by this trial. Diagonal bits are private. -/
def trialWords (t : Fin (singlePairTrials n d)) : List Bool :=
  if D.selected t ∧ D.left ≠ D.right then D.bits t else []

/-- The ordered singleton words actually copied by this row, empty on the diagonal. -/
def crossingWords := if D.left = D.right then [] else (singleVisits blocks width D.axis D.left D.right).map D.slotBit

/-- Filtering one trial's slot offsets emits precisely the selected singleton bits. -/
theorem candidate_bits (t : Fin (singlePairTrials n d)) :
    (((List.finRange (blocks*width)).filterMap (singleTrial D.axis D.left D.right t)).map D.slotBit) =
      if D.selected t then D.bits t else [] := by
  by_cases ok : D.selected t
  · rw [ite_eq_left ok]
    let f := fun j : Fin (blocks*width) => (singleOrderedEquiv blocks width D.axis D.left D.right (⟨t,ok⟩,j)).val
    have eq := (List.filterMap_eq_map_iff_forall_eq_some (f := singleTrial D.axis D.left D.right t)
      (g := f) (l := List.finRange (blocks*width))).mpr (fun j _ => by simp only [singleTrial,dite_eq_left ok]; rfl)
    rw [eq,List.map_map,bits,List.ofFn_eq_map]
    rfl
  · have skipped : (List.finRange (blocks*width)).filterMap (singleTrial D.axis D.left D.right t) = ([] : List (SingleSlot n d blocks width)) :=
      List.filterMap_eq_nil_iff.mpr (fun _ _ => by simp only [singleTrial,dite_eq_right ok])
    rw [ite_eq_right ok,skipped,List.map_nil]

private theorem all_words : (List.finRange (singlePairTrials n d)).flatMap D.trialWords = D.crossingWords := by
  by_cases eq : D.left = D.right
  · simp [crossingWords,eq,trialWords]
  · rw [crossingWords,ite_eq_right eq,singleVisits,List.map_flatMap]
    apply List.flatMap_congr
    intro t _
    rw [D.candidate_bits]
    by_cases yes : D.selected t
    · rw [trialWords,ite_eq_left ⟨yes,eq⟩,ite_eq_left yes]
    · rw [trialWords,ite_eq_right (fun h => yes h.1),ite_eq_right yes]

/-- The native cursor counts exactly the preceding accepted off-diagonal bit intervals. -/
theorem before_cursor (m : Memory w) (k : ℕ) (hk : k ≤ singlePairTrials n d) :
    (D.before m k).1 = D.crossing+(trialPrefix D.trialWords k).length := by
  induction k with
  | zero => simp [before,trialPrefix]
  | succ k ih =>
    let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
    have tv : t.val = k := rfl
    have prev := ih (by omega)
    rw [trialPrefix_step _ t]
    by_cases ok : D.selected t
    · rw [D.before_visit m t ok]
      by_cases eq : D.left=D.right
      · have skip : ¬ (D.selected t ∧ D.left ≠ D.right) := fun h => h.2 eq
        simp only [crossWords,ite_eq_left eq,trialWords,ite_eq_right skip,List.append_nil,Nat.add_zero,tv,prev]
      · have go : D.selected t ∧ D.left ≠ D.right := ⟨ok,eq⟩
        simp only [crossWords,ite_eq_right eq,trialWords,ite_eq_left go,List.length_append,bits,List.length_ofFn,tv,prev,Nat.add_assoc]
    · rw [D.before_skip m t ok]
      simpa only [trialWords,ok,false_and,ite_false,List.append_nil] using prev

/-- At the row boundary the cursor has consumed the complete ordered singleton list. -/
theorem final_cursor (m : Memory w) : (D.before m (singlePairTrials n d)).1 = D.crossing+D.crossingWords.length := by
  simpa only [trialPrefix_full,all_words] using D.before_cursor m _ le_rfl

private theorem single_streams (same : Bool) (bs : List Bool) :
    (singlePositions same bs).filterMap Position.selectorBit = [] ∧
      (singlePositions same bs).filterMap Position.crossBit = if same then [] else bs := by
  cases same <;> induction bs with
    | nil => simp [singlePositions]
    | cons x xs ih => simp_all [singlePositions,List.filterMap_cons,Position.selectorBit,Position.crossBit]

/-- An ordered shared interval and separated singleton banks prepare all native
trials. The diagonal needs only destination separation because its bits are private. -/
theorem preparedRow_of_streams (src : Set ℕ) (m : Memory w) (stream : Resident src m D.crossing D.crossingWords)
    (dest : ∀ (t : Fin (singlePairTrials n d)), D.selected t → ∀ j < blocks*width,
      D.address t+j ∉ src ∧ D.address t+j < 2^w) : D.PreparedRow src m := by
  rw [← D.all_words] at stream
  intro t ok
  let c : Cursor := ⟨D.selector,(D.before m t.val).1,D.address t⟩
  have ss := single_streams (decide (D.left=D.right)) (D.bits t)
  have sel : Resident src m c.selector ((D.positions t).filterMap Position.selectorBit) :=
    ss.1 ▸ Resident.nil src m c.selector
  have eq : (D.positions t).filterMap Position.crossBit = D.trialWords t := by
    rw [positions,ss.2]
    by_cases he : D.left=D.right <;> simp [trialWords,he,ok]
  have cr : Resident src m c.crossing ((D.positions t).filterMap Position.crossBit) := by
    change Resident src m (D.before m t.val).1 _
    rw [eq,D.before_cursor m t.val t.isLt.le]
    exact Resident.atTrial D.trialWords t stream
  exact prepared_of_streams src (D.positions t) c m sel.bits cr.bits sel.addresses cr.addresses
    (fun j hj => dest t ok j (by simpa only [positions,singlePositions,List.length_map,bits,List.length_ofFn] using hj))

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterSharedStreams.lean
section

/-! # Canonical common words of each strict label-pair view

Both incident groups read the same selector stream. Its crossing suffix consists
of packet bits in the stable packet-counter order, then singleton bits in the two
orientations. These lists realize the exact widths of the declaration at its chosen cut.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase Tally

variable {n d blocks b h K s : ℕ}

/-- The selector prefix of one actual strict symbol-pair row. -/
def commonSelectors (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) : List Bool :=
  (packetVisits blocks i sym).flatMap (selectorStream ∘ select)

/-- The stable crossing suffix of one actual strict row. It visits both singleton orientations once. -/
def commonCrossings (b : ℕ) (i : Fin (n+1)) (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) : List Bool :=
  (packetVisits blocks i sym).flatMap (fun p => crossingStream b (select p) i (z p)) ++
    (singleVisits blocks (h*b) i sym.val.1 sym.val.2).map single ++
    (singleVisits blocks (h*b) i sym.val.2 sym.val.1).map single

/-- The public row descriptor reserves exactly the emitted little-endian selector words. -/
theorem commonSelectors_length (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (commonSelectors select i sym).length = rowSelectorBits n d blocks K h i (Sym2.mk sym.val.1 sym.val.2) := by
  simp only [commonSelectors,List.length_flatMap,Function.comp_def,selectorStream_length]
  rw [packetVisits_sum,strict_rowSelectorBits]
  simp [card_packets_row,selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]

private theorem single_ones {n d blocks b h K s : ℕ} (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (a t : Fin d) (neq : a ≠ t) :
    ((singleVisits blocks (h*b) i a t).map fun q => crossCount b s select (.inr q) i).sum =
      (singleVisits blocks (h*b) i a t).length := by
  have fixed : (singleVisits blocks (h*b) i a t).map (fun q => crossCount b s select (.inr q) i) =
      (singleVisits blocks (h*b) i a t).map (fun _ => (1 : ℕ)) := by
    apply List.map_congr_left
    intro q hq
    obtain ⟨ha,ht⟩ := (mem_singleVisits _ _ _ _ _ q).mp hq
    simp [crossCount,ha,ht,neq]
  rw [fixed]
  simp

/-- The shared bit list after the selector prefix has exactly the declared cut width. -/
theorem commonCrossings_length (i : Fin (n+1)) (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    (commonCrossings b i sym select z single).length =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i := by
  rw [← strictVisits_subtotal b s select i i sym,single_ones select i _ _ sym.property.ne,
    single_ones select i _ _ sym.property.ne']
  simp only [commonCrossings,List.length_append,List.length_map,List.length_flatMap,
    crossingStream_length,crossCount]

/-- If the binary declaration passes, its actual reserved selector-plus-crossing
length is exactly the number of words produced in canonical order. -/
theorem strictShared_length (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) (D : LengthDeclaration n d)
    (valid : passesLengths b s select D) :
    (commonSelectors select D.1 sym ++ commonCrossings b D.1 sym select z single).length =
      rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)+D.2 (Sym2.mk sym.val.1 sym.val.2) D.1 := by
  rw [List.length_append,commonSelectors_length,commonCrossings_length,valid.1]

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end
