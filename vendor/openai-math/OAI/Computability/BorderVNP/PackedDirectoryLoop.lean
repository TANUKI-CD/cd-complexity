-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeISALengthScan
import OAI.Computability.BorderVNP.CrossingProfileValue
import OAI.Computability.BorderVNP.GeometryAdvicePrepareGather
import OAI.Computability.BorderVNP.RoutingISANativeTags
import Mathlib.Data.List.SplitLengths
import OAI.Computability.BorderVNP.PackedDirectoryEval

-- OAI/Computability/BorderVNP/DiagonalTallyRAMValues.lean
section

/-! # Natural exponents in the global tally array

On bounded inputs the native column scans compute the natural exponents of the
assigned monomial. The first coordinates store parameter exponents, followed by
the multiplicities of the fixed list of gadget entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Inside the written slice, each coordinate has precisely its designated total. -/
theorem writeTotals_at {w : ℕ} (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w)
    (j len c : ℕ) (hl : j ≤ c) (hu : c < j+len) :
    writeTotals f a m j len (f.totals+c) = a c := by
  have outside (m : Memory w) (i l d : ℕ) (hd : d < i ∨ i+l ≤ d) :
      writeTotals f a m i l (f.totals+d) = m (f.totals+d) := by
    induction l generalizing i m with
    | zero => rfl
    | succ l ih =>
      rw [writeTotals, ih _ _ (by omega)]
      exact Function.update_of_ne (by omega) ..
  induction len generalizing j m with
  | zero => omega
  | succ l ih =>
    rw [writeTotals]
    rcases Nat.eq_or_lt_of_le hl with rfl | hlt
    · rw [outside _ _ _ _ (.inl (by omega)), Function.update_self]
    · exact ih _ _ (by omega) (by omega)

/-- Casting the natural subtotal sum into a machine word agrees with word addition. -/
theorem word_sum {w R : ℕ} (f : Fin R → ℕ) :
    (∑ i, word w (f i)) = word w (∑ i, f i) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Fin.sum_univ_succ (fun i => word w (f i)), Fin.sum_univ_succ f, ih, word_add]

/-- The emitted word can be read as the natural sum when that sum fits the selected width. -/
theorem totals_nat {w : ℕ} (f : TotalsFrame) (a : ℕ → ℕ → ℕ) (m : Memory w)
    (c : ℕ) (hc : c < f.dim) (hfit : (∑ i : Fin f.teams, a i.val c) < 2^w) :
    (writeTotals f (fun j => ∑ i : Fin f.teams, word w (a i.val j)) m 0 f.dim (f.totals+c)).val =
      ∑ i : Fin f.teams, a i.val c := by
  rw [writeTotals_at _ _ _ _ _ _ (by omega) (by omega),word_sum,word_val _ _ hfit]

/-- Natural tally row associated to one fully specified team's unary bits and
gadget counts. This is the precise data used by the final residue entry. -/
noncomputable def tallyRow {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (i : Fin R) (j : Fin (h+u)) : ℕ :=
  Fin.append (fun p => ∑ k : Fin b, if t.powers i p k then 2^k.val else 0) (t.counts i) j

/-- The parameter part of the column sum is the exponent of the actual formal monomial. -/
theorem tallyRow_parameter {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (p : Fin h) : (∑ i, tallyRow t i (Fin.castAdd u p)) = t.exponents p := by
  classical
  simp [tallyRow, Fin.append_left, Diagonal.Tally.exponents, Diagonal.batchExponent,
    Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Each chosen gadget entry contributes its multiplicity even if that entry has value zero. -/
theorem tallyRow_gadget {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (g : Fin u) : (∑ i, tallyRow t i (Fin.natAdd h g)) = ∑ i, t.counts i g := by
  simp only [tallyRow, Fin.append_right]

/-- Verifying every team's own broadcast row forces the entire array. -/
theorem unique_claims {R d : ℕ} (a : Fin R → Fin d → ℕ) :
    ∃! claim : Fin R → Fin d → ℕ, ∀ team coord, claim team coord = a team coord :=
  ⟨a, fun _ _ => rfl, fun _ h => funext fun i => funext fun j => h i j⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMStage.lean
section

/-! # Linked execution of the complete distributed tally stage

The only comparison with the candidate common prefix is the check of the current
team's own row. Every entry of the global output is computed from that prefix. Once
all teams pass their checks, the broadcast therefore has one possible value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- The encoded subtotal proposed at a given team and coordinate. -/
def claimWord (f : Frame) (xs : List (List Bool)) (i j : ℕ) : Word w :=
  word w (VPVNP.TapeWord.value (xs[j+f.dim*i]?.getD []))

/-- The directory and input words immediately before and after decoding the broadcast. -/
structure Input {w : ℕ} (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool)) : Prop where
  /-- All pointers and dimensions including end sentinels fit. -/
  fits : f.addressesFit w (pub 0).val
  /-- The original directory. -/
  initialFrame : f.resident pub m
  /-- The sparse record stream occupies its prescribed interval. -/
  recordsAt : DiagonalTallyScatter.RecordsAt m f.records rs
  /-- The record count agrees with the installed frame. -/
  recordCount : rs.length = f.count
  /-- Every coordinate is in the combined tally bank. -/
  coords : ∀ r ∈ rs, r.1 < f.dim
  /-- No partial sum wraps at any physical counter address. -/
  sumsFit : ∀ a, (m a).val + DiagonalTallyScatter.incrementAt f.localBase a rs < 2^w
  /-- Scatter does not overwrite its yet-unread records. -/
  separate : DiagonalTallyScatter.Separate f.localBase f.dim f.records (f.records+2*f.count)
  /-- The scalar directory remains readable after the local updates. -/
  afterLocalFrame : f.resident pub (DiagonalTallyScatter.after f.localBase rs m)
  /-- The bit stream of common, fixed-width subtotal words remains readable after scatter. -/
  bitsAt : DiagonalTallyBits.WordsAt (DiagonalTallyScatter.after f.localBase rs m) f.rawBits xs
  /-- The broadcast has one word for every team and coordinate. -/
  claimCount : xs.length = f.teams*f.dim
  /-- Every subtotal has its exact fixed binary length. -/
  wordLengths : ∀ b ∈ xs, b.length = f.width
  /-- The raw and decoded intervals do not overlap. -/
  packSeparate : f.rawBits+(f.teams*f.dim)*f.width ≤ f.claims ∨
    f.claims+f.teams*f.dim ≤ f.rawBits
  /-- The scalar directory is readable at both final subroutines. -/
  decodedFrame : f.resident pub (DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs)
  /-- The global output follows the decoded claim array. -/
  totalsSeparate : f.claims+f.dim*f.teams ≤ f.totals
  /-- The decoded subtotal words are separate from the local count bank. -/
  localSeparate : f.localBase+f.dim ≤ f.claims ∨ f.claims+f.teams*f.dim ≤ f.localBase

/-- The linked routine returns after the four directory reads and the sparse
update, bit decode, one row check, and all column sums. -/
def costBound (f : Frame) : ℕ :=
  scatterSetup.slots + packSetup.slots + verifySetup.slots + aggregateSetup.slots +
    (13*f.count+3) + (8*(f.teams*f.dim)*(f.width+1)+8) + (6*f.dim+1) +
    ((5*f.teams+8)*f.dim+1)

/-- Every encoded word appears at its prescribed rectangular address in the decoded memory. -/
theorem contains_claimWord (f : Frame) (xs : List (List Bool)) (m : Memory w)
    (hx : xs.length = f.teams*f.dim) :
    f.toTotalsFrame.contains (claimWord f xs) (DiagonalTallyBits.outputMemory m f.claims xs) := by
  intro i hi j hj
  have hj' : j+f.dim*i < xs.length := by
    rw [hx, Nat.mul_comm f.teams f.dim]
    have h := Nat.mul_le_mul_left f.dim (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at h
    omega
  rw [Nat.add_assoc, DiagonalTallyBits.outputMemory_word _ _ _ _ hj']
  simp [claimWord, List.getElem?_eq_getElem hj']

/-- The actual linked table has a positive, choice-free path for a valid assignment
and a broadcast agreeing with its own row. At the output it has written precisely the
sums of the individual decoded subtotal words. -/
theorem stage_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs)
    (hm : ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j) :
    let packed := DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs
    ∃ es t, Runs pub mac stage s m es t (writeTotals f.toTotalsFrame
        (fun j => ∑ i : Fin f.teams, claimWord f xs i.val j) packed 0 f.dim) ∧
      traceCost es ≤ costBound f ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 := by
  let localMem := DiagonalTallyScatter.after f.localBase rs m
  let packed := DiagonalTallyBits.outputMemory localMem f.claims xs
  have hh := h.fits
  obtain ⟨dir,localFit,recordFit,rawFit,claimFit,totalFit,teamFit,teamsFit,widthFit⟩ := hh
  obtain ⟨a,s₁,r₁,c₁,loaded⟩ := scatterSetup_runs pub mac m s f h.initialFrame h.fits
  obtain ⟨b,s₂,r₂,_,_,c₂⟩ := DiagonalTallyScatter.scatter_runs pub mac s₁ m rs loaded (by rw [h.recordCount])
    localFit.le h.separate h.recordsAt h.coords h.sumsFit
  obtain ⟨c,s₃,r₃,c₃,p₅₀,p₅₁,p₅₂,p₅₃,p₆₃⟩ := packSetup_runs pub mac localMem s₂ f h.afterLocalFrame h.fits
  obtain ⟨d,s₄,r₄,c₄,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac s₃ localMem xs p₅₀ p₅₃
    (p₅₁.trans h.claimCount.symm) p₅₂ p₆₃ widthFit h.wordLengths
    (h.claimCount ▸ rawFit) (by rw [h.claimCount]; omega)
    (h.claimCount ▸ h.packSeparate) h.bitsAt
  obtain ⟨e,s₅,r₅,c₅,h₄₈,h₄₉,h₅₀,h₆₃⟩ := verifySetup_runs pub mac packed s₄ f h.decodedFrame h.fits
  have table := contains_claimWord f xs localMem h.claimCount
  have indexFit := Nat.mul_le_mul_right f.dim (Nat.succ_le_of_lt teamFit)
  rw [Nat.succ_mul] at indexFit
  obtain ⟨g,s₆,r₆,c₆,_,_,_,_⟩ := verifyRow_runs (pub := pub) (macros := mac) f.dim f.localBase
    (f.claims+f.team*f.dim) s₅ packed localFit (by omega) h₄₈ h₄₉ h₅₀ h₆₃ (by
      intro j hj
      have outside : f.localBase+j < f.claims ∨ f.claims+xs.length ≤ f.localBase+j := by
        rw [h.claimCount]
        rcases h.localSeparate with h | h <;> omega
      have he := DiagonalTallyBits.outputMemory_outside localMem f.claims (f.localBase+j) xs outside
      have hx := table f.team teamFit j hj
      exact he.trans ((hm j hj).trans (by simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hx.symm)))
  obtain ⟨k,s₇,r₇,c₇,hf,hj⟩ := aggregateSetup_runs pub mac packed s₆ f h.decodedFrame h.fits
  obtain ⟨l,t,r₈,c₈,_,_⟩ := aggregate_runs (pub := pub) (macros := mac) f.toTotalsFrame
    ⟨by simpa [Nat.mul_comm] using claimFit,totalFit,teamsFit⟩ h.totalsSeparate
    (claimWord f xs) 0 f.dim (Nat.zero_add _) s₇ packed hf (by simpa using hj) table
  have run := r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq (r₇.seq r₈))))))
  refine ⟨_,t,run, ?_, ordinary_run (show ordinary stage = true by decide) run⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change traceCost a + (traceCost b + (traceCost c + (traceCost d + (traceCost e +
    (traceCost g + (traceCost k + traceCost l)))))) ≤ _
  rw [ordinary_cost (by decide) r₂, ordinary_cost (by decide) r₄, ordinary_cost (by decide) r₆,
    ordinary_cost (by decide) r₈, c₂.1, c₄.1, c₆.1, c₈.1, h.claimCount,h.recordCount]
  have hx := DiagonalTallyBits.ticks_le (f.teams*f.dim) f.width
  unfold costBound
  omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyUnpack.lean
section

/-! # Bit serialization of the global tally words

The Fourier query circuit consumes one word per Boolean input. A fixed loop takes
the quotient and remainder of the output offset by the bit width, reads the named
counter, then shifts and masks it. The least significant bit occupies offset zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyUnpack

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Select the source word and digit corresponding to the current output offset. -/
def selectBit : Code := .block [.binary .div 54 52 49, .binary .mod 55 52 49,
  .binary .add 54 48 54, .load 56 54, .binary .add 57 50 52]

/-- Read the selected bit using one shift and one mask, then write it. -/
def storeBit : Code := .block [.binary .shiftRight 56 56 55, .binary .bitAnd 56 56 63,
  .store 57 56, .binary .add 52 52 63]

/-- One iteration has a fixed instruction count. -/
def body : Code := .seq selectBit storeBit

/-- Flatten the coordinate-major, little-endian bit array. Registers 48,49,50,51,52
hold the source base, bit width, destination base, total bit count, and current offset. -/
def unpack : Code := .whileLt 52 51 body

variable {w : ℕ}

/-- The chosen word, its bit width, and both physical memory intervals. -/
structure Frame where
  /-- Word address of the first input tally. -/
  src : ℕ
  /-- Bit width to be supplied per coordinate. -/
  width : ℕ
  /-- Word address of the first Boolean output bit. -/
  dst : ℕ
  /-- Number of coordinates times the bit width. -/
  total : ℕ

/-- Registers fixed throughout the loop. -/
def Frame.loaded (f : Frame) (s : Bank w) : Prop :=
  (s 48).val = f.src ∧ (s 49).val = f.width ∧ (s 50).val = f.dst ∧
    (s 51).val = f.total ∧ (s 63).val = 1

/-- In-bounds disjoint layout, including the final sentinel. -/
def Frame.fits (f : Frame) (w : ℕ) : Prop :=
  0 < f.width ∧ f.width ≤ w ∧ f.src+f.total/f.width+1 < 2^w ∧ f.dst+f.total < 2^w ∧
    (f.src+f.total/f.width+1 ≤ f.dst ∨ f.dst+f.total ≤ f.src)

/-- Bit at a flattened coordinate of the output array, expressed in the original memory. -/
def Frame.digit (f : Frame) (m : Memory w) (i : ℕ) : Bool :=
  (m (f.src+i/f.width)).val.testBit (i%f.width)

private theorem storedBit_value (a b one : Word w) (hb : b.val < w) (ho : one.val = 1) :
    BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval a b) one =
      word w ((a.val.testBit b.val).toNat) := by
  have hd : (a.val >>> b.val) < 2^w :=
    (by rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self ..).trans_lt a.isLt)
  rw [Nat.shiftRight_eq_div_pow] at hd
  simp only [BinaryOp.eval, hb, ite_true, Fin.val_ofNat, ho, Nat.and_one_is_mod,
    Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hd]
  by_cases h : a.val / 2^b.val % 2 = 1
  · simp [h,word]
  · have he : a.val / 2^b.val % 2 = 0 := by omega
    simp [he,word]

private theorem body_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (f : Frame) (hl : f.loaded s) (hf : f.fits w) {i : ℕ} (hi : i < f.total) (hs : (s 52).val = i) :
    ∃ es t, Runs pub mac body s m es t
        (Function.update m (f.dst+i) (word w (f.digit m i).toNat)) ∧ traceCost es ≤ 9 ∧
      f.loaded t ∧ (t 52).val = i+1 := by
  obtain ⟨s48,s49,s50,s51,s63⟩ := hl
  obtain ⟨hw,hw',hsrc,hdst,_⟩ := hf
  have hdiv : i/f.width ≤ f.total/f.width := Nat.div_le_div_right hi.le
  have hsrc' : f.src+i/f.width < 2^w := by omega
  have hdst' : f.dst+i < 2^w := by omega
  have his : i+1 < 2^w := by omega
  have ha : selectBit.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [selectBit,Code.block,Code.safeReadOnly,Code.evalNat,readings,addressOpFits,addressOp,
      Function.update,s48,s49,s50,hs,hw,hsrc',hdst']
  obtain ⟨es,t,hr,hc,ht⟩ := Code.runReadOnly selectBit pub mac m s ha
  have H : (t 55).val = i%f.width ∧ t 56 = m (f.src+i/f.width) ∧ (t 57).val = f.dst+i ∧
      f.loaded t ∧ (t 52).val = i := by
    have hh : readings t 55 = i%f.width ∧ readings t 56 = (m (f.src+i/f.width)).val ∧
        readings t 57 = f.dst+i ∧ readings t 48 = f.src ∧ readings t 49 = f.width ∧
        readings t 50 = f.dst ∧ readings t 51 = f.total ∧ readings t 63 = 1 ∧ readings t 52 = i := by
      rw [ht]
      simp [selectBit,Code.block,Code.evalNat,readings,addressOp,Function.update,s48,s49,s50,s51,s63,hs]
    exact ⟨hh.1, Fin.ext hh.2.1, hh.2.2.1, ⟨hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1⟩,hh.2.2.2.2.2.2.2.2⟩
  obtain ⟨t55,t56,t57,tFrame,t52⟩ := H
  obtain ⟨t48,t49,t50,t51,t63⟩ := tFrame
  have he : BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval (t 56) (t 55)) (t 63) =
      word w (f.digit m i).toNat := by
    rw [storedBit_value _ _ _ (by rw [t55]; exact (Nat.mod_lt _ hw).trans_le hw') t63, t56,t55]
    rfl
  let e := effect false t m storeBit
  have run := effect_runs pub mac false t m storeBit (by decide)
  have info : e.mem = Function.update m (f.dst+i) (word w (f.digit m i).toNat) ∧
      f.loaded e.bank ∧ (e.bank 52).val = i+1 ∧ TraceOK e.trace [] 4 := by
    have hadd : (t 52+t 63).val = i+1 := by rw [Fin.val_add,t52,t63,Nat.mod_eq_of_lt his]
    simp [e,storeBit,Code.block,effect,Frame.loaded,Function.update,t48,t49,t50,t51,t63,t57,
      TraceOK,tick,BinaryOp.eval] at hadd ⊢
    all_goals first | exact hadd | simp_all [BinaryOp.eval,Frame.digit]
  change Runs pub mac storeBit t m e.trace e.bank e.mem at run
  rw [info.1] at run
  refine ⟨_,_,.seq hr run, ?_, info.2.1, info.2.2.1⟩
  rw [show traceCost (es++e.trace) = traceCost es+traceCost e.trace from VPVNP.RAMBuckets.cost_append ..,
    DiagonalTallyRAM.ordinary_cost (by decide) run,info.2.2.2.1]
  have hslt : selectBit.slots = 5 := by decide
  omega

/-- Memory after writing a consecutive slice of the flattened Boolean output. -/
def writeSlice (dst : ℕ) (g : ℕ → Bool) (m : Memory w) (i : ℕ) : ℕ → Memory w
  | 0 => m
  | n+1 => writeSlice dst g (Function.update m (dst+i) (word w (g i).toNat)) (i+1) n

/-- Decode any suffix of the coordinate-major bit array. It costs at most ten
native ticks per bit and one final test, with all previous words recorded. -/
theorem unpack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (f : Frame)
    (s : Bank w) (m : Memory w) (i n : ℕ) (hf : f.fits w) (hl : f.loaded s)
    (hi : (s 52).val = i) (hlen : i+n = f.total) :
    ∃ es t, Runs pub mac unpack s m es t (writeSlice f.dst (f.digit m) m i n) ∧
      traceCost es ≤ 10*n+1 ∧ f.loaded t ∧ (t 52).val = f.total := by
  induction n generalizing i s m with
  | zero =>
    have ht := hl.2.2.2.1
    have hid : i = f.total := by omega
    refine ⟨_,_, .whileDone (by change ¬(s 52).val < (s 51).val; omega), ?_, hl, hi.trans hid⟩
    simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
  | succ n ih =>
    have hj : i < f.total := by omega
    have hg : s 52 < s 51 := by
      change (s 52).val < (s 51).val
      rw [hi,hl.2.2.2.1]
      exact hj
    obtain ⟨es,t,step,hc,ht,hti⟩ := body_runs pub mac s m f hl hf hj hi
    let m' := Function.update m (f.dst+i) (word w (f.digit m i).toNat)
    obtain ⟨fs,z,loop,hc',hz,hzi⟩ := ih t m' (i+1) ht hti (by omega)
    have he (j : ℕ) (h : j < f.total) : f.digit m' j = f.digit m j := by
      have hdiv : j/f.width ≤ f.total/f.width := Nat.div_le_div_right h.le
      have hsep := hf.2.2.2.2
      have hne : f.src+j/f.width ≠ f.dst+i := by
        rcases hsep with h₁ | h₂
        · exact ((Nat.lt_succ_of_le (Nat.add_le_add_left hdiv _)).trans_le
            (h₁.trans (Nat.le_add_right _ _))).ne
        · exact ((Nat.add_lt_add_left hj _).trans_le (h₂.trans (Nat.le_add_right _ _))).ne'
      simp [Frame.digit,m',hne]
    have congrSlice (start len : ℕ) (hbound : start+len ≤ f.total) (mem : Memory w) :
        writeSlice f.dst (f.digit m') mem start len = writeSlice f.dst (f.digit m) mem start len := by
      induction len generalizing start mem with
      | zero => rfl
      | succ len ih' => rw [writeSlice,writeSlice,he start (by omega),ih' (start+1) (by omega)]
    rw [congrSlice (i+1) n (by omega) m'] at loop
    refine ⟨_,_, .whileStep hg step loop, ?_, hz, hzi⟩
    change 1 + traceCost (es++fs) ≤ _
    rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega

/-- The native output at each named coordinate and bit has the required Boolean value. -/
theorem writeSlice_at (dst : ℕ) (g : ℕ → Bool) (m : Memory w) (i n j : ℕ)
    (hi : i ≤ j) (hj : j < i+n) : writeSlice dst g m i n (dst+j) = word w (g j).toNat := by
  have outside (mem : Memory w) (a len b : ℕ) (hb : b < a ∨ a+len ≤ b) :
      writeSlice dst g mem a len (dst+b) = mem (dst+b) := by
    induction len generalizing a mem with
    | zero => rfl
    | succ len ih => rw [writeSlice,ih _ _ (by omega),Function.update_of_ne (by omega)]
  induction n generalizing m i with
  | zero => omega
  | succ n ih =>
    rw [writeSlice]
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · rw [outside _ _ _ _ (.inl (by omega)), Function.update_self]
    · exact ih _ _ (by omega) (by omega)

/-- Output offset `c*width+j` reads bit `j` of counter `c`, in the original memory. -/
theorem digit_at (f : Frame) (m : Memory w) {c j : ℕ} (hj : j < f.width) :
    f.digit m (c*f.width+j) = (m (f.src+c)).val.testBit j := by
  have hp : 0 < f.width := by omega
  rw [Frame.digit, Nat.mul_comm c f.width, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, Nat.add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]

end DiagonalTallyUnpack

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMSerialize.lean
section

/-! # Passing the computed subtotals to the Fourier query

The instruction table reads the result bank, bit destination and common word width
from frame slots 41–43. The serialized coordinate-major buffer is the input to
the index and scalar assembly, which can extend each word by zero bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Load the word array and requested bit width, then compute the flat bit count. -/
def serializeSetup : Code := .block [
  readFrame 48 60 61 41, readFrame 49 60 61 43, readFrame 50 60 61 42,
  readFrame 51 60 61 33, .binary .mul 51 51 49, .constant 52 0, .constant 63 1]

/-- Read every global word and write its low-to-high bits for the residue entry. -/
def serialize : Code := .seq serializeSetup DiagonalTallyUnpack.unpack

/-- The complete local routine for subtotals, global sums, and the Boolean input layout. -/
def complete : Code := .seq stage serialize

variable {w : ℕ}

/-- Contents of the four directory words used by the bit output stage. -/
def serializeFrame (pub : Arg → Word w) (m : Memory w)
    (f : DiagonalTallyUnpack.Frame) (dim : ℕ) : Prop :=
  let a := (pub 0).val
  (m (a+41)).val = f.src ∧ (m (a+42)).val = f.dst ∧ (m (a+43)).val = f.width ∧
    (m (a+33)).val = dim ∧ f.total = dim*f.width

set_option maxRecDepth 3000 in
private theorem serializeSetup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyUnpack.Frame) (dim : ℕ)
    (hframe : serializeFrame pub m f dim) (hf : f.fits w) (hdir : (pub 0).val+43 < 2^w) :
    ∃ es t, Runs pub mac serializeSetup s m es t m ∧ traceCost es ≤ serializeSetup.slots ∧
      f.loaded t ∧ (t 52).val = 0 := by
  obtain ⟨src,dst,width,hDim,hCount⟩ := hframe
  have hspace := hf.2.2.2.1
  have hw : w ≠ 0 := by intro he; subst w; simp at hdir
  have hsafe : serializeSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [serializeSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,readings,
      addressOp,addressOpFits,Function.update,width,hDim]; omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly serializeSetup pub mac m s hsafe
  refine ⟨es,t,r,hc,?_⟩
  change (readings t 48 = _ ∧ readings t 49 = _ ∧ readings t 50 = _ ∧ readings t 51 = _ ∧
    readings t 63 = _) ∧ readings t 52 = _
  rw [ht]
  simp [serializeSetup,readFrame,Code.block,Code.evalNat,readings,addressOp,Function.update,
    src,dst,width,hDim,hCount]

/-- The serialized image of the total words is obtained by genuine instructions.
Bit `j` of word `c` is placed at `dst+c*width+j`. -/
theorem serialize_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyUnpack.Frame) (dim : ℕ)
    (hframe : serializeFrame pub m f dim) (hf : f.fits w) (hdir : (pub 0).val+43 < 2^w) :
    ∃ es t m', Runs pub mac serialize s m es t m' ∧
      traceCost es ≤ serializeSetup.slots+10*f.total+1 ∧
      ∀ c < dim, ∀ j < f.width,
        m' (f.dst+(c*f.width+j)) = word w ((m (f.src+c)).val.testBit j).toNat := by
  obtain ⟨a,u,ra,ha,hload,hi⟩ := serializeSetup_runs pub mac s m f dim hframe hf hdir
  obtain ⟨b,t,rb,hb,_,_⟩ :=
    DiagonalTallyUnpack.unpack_runs pub mac f u m 0 f.total hf hload hi (Nat.zero_add _)
  refine ⟨a++b,t,_,.seq ra rb,?_,?_⟩
  · rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro c hc j hj
    have hbound : c*f.width+j < f.total := by
      have hh := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt hc)
      rw [Nat.succ_mul] at hh
      rw [hframe.2.2.2.2]; omega
    rw [DiagonalTallyUnpack.writeSlice_at _ _ _ _ _ _ (Nat.zero_le _) (by omega),
      DiagonalTallyUnpack.digit_at f m hj]

/-- The final serialized stage is deterministic through every private and public word probe. -/
theorem complete_unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub mac complete s m es t mt) (b : Runs pub mac complete s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMAcceptance.lean
section

/-!
# Returning from the tally validator forces the claimed row

This is the converse to the constructed run. It uses the actual deterministic prefixes of
the emitted table, so a false claim cannot contribute a second successful continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem seq_tail {a b : Code} {s u z : Bank w} {m mu mz : Memory w} {es fs}
    (ra : Runs pub mac a s m es u mu) (hd : a.deterministic = true)
    (r : Runs pub mac (.seq a b) s m fs z mz) : ∃ gs, Runs pub mac b u mu gs z mz := by
  cases r with
  | atom h _ _ => cases h
  | seq first second =>
    obtain ⟨_,rfl,rfl⟩ := ra.unique_of_deterministic hd first
    exact ⟨_,second⟩

/-- A successful run on a well-formed input forces agreement of all coordinates
in this team's claimed row with its true local increments. -/
theorem stage_sound (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs) {es t mt} (r : Runs pub mac stage s m es t mt) :
    ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j := by
  let localMem := DiagonalTallyScatter.after f.localBase rs m
  let packed := DiagonalTallyBits.outputMemory localMem f.claims xs
  obtain ⟨_,localFit,_,rawFit,claimFit,_,teamFit,_,widthFit⟩ := h.fits
  obtain ⟨_,s₁,r₁,_,loaded⟩ := scatterSetup_runs pub mac m s f h.initialFrame h.fits
  obtain ⟨_,s₂,r₂,_,_,_⟩ := DiagonalTallyScatter.scatter_runs pub mac s₁ m rs loaded
    (by rw [h.recordCount]) localFit.le h.separate h.recordsAt h.coords h.sumsFit
  obtain ⟨_,s₃,r₃,_,p₅₀,p₅₁,p₅₂,p₅₃,p₆₃⟩ := packSetup_runs pub mac localMem s₂ f h.afterLocalFrame h.fits
  obtain ⟨_,s₄,r₄,_,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac s₃ localMem xs p₅₀ p₅₃
    (p₅₁.trans h.claimCount.symm) p₅₂ p₆₃ widthFit h.wordLengths
    (h.claimCount ▸ rawFit) (by rw [h.claimCount]; omega)
    (h.claimCount ▸ h.packSeparate) h.bitsAt
  obtain ⟨_,s₅,r₅,_,h48,h49,h50,h63⟩ := verifySetup_runs pub mac packed s₄ f h.decodedFrame h.fits
  obtain ⟨_,rt₁⟩ := seq_tail r₁ (by decide) r
  obtain ⟨_,rt₂⟩ := seq_tail r₂ (by decide) rt₁
  obtain ⟨_,rt₃⟩ := seq_tail r₃ (by decide) rt₂
  obtain ⟨_,rt₄⟩ := seq_tail r₄ (by decide) rt₃
  obtain ⟨_,rt₅⟩ := seq_tail r₅ (by decide) rt₄
  cases rt₅ with
  | atom h _ _ => cases h
  | seq check _ =>
    have hIndex := Nat.mul_le_mul_right f.dim (Nat.succ_le_of_lt teamFit)
    rw [Nat.succ_mul] at hIndex
    have sound := verifyRow_sound (pub := pub) (macros := mac) f.dim f.localBase
      (f.claims+f.team*f.dim) s₅ packed localFit (by omega) h48 h49 h50 h63 check
    intro j hj
    have outside : f.localBase+j < f.claims ∨ f.claims+xs.length ≤ f.localBase+j := by
      rw [h.claimCount]
      rcases h.localSeparate with h | h <;> omega
    have left := DiagonalTallyBits.outputMemory_outside localMem f.claims (f.localBase+j) xs outside
    have right := contains_claimWord f xs localMem h.claimCount f.team teamFit j hj
    exact left.symm.trans ((sound j hj).trans (by
      simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using right))

/-- The fixed native table has an accepting choice tape exactly for matching claims. -/
theorem stage_accepts_iff (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs) :
    (∃ bits es, TeamRAM.execute (stage.program.fetch pub mac) ⟨0,s⟩ m bits = some es) ↔
      ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
        claimWord f xs f.team j := by
  constructor
  · rintro ⟨bits,es,run⟩
    obtain ⟨⟨t,mt,hr⟩,_⟩ := (Code.execute_iff_runs (c := stage) stage_withoutAccept).mp run
    exact stage_sound pub mac s m f rs xs h hr
  · intro hm
    obtain ⟨es,t,run,_,_⟩ := stage_runs pub mac s m f rs xs h hm
    exact ⟨_,_,(stage_execute_iff run _ _).mpr ⟨rfl,rfl⟩⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMResult.lean
section

/-! # The compiled distributed tally table and its literal output bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- Result bank obtained before bit serialization. -/
def resultBank (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool)) (m : Memory w) :
    Memory w :=
  let packed := DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs
  writeTotals f.toTotalsFrame (fun j => ∑ i : Fin f.teams, claimWord f xs i.val j) packed 0 f.dim

/-- The linked native program checks the current team's common row, sums *every* team
on each coordinate, and returns the literal bits of the resulting word totals. -/
theorem complete_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (g : DiagonalTallyUnpack.Frame)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool)) (hi : Input f pub m rs xs)
    (hm : ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j)
    (hf : g.fits w) (hdir : (pub 0).val+43 < 2^w) (hs : g.src = f.totals)
    (hg : serializeFrame pub (resultBank f rs xs m) g f.dim) :
    ∃ es t m', Runs pub mac complete s m es t m' ∧
      traceCost es ≤ costBound f + serializeSetup.slots+10*g.total+1 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      ∀ c < f.dim, ∀ j < g.width, m' (g.dst+(c*g.width+j)) =
        word w (((∑ i : Fin f.teams, claimWord (w := w) f xs i.val c).val.testBit j).toNat) := by
  obtain ⟨a,u,ra,ha,_⟩ := stage_runs pub mac s m f rs xs hi hm
  obtain ⟨b,t,mt,rb,hb,bits⟩ := serialize_runs pub mac u (resultBank f rs xs m) g f.dim hg hf hdir
  have run : Runs pub mac complete s m (a++b) t mt := ra.seq rb
  refine ⟨a++b,t,mt,run,?_,ordinary_run (by decide) run,?_⟩
  · unfold traceCost
    rw [VPVNP.RAMBuckets.cost_append]; change traceCost a+traceCost b ≤ _; omega
  · intro c hc j hj
    rw [bits c hc j hj, hs, resultBank, writeTotals_at _ _ _ _ _ _ (Nat.zero_le _) (by omega)]

/-- In every accepting execution, including executions of the subsequent bit encoder,
each claim of the current team agrees with the actual subtotal. -/
theorem complete_sound (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (hi : Input f pub m rs xs) {es t mt} (r : Runs pub mac complete s m es t mt) :
    ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j := by
  cases r with
  | atom h _ _ => cases h
  | seq check _ => exact stage_sound pub mac s m f rs xs hi check

/-- Under the machine-word bound the produced bit is the corresponding bit of the
natural sum, even when the final index offset uses many more bits. -/
theorem claimSum_val (f : Frame) (xs : List (List Bool)) (c : ℕ)
    (a : Fin f.teams → ℕ) (h : ∀ i, claimWord (w := w) f xs i.val c = word w (a i))
    (hfit : ∑ i, a i < 2^w) :
    (∑ i : Fin f.teams, claimWord (w := w) f xs i.val c).val = ∑ i, a i := by
  simp_rw [h]
  exact congrArg Fin.val (word_sum a) |>.trans (word_val _ _ hfit)

/-- The complete compiled table admits exactly its chronological tape of empty
choice lists. Every instruction event on a constructed run has positive sign. -/
theorem complete_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es} (r : Runs pub mac complete s m es t mt)
    (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (complete.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := complete) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := complete_unique r run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,r⟩,rfl⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMLayout.lean
section

/-!
# Installing the native tally stage on disjoint word intervals

Only the input memory and the numerical interval endpoints need to be checked by the
caller. The emitted instructions preserve their directory, the still unread common bits,
and every local count outside a written interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter

variable {w : ℕ}

/-- Disjoint half-open physical intervals, allowing either physical ordering. -/
def separated (base len base' len' : ℕ) : Prop :=
  base+len ≤ base' ∨ base'+len' ≤ base

private theorem outside_of_separated {a b x y i : ℕ} (hs : separated a b x y)
    (hl : x ≤ i) (hu : i < x+y) : i < a ∨ a+b ≤ i := by
  rcases hs with h | h <;> omega

private theorem scatter_outside (m : Memory w) (base dim i : ℕ) (rs : List (ℕ × ℕ))
    (hs : ∀ r ∈ rs, r.1 < dim) (ho : i < base ∨ base+dim ≤ i) : after base rs m i = m i := by
  have hz : incrementAt base i rs = 0 := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have hc := hs r List.mem_cons_self
      have he : base+r.1 ≠ i := by omega
      simp only [incrementAt,he,ite_false,zero_add]
      exact ih (fun x hx => hs x (.tail _ hx))
  simp [DiagonalTallyScatter.after,hz,word]

private theorem resident_congr (f : Frame) (pub : Arg → Word w) (m m' : Memory w)
    (hr : f.resident pub m)
    (he : ∀ j, (pub 0).val+32 ≤ j → j < (pub 0).val+44 → m' j = m j) :
    f.resident pub m' := by
  dsimp [Frame.resident] at *
  repeat' rw [he _ (by omega) (by omega)]
  exact hr

/-- Build the execution input from the initial directory, records, and common bit buffer,
using disjoint address intervals. No proof about an intermediate instruction state is needed. -/
theorem Input.of_disjoint (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (fit : f.addressesFit w (pub 0).val) (resident : f.resident pub m)
    (records : RecordsAt m f.records rs) (count : rs.length = f.count)
    (coords : ∀ r ∈ rs, r.1 < f.dim)
    (valuesFit : ∀ a, (m a).val + incrementAt f.localBase a rs < 2^w)
    (raw : DiagonalTallyBits.WordsAt m f.rawBits xs)
    (num : xs.length = f.teams*f.dim) (lengths : ∀ b ∈ xs, b.length = f.width)
    (recordsDisjoint : separated f.records (2*f.count) f.localBase f.dim)
    (localDir : separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (rawLocal : separated f.localBase f.dim f.rawBits ((f.teams*f.dim)*f.width))
    (rawClaim : separated f.rawBits ((f.teams*f.dim)*f.width) f.claims (f.teams*f.dim))
    (claimLocal : separated f.localBase f.dim f.claims (f.teams*f.dim))
    (claimBeforeTotal : f.claims+f.dim*f.teams ≤ f.totals) :
    Input f pub m rs xs := by
  let localMem := after f.localBase rs m
  have keep j (hl : (pub 0).val+32 ≤ j) (hu : j < (pub 0).val+44) :
      localMem j = m j :=
    scatter_outside m f.localBase f.dim j rs coords (outside_of_separated localDir hl (by omega))
  have localFrame := resident_congr f pub m localMem resident keep
  refine ⟨fit,resident,records,count,coords,valuesFit,?_,localFrame,?_,num,lengths,rawClaim,?_,
    claimBeforeTotal,claimLocal⟩
  · intro i hi
    exact outside_of_separated recordsDisjoint (Nat.le_add_right ..) (by omega)
  · apply DiagonalTallyBits.words_congr m localMem f.rawBits f.width xs raw lengths
    intro i hl hu
    rw [num] at hu
    exact scatter_outside m _ _ _ rs coords (outside_of_separated rawLocal hl hu)
  · apply resident_congr f pub localMem _ localFrame
    intro j hl hu
    apply DiagonalTallyBits.outputMemory_outside
    rw [num]
    exact outside_of_separated claimDir hl (by omega)

private theorem total_outside (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w) (j len p : ℕ)
    (h : p < f.totals+j ∨ f.totals+(j+len) ≤ p) : writeTotals f a m j len p = m p := by
  induction len generalizing m j with
  | zero => rfl
  | succ len ih =>
    rw [writeTotals,ih _ _ (by omega)]
    exact Function.update_of_ne (by omega) ..

/-- The final bit encoder can use the original directory in every ordinary layout. -/
theorem resultBank_serializeFrame (f : Frame) (g : DiagonalTallyUnpack.Frame) (pub : Arg → Word w)
    (m : Memory w) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (hi : Input f pub m rs xs) (hg : serializeFrame pub m g f.dim)
    (localDir : separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (totalDir : separated f.totals f.dim ((pub 0).val+32) 12) :
    serializeFrame pub (resultBank f rs xs m) g f.dim := by
  have he (i : ℕ) (hl : (pub 0).val+32 ≤ i) (hu : i < (pub 0).val+44) :
      resultBank f rs xs m i = m i := by
    have ht := outside_of_separated totalDir hl (by omega : i < (pub 0).val+32+12)
    have hc := outside_of_separated claimDir hl (by omega : i < (pub 0).val+32+12)
    have hh := outside_of_separated localDir hl (by omega : i < (pub 0).val+32+12)
    rw [resultBank,total_outside _ _ _ _ _ _ (by simpa using ht),
      DiagonalTallyBits.outputMemory_outside _ _ _ _ (hi.claimCount ▸ hc)]
    exact scatter_outside m _ _ _ rs hi.coords hh
  dsimp [serializeFrame] at *
  repeat' rw [he _ (by omega) (by omega)]
  exact hg

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMBroadcast.lean
section

/-! # Uniqueness of the actual common bit prefix

Each team constrains a different row in a row-major encoding. A fixed field width gives
each bounded subtotal a unique little-endian representation, so the physical broadcast
has multiplicity one for a fully assigned substituted contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM VPVNP.TapeWord

variable {w b R d : ℕ}

/-- Flatten a table of subtotal words to their literal little-endian fields. -/
def broadcast (b : ℕ) (a : Fin R → Fin d → ℕ) : List (List Bool) :=
  List.ofFn fun k : Fin (R*d) => wordBits (word b (a k.divNat k.modNat))

/-- Native input word at a row and coordinate. -/
def fieldWord (w : ℕ) (xs : List (List Bool)) (i : Fin R) (j : Fin d) : Word w :=
  word w (value (xs[(finProdFinEquiv (i,j)).val]?.getD []))

/-- The native reader and the rectangular array use the same flattening order. -/
theorem claimWord_fieldWord (f : Frame) (hd : f.dim = d) (xs : List (List Bool))
    (i : Fin R) (j : Fin d) : claimWord (w := w) f xs i.val j.val = fieldWord w xs i j := by
  simp only [claimWord,fieldWord,hd,finProdFinEquiv_apply_val]

private theorem encoded_field (a : Fin R → Fin d → ℕ) (b : ℕ) (i : Fin R) (j : Fin d) :
    (broadcast b a)[(finProdFinEquiv (i,j)).val]?.getD [] = wordBits (word b (a i j)) := by
  let k := finProdFinEquiv (i,j)
  have hh : k.val < (broadcast b a).length := by simp [broadcast]
  change (broadcast b a)[k.val]?.getD [] = _
  rw [List.getElem?_eq_getElem hh]
  simp only [Option.getD_some,broadcast,List.getElem_ofFn]
  have he : (k.divNat,k.modNat) = (i,j) := finProdFinEquiv.symm_apply_apply _
  exact congrArg (fun p => wordBits (word b (a p.1 p.2))) he

/-- The actual width-limited decode of a generated word gives the specified subtotal. -/
theorem fieldWord_broadcast (a : Fin R → Fin d → ℕ) (hfit : ∀ i j, a i j < 2^b)
    (i : Fin R) (j : Fin d) : fieldWord w (broadcast b a) i j = word w (a i j) := by
  rw [fieldWord,encoded_field,value_wordBits,word_val _ _ (hfit i j)]

private theorem force_field (a : Fin R → Fin d → ℕ) (hb : b ≤ w)
    (hfit : ∀ i j, a i j < 2^b) (xs : List (List Bool)) (hlen : xs.length = R*d)
    (hw : ∀ z ∈ xs, z.length = b)
    (hclaim : ∀ i j, fieldWord w xs i j = word w (a i j)) :
    xs = broadcast b a := by
  apply List.ext_getElem (by simpa [broadcast] using hlen)
  intro k h1 h2
  let l : Fin (R*d) := ⟨k,hlen ▸ h1⟩
  let i := l.divNat
  let j := l.modNat
  have hp : (finProdFinEquiv (i,j)).val = k :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply l)
  have hb' : xs[k].length = b := hw _ (List.getElem_mem h1)
  have hcap : 2^b ≤ 2^w := Nat.pow_le_pow_right (by decide) hb
  have hv := value_lt xs[k]
  rw [hb'] at hv
  have hword := hclaim i j
  rw [fieldWord,hp,List.getElem?_eq_getElem h1,Option.getD_some] at hword
  have hval := congrArg Fin.val hword
  rw [word_val _ _ (hv.trans_le hcap),word_val _ _ ((hfit i j).trans_le hcap)] at hval
  have hdest := encoded_field a b i j
  rw [hp,List.getElem?_eq_getElem h2,Option.getD_some] at hdest
  rw [hdest]
  apply eq_of_length_value
  · simpa using hb'
  · rwa [value_wordBits,word_val _ _ (hfit i j)]

/-- Exactly one fixed-width common bit buffer passes all numeric row constraints. -/
theorem unique_broadcast (a : Fin R → Fin d → ℕ) (hb : b ≤ w) (hfit : ∀ i j, a i j < 2^b) :
    ∃! xs : List (List Bool), xs.length = R*d ∧ (∀ z ∈ xs, z.length = b) ∧
      ∀ i j, fieldWord w xs i j = word w (a i j) := by
  refine ⟨broadcast b a, ⟨by simp [broadcast], ?_, fieldWord_broadcast a hfit⟩, ?_⟩
  · intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    exact length_wordBits _
  · rintro xs ⟨hl,hw,hc⟩
    exact force_field a hb hfit xs hl hw hc

/-- A common broadcast accepted by every native team table equals the literal encoding
of its actual local count words, regardless of the traces and ending states. -/
theorem broadcast_of_complete_runs (a : Fin R → Fin d → ℕ) (hb : b ≤ w)
    (hfit : ∀ i j, a i j < 2^b) (xs : List (List Bool)) (hlen : xs.length = R*d)
    (hw : ∀ z ∈ xs, z.length = b) (f : Fin R → Frame)
    (pub : Fin R → Arg → Word w) (mac : Fin R → TeamOpcode.Macros w 8)
    (s : Fin R → Bank w) (m : Fin R → Memory w) (rs : Fin R → List (ℕ × ℕ))
    (hf : ∀ i, (f i).dim = d ∧ (f i).team = i.val)
    (input : ∀ i, Input (f i) (pub i) (m i) (rs i) xs)
    (localCounts : ∀ i (j : Fin d),
      DiagonalTallyScatter.after (f i).localBase (rs i) (m i) ((f i).localBase+j.val) = word w (a i j))
    (accepted : ∀ i, ∃ es t mt, Runs (pub i) (mac i) complete (s i) (m i) es t mt) :
    xs = broadcast b a := by
  apply force_field a hb hfit xs hlen hw
  intro i j
  obtain ⟨es,t,mt,r⟩ := accepted i
  have hm := complete_sound (pub i) (mac i) (s i) (m i) (f i) (rs i) xs (input i) r
    j.val ((hf i).1 ▸ j.isLt)
  rw [(hf i).2,claimWord_fieldWord (f i) (hf i).1 xs i j,localCounts] at hm
  exact hm.symm

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMClear.lean
section

/-! # Initializing the local counter array through the actual instruction table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Locate the team's fresh counter bank and initialize the clear-loop cursor. -/
def clearSetup : Code := .block [readFrame 48 60 61 32,readFrame 49 60 61 33,
  .constant 50 0,.constant 51 0,.constant 63 1]

/-- Explicitly write one zero word and advance the coordinate number. -/
def clearStep : Code := .block [.binary .add 52 48 50,.store 52 51,.binary .add 50 50 63]

/-- The scratch contents before the routine may be arbitrary. -/
def clear : Code := .seq clearSetup (.whileLt 50 49 clearStep)

/-- Memory after resetting a prefix of the team's local counters. -/
def cleared {α : Type*} [Zero α] (m : ℕ → α) (base n a : ℕ) : α :=
  if base≤a ∧ a<base+n then 0 else m a

private theorem cleared_succ {α : Type*} [Zero α] (m : ℕ → α) (base n : ℕ) :
    Function.update (cleared m base n) (base+n) 0 = cleared m base (n+1) := by
  funext a
  by_cases h : a=base+n
  · subst a; simp [cleared]
  · rw [Function.update_of_ne h]
    unfold cleared; split_ifs <;> first | rfl | omega

private structure ClearState (base dim i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  baseEq : z.reg 48=base
  limit : z.reg 49=dim
  cursor : z.reg 50=i
  zeroEq : z.reg 51=0
  oneEq : z.reg 63=1
  mem : z.mem=cleared orig base i

variable {w : ℕ}

private theorem clear_step_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base dim i : ℕ) (orig : ℕ → ℕ)
    (hi : i<dim) (room : base+dim<2^w) (hs : ClearState base dim i orig (.ofWords s m)) :
    BoundedRun pub mac clearStep s m clearStep.slots (ClearState base dim (i+1) orig) := by
  let z := NatState.ofWords s m
  change ClearState base dim i orig z at hs
  obtain ⟨b,d,c,zeroEq,oneEq,mem⟩ := hs
  have safe : clearStep.fixedSafe w (readings pub) z := by
    simp [clearStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,b,c,oneEq]; omega
  apply (clearStep.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change ClearState base dim (i+1) orig (clearStep.fixedEval (readings pub) z)
  constructor
  case mem =>
    simp [clearStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,b,c,zeroEq,mem,
      cleared_succ]
  all_goals simp [clearStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,b,d,c,zeroEq,oneEq]

/-- Every local coordinate starts at zero after the native routine, independently of
old memory. All other addresses retain their preceding values. -/
theorem clear_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (hr : f.resident pub m) (fit : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac clear s m es t (cleared m f.localBase f.dim) ∧
      traceCost es ≤ clearSetup.slots+4*f.dim+1 := by
  obtain ⟨base,dim,_,_,_,_,_,_,_,_⟩ := hr
  obtain ⟨dir,room,_,_,_,_,_,_,_⟩ := fit
  have hw : w≠0 := by rintro rfl; simp at dir
  have safe : clearSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [clearSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOpFits,readings,hw]; omega
  obtain ⟨a,t,ra,ha,ht⟩ := clearSetup.runReadOnly pub mac m s safe
  have init : ClearState f.localBase f.dim 0 (readings m) (.ofWords t m) := by
    constructor
    case mem => funext i; simp [cleared,NatState.ofWords]
    all_goals
      change readings t _ = _
      rw [ht]
      simp [clearSetup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,base,dim]
  obtain ⟨b,z,mz,rb,hb,hz⟩ := run_counted_loop pub mac 50 49 clearStep f.dim clearStep.slots
    (fun i => ClearState f.localBase f.dim i (readings m)) (fun _ _ h => ⟨h.cursor,h.limit⟩)
    (fun i hi su mu h => clear_step_runs pub mac su mu f.localBase f.dim i _ hi room h)
    0 (by omega) t m init
  have hm : mz=cleared m f.localBase f.dim := by
    funext j
    apply Fin.ext
    simpa only [cleared,NatState.ofWords,readings,apply_ite Fin.val,Fin.val_zero] using congrFun hz.mem j
  refine ⟨_,_,ra.seq (hm ▸ rb),?_⟩
  rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.sub_zero,show clearStep.slots = 3 by decide] at hb; omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionHeaderFields.lean
section

/-! # The mode bit, auxiliary bits and subtotal fields in a common transmission header

Evaluation carries fixed-width little-endian subtotal claims in row-major order.
The unit branch uses the all-zero header of the same physical length. The copied
words, including a possible zero padding suffix, supply the actual native tally
reader at the address immediately following the mode and auxiliary bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {R d b w : ℕ}

/-- Evaluation-mode spelling for a candidate list of subtotal fields. -/
def spelling (aux : List Bool) (fields : List (List Bool)) : List Bool :=
  true :: (aux ++ fields.flatten)

/-- Canonical evaluation header carrying each team's actual subtotal words. -/
def evaluation (aux : List Bool) (b : ℕ) (claims : Fin R → Fin d → ℕ) : List Bool :=
  spelling aux (DiagonalTallyRAM.broadcast b claims)

/-- The all-zero unit-mode header occupies the same reserved range. -/
def unit (length : ℕ) : List Bool := List.replicate length false

/-- Append exactly the unused zero bits of a fixed-width transmission header. -/
def padded (header : List Bool) (extra : ℕ) := header ++ List.replicate extra false

/-- The canonical claim bank has exactly one field per team and coordinate. -/
theorem field_count (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).length = R*d := by simp [DiagonalTallyRAM.broadcast]

/-- Every canonical subtotal word has the public field width, including zero-width words. -/
theorem field_width (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    ∀ xs ∈ DiagonalTallyRAM.broadcast b claims, xs.length = b := by
  intro xs h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact length_wordBits _

/-- Number of literal subtotal bits broadcast in row-major order. -/
theorem flat_length (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).flatten.length = R*d*b := by
  rw [List.length_flatten, List.map_eq_replicate_iff.mpr (field_width claims b),
    List.sum_replicate_nat, field_count]

/-- One mode bit, the auxiliary bit string, and the full common subtotal bank. -/
theorem evaluation_length (aux : List Bool) (b : ℕ) (claims : Fin R → Fin d → ℕ) :
    (evaluation aux b claims).length = 1+aux.length+R*d*b := by
  simp only [evaluation,spelling,List.length_cons,List.length_append,flat_length]; omega

/-- Equal physical lengths of the canonical unit and zero-padded evaluation spellings. -/
theorem unit_length (aux : List Bool) (b extra : ℕ) (claims : Fin R → Fin d → ℕ) :
    (unit (1+aux.length+R*d*b+extra)).length = (padded (evaluation aux b claims) extra).length := by
  simp [unit,padded,evaluation_length]

/-- Every bit occupies one shared-memory word, with its literal Boolean value. -/
def FlatAt (m : Memory w) (base : ℕ) (xs : List Bool) : Prop :=
  ∀ i : Fin xs.length, m (base+i.val) = word w xs[i].toNat

/-- Read the initial segment of a copied physical bit bank. -/
theorem FlatAt.left {m : Memory w} {base : ℕ} {xs ys : List Bool} (h : FlatAt m base (xs++ys)) :
    FlatAt m base xs := by
  intro i
  have hi : i.val < (xs++ys).length := by simp; omega
  have k := h ⟨i.val,hi⟩
  change m (base+i.val) = word w (xs++ys)[i.val].toNat at k
  rwa [List.getElem_append_left i.isLt] at k

/-- Read the suffix at the physical address following the initial segment. -/
theorem FlatAt.right {m : Memory w} {base : ℕ} {xs ys : List Bool} (h : FlatAt m base (xs++ys)) :
    FlatAt m (base+xs.length) ys := by
  intro i
  have hi : xs.length+i.val < (xs++ys).length := by simp
  have k := h ⟨xs.length+i.val,hi⟩
  change m (base+(xs.length+i.val)) = word w (xs++ys)[xs.length+i.val].toNat at k
  change m ((base+xs.length)+i.val) = word w ys[i.val].toNat
  simpa only [List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val),
    Nat.add_sub_cancel_left,Nat.add_assoc] using k

private theorem bitsFromFlat {m : Memory w} (hw : 0 < w) (base : ℕ) (xs : List Bool)
    (read : FlatAt m base xs) : DiagonalTallyBits.BitsAt m base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons x xs ih =>
    have h := read ⟨0,by simp⟩
    change m (base+0) = word w x.toNat at h
    have fit : x.toNat < 2^w := by have one := Nat.one_lt_two_pow hw.ne'; cases x <;> simp_all
    refine ⟨by rw [Nat.add_zero] at h; rw [h,word_val w _ fit],?_⟩
    exact ih (base+1) (FlatAt.right (xs := [x]) (ys := xs) read)

/-- Turn actual contiguous Boolean words into the nested native reader's per-field input.
At positive machine width both bit values have their ordinary natural readings. -/
theorem fieldsFromFlat {m : Memory w} (hw : 0 < w) (base : ℕ) (xs : List (List Bool))
    (read : FlatAt m base xs.flatten) : DiagonalTallyBits.WordsAt m base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons x xs ih =>
    change FlatAt m base (x++xs.flatten) at read
    exact ⟨bitsFromFlat hw base x read.left, ih (base+x.length) read.right⟩

/-- The first subtotal field begins immediately after the copied mode bit and auxiliary string. -/
theorem fieldsAt {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (xs : List (List Bool)) (read : FlatAt m copyBase (spelling aux xs)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) xs := by
  have tail : FlatAt m (copyBase+1) (aux++xs.flatten) :=
    FlatAt.right (xs := [true]) (ys := aux++xs.flatten) read
  exact fieldsFromFlat hw _ xs tail.right

/-- The same absolute field addresses are read from a header whose reservation ends in zeros. -/
theorem fieldsAt_padded {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (xs : List (List Bool)) (extra : ℕ) (read : FlatAt m copyBase (padded (spelling aux xs) extra)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) xs := fieldsAt hw copyBase aux xs read.left

/-- Specialization to the exact field values used to construct an evaluation run. -/
theorem evaluation_fieldsAt {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (b : ℕ) (claims : Fin R → Fin d → ℕ) (read : FlatAt m copyBase (evaluation aux b claims)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) (DiagonalTallyRAM.broadcast b claims) :=
  fieldsAt hw copyBase aux _ read

/-- The native reader interprets a flat claim bank in consecutive fields of the public width. -/
def splitFields (width count : ℕ) (bits : List Bool) : List (List Bool) :=
  (List.replicate count width).splitLengths bits

/-- Splitting at the public field boundaries consumes all bits of a correctly sized bank. -/
theorem splitFields_flatten (width count : ℕ) (bits : List Bool) (h : bits.length = count*width) :
    (splitFields width count bits).flatten = bits :=
  List.flatten_splitLengths _ _ (by rw [List.sum_replicate_nat,h])

/-- Every interpreted field has the public width, also when that width is zero. -/
theorem splitFields_width (width count : ℕ) (bits : List Bool) (h : bits.length = count*width) :
    ∀ s ∈ splitFields width count bits, s.length = width := by
  have eq := List.map_splitLengths_length bits (List.replicate count width) (by rw [List.sum_replicate_nat,h])
  intro s hs
  have mem := List.mem_map_of_mem (f := List.length) hs
  change s.length ∈ ((List.replicate count width).splitLengths bits).map List.length at mem
  rw [eq] at mem
  exact (List.mem_replicate.mp mem).2

private theorem split_flatten (xs : List (List Bool)) :
    (xs.map List.length).splitLengths xs.flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Reading the canonical flat bit bank restores the exact original subtotal fields. -/
theorem splitFields_broadcast (b : ℕ) (claims : Fin R → Fin d → ℕ) :
    splitFields b (R*d) (DiagonalTallyRAM.broadcast b claims).flatten =
      DiagonalTallyRAM.broadcast b claims := by
  have lengths := List.map_eq_replicate_iff.mpr (field_width claims b)
  rw [field_count] at lengths
  rw [splitFields,← lengths,split_flatten]

/-- An arbitrary correctly sized copied claim string directly supplies the native
reader's consecutive fixed-width fields. -/
theorem splitFieldsAt {m : Memory w} (hw : 0 < w) (copyBase width count : ℕ) (aux raw : List Bool)
    (size : raw.length = count*width) (read : FlatAt m copyBase (true :: (aux++raw))) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) (splitFields width count raw) := by
  apply fieldsAt hw copyBase aux
  rwa [spelling,splitFields_flatten width count raw size]

/-- Exactly one literal flat claim string decodes to a given bounded table of counts.
Fixed-width splitting and flattening are inverse even for empty banks or zero-width fields. -/
theorem unique_claim_bits (claims : Fin R → Fin d → ℕ) (hb : b ≤ w) (fits : ∀ i j, claims i j < 2^b) :
    ∃! raw : List Bool, raw.length = R*d*b ∧
      ∀ i j, DiagonalTallyRAM.fieldWord w (splitFields b (R*d) raw) i j = word w (claims i j) := by
  let fields := DiagonalTallyRAM.broadcast b claims
  refine ⟨fields.flatten,⟨flat_length claims b,?_⟩,?_⟩
  · intro i j
    rw [show splitFields b (R*d) fields.flatten = fields from splitFields_broadcast ..]
    exact DiagonalTallyRAM.fieldWord_broadcast claims fits i j
  · rintro raw ⟨n,h⟩
    have hu := DiagonalTallyRAM.unique_broadcast claims hb fits
    have eq := hu.unique (y₁ := splitFields b (R*d) raw) (y₂ := fields)
      ⟨by simp [splitFields],splitFields_width b (R*d) raw n,h⟩
      ⟨field_count claims b,field_width claims b,DiagonalTallyRAM.fieldWord_broadcast claims fits⟩
    rw [← eq,splitFields_flatten b (R*d) raw n]

/-- Every evaluation header whose interpreted claims pass the actual native tally checks
is the canonical spelling of the checked local counts. The auxiliary bits are fixed here. -/
theorem evaluation_of_complete_runs (aux bits : List Bool) (claims : Fin R → Fin d → ℕ)
    (hb : b ≤ w) (fits : ∀ i j, claims i j < 2^b) (count : bits.length = R*d*b)
    (f : Fin R → DiagonalTallyRAM.Frame) (pub : Fin R → Arg → Word w)
    (mac : Fin R → TeamOpcode.Macros w 8) (s : Fin R → Bank w) (m : Fin R → Memory w)
    (rs : Fin R → List (ℕ × ℕ)) (hf : ∀ i, (f i).dim = d ∧ (f i).team = i.val)
    (input : ∀ i, DiagonalTallyRAM.Input (f i) (pub i) (m i) (rs i) (splitFields b (R*d) bits))
    (localCounts : ∀ i (j : Fin d), DiagonalTallyScatter.after (f i).localBase (rs i) (m i)
      ((f i).localBase+j.val) = word w (claims i j))
    (accepted : ∀ i, ∃ es t mt, Runs (pub i) (mac i) DiagonalTallyRAM.complete (s i) (m i) es t mt) :
    true :: (aux++bits) = evaluation aux b claims := by
  have eq := DiagonalTallyRAM.broadcast_of_complete_runs claims hb fits (splitFields b (R*d) bits)
    (by simp [splitFields]) (splitFields_width b (R*d) bits count) f pub mac s m rs hf input localCounts accepted
  rw [evaluation,spelling,← eq,splitFields_flatten b (R*d) bits count]

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryFit.lean
section

/-! # Public word-fit tests for the compact delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- For one candidate it suffices to fit its half-open field and block endpoints.
The explicit index bound also covers a zero-width block during setup. -/
structure EndpointsFit (w start len block step : ℕ) : Prop where
  /-- Positive width is the Euclidean divisor. -/
  positive : 0 < block
  /-- Absolute block number. -/
  index : start/block+step < 2^w
  /-- End of the source field. -/
  fieldEnd : start+len < 2^w
  /-- End of the addressed uniform block. -/
  blockEnd : (start/block+step)*block+block < 2^w

private theorem intersection_safe_iff {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    intersection.safeReadOnly w pub mem s ↔ EndpointsFit w (s 22) (s 23) (s 24) (s 25) := by
  have iff : ∀ a b c e, EndpointsFit w a b c e ↔ 0 < c ∧ a/c+e < 2^w ∧
      a+b < 2^w ∧ (a/c+e)*c+c < 2^w := fun a b c e =>
    ⟨fun h => ⟨h.positive,h.index,h.fieldEnd,h.blockEnd⟩,fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩
  by_cases left : s 22 < (s 22/s 24+s 25)*s 24 <;>
    by_cases right : (s 22/s 24+s 25)*s 24+s 24 < s 22+s 23 <;>
    simp (config := { decide := true }) [intersection, Code.block, Code.evalNat, Code.safeReadOnly,
      addressOpFits,addressOp,left,right,iff] <;> omega

/-- The private case uses the end of the actual two-word descriptor and both output
offsets. These numerical inequalities only refer to the original public layout. -/
def LayoutFitsPrivate (d : Layout) (w base : ℕ) (dest : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  let j := i/2
  let start := j*d.description
  let block := d.literal/2
  let step := i%2
  let beginAt := max start ((start/block+step)*block)
  EndpointsFit w start d.description block step ∧
    base+j*2+1 < 2^w ∧ d.literal + beginAt < 2^w ∧ (dest j).2+beginAt < 2^w

/-- The live case uses its team/site entry in the two-word public placement array.
The stored offset and both intersection endpoints are checked before writing a row. -/
def LayoutFitsLive (d : Layout) (w base : ℕ) (dest : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  let j := i - 2*d.entries
  let k := d.literal/d.block+2
  let u := j/k
  let a := u/d.fields
  let team := a/d.processors
  let start := a%d.processors*d.stride + u%d.fields*(d.literal+(d.teams-1)*d.link)
  let site := start/d.block+j%k
  let entry := team*d.sites+site
  let beginAt := max start (site*d.block)
  EndpointsFit w start d.literal d.block (j%k) ∧
    base+entry*2+1 < 2^w ∧ (dest entry).2+(beginAt-site*d.block) < 2^w

private theorem componentFits {x y base cap : ℕ} (h : base+(x+y)*2+1 < cap) : x < cap := by omega

/-- A finite list of ordinary coordinate inequalities certifies each candidate's
actual fixed-word computation, including all subtractions and Euclidean divisors. -/
theorem candidate_safe {w : ℕ} {d : Layout} {p l : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) (h : Prepared d p l s) (hp : 0 < d.processors) (hf : 0 < d.fields)
    (hrow : if s 19 < 2*d.entries then LayoutFitsPrivate d w p (placement mem p) (s 19)
      else LayoutFitsLive d w l (placement mem l) (s 19)) :
    candidate.safeReadOnly w pub mem s := by
  rcases h with ⟨⟨h0,h1,h2⟩,⟨h3,h4,h5,h6,h7,h8,h9,h10⟩,⟨h11,h12⟩,⟨h13,h14,h15,h16,h17,h18⟩⟩
  by_cases priv : s 19 < 2*d.entries
  · simp only [priv,ite_true,LayoutFitsPrivate,placement] at hrow
    obtain ⟨he,ha,ho,hd⟩ := hrow
    have room := he
    rcases he with ⟨hb,hi,hs,hl⟩
    simp (config := { decide := true }) [candidate,privateCandidate,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOpFits,addressOp,priv,h13,h15,h4,h5,h9,h1,h2,h11,hp,intersect_eval,getPlacement,
      intersection_safe_iff,room]
    omega
  · simp only [priv,ite_false,LayoutFitsLive,placement] at hrow
    obtain ⟨he,ha,hd⟩ := hrow
    have hx := componentFits ha
    have room := he
    rcases he with ⟨hb,hi,hs,hl⟩
    simp (config := { decide := true }) [candidate,liveCandidate,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOpFits,addressOp,priv,h13,h14,h8,h10,h4,h16,h17,h5,h7,h1,h2,h12,hp,hf,intersect_eval,
      getPlacement,intersection_safe_iff,room]
    repeat' apply And.intro
    all_goals omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryLoop.lean
section

/-! # Running the compact directory loop on the shared team memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- The memory words emitted by a positive candidate; empty candidates emit none. -/
def output (w : ℕ) (r : Row) : List (Word w) :=
  if r.width = 0 then [] else r.words.map (word w)

/-- Each populated record occupies seven words; a skipped record occupies zero. -/
theorem output_length (w : ℕ) (r : Row) : (output w r).length = if r.width = 0 then 0 else 7 := by
  by_cases h : r.width = 0 <;> simp [output,h,Row.words]

private theorem prepared_congr {d : Layout} {p l : ℕ} {s t : Reg → ℕ} (h : Prepared d p l s)
    (ht : ∀ i : Reg, i.val ≤ 18 → t i = s i) : Prepared d p l t := by
  rcases h with ⟨hc,hs,hb,hd⟩
  constructor <;> simp (config := { decide := true }) [ht,hc,hs,hb,hd]

private theorem result_words (s : Bank w) :
    [32,33,34,35,36,37,38].map s = (result (readings s)).words.map (word w) := by
  simp [result,Row.words,readings,word]

/-- Execute a single candidate, skipping it if its width vanishes. The candidate counter
advances in both cases, but the output address advances only on a populated row. -/
theorem rowStep_runs {d : Layout} {p l : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : ℕ) (prepared : Prepared d p l (readings s))
    (ptr : (s 20).val = a) (room : a+7 < 2^w) (next : (s 19).val+1 < 2^w)
    (safe : candidate.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let row := d.row (placement (readings m) p) (placement (readings m) l) (s 19).val
    ∃ es t, Runs pub macros rowStep s m es t (putWords m a (output w row)) ∧
      traceCost es ≤ candidate.slots+18 ∧ Prepared d p l (readings t) ∧
      (t 19).val = (s 19).val+1 ∧ (t 20).val = a+(output w row).length ∧ t 21 = s 21 := by
  let row := d.row (placement (readings m) p) (placement (readings m) l) (s 19).val
  obtain ⟨es,u,hcalc,hcost,hu⟩ := candidate.runReadOnly pub macros m s safe
  have hlow (i : Reg) (hi : i.val < 22) : u i = s i := by
    apply Fin.ext
    exact (congrFun hu i).trans (candidate.evalNat_protected _ _ _ (by decide : candidate.protects 22 = true) i hi)
  have hres : result (readings u) = row :=
    (congrArg result hu).trans (candidate_eval _ _ _ prepared)
  have hzero : (u 0).val = 0 := (congrArg Fin.val (hlow 0 (by decide))).trans prepared.constants.1
  have hone : u 1 = 1 := by
    have h : (u 1).val = 1 := (congrArg Fin.val (hlow 1 (by decide))).trans prepared.constants.2.1
    apply Fin.ext
    simpa only [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w)] using h
  have hptr : u 20 = word w a := Fin.ext (by rw [hlow _ (by decide),ptr,word_val w a (by omega)])
  have hw : (u 38).val = row.width := congrArg Row.width hres
  let branch : Code := .ifLt 0 38 (pushWords [32,33,34,35,36,37,38]) .nop
  have emit : ∃ fs v, Runs pub macros branch u m fs v (putWords m a (output w row)) ∧
      traceCost fs ≤ 16 ∧ (∀ i : Reg, i ≠ 20 → v i = u i) ∧
      (v 20).val = a+(output w row).length := by
    by_cases hz : row.width = 0
    · have guard : ¬ u 0 < u 38 := by change ¬ (u 0).val < (u 38).val; omega
      have r := Runs.ifLt (pub := pub) (macros := macros) (s := u) (m := m) (x := 0) (y := 38) (a := pushWords [32,33,34,35,36,37,38]) (b := .nop)
        (by simpa only [guard,ite_false] using (Runs.localStep (pub := pub) (macros := macros)
          (c := .nop) (s := u) m rfl rfl))
      refine ⟨[tick w,tick w],u,?_,by change 2 ≤ 16; decide, fun _ _ => rfl,?_⟩
      · simpa [branch,output,hz,putWords] using r
      · simpa [output,hz] using (congrArg Fin.val (hlow 20 (by decide))).trans ptr
    · have guard : u 0 < u 38 := by change (u 0).val < (u 38).val; omega
      obtain ⟨fs,run,ct⟩ := pushWords_runs pub macros [32,33,34,35,36,37,38] u m a hptr hone room (by decide)
      have words : [32,33,34,35,36,37,38].map u = output w row := by
        rw [result_words,hres,output,ite_eq_right hz]
      rw [words] at run
      refine ⟨_,_,Runs.ifLt (by simpa only [guard,ite_true] using run),?_,
        fun i hi => Function.update_of_ne hi ..,?_⟩
      · change 1+traceCost fs ≤ 16
        simp only [List.length_cons,List.length_nil] at ct
        omega
      · rw [Function.update_self,output_length,ite_eq_right hz]
        exact word_val w (a+7) room
  obtain ⟨fs,v,r,hc,hkeep,hv⟩ := emit
  let m' := putWords m a (output w row)
  let t := Function.update v 19 (v 19 + v 1)
  have advance : Runs pub macros (.binary .add 19 19 1) v m' [tick w] t m' := Runs.localStep _ rfl rfl
  have keep (i : Reg) (hi : i.val ≤ 18) : t i = s i := by
    have h19 : i ≠ 19 := by intro e; subst i; omega
    have h20 : i ≠ 20 := by intro e; subst i; omega
    exact (Function.update_of_ne h19 ..).trans ((hkeep i h20).trans (hlow i (by omega)))
  refine ⟨_,t,.seq hcalc (.seq r advance),?_,prepared_congr prepared (fun i hi => congrArg Fin.val (keep i hi)),?_,?_,?_⟩
  · rw [show traceCost (es ++ (fs ++ [tick w])) = traceCost es + (traceCost fs + 1) by
      simp only [traceCost,VPVNP.RAMBuckets.cost_append]; rfl]
    omega
  · rw [show t 19 = v 19+v 1 from Function.update_self .., hkeep 19 (by decide), hkeep 1 (by decide),
      hlow 19 (by decide), hone, Fin.val_add]
    simp only [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2^w),Nat.mod_eq_of_lt next]
  · simpa [t] using hv
  · change Function.update v 19 (v 19+v 1) 21 = s 21
    rw [Function.update_of_ne (by decide : (21:Reg) ≠ 19),hkeep 21 (by decide),hlow 21 (by decide)]

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end
