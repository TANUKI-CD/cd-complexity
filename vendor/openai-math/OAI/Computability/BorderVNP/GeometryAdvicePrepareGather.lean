-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalTallyScatter
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.VPVNP.RAMTapeWordSimple
import OAI.Computability.BorderVNP.TransmissionCost

-- OAI/Computability/BorderVNP/DiagonalTallyScatterLoop.lean
section

/-! # Correctness and trace uniqueness of the native tally scatter loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val word_add TraceOK)

variable {w : ℕ}

private theorem recordsAt_congr (m m' : Memory w) (rs : List (ℕ × ℕ)) (p : ℕ)
    (h : RecordsAt m p rs) (he : ∀ a, p ≤ a → a < p+2*rs.length → m' a = m a) :
    RecordsAt m' p rs := by
  induction rs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨a,b,ht⟩ := h
    have hp := he p le_rfl (by simp)
    have hp' := he (p+1) (by omega) (by simp; omega)
    refine ⟨hp ▸ a, hp' ▸ b, ih (p+2) ht (fun j hj hbound => he j (by omega) ?_)⟩
    simp only [List.length_cons] at *
    omega

private theorem word_val_self (a : Word w) : word w a.val = a :=
  Fin.ext (word_val w a.val a.isLt)

private theorem after_cons (base i v p : ℕ) (m : Memory w) (rs : List (ℕ × ℕ))
    (hv : (m (p+1)).val = v) :
    after base rs (Function.update m (base+i) (m (base+i) + m (p+1))) = after base ((i,v)::rs) m := by
  have he : word w v = m (p+1) := hv ▸ word_val_self _
  funext a
  by_cases h : a = base+i
  · subst a
    simp [after, incrementAt, he, add_assoc]
  · simp [after, incrementAt, h, Ne.symm h]

/-- When the natural sum fits the word, reading the final physical tally returns
the integer subtotal without reduction modulo the word width. -/
theorem after_val (base a : ℕ) (rs : List (ℕ × ℕ)) (m : Memory w)
    (h : (m a).val + incrementAt base a rs < 2^w) :
    (after base rs m a).val = (m a).val + incrementAt base a rs := by
  have hi : incrementAt base a rs < 2^w := by omega
  simp only [after, Fin.val_add, word_val w _ hi, Nat.mod_eq_of_lt h]

/-- At tally coordinate `i` the increment is exactly the sum of every record
targeting that coordinate, including repeated visits. -/
theorem incrementAt_coordinate (base i : ℕ) (rs : List (ℕ × ℕ)) :
    incrementAt base (base+i) rs = ((rs.filter (fun r => decide (r.1 = i))).map Prod.snd).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.1 = i <;> simp [incrementAt, h, ih]

/-- The final memory equals the initial memory plus all increments at each address.
The only ticks other than the thirteen ticks per record are the final loop test. -/
theorem loop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rs : List (ℕ × ℕ)) {base dim p stop : ℕ}
    (hs : Loaded s base dim p stop) (hend : p+2*rs.length = stop)
    (hbase : base+dim ≤ 2^w) (hsep : Separate base dim p stop) (hr : RecordsAt m p rs)
    (hcoords : ∀ r ∈ rs, r.1 < dim) (htally : ∀ a, (m a).val + incrementAt base a rs < 2^w) :
    ∃ es t, Runs pub mac (.whileLt 50 51 body) s m es t (after base rs m) ∧
      Loaded t base dim stop stop ∧ Preserved s t ∧ TraceOK es [] (13*rs.length+1) := by
  induction rs generalizing s m p with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hend
    subst stop
    have he : s 50 = s 51 := Fin.ext (hs.2.2.1.trans hs.2.2.2.1.symm)
    have hm : after base [] m = m := by ext; simp [after,incrementAt]
    rw [hm]
    refine ⟨_, s, .whileDone (by simp [he]), hs, (fun _ _ _ _ _ _ _ => rfl), ?_⟩
    simp [TraceOK,tick]
  | cons r rs ih =>
    obtain ⟨i,v⟩ := r
    have hh : p+2+2*rs.length = stop := by simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hend
    have hi := hcoords (i,v) (List.mem_cons_self)
    change i < dim at hi
    have hguard : s 50 < s 51 := by
      change (s 50).val < (s 51).val
      rw [hs.2.2.1,hs.2.2.2.1]; omega
    obtain ⟨hcoord,hinc,hrest⟩ := hr
    have hv : (m (base+i)).val + v < 2^w := by
      have h := htally (base+i)
      simp [incrementAt] at h
      omega
    obtain ⟨es,t,hbody,hloaded,hpres,htrace⟩ := body_runs pub mac s m hs (by omega) hi (by omega)
      hv hcoord hinc
    let m' := Function.update m (base+i) (m (base+i)+m (p+1))
    have hdis := hsep i hi
    have hr' : RecordsAt m' (p+2) rs := recordsAt_congr m m' rs _ hrest (fun a ha hb => by
      have : a ≠ base+i := by omega
      simp [m',this])
    have hs' : Separate base dim (p+2) stop := by
      intro j hj
      have h := hsep j hj
      omega
    have ht' (a : ℕ) : (m' a).val + incrementAt base a rs < 2^w := by
      have h := htally a
      by_cases ha : a = base+i
      · subst a
        have hadd : (m (base+i)+m (p+1)).val = (m (base+i)).val + v := by
          rw [Fin.val_add, Nat.mod_eq_of_lt (by omega),hinc]
        simpa [m',hadd,incrementAt,Nat.add_assoc] using h
      · simpa [m',incrementAt,ha,Ne.symm ha] using h
    obtain ⟨fs,z,hloop,hz,hpz,hfz⟩ := ih t m' hloaded hh hs' hr' (fun j hj => hcoords _ (.tail _ hj)) ht'
    have run := Runs.whileStep hguard hbody hloop
    change Runs pub mac (.whileLt 50 51 body) s m _ z (after base rs m') at run
    rw [show after base rs m' = after base ((i,v)::rs) m from after_cons base i v p m rs hinc] at run
    refine ⟨_, z, run, hz, hpres.trans hpz, ?_⟩
    have he : 12+(13*rs.length+1)+1 = 13*((i,v)::rs).length+1 := by simp; omega
    simpa only [he, List.nil_append] using (htrace.append hfz).cons_tick

/-- The complete fragment returns after exactly `13 * rs.length + 3` native ticks.
Every address is updated by its natural subtotal, all private choices are empty and
all signs are positive. -/
theorem scatter_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (rs : List (ℕ × ℕ)) {base dim p stop : ℕ} (hs : Loaded s base dim p stop)
    (hend : p+2*rs.length = stop) (hbase : base+dim ≤ 2^w) (hsep : Separate base dim p stop)
    (hr : RecordsAt m p rs) (hcoords : ∀ r ∈ rs, r.1 < dim)
    (htally : ∀ a, (m a).val + incrementAt base a rs < 2^w) :
    ∃ es t, Runs pub mac scatter s m es t (after base rs m) ∧ Loaded t base dim stop stop ∧
      Preserved s t ∧ TraceOK es [] (13*rs.length+3) := by
  obtain ⟨es,t,run,hz,hpres,htrace⟩ := loop_runs pub mac s m rs hs hend hbase hsep hr hcoords htally
  have he : t 50 = t 51 := Fin.ext (hz.2.2.1.trans hz.2.2.2.1.symm)
  let mt := after base rs m
  have tail : Runs pub mac (.ifEq 50 51 .nop .reject) t mt [tick w,tick w] t mt :=
    .ifEq (by rw [ite_eq_left he]; exact Runs.localStep _ rfl rfl)
  have ht : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
  exact ⟨_,t,.seq run tail,hz,hpres,by simpa [Nat.add_assoc] using htrace.append ht⟩

/-- The emitted native table accepts exactly one trace and its choice tape for a
valid scatter execution. This uses the inverse instruction decoding theorem. -/
theorem scatter_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (h : Runs pub mac scatter s m es t mt) (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (scatter.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := scatter) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := h.unique_of_deterministic (by decide) run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyBits.lean
section

/-! # Native little-endian packing of broadcast subtotal bits

Registers 50 through 53 contain the first bit address, word count, bits per
word, and first destination address. Register 63 contains one. The fragment
consumes consecutive one-word bits, advances both cursors, and verifies the
encoding and machine width on the actual instruction path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits
open scoped Fin.CommRing

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)

/-- Consume one Boolean digit and advance its address, power of two, and position. -/
def digitUpdate : Code := .block [.binary .mul 60 59 57, .binary .add 56 56 60,
  .binary .add 57 57 57, .binary .add 50 50 63, .binary .add 55 55 63]

/-- Read and reject a nonbinary digit before arithmetic uses it. -/
def bitBody : Code := .seq (.load 59 50) (.ifLt 63 59 .reject digitUpdate)

/-- Start a subtotal with zero bits, accumulator zero, and place value one. -/
def startWord : Code := .block [.constant 55 0, .constant 56 0, .copy 57 63]

/-- Store the packed word and advance the destination and completed-word counter. -/
def finishWord : Code := .block [.store 53 56, .binary .add 53 53 63, .binary .add 54 54 63]

/-- Pack one word from its low bit upwards. -/
def wordBody : Code := .seq startWord (.seq (.whileLt 55 52 bitBody) finishWord)

/-- For positive width test the highest requested place value. Shifting beyond the
physical word width gives zero, which rejects. Zero requested bits always fit. -/
def widthGuard : Code := .seq (.constant 60 0) (.ifEq 52 60 .nop
  (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
    (.ifEq 61 60 .reject .nop))))

/-- Validate the width and pack every claimed subtotal. -/
def pack : Code := .seq widthGuard (.seq (.constant 54 0) (.whileLt 54 51 wordBody))

/-- Bits laid out consecutively in the physical input memory, one full word each. -/
def BitsAt {w : ℕ} (m : Memory w) : ℕ → List Bool → Prop
  | _, [] => True
  | p, b :: bs => (m p).val = b.toNat ∧ BitsAt m (p+1) bs

/-- Register bank agreement outside a finite list of destinations. -/
def Preserves {w : ℕ} (d : List Reg) (s t : Bank w) : Prop := ∀ i ∉ d, t i = s i

/-- Word registers touched by the digit loop. -/
def digitScratch : List Reg := [50,55,56,57,59,60]

/-- Word registers touched by the complete packing fragment. -/
def scratch : List Reg := [50,53,54,55,56,57,59,60,61]

/-- Untouched registers are preserved across a sequence of instructions. -/
theorem Preserves.trans {w : ℕ} {d : List Reg} {s t z : Bank w}
    (h : Preserves d s t) (h' : Preserves d t z) : Preserves d s z :=
  fun i hi => (h' i hi).trans (h i hi)

private theorem word_eq {w a : ℕ} (x : Word w) (h : x.val = a) : x = word w a := by
  rw [← h]
  exact Fin.ext (word_val w _ x.isLt).symm

/-- One legal bit consumes seven native ticks. Arithmetic takes place in words,
so the last doubling may wrap without altering the accumulated result. -/
theorem bitBody_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (hone : (s 63).val = 1)
    (hb : (m (s 50).val).val = b.toNat) :
    ∃ es t, Runs pub mac bitBody s m es t m ∧ TraceOK es [] 7 ∧ Preserves digitScratch s t ∧
      t 50 = s 50+1 ∧ t 55 = s 55+1 ∧ t 56 = s 56 + word w b.toNat * s 57 ∧ t 57 = s 57+s 57 := by
  let u := Function.update s (59 : Reg) (m (s 50).val)
  let e := effect false u m digitUpdate
  have h63 : s 63 = 1 := word_eq _ hone
  have h59 : m (s 50).val = word w b.toNat := word_eq _ hb
  have hle : ¬ u 63 < u 59 := by
    change ¬ (u 63).val < (u 59).val
    cases b <;> simp [u, hone, hb]
  have update := effect_runs pub mac false u m digitUpdate (by decide)
  have hm : e.mem = m := rfl
  change Runs pub mac digitUpdate u m e.trace e.bank e.mem at update
  rw [hm] at update
  have step := Runs.seq (Runs.load pub mac 59 50 s m)
    (Runs.ifLt (a := .reject) (x := 63) (y := 59) (b := digitUpdate)
      (s := u) (by simpa only [ite_eq_right hle] using update))
  refine ⟨_,e.bank,step,?_,?_,?_⟩
  · simp [e, digitUpdate, Code.block, effect, TraceOK, tick]
  · intro i hi
    simp only [digitScratch,List.mem_cons,not_or] at hi
    simp [e,digitUpdate,Code.block,effect,u,Function.update,hi]
  · simp [e,digitUpdate,Code.block,effect,u,Function.update,BinaryOp.eval,h63,h59]

/-- The digit loop at an arbitrary current position adds the natural value of the
remaining little-endian bits times the current place. It performs no writes. -/
theorem bitLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p j width : ℕ}
    (hp : (s 50).val = p) (hj : (s 55).val = j) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : j+bs.length = width) (hfit : p+bs.length < 2^w) (hbits : BitsAt m p bs) :
    ∃ es t, Runs pub mac (.whileLt 55 52 bitBody) s m es t m ∧ TraceOK es [] (8*bs.length+1) ∧
      Preserves digitScratch s t ∧ (t 50).val = p+bs.length ∧
      t 56 = s 56 + s 57 * word w (VPVNP.TapeWord.value bs) := by
  induction bs generalizing s p j with
  | nil =>
    have heq : s 55 = s 52 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,?_⟩
    · simp [TraceOK,tick]
    · simp [VPVNP.TapeWord.value]
  | cons b bs ih =>
    obtain ⟨hb,hrest⟩ := hbits
    obtain ⟨es,t,run,htrace,hpres,hp',hj',ha',hv'⟩ := bitBody_runs pub mac s m b hone (hp ▸ hb)
    have hval1 : (1 : Word w).val = 1 := by
      rw [← show s 63 = 1 from word_eq _ hone,hone]
    have hp'' : (t 50).val = p+1 := by
      rw [hp', Fin.val_add_eq_of_add_lt (by simp only [hp,hval1]; simp at hfit; omega), hp,hval1]
    have hj'' : (t 55).val = j+1 := by
      have hbound : width < 2^w := hw ▸ (s 52).isLt
      rw [hj', Fin.val_add_eq_of_add_lt (by simp only [hj,hval1]; simp at hlen; omega),hj,hval1]
    have hguard : s 55 < s 52 := by
      change (s 55).val < (s 52).val
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨fs,z,next,hft,hpZ,hptr,hacc⟩ := ih t hp'' hj'' ((congrArg Fin.val (hpres 52 (by decide))).trans hw)
      ((congrArg Fin.val (hpres 63 (by decide))).trans hone) (by simp at hlen; omega)
      (by simp at hfit; omega) hrest
    refine ⟨_,z,.whileStep hguard run next,?_, hpres.trans hpZ, ?_, ?_⟩
    · have he : 7+(8*bs.length+1)+1 = 8*(b::bs).length+1 := by simp; omega
      simpa only [he, List.nil_append] using (htrace.append hft).cons_tick
    · simp only [List.length_cons]; omega
    · rw [hacc,ha',hv']
      rw [VPVNP.TapeWord.value, DiagonalResidueRAM.word_add,
        show word w (2 * VPVNP.TapeWord.value bs) = word w 2 * word w (VPVNP.TapeWord.value bs) from Fin.ext (Nat.mul_mod ..),
        DiagonalResidueRAM.word_two]
      ring

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyBitsLoop.lean
section

/-! # Packing every claimed subtotal at its allocated physical destination -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- The input buffer is a list of consecutive little-endian words. -/
def WordsAt (m : Memory w) : ℕ → List (List Bool) → Prop
  | _, [] => True
  | p, b::bs => BitsAt m p b ∧ WordsAt m (p+b.length) bs

/-- Write the decoded words at successive destination addresses. -/
def outputMemory : Memory w → ℕ → List (List Bool) → Memory w
  | m, _, [] => m
  | m, d, b::bs => outputMemory (Function.update m d (word w (value b))) (d+1) bs

private theorem bits_congr (m m' : Memory w) (p : ℕ) (bs : List Bool) (hb : BitsAt m p bs)
    (he : ∀ j, p ≤ j → j < p+bs.length → m' j = m j) : BitsAt m' p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    have h := he p le_rfl (by simp)
    refine ⟨h ▸ hb.1, ih _ hb.2 (fun j hj hn => he j (by omega) ?_)⟩
    simp at *; omega

/-- The encoded words can be read from any memory agreeing throughout the raw bit interval. -/
theorem words_congr (m m' : Memory w) (p width : ℕ) (xs : List (List Bool))
    (hx : WordsAt m p xs) (hw : ∀ b ∈ xs, b.length = width)
    (he : ∀ j, p ≤ j → j < p+xs.length*width → m' j = m j) : WordsAt m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b xs ih =>
    have h := hw b List.mem_cons_self
    have he' : ∀ j, p ≤ j → j < p+width+xs.length*width → m' j = m j := by
      simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he
    refine ⟨bits_congr _ _ _ _ hx.1 (fun j hj hh => he' j hj (by omega)),
      ih (p+b.length) hx.2 (fun l hl => hw _ (.tail _ hl)) ?_⟩
    intro j hj hn; exact he' j (by omega) (by omega)

/-- A complete word consumes three setup instructions, eight instructions per
bit including its loop test, a terminal bit-loop test, and three write instructions. -/
theorem wordBody_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p d i : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hw : (s 52).val = bs.length) (hone : (s 63).val = 1)
    (hfit : p+bs.length < 2^w) (hdfit : d+1 < 2^w) (hifit : i+1 < 2^w)
    (hb : BitsAt m p bs) :
    ∃ es t, Runs pub mac wordBody s m es t (Function.update m d (word w (value bs))) ∧
      TraceOK es [] (8*bs.length+7) ∧ Preserves scratch s t ∧
      (t 50).val = p+bs.length ∧ (t 53).val = d+1 ∧ (t 54).val = i+1 := by
  let a := effect false s m startWord
  have ha := effect_runs pub mac false s m startWord (by decide)
  change Runs pub mac startWord s m a.trace a.bank m at ha
  have a50 : (a.bank 50).val = p := by simpa [a,startWord,effect,Code.block,Function.update] using hp
  have a55 : (a.bank 55).val = 0 := by simp [a,startWord,effect,Code.block,Function.update]
  have a52 : (a.bank 52).val = 0+bs.length := by simpa [a,startWord,effect,Code.block,Function.update] using hw
  have a63 : (a.bank 63).val = 1 := by simpa [a,startWord,effect,Code.block,Function.update] using hone
  obtain ⟨fs,y,loop,ht,hy,hy50,hy56⟩ := bitLoop_runs pub mac a.bank m bs a50 a55 a52 a63 rfl hfit hb
  have h1 : s 63 = 1 := Fin.ext (by rw [hone, ← DiagonalResidueRAM.word_one]; exact
    (word_val w 1 (hone ▸ (s 63).isLt)).symm)
  have hyacc : y 56 = word w (value bs) := by
    simpa [a,startWord,Code.block,effect,Function.update,h1] using hy56
  have y53 : (y 53).val = d := by
    rw [hy 53 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hd
  have y54 : (y 54).val = i := by
    rw [hy 54 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hi
  have y63 : (y 63).val = 1 := (congrArg Fin.val (hy 63 (by decide))).trans a63
  let e := effect false y m finishWord
  have run := effect_runs pub mac false y m finishWord (by decide)
  change Runs pub mac finishWord y m e.trace e.bank e.mem at run
  have hem : e.mem = Function.update m d (word w (value bs)) := by
    simp [e,finishWord,Code.block,effect,y53,hyacc]
  rw [hem] at run
  refine ⟨_,e.bank,.seq ha (.seq loop run),?_,?_,?_,?_,?_⟩
  · have hta : TraceOK a.trace [] 3 := by simp [a,startWord,Code.block,effect,TraceOK,tick]
    have hte : TraceOK e.trace [] 3 := by simp [e,finishWord,Code.block,effect,TraceOK,tick]
    have he : 3 + (8*bs.length+1+3) = 8*bs.length+7 := by omega
    simpa only [List.nil_append, he] using hta.append (ht.append hte)
  · intro j hj
    have hd' : j ∉ digitScratch := fun h => hj (by simpa [scratch,digitScratch] using
      (show j = 50 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 59 ∨ j = 60 ∨ j = 61 from by
        simp [digitScratch] at h; tauto))
    have h₁ := hy j hd'
    simp [scratch] at hj
    simpa [e,finishWord,Code.block,effect,a,startWord,Function.update,hj] using h₁
  · simpa [e,finishWord,Code.block,effect,Function.update] using hy50
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 53).val+(y 63).val < 2^w by omega),y53,y63]
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 54).val+(y 63).val < 2^w by omega),y54,y63]

/-- All words are packed in sequence, on disjoint bounded input and output intervals.
The destination stores coincide with the mathematical little-endian interpretation. -/
theorem wordsLoop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (xs : List (List Bool)) {p d i width total : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hc : (s 51).val = total) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : i+xs.length = total) (hwidth : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac (.whileLt 54 51 wordBody) s m es t (outputMemory m d xs) ∧
      TraceOK es [] (xs.length*(8*width+8)+1) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  induction xs generalizing s m p d i with
  | nil =>
    have heq : s 54 = s 51 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,by simpa using hd⟩
    simp [TraceOK,tick]
  | cons b xs ih =>
    obtain ⟨hbits,hrest⟩ := hb
    have hbwidth := hwidth b List.mem_cons_self
    have hn := fun l (h : l ∈ xs) => hwidth l (.tail b h)
    simp only [List.length_cons, Nat.succ_mul] at hlen hfit hdfit hsep
    have htotal : total < 2^w := hc ▸ (s 51).isLt
    have guard : s 54 < s 51 := by change (s 54).val < (s 51).val; omega
    obtain ⟨es,t,run,htrace,hp',ht50,ht53,ht54⟩ := wordBody_runs pub mac s m b hp hd hi
      (hw.trans hbwidth.symm) hone (by omega) (by omega) (by omega) hbits
    let m' := Function.update m d (word w (value b))
    have hr : WordsAt m' (p+b.length) xs :=
      words_congr m m' _ width xs hrest hn (fun j hj hj' => by
        have : j ≠ d := by omega
        simp [m',this])
    obtain ⟨fs,z,loop,hft,hpr,hz50,hz53⟩ := ih t m' ht50 ht53 ht54
      ((congrArg Fin.val (hp' 51 (by decide))).trans hc) ((congrArg Fin.val (hp' 52 (by decide))).trans hw)
      ((congrArg Fin.val (hp' 63 (by decide))).trans hone) (by omega) hn (by omega) (by omega)
      (by omega) hr
    refine ⟨_,z,.whileStep guard run loop,?_,hp'.trans hpr,by simp only [List.length_cons, Nat.succ_mul]; omega,by simp only [List.length_cons]; omega⟩
    have he : 8*b.length+7+(xs.length*(8*width+8)+1)+1 = (b::xs).length*(8*width+8)+1 := by rw [List.length_cons,Nat.succ_mul xs.length (8*width+8)]; omega
    simpa only [he, List.nil_append] using (htrace.append hft).cons_tick

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyBitsWidth.lean
section

/-! # Native validation of the bit width for a tally broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (TraceOK effect effect_runs)

/-- Width zero takes the short branch. Positive width performs a highest-bit test. -/
def widthTicks (width : ℕ) := if width = 0 then 3 else 6

/-- The physical width test accepts every fitting width, preserving every register
other than the two scratch values used for the high-bit calculation. -/
theorem widthGuard_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hone : (s 63).val = 1) (hfit : (s 52).val ≤ w) :
    ∃ es t, Runs pub mac widthGuard s m es t m ∧ TraceOK es [] (widthTicks (s 52).val) ∧
      Preserves [60,61] s t := by
  let a := Function.update s (60 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 60 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  by_cases hz : (s 52).val = 0
  · have eq : a 52 = a 60 := by apply Fin.ext; simp [a,hz]
    have tail : Runs pub mac (.ifEq 52 60 .nop (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
      (.ifEq 61 60 .reject .nop)))) a m [tick w,tick w] a m :=
      .ifEq (by rw [ite_eq_left eq]; exact Runs.localStep _ rfl rfl)
    refine ⟨_,a,.seq init tail,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [a,hj]
  · have neq : a 52 ≠ a 60 := fun he => hz (by simpa [a] using congrArg Fin.val he)
    let y := Function.update a (61 : Reg) (a 52-a 63)
    let z := Function.update y (61 : Reg) (BinaryOp.shiftLeft.eval (y 63) (y 61))
    have sub : Runs pub mac (.binary .sub 61 52 63) a m [tick w] y m := Runs.localStep _ rfl rfl
    have shift : Runs pub mac (.binary .shiftLeft 61 63 61) y m [tick w] z m := Runs.localStep _ rfl rfl
    have hle : s 63 ≤ s 52 := by change (s 63).val ≤ (s 52).val; omega
    have sy : (y 61).val = (s 52).val-1 := by simp [y,a,Fin.sub_val_of_le hle,hone]
    have sy63 : (y 63).val = 1 := by simpa [y,a,Function.update] using hone
    have hk : (s 52).val-1 < w := by omega
    have hpow : 2 ^ ((s 52).val-1) < 2^w := Nat.pow_lt_pow_right Nat.one_lt_two hk
    have high : (z 61).val = 2 ^ ((s 52).val-1) := by
      simp [z,BinaryOp.eval,sy,sy63,hk,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hpow]
    have zero : (z 60).val = 0 := by simp [z,y,a,Function.update]
    have test : z 61 ≠ z 60 := fun he => by rw [he,zero] at high; exact (Nat.ne_of_gt (Nat.two_pow_pos _)) high.symm
    have yes : Runs pub mac (.ifEq 61 60 .reject .nop) z m [tick w,tick w] z m :=
      .ifEq (by rw [ite_eq_right test]; exact Runs.localStep _ rfl rfl)
    have main := Runs.ifEq (s := a) (x := 52) (y := 60) (a := .nop)
      (b := .seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61) (.ifEq 61 60 .reject .nop)))
      (by simpa only [ite_eq_right neq] using Runs.seq sub (Runs.seq shift yes))
    refine ⟨_,z,.seq init main,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [z,y,a,Function.update,hj]

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyBitsPack.lean
section

/-! # Exact native trace and output words of the broadcast decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- Outside the destination interval the final memory agrees with its input. -/
theorem outputMemory_outside (m : Memory w) (d a : ℕ) (xs : List (List Bool))
    (h : a < d ∨ d+xs.length ≤ a) : outputMemory m d xs a = m a := by
  induction xs generalizing d m with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [outputMemory, ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- The output word at each coordinate is the decoded little-endian value of exactly
its own `width` bits, including when the width is zero. -/
theorem outputMemory_word (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ) (hi : i < xs.length) :
    outputMemory m d xs (d+i) = word w (value xs[i]) := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [outputMemory,outputMemory_outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      simpa [outputMemory,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (Function.update m d (word w (value b))) (d+1) i hi'

/-- The raw value fits without truncation under the checked machine-width condition. -/
theorem outputMemory_word_val (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ)
    (hi : i < xs.length) (hfit : xs[i].length ≤ w) :
    (outputMemory m d xs (d+i)).val = value xs[i] := by
  rw [outputMemory_word m d xs i hi]
  exact word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) hfit))

/-- The exact number of ticks through the width guard, setup, and both packing loops. -/
def ticks (count width : ℕ) := widthTicks width + 1 + (count*(8*width+8)+1)

/-- The decoder has linear cost in the number of input bits and output words. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 8*count*(width+1)+8 := by
  unfold ticks widthTicks
  split <;> nlinarith

/-- On a disjoint bounded layout and a canonical bit stream the physical instruction
table decodes every broadcast word. Registers outside the documented ABI scratch
are preserved and the event record has no private guesses or sign changes. -/
theorem pack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (xs : List (List Bool)) {p d width : ℕ} (hp : (s 50).val = p) (hd : (s 53).val = d)
    (hc : (s 51).val = xs.length) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hwidth : width ≤ w) (hwords : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac pack s m es t (outputMemory m d xs) ∧
      TraceOK es [] (ticks xs.length width) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  obtain ⟨es,t,guard,ht,hp₁⟩ := widthGuard_runs pub mac s m hone (hw ▸ hwidth)
  let u := Function.update t (54 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 54 0) t m [tick w] u m := Runs.localStep _ rfl rfl
  have hu (j : Reg) (h : j ∉ [54,60,61]) : u j = s j := by
    simp at h
    simp [u,h,hp₁ j (by simp [h])]
  obtain ⟨fs,z,run,hfs,hp₂,hz,hz'⟩ := wordsLoop_runs pub mac u m xs
    ((congrArg Fin.val (hu 50 (by decide))).trans hp) ((congrArg Fin.val (hu 53 (by decide))).trans hd)
    (i := 0) (by simp [u]) ((congrArg Fin.val (hu 51 (by decide))).trans hc)
    ((congrArg Fin.val (hu 52 (by decide))).trans hw) ((congrArg Fin.val (hu 63 (by decide))).trans hone)
    (Nat.zero_add _) hwords hfit hdfit hsep hb
  refine ⟨_,z,.seq guard (.seq init run),?_,?_,hz,hz'⟩
  · have h₁ : TraceOK [tick w] [] 1 := by simp [TraceOK,tick]
    simpa [ticks,hw,Nat.add_assoc] using ht.append (h₁.append hfs)
  · intro j hj
    apply (hp₂ j hj).trans
    apply hu
    simp [scratch] at hj
    simp [hj]

/-- Native acceptance at any choice tape is unique for a returning pack execution. -/
theorem pack_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (h : Runs pub mac pack s m es t mt) (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (pack.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := pack) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := h.unique_of_deterministic (by decide) run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMPayload.lean
section

/-! # The finite payload of gate records, public operands, and query addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- The six word operands consumed by the fixed entry evaluator. -/
def headerWords (w : ℕ) (d : Frame) : List (Word w) :=
  [word w d.gates,word w d.guesses,word w d.advice,word w d.base,word w d.output,word w d.query]

/-- The single packed literal payload: frame words, gate records, gather addresses. -/
def payload (w base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) : List (Word w) :=
  headerWords w (frame base (start+6) c) ++
    adviceData (List.ofFn (rows base c.program)) ++ List.ofFn (word w ∘ src)

/-- Literal length is independent of query values and private guesses. -/
theorem payload_length (base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    (payload w base start c src).length = 6+3*k+u := by
  simp [payload,headerWords,adviceData_length]; omega

/-- All words are present in memory at successive addresses. -/
def Words (m : Memory w) (start : ℕ) (xs : List (Word w)) : Prop :=
  ∀ i : Fin xs.length, m (start+i.val) = xs[i.val]

/-- Split a contiguous word array at the known first-block length. -/
theorem Words.append {m : Memory w} {start : ℕ} {xs ys : List (Word w)}
    (h : Words m start (xs++ys)) : Words m start xs ∧ Words m (start+xs.length) ys := by
  constructor
  · intro i
    exact (h ⟨i.val,by simp; omega⟩).trans (List.getElem_append_left i.isLt)
  · intro i
    have hx := h ⟨xs.length+i.val, by simp⟩
    simpa [Nat.add_assoc,List.getElem_append_right] using hx

/-- The bit packing routine reproduces the original word array. -/
theorem words_after_pack (m : Memory w) (start : ℕ) (xs : List (Word w)) :
    Words (DiagonalTallyBits.outputMemory m start (xs.map BurstRAM.wordBits)) start xs := by
  intro i
  rw [DiagonalTallyBits.outputMemory_word m start _ i.val (by simp), List.getElem_map,
    TapeWord.value_wordBits]
  exact Fin.ext (word_val w _ xs[i.val].isLt)

/-- The advised words split into a valid six-word header, the circuit's
three-word records, and the address of each public bit. -/
theorem payload_parts {m : Memory w} {base start : ℕ} {c : Circuit (Fin u ⊕ Fin v) k}
    {src : Fin u → ℕ} (h : Words m start (payload w base start c src)) :
    Words m start (headerWords w (frame base (start+6) c)) ∧ hasAdvice m base (start+6) c ∧
      (∀ i, m (start+6+3*k+i.val) = word w (src i)) := by
  obtain ⟨h₁,hs⟩ := h.append
  obtain ⟨hh,hg⟩ := h₁.append
  refine ⟨hh,hg,?_⟩
  intro i
  have h' := hs ⟨i.val, by simp⟩
  simp [headerWords,adviceData_length] at h'
  convert h' using 2; omega

/-- The list of address/bit pairs is independent of private branch choices. -/
def pairs (src : Fin u → ℕ) (x : Fin u → Bool) : List (ℕ × Bool) :=
  List.ofFn (fun i => (src i,x i))

/-- Reconstruct the semantic source-list contract from real memory words. -/
theorem sourcesAt_of_words (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool))
    (ha : Words m ip (xs.map (word w ∘ Prod.fst)))
    (hb : ∀ t ∈ xs, t.1 < 2^w ∧ m t.1 = wordBit w t.2) : sourcesAt m ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    have h₀ := ha ⟨0,by simp⟩
    have h := hb (a,b) (by simp)
    refine ⟨by simpa using h₀,h.1,h.2,ih (ip+1) ?_ (fun t ht => hb _ (by simp [ht]))⟩
    intro i
    have h' := ha ⟨i.val+1,by simpa using i.isLt⟩
    simpa [Nat.add_assoc,Nat.add_comm 1] using h'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMStage.lean
section

/-!
# Unpacking residue advice supplied as distributed literal bits

Frame fields 28, 19, 29 and 30 supply the dense input-bit base, packed
output base, number of words and physical word width. The first six
decoded words are loaded into registers 32–37 using individual probes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA

/-- Load a shared frame word through register 47, using 60 as address scratch. -/
def readField (dst : Reg) (f : Word 8) : Code := .block [
  .constant 60 f, .binary .add 60 47 60, .load dst 60]

/-- Complete register initialization for the existing ordinary bit-packing routine. -/
def packRegisters : Code := .block [
  readField 50 28, readField 53 19, readField 51 29, readField 52 30,
  .copy 48 53, .constant 63 1]

/-- Get the public frame address before reading any shared header word. -/
def beginPack : Code := .seq (.publicWord 47 0) packRegisters

/-- Load one decoded operand, retaining the pointer to the next operand. -/
def operand (r : Reg) : Code := .seq (.load r 48) (.binary .add 48 48 63)

/-- Read the six operands from the front of the packed literal data. -/
def loadHeader : Code := .block [operand 32, operand 33, operand 34, operand 35, operand 36, operand 37]

/-- Before entry evaluation the team runs only fixed finite operations. -/
def prepare : Code := .seq beginPack (.seq DiagonalTallyBits.pack (.seq loadHeader gather))

/-- The complete staged reader, including its residue query's final true-bit guard. -/
def stagedReader : Code := .seq prepare reader

variable {w u v k : ℕ}

/-- Physical memory frame operands for the packed, delivered bit payload. -/
def packFrame (pub : Arg → Word w) (m : Memory w) (dense start count : ℕ) : Prop :=
  let b := (pub 0).val
  m (b+28) = word w dense ∧ m (b+19) = word w start ∧
    m (b+29) = word w count ∧ m (b+30) = word w w

/-- Read the four actual physical frame words and preserve the packed base
for the next stage. This takes fifteen instructions on any starting bank. -/
theorem beginPack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense start count : ℕ) (h : packFrame pub m dense start count)
    (hb : (pub 0).val+30 < 2^w) :
    ∃ z, Exact pub mac beginPack s m [] 15 z m ∧ z 50 = word w dense ∧ z 53 = word w start ∧
      z 51 = word w count ∧ z 52 = word w w ∧ z 63 = 1 ∧ z 48 = word w start := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m packRegisters
  have hpub : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w],Runs.localStep _ rfl rfl,by simp [TraceOK,tick]⟩
  have htrace : TraceOK e.trace [] 14 := by simp [e,packRegisters,readField,Code.block,effect,TraceOK,tick]
  have hrest : Exact pub mac packRegisters t m [] 14 e.bank m :=
    ⟨_,effect_runs pub mac false t m packRegisters (by decide),htrace⟩
  refine ⟨e.bank,hpub.seq hrest,?_⟩
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  have val (n : ℕ) (hn : n ≤ 30) :
      ((pub 0) + word w n).val = (pub 0).val + n := by
    have hv := word_val w n (by omega)
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  simp only [e,packRegisters,readField,Code.block,effect]
  simp [BinaryOp.eval, t, Function.update]
  change m ((pub 0)+word w 28).val = _ ∧ m ((pub 0)+word w 19).val = _ ∧
    m ((pub 0)+word w 29).val = _ ∧ m ((pub 0)+word w 30).val = _ ∧ _ ∧ _
  rw [val 28 (by decide),val 19 (by decide),val 29 (by decide),val 30 (by decide)]
  refine ⟨h₀,h₁,h₂,h₃,rfl,?_⟩
  change m ((pub 0)+word w 19).val = _
  rw [val 19 (by decide)]; exact h₁

/-- Directly reading the six known header words yields precisely the register
frame accepted by the generic native entry evaluator. -/
theorem loadHeader_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start : ℕ) (d : Frame)
    (hp : s 48 = word w start) (hone : s 63 = 1) (hf : start+5 < 2^w)
    (h : Words m start (headerWords w d)) :
    ∃ z, Exact pub mac loadHeader s m [] 12 z m ∧ d.loaded z := by
  let e := effect false s m loadHeader
  refine ⟨e.bank,⟨e.trace,effect_runs pub mac false s m loadHeader (by decide),?_⟩,?_⟩
  · simp [e,loadHeader,operand,Code.block,effect,TraceOK,tick]
  · have atField (n : ℕ) (hn : n<6) := h ⟨n,hn⟩
    have step (a : ℕ) : word w a+1 = word w (a+1) := (word_add w a 1).symm
    simp only [Frame.loaded,e,loadHeader,operand,Code.block,effect]
    simp [BinaryOp.eval, Function.update, hp,hone,step,-word_add,Nat.add_assoc]
    simp only [word_val w start (by omega),word_val w (start+1) (by omega),
      word_val w (start+2) (by omega),word_val w (start+3) (by omega),
      word_val w (start+4) (by omega),word_val w (start+5) hf]
    exact ⟨atField 0 (by decide),atField 1 (by decide),atField 2 (by decide),
      atField 3 (by decide),atField 4 (by decide),atField 5 (by decide)⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryOutputLoad.lean
section

/-! # Load the output references of the geometry circuit

Five shared frame words locate the reference stream, temporary bit array,
packed result array, word count, and width. The first reference names the
validity bit. Remaining references are supplied in low-to-high bit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Shared output-frame operands, with the source pointer addressing the validity reference. -/
structure Layout where
  /-- Address of the validity reference followed by all word-bit references. -/
  refs : ℕ
  /-- Address of the temporary bit stream. -/
  temp : ℕ
  /-- First address of the result word array. -/
  dest : ℕ
  /-- Number of result words. -/
  count : ℕ
  /-- Number of significant bits in each result word. -/
  width : ℕ

/-- The five addresses and sizes are read from the public geometry frame. -/
def Layout.loaded {w : ℕ} (l : Layout) (pub : Arg → Word w) (m : Memory w) : Prop :=
  let b := (pub 0).val
  m (b+104) = word w l.refs ∧ m (b+105) = word w l.temp ∧
    m (b+106) = word w l.dest ∧ m (b+107) = word w l.count ∧ m (b+108) = word w l.width

/-- The gather loop's persistent registers also retain the operands for packing. -/
def Layout.gatherFrame (l : Layout) (valid : Bool) : Frame :=
  ⟨l.temp,l.count,l.width,l.dest,valid.toNat,l.count*l.width⟩

/-- Read the fields and dereference the validity wire, then advance past it. -/
def loadFields : Code := .block [
  readField 42 104, readField 32 105, readField 35 106, readField 33 107, readField 34 108,
  .constant 38 1, .constant 39 0, .copy 40 32, .copy 41 39,
  .binary .mul 37 33 34, .load 43 42, .load 36 43, .binary .add 42 42 38]

/-- Find the shared frame and load the output-stage operands. -/
def loadOutput : Code := .seq (.publicWord 47 0) loadFields

variable {w : ℕ}

/-- Native effects of the header reads, including a constant, input, or gate
selected by the first reference. The initial bank may be arbitrary. -/
theorem loadOutput_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (a : ℕ) (valid : Bool)
    (h : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (hr : l.refs < 2^w) (ha : a < 2^w)
    (href : m l.refs = word w a) (hv : m a = wordBit w valid) :
    ∃ z, Exact pub mac loadOutput s m [] 24 z m ∧
      (l.gatherFrame valid).stable z ∧ z 40 = word w l.temp ∧ z 41 = 0 ∧
      z 42 = word w (l.refs+1) := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m loadFields
  have first : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w], Runs.localStep m rfl rfl, by simp [TraceOK,tick]⟩
  have rest : Exact pub mac loadFields t m [] 23 e.bank m :=
    ⟨_,effect_runs pub mac false t m loadFields (by decide),
      by simp [loadFields,readField,Code.block,effect,TraceOK,tick]⟩
  refine ⟨e.bank,first.seq rest,?_⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  have val (n : ℕ) (hn : n ≤ 108) : ((pub 0)+word w n).val = (pub 0).val+n := by
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [word_val _ _ (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [e,loadFields,readField,Code.block,effect,Frame.stable,Frame.loaded,Layout.gatherFrame]
  simp [BinaryOp.eval,t,Function.update]
  change ((m ((pub 0)+word w 105).val = word w l.temp ∧
    m ((pub 0)+word w 107).val = word w l.count ∧
    m ((pub 0)+word w 108).val = word w l.width ∧
    m ((pub 0)+word w 106).val = word w l.dest ∧
    m (m (m ((pub 0)+word w 104).val).val).val = word w valid.toNat ∧
    m ((pub 0)+word w 107).val * m ((pub 0)+word w 108).val = word w (l.count*l.width)) ∧ (1 : Word w) = 1) ∧
    m ((pub 0)+word w 105).val = word w l.temp ∧ m ((pub 0)+word w 104).val + 1 = word w l.refs+1
  rw [val 104 (by decide),val 105 (by decide),val 106 (by decide),val 107 (by decide),
    val 108 (by decide),h₀,h₁,h₂,h₃,h₄,word_val _ _ hr,href,word_val _ _ ha,hv,word_mul]
  simp [wordBit,word]

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryOutput.lean
section

/-! # Scatter a shared Boolean geometry circuit's selected outputs

The interpreter checks the circuit's validity bit, gathers arbitrary wire
references, and packs each word in its allocated result array. Its linear cost
counts both indirect probes per gathered bit. All loops use native ISA guards.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyBits (WordsAt BitsAt outputMemory)

variable {w : ℕ}

/-- After gathering, move the persistent header words into the packing ABI. -/
def packOperands : Code := .block [
  .copy 50 32, .copy 51 33, .copy 52 34, .copy 53 35, .copy 63 38]

/-- Scan the advised outputs into the temporary array, then pack the result. -/
def scatter : Code :=
  .seq (.whileLt 41 37 gatherBody) (.seq packOperands DiagonalTallyBits.pack)

/-- The geometry instruction path rejects when its dereferenced validity bit is zero. -/
def code : Code := .seq loadOutput (.ifEq 36 38 scatter .reject)

/-- Exact number of ticks on a valid geometry output. -/
def ticks (count width : ℕ) : ℕ :=
  24 + (7*(count*width)+1 + (5 + DiagonalTallyBits.ticks count width) + 1)

/-- The entire deterministic output pass has linear word-and-bit cost. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 15*count*(width+1)+39 := by
  have := DiagonalTallyBits.ticks_le count width
  unfold ticks
  nlinarith

private theorem bitsAt_of_get (m : Memory w) (p : ℕ) (bs : List Bool)
    (h : ∀ i : Fin bs.length, (m (p+i.val)).val = bs[i.val].toNat) : BitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨by simpa using h ⟨0,by simp⟩,ih (p+1) ?_⟩
    intro i
    simpa [Nat.add_assoc,Nat.add_comm 1] using h ⟨i.val+1,by simp⟩

/-- Coordinate reads of the flattened bit stream supply every consecutive output word. -/
theorem wordsAt_of_get (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ i : Fin xs.flatten.length, (m (p+i.val)).val = xs.flatten[i.val].toNat) :
    WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨bitsAt_of_get _ _ _ (fun i => ?_), ih (p+b.length) ?_⟩
    · simpa [List.getElem_append_left i.isLt] using h ⟨i.val,by simp; omega⟩
    · intro i
      simpa [Nat.add_assoc,List.getElem_append_right] using h ⟨b.length+i.val, by simpa only [List.flatten_cons,List.length_append,Nat.add_lt_add_iff_left] using i.isLt⟩

/-- The concrete memory image of the bit gather followed by the word stores. -/
def resultMemory (m : Memory w) (l : Layout) (xs : List (List Bool)) : Memory w :=
  outputMemory (putBits m l.temp xs.flatten) l.dest xs

/-- The decoded output word in the specified result array. -/
theorem resultMemory_word (m : Memory w) (l : Layout) (xs : List (List Bool))
    (i : Fin xs.length) : resultMemory m l xs (l.dest+i.val) = word w (VPVNP.TapeWord.value xs[i.val]) :=
  DiagonalTallyBits.outputMemory_word _ _ _ _ i.isLt

/-- Both writes have disjoint explicit footprints. -/
theorem resultMemory_outside (m : Memory w) (l : Layout) (xs : List (List Bool)) (a : ℕ)
    (h₁ : a < l.dest ∨ l.dest+xs.length ≤ a) (h₂ : a < l.temp ∨ l.temp+xs.flatten.length ≤ a) :
    resultMemory m l xs a = m a :=
  (DiagonalTallyBits.outputMemory_outside _ _ _ _ h₁).trans (putBits_outside _ _ _ _ h₂)

/-- Width, address, and non-overlap requirements for the two output loops. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  /-- Requested output bits fit one native word. -/
  width : l.width ≤ w
  /-- The source-list sentinel is a valid address. -/
  refsEnd : l.refs+1+l.count*l.width < 2^w
  /-- The temporary output stream precedes the address list. -/
  tempEnd : l.temp+l.count*l.width ≤ l.refs+1
  /-- The result-array sentinel is a valid address. -/
  destEnd : l.dest+l.count < 2^w
  /-- Packing leaves all unread bits intact. -/
  separated : l.temp+l.count*l.width ≤ l.dest ∨ l.dest+l.count ≤ l.temp

private theorem packOperands_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (valid : Bool)
    (hs : (l.gatherFrame valid).stable s) :
    ∃ z, Exact pub mac packOperands s m [] 5 z m ∧ z 50 = word w l.temp ∧
      z 51 = word w l.count ∧ z 52 = word w l.width ∧ z 53 = word w l.dest ∧ z 63 = 1 := by
  let e := effect false s m packOperands
  refine ⟨e.bank,⟨_,effect_runs pub mac false s m packOperands (by decide),?_⟩,?_⟩
  · simp [packOperands,Code.block,effect,TraceOK,tick]
  · simp [e,packOperands,Code.block,effect,Function.update]
    exact ⟨hs.1.1,hs.1.2.1,hs.1.2.2.1,hs.1.2.2.2.1,hs.2.1⟩

/-- A valid gate table supplies the actual source-address stream and the words
at those sources. The fixed machine produces exactly the packed array. -/
theorem code_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (validAddr : ℕ) (sources : List (ℕ × Bool)) (xs : List (List Bool))
    (hf : l.Fits w) (hframe : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (ha : validAddr < 2^w) (href : m l.refs = word w validAddr) (hv : m validAddr = wordBit w true)
    (hsrc : sourcesAt m (l.refs+1) sources)
    (hdis : ∀ t ∈ sources, t.1 < l.temp ∨ l.temp+l.count*l.width ≤ t.1)
    (hbits : sources.map Prod.snd = xs.flatten) (hcount : xs.length = l.count)
    (hwords : ∀ b ∈ xs, b.length = l.width) :
    ∃ z, Exact pub mac code s m [] (ticks l.count l.width) z (resultMemory m l xs) := by
  have limit := hf.refsEnd
  have sep := hf.tempEnd
  have dest := hf.destEnd
  have hw : 1 < 2^w := by omega
  have len (ys : List (List Bool)) (hy : ∀ b ∈ ys, b.length = l.width) :
      ys.flatten.length = ys.length*l.width := by
    induction ys with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
      rw [hy b (by simp),ih (fun t ht => hy t (by simp [ht])), Nat.add_comm]
  have hlen : sources.length = l.count*l.width := by
    simpa [len xs hwords,hcount] using congrArg List.length hbits
  obtain ⟨u,first,hu,h40,h41,h42⟩ :=
    loadOutput_runs pub mac s m l validAddr true hframe hb (by omega) ha href hv
  obtain ⟨t,gather,ht⟩ := gather_loop pub mac (l.gatherFrame true) u m l.temp (l.refs+1) 0 sources
    hu h40 h41 h42 (by simpa [Layout.gatherFrame] using hlen)
    (by change l.count*l.width < _; omega) hsrc (by omega) (by omega)
    (fun a ha => by simpa only [hlen] using hdis a ha)
  rw [hbits,hlen] at gather
  let mt := putBits m l.temp xs.flatten
  obtain ⟨p,install,hp₀,hp₁,hp₂,hp₃,hp₄⟩ := packOperands_runs pub mac t mt l true ht
  have bits : WordsAt mt l.temp xs := wordsAt_of_get _ _ _ fun i => by
    rw [show mt (l.temp+i.val) = _ from putBits_get m l.temp xs.flatten i,wordBit_val hw]
  obtain ⟨es,z,packed,tr,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac p mt xs
    (p := l.temp) (d := l.dest) (width := l.width)
    (hp₀ ▸ word_val _ _ (by omega)) (hp₃ ▸ word_val _ _ (by omega))
    (by rw [hp₁,word_val _ _ (by omega),hcount])
    (hp₂ ▸ word_val _ _ (hf.width.trans_lt (Nat.lt_pow_self (by decide))))
    (hp₄ ▸ word_val w 1 hw) hf.width hwords (by rw [hcount]; omega)
    (by rw [hcount]; exact dest) (by rw [hcount]; exact hf.separated) bits
  have packRun : Exact pub mac DiagonalTallyBits.pack p mt [] (DiagonalTallyBits.ticks l.count l.width) z
      (resultMemory m l xs) := ⟨es,packed,hcount ▸ tr⟩
  obtain ⟨fs,body,ticksBody⟩ := gather.seq (install.seq packRun)
  have ok : u 36 = u 38 := hu.1.2.2.2.2.1.trans hu.2.1.symm
  have branch : Exact pub mac (.ifEq 36 38 scatter .reject) u m []
      (7*(l.count*l.width)+1 + (5+DiagonalTallyBits.ticks l.count l.width)+1) z (resultMemory m l xs) :=
    ⟨_,.ifEq (by simpa only [ite_eq_left ok,scatter] using body),ticksBody.cons_tick⟩
  exact ⟨z,first.seq branch⟩

/-- A zero validity bit prevents any returning execution on any choice tape. -/
theorem invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (validAddr : ℕ) (hframe : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (hr : l.refs < 2^w) (ha : validAddr < 2^w) (href : m l.refs = word w validAddr)
    (hv : m validAddr = wordBit w false) {es z mz} : ¬ Runs pub mac code s m es z mz := by
  obtain ⟨u,⟨ds,first,_⟩,hu,_,_,_⟩ := loadOutput_runs pub mac s m l validAddr false hframe hb hr ha href hv
  have zero : u 36 = 0 := hu.1.2.2.2.2.1
  have ne : u 36 ≠ u 38 := by
    rw [zero,hu.2.1]
    intro h
    have hh := congrArg Fin.val h
    rw [show (1 : Word w).val = 1 from word_val w 1 (by omega)] at hh
    simp at hh
  intro r
  cases r with
  | atom h => cases h
  | seq a b =>
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) a
    cases b with
    | atom h => cases h
    | ifEq branch =>
      rw [ite_eq_right ne] at branch
      cases branch with
      | atom _ h => cases h

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMPrepare.lean
section

/-!
# Complete physical staging from the delivered advice and source bits

The deterministic prefix performs the actual literal-bit packing, header
reads and indirect gathers. Its post-state has the exact circuit and query
required by the fixed reader, independently of all initial scratch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Separated physical source and destination regions for a fixed payload.
The locations may be before or after either writable interval. -/
structure Layout (base start dense : ℕ) (src : Fin u → ℕ) (v k w : ℕ) : Prop where
  /-- All valuation words precede the decoded literal region. -/
  valuation : gateBase base u v + k ≤ start
  /-- End of the packed word region, including the gather list. -/
  packed : start+(6+3*k+u) < 2^w
  /-- End of the source bit stream in the physical memory. -/
  denseFit : dense+(6+3*k+u)*w < 2^w
  /-- Packed output words cannot overwrite unread literal bits. -/
  denseSeparate : dense+(6+3*k+u)*w ≤ start ∨ start+(6+3*k+u) ≤ dense
  /-- Query source addresses fit the actual address bank. -/
  sourceFit : ∀ i, src i < 2^w
  /-- The query gather never overwrites an unread query source. -/
  sourceQuery : ∀ i, src i < base ∨ base+2+u ≤ src i
  /-- The advice unpack never overwrites a query source. -/
  sourcePacked : ∀ i, src i < start ∨ start+(6+3*k+u) ≤ src i

/-- Precise instruction cost before the first verifier instruction. -/
def prepareTicks (u k w : ℕ) := 15 + DiagonalTallyBits.ticks (6+3*k+u) w + 12 + 11 + 7*u + 1

private theorem setConstants_preserves {m : Memory w} {base a : ℕ} (h : a<base ∨ base+2 ≤ a) :
    setConstants m base a = m a := by
  simp [setConstants,Function.update_of_ne (by omega : a ≠ base+1),Function.update_of_ne (by omega : a ≠ base)]

private theorem gathered_query {m : Memory w} (base : ℕ) (x : Fin u → Bool) :
    queryLoaded (putBits (setConstants m base) (base+2) (List.ofFn x)) base x := by
  refine ⟨fun b => ?_,fun i => ?_⟩
  · rw [putBits_outside _ _ _ _ (.inl (by cases b <;> simp))]
    cases b <;> simp [setConstants,wordBit]
    rfl
  · simpa using putBits_get (setConstants m base) (base+2) (List.ofFn x) ⟨i.val, by simp⟩

set_option maxHeartbeats 1600000 in
/-- The deterministic native prefix constructs the entire input for the
residue evaluator from its delivered payload bits and shared source cells. -/
theorem prepare_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac prepare s m [] (prepareTicks u k w) z mz ∧
      (frame base (start+6) c).loaded z ∧ queryLoaded mz base x ∧ hasAdvice mz base (start+6) c := by
  let words := payload w base start c src
  let data := words.map BurstRAM.wordBits
  let n := 6+3*k+u
  let d := frame base (start+6) c
  have hlen : data.length = n := by simp [data,words,n,payload_length]
  have hv : gateBase base u v + k ≤ start := L.valuation
  have hp : start+n < 2^w := L.packed
  have hd : dense+n*w < 2^w := L.denseFit
  have hW : w < 2^w := Nat.lt_pow_self (by decide)
  have hw₂ : 1 < 2^w := by omega
  obtain ⟨t,rt,hs₀,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := beginPack_runs pub mac s m dense start n hframe hpub
  obtain ⟨es,z,rp,tp,keep,_,_⟩ := DiagonalTallyBits.pack_runs pub mac t m data
    (p := dense) (d := start) (width := w)
    (by rw [hs₀,word_val _ _ (by omega)]) (by rw [hs₁,word_val _ _ (by omega)])
    (by rw [hs₂,word_val _ _ (by omega),hlen]) (by rw [hs₃,word_val _ _ hW])
    (by rw [hs₄]; exact word_val _ _ hw₂) le_rfl
    (by intro b hb; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb; simp [BurstRAM.wordBits]) (hlen ▸ hd)
    (hlen ▸ hp) (hlen ▸ L.denseSeparate) hbits
  let m₀ := DiagonalTallyBits.outputMemory m start data
  have packRun : Exact pub mac DiagonalTallyBits.pack t m [] (DiagonalTallyBits.ticks n w) z m₀ :=
    ⟨es,rp,hlen ▸ tp⟩
  have packed := words_after_pack m start words
  obtain ⟨head,advised,whereAt⟩ := payload_parts (m := m₀) packed
  obtain ⟨q,rh,hload⟩ := loadHeader_runs pub mac z m₀ start d
    ((keep 48 (by decide)).trans hs₅) ((keep 63 (by decide)).trans hs₄) (by dsimp [n] at hp; omega) head
  have hbase : base+2+u ≤ start := by unfold gateBase at hv; omega
  let e := effect false q m₀ gatherSetup
  obtain ⟨hst,hc,hi,hip,hm,htr⟩ := gather_setup_effect d q m₀ hload (by change base+1 < _; omega)
  let m₁ := setConstants m₀ base
  have gsetup : Exact pub mac gatherSetup q m₀ [] 11 e.bank m₁ := by
    have eqm : (effect false q m₀ gatherSetup).mem = m₁ := hm
    exact ⟨e.trace,by simpa only [eqm,e] using effect_runs pub mac false q m₀ gatherSetup (by decide),htr⟩
  let xs := pairs src x
  have hxs : xs.length = u := by simp [xs,pairs]
  have hb : xs.map Prod.snd = List.ofFn x := by simp [xs,pairs,List.map_ofFn,Function.comp_def]
  have sources : sourcesAt m₁ (start+6+3*k) xs := by
    apply sourcesAt_of_words
    · intro i
      have lt : i.val < u := by simpa [xs,pairs] using i.isLt
      rw [show m₁ (start+6+3*k+i.val) = m₀ _ from setConstants_preserves (Or.inr (by omega))]
      simpa [xs,pairs,List.map_ofFn] using whereAt ⟨i.val,lt⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      have qs := L.sourceQuery i
      have ps := L.sourcePacked i
      have unp : m₀ (src i) = m (src i) :=
        DiagonalTallyBits.outputMemory_outside _ _ _ _ (by rw [hlen]; exact ps)
      exact ⟨L.sourceFit i, (setConstants_preserves (by omega : src i < base ∨ base+2 ≤ src i)).trans
        (unp.trans (hsrc i))⟩
  obtain ⟨last,gl,hlast⟩ := gather_loop pub mac d e.bank m₁ (base+2) (start+6+3*k) 0 xs hst hc hi hip
    (by simpa [d,frame] using hxs) (by change u<_; dsimp [n] at hp; omega) sources
    (by rw [hxs]; omega) (by rw [hxs]; dsimp [n] at hp; omega)
    (fun t ht => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; have hh := L.sourceQuery i; rw [hxs]; dsimp; omega)
  have run := rt.seq (packRun.seq (rh.seq (gsetup.seq gl)))
  rw [hb] at run
  refine ⟨last,putBits m₁ (base+2) (List.ofFn x),?_,hlast.1,gathered_query base x,?_⟩
  · rw [show prepareTicks u k w = 15+(DiagonalTallyBits.ticks n w+(12+(11+(7*xs.length+1)))) by
      dsimp only [prepareTicks,n]; rw [hxs]; omega]
    exact run
  · intro i
    rw [putBits_outside _ _ _ _ (Or.inr (by simp; omega))]
    change setConstants m₀ base (start+6+i.val) = _
    rw [setConstants_preserves (Or.inr (by omega))]
    exact advised i

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryAdvicePrepareFrame.lean
section

/-! # Physical operands for unpacking a team's geometry circuit

Four public directory words specify the delivered bit array, the packed array,
its full length (including the output-reference directory), and the physical word
width. The packet uses the same six-word circuit header as the residue reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA
open DiagonalResidueRAM

variable {w u k : ℕ}

/-- Geometry advice directory fields for dense bits, packed words, word count and width. -/
def frame98 (pub : Arg → Word w) (m : Memory w) (dense start count : ℕ) : Prop :=
  let b := (pub 0).val
  m (b+98) = word w dense ∧ m (b+99) = word w start ∧
    m (b+100) = word w count ∧ m (b+101) = word w w

private def registers : Code := .block [
  readField 50 98, readField 53 99, readField 51 100, readField 52 101,
  .copy 48 53, .constant 63 1]

/-- Load the four geometry-frame operands and retain the header pointer. -/
def beginPack : Code := .seq (.publicWord 47 0) registers

/-- Fixed instruction sequence unpacking the entire payload and gathering the query. -/
def prepare : Code := .seq beginPack (.seq DiagonalTallyBits.pack (.seq loadHeader gather))

/-- Evaluate the packed Boolean gate table after its physical operands are ready. -/
def stage : Code := .seq prepare evaluate

/-- Instruction count through header loading and query gathering. -/
def prepareTicks (u count w : ℕ) : ℕ := 15 + DiagonalTallyBits.ticks count w + 12 + 11 + 7*u + 1

/-- Instruction count through the last shared gate and the validity load. -/
def stageTicks (u k count w : ℕ) : ℕ := prepareTicks u count w + (14*k+11)

/-- Memory layout for the whole packet and the gate valuation, including each query source. -/
structure Layout (base start dense : ℕ) (src : Fin u → ℕ) (k w count : ℕ) : Prop where
  /-- The gate valuation ends before the packed advice starts. -/
  valuation : gateBase base u 0 + k ≤ start
  /-- One past the packed advice fits in an address word. -/
  packed : start+count < 2^w
  /-- One past the source stream fits in an address word. -/
  denseFit : dense+count*w < 2^w
  /-- Packed stores preserve every unread advice bit. -/
  denseSeparate : dense+count*w ≤ start ∨ start+count ≤ dense
  /-- The public query addresses fit. -/
  sourceFit : ∀ i, src i < 2^w
  /-- Gathering query bits preserves the remaining query sources. -/
  sourceQuery : ∀ i, src i < base ∨ base+2+u ≤ src i
  /-- Unpacking the packet preserves all query sources. -/
  sourcePacked : ∀ i, src i < start ∨ start+count ≤ src i

/-- Reading the geometry directory sets all pack operands, without modifying memory. -/
theorem beginPack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense start count : ℕ) (h : frame98 pub m dense start count)
    (hb : (pub 0).val+101 < 2^w) :
    ∃ z, Exact pub mac beginPack s m [] 15 z m ∧ z 50 = word w dense ∧ z 53 = word w start ∧
      z 51 = word w count ∧ z 52 = word w w ∧ z 63 = 1 ∧ z 48 = word w start := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m registers
  have rd : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w], Runs.localStep _ rfl rfl, by simp [TraceOK,tick]⟩
  have tr : TraceOK e.trace [] 14 := by simp [e,registers,readField,Code.block,effect,TraceOK,tick]
  have rs : Exact pub mac registers t m [] 14 e.bank m :=
    ⟨_,effect_runs pub mac false t m registers (by decide),tr⟩
  refine ⟨e.bank,rd.seq rs,?_⟩
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  have val (n : ℕ) (hn : n ≤ 101) : ((pub 0) + word w n).val = (pub 0).val+n := by
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [word_val w n (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [e,registers,readField,Code.block,effect]
  simp [BinaryOp.eval,t,Function.update]
  change m ((pub 0)+word w 98).val = _ ∧ m ((pub 0)+word w 99).val = _ ∧
    m ((pub 0)+word w 100).val = _ ∧ m ((pub 0)+word w 101).val = _ ∧ _ ∧ _
  rw [val 98 (by decide),val 99 (by decide),val 100 (by decide),val 101 (by decide)]
  refine ⟨h₀,h₁,h₂,h₃,rfl,?_⟩
  change m ((pub 0)+word w 99).val = _
  rw [val 99 (by decide)]
  exact h₁

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryAdvicePrepareGather.lean
section

/-! # Reading the packed geometry header and gathering the input wires

The native gather dereferences the addresses following the gate records.
Its only writes are the constants and the query bits at the valuation base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA DiagonalResidueRAM

variable {w u k : ℕ}

private theorem constants_outside (m : Memory w) {base a : ℕ} (h : a<base ∨ base+2 ≤ a) :
    setConstants m base a = m a := by
  simp [setConstants,Function.update_of_ne (by omega : a ≠ base+1),Function.update_of_ne (by omega : a ≠ base)]

/-- Memory obtained by setting the two constant cells and gathering the public input. -/
def queryMemory (m : Memory w) (base : ℕ) (x : Fin u → Bool) : Memory w :=
  putBits (setConstants m base) (base+2) (List.ofFn x)

/-- Gathered cells realize the query and both constants, including an empty query. -/
theorem queryMemory_loaded (m : Memory w) (base : ℕ) (x : Fin u → Bool) :
    queryLoaded (queryMemory m base x) base x := by
  refine ⟨fun b => ?_,fun i => ?_⟩
  · rw [queryMemory, putBits_outside _ _ _ _ (.inl (by cases b <;> simp))]
    cases b <;> simp [setConstants,wordBit]
    rfl
  · simpa [queryMemory] using putBits_get (setConstants m base) (base+2) (List.ofFn x) ⟨i.val, by simp⟩

/-- The writes leave all cells outside the constant/query interval untouched. -/
theorem queryMemory_outside (m : Memory w) (base : ℕ) (x : Fin u → Bool) (a : ℕ)
    (h : a<base ∨ base+2+u ≤ a) : queryMemory m base x a = m a := by
  rw [queryMemory, putBits_outside _ _ _ _ (by simp; omega)]
  exact constants_outside _ (by omega)

/-- The six header probes and indirect input gathers preserve all gate records and the
output-reference suffix. This contract gives the complete post-gather memory. -/
theorem headerGather_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool)
    (hp : s 48 = word w start) (hone : s 63 = 1)
    (hv : gateBase base u 0 + k ≤ start) (hf : start+(6+3*k+u) < 2^w)
    (srcFit : ∀ i, src i < 2^w) (srcQuery : ∀ i, src i < base ∨ base+2+u ≤ src i)
    (hsrc : ∀ i, m (src i) = wordBit w (x i))
    (hwords : Words m start (payload w base start c src)) :
    ∃ z, Exact pub mac (.seq loadHeader gather) s m [] (12+(11+(7*u+1))) z (queryMemory m base x) ∧
      (frame base (start+6) c).loaded z := by
  let d := frame base (start+6) c
  have hbase : base+2+u ≤ start := by unfold gateBase at hv; omega
  obtain ⟨head,_,whereAt⟩ := payload_parts hwords
  obtain ⟨q,rh,hload⟩ := loadHeader_runs pub mac s m start d hp hone (by omega) head
  let e := effect false q m gatherSetup
  let m₁ := setConstants m base
  obtain ⟨hst,hc,hi,hip,hm,htr⟩ := gather_setup_effect d q m hload (by change base+1 < _; omega)
  have rs : Exact pub mac gatherSetup q m [] 11 e.bank m₁ := by
    have eqm : (effect false q m gatherSetup).mem = m₁ := hm
    exact ⟨e.trace,by simpa only [eqm,e] using effect_runs pub mac false q m gatherSetup (by decide),htr⟩
  let xs := pairs src x
  have hxs : xs.length = u := by simp [xs,pairs]
  have hb : xs.map Prod.snd = List.ofFn x := by simp [xs,pairs,List.map_ofFn,Function.comp_def]
  have sources : sourcesAt m₁ (start+6+3*k) xs := by
    apply sourcesAt_of_words
    · intro i
      have lt : i.val < u := by simpa [xs,pairs] using i.isLt
      rw [show m₁ (start+6+3*k+i.val) = m _ from constants_outside _ (.inr (by omega))]
      simpa [xs,pairs,List.map_ofFn] using whereAt ⟨i.val,lt⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      have hsep := srcQuery i
      exact ⟨srcFit i, (constants_outside m (by omega : src i < base ∨ base+2 ≤ src i)).trans (hsrc i)⟩
  obtain ⟨z,rl,hz⟩ := gather_loop pub mac d e.bank m₁ (base+2) (start+6+3*k) 0 xs hst hc hi hip
    (by simpa [d,frame] using hxs) (by change u < _; omega) sources
    (by rw [hxs]; omega) (by rw [hxs]; omega)
    (fun t ht => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; have hh := srcQuery i; rw [hxs]; dsimp; omega)
  rw [hb,hxs] at rl
  exact ⟨z,rh.seq (rs.seq rl),hz.1⟩

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end
