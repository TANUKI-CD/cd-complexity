-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedBankBoxOrdinal
import OAI.Computability.QuantumFactoring.BitStackIncrement
import Mathlib.Tactic.FinCases

-- OAI/Computability/BorderVNP/CellPacketReadMany.lean
section

/-! # Bounded counted-list traversal for the native packet decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

/-- A checked conversion of a binary length to unary loop tokens. Its clock is measured in
the number of declared members, each of which has a nonempty literal packet encoding. -/
structure CountRoutine (k : Fin 3) where
  /-- Program using the digit scratch stack and the designated list counter. -/
  program : Program Register
  /-- Absolute numerical clock multiplier. -/
  scale : ℕ
  /-- Conversion leaves every other counter and both public streams intact. -/
  runs (n : ℕ) (rest out : List Bool) (ct : Fin 3 → List Bool) (hc : ct k = []) :
    ∃ c ≤ scale*(n+1)^2, Runs program
      (Function.update (bank rest out ct) Register.digits n.bits.reverse)
      (bank rest out (Function.update ct k (List.replicate n true))) c

private theorem update_count (k : Fin 3) (s out : List Bool) (ct : Fin 3 → List Bool) (v : List Bool) :
    Function.update (bank s out ct) (Register.counter k) v = bank s out (Function.update ct k v) := by
  funext r
  cases r <;> simp [bank,Function.update]

private def visitsCost {α : Type} (src : α → List Bool) (C : ℕ) (xs : List α) :=
  (xs.map (fun a => C*((src a).length+1)^2+1)).sum

private theorem visitsCost_le {α : Type} (src : α → List Bool) (C : ℕ)
    (hp : ∀ a, 0 < (src a).length) (xs : List α) :
    visitsCost src C xs ≤ (4*C+1)*(xs.flatMap src).length^2 := by
  induction xs with
  | nil => simp [visitsCost]
  | cons a as ih =>
    have hl := hp a
    have hw : (src a).length+1 ≤ 2*(src a).length := by omega
    have he := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hw 2)
    have hu : 1 ≤ (src a).length^2 := Nat.one_le_pow _ _ hl
    simp only [visitsCost, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append] at ih ⊢
    nlinarith only [ih,he,hu,Nat.zero_le (C*(src a).length*(as.flatMap src).length),
      Nat.zero_le ((src a).length*(as.flatMap src).length)]

private theorem many_runs {α : Type} {src dst : α → List Bool} {K : Finset (Fin 3)} (k : Fin 3)
    (hk : k ∉ K) (p : Reader src dst K) (xs : List α) (rest out : List Bool)
    (ct : Fin 3 → List Bool) (hc : ∀ j ∈ K, ct j = []) (h0 : ct k = []) :
    ∃ c ≤ visitsCost src p.scale xs+1, Runs (.loop (.counter k) p.program p.program)
      (bank (xs.flatMap src ++ rest) out (Function.update ct k (List.replicate xs.length true)))
      (bank rest ((xs.flatMap dst).reverse ++ out) ct) c := by
  induction xs generalizing out with
  | nil =>
    have he : Function.update ct k [] = ct := by rw [← h0, Function.update_eq_self]
    simp only [List.length_nil, List.replicate_zero, he, List.flatMap_nil, List.nil_append,
      List.reverse_nil, visitsCost, List.map_nil, List.sum_nil, Nat.zero_add]
    exact ⟨1,le_rfl,Runs.loop_nil h0⟩
  | cons a as ih =>
    let ctx := Function.update ct k (List.replicate as.length true)
    obtain ⟨u,hu,run⟩ := p.runs a (as.flatMap src ++ rest) out ctx (fun j hj => by
      have he : j ≠ k := fun h => hk (h ▸ hj)
      simpa only [ctx,Function.update_of_ne he] using hc j hj)
    obtain ⟨v,hv,again⟩ := ih ((dst a).reverse ++ out)
    let start := bank (src a ++ (as.flatMap src ++ rest)) out
      (Function.update ct k (List.replicate (a::as).length true))
    have hs : start (.counter k) = true :: List.replicate as.length true := by simp [start,bank,List.replicate_succ]
    have hup : Function.update start (.counter k) (List.replicate as.length true) =
        bank (src a ++ (as.flatMap src ++ rest)) out ctx := by
      simp only [start,update_count,Function.update_idem,ctx]
    have hloop := Runs.loop_true (p := p.program) hs (hup.symm ▸ run) again
    refine ⟨v+u+1,?_,?_⟩
    · simp only [visitsCost, List.map_cons,List.sum_cons] at hv ⊢
      omega
    · simpa only [start,List.flatMap_cons,List.reverse_append,List.append_assoc] using hloop

/-- Execute the count header, fill a designated counter and visit each serialized member.
The child program sees the remaining count on its caller-owned stack. -/
def readMany {α : Type} {src dst : α → List Bool} {K : Finset (Fin 3)}
    (k : Fin 3) (counter : CountRoutine k) (p : Reader src dst K)
    (hk : k ∉ K) (hp : ∀ a, 0 < (src a).length) :
    Reader (fun xs : List α => wire [xs.length] ++ xs.flatMap src) (fun xs => xs.flatMap dst) (insert k K) where
  program := .seq (readScalarCode .digits (fun b => [b]))
    (.seq counter.program (.loop (.counter k) p.program p.program))
  scale := 8+counter.scale+(4*p.scale+1)
  runs xs rest out ct h := by
    let tail := xs.flatMap src ++ rest
    let s := bank (wire [xs.length] ++ tail) out ct
    have h0 := h k (Finset.mem_insert_self ..)
    obtain ⟨u,hu,word⟩ := readScalarCode_runs s .digits (by decide) (by decide) (fun b => [b])
      xs.length.bits tail (by simp [s,bank]) rfl
    have he : Function.update (Function.update s .input tail) .digits
        ((xs.length.bits.flatMap fun b => [b]).reverse ++ s .digits) =
        Function.update (bank tail out ct) .digits xs.length.bits.reverse := by
      funext r; cases r <;> simp [s,bank,Function.update]
    rw [he] at word
    obtain ⟨v,hv,tokens⟩ := counter.runs xs.length tail out ct h0
    obtain ⟨w,hw,body⟩ := many_runs k hk p xs rest out ct (fun j hj => h j (Finset.mem_insert_of_mem hj)) h0
    refine ⟨w+v+u,?_,?_⟩
    · have hvst := visitsCost_le src p.scale hp xs
      have hlen := length_le_flat src xs hp
      have hwl : xs.length.bits.length+1 ≤ (wire [xs.length]).length := by simp [wire,CellMacro.Generator.records]; omega
      let n := (wire [xs.length] ++ xs.flatMap src).length
      have hB : xs.length.bits.length+1 ≤ (n+1)^2 := by
        have hl : xs.length.bits.length+1 ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
        nlinarith only [hl, Nat.zero_le n, Nat.zero_le (n^2)]
      have hN : xs.length+1 ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
      have hT : (xs.flatMap src).length ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
      have hV := Nat.mul_le_mul_left counter.scale (Nat.pow_le_pow_left hN 2)
      have hW := Nat.mul_le_mul_left (4*p.scale+1) (Nat.pow_le_pow_left hT 2)
      have hn : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
      change _ ≤ (8+counter.scale+(4*p.scale+1))*(n+1)^2
      simp only [List.length_singleton, max_self] at hu
      rw [Nat.add_mul,Nat.add_mul]
      omega
    · simpa only [s,tail,List.append_assoc] using Runs.seq word (Runs.seq tokens body)

/-- A typed prefix reader can operate under any fixed number of CQF quote layers. -/
abbrev TypedReader {α : Type} (raw : α → List ℕ) (dst : α → List Bool) (clean : Finset (Fin 3)) :=
  (emit : Emit) → Reader (fun a => wire (raw a)) (fun a => (dst a).flatMap emit) clean

/-- Relabel a typed input with pointwise-equal physical field sequences and output bits. -/
def typedOn {α β : Type} {raw : α → List ℕ} {dst : α → List Bool} {K : Finset (Fin 3)}
    (p : TypedReader raw dst K) (f : β → α) {src' : β → List ℕ} {dst' : β → List Bool}
    (hs : ∀ b, raw (f b) = src' b) (hd : ∀ b, dst (f b) = dst' b) : TypedReader src' dst' K :=
  fun emit => ((p emit).on f).castCode (fun b => congrArg wire (hs b)) (fun b => congrArg (List.flatMap emit) (hd b))

/-- Pairing two actual typed readers implements precisely the upstream first-component framing. -/
def typedPair {α β : Type} {raw : α → List ℕ} {dst : α → List Bool}
    {raw' : β → List ℕ} {dst' : β → List Bool} {K L : Finset (Fin 3)}
    (p : TypedReader raw dst K) (q : TypedReader raw' dst' L) :
    TypedReader (fun x : α × β => raw x.1 ++ raw' x.2) (prodCode dst dst') (K ∪ L) := by
  intro emit
  let pp := (p (underQuote emit)).on (Prod.fst : α × β → α)
  let qq := (q emit).on (Prod.snd : α × β → β)
  let endQuote : Reader (fun _ : α × β => []) (fun _ => emit false) K := (Reader.literal _).reserve (Finset.empty_subset K)
  have hK : K ∪ K = K := Finset.union_self K
  let b := (pp.followed endQuote).followed qq
  exact (hK ▸ b).castCode (fun x => by simp)
    (fun x => by simp [prodCode,pairBits,flatMap_quote,List.append_assoc])

/-- A length-prefixed packet list becomes a CQF tagged list with a quoted frame for every
child payload and its own final false marker. -/
def typedList {α : Type} {raw : α → List ℕ} {dst : α → List Bool} {K : Finset (Fin 3)}
    (k : Fin 3) (counter : CountRoutine k) (p : TypedReader raw dst K)
    (hk : k ∉ K) (hp : ∀ a, 0 < (wire (raw a)).length) :
    TypedReader (fieldList raw) (listCode dst) (insert k K) := by
  intro emit
  let add (b : Bool) : Reader (fun _ : α => []) (fun _ => emit b) K :=
    (Reader.literal _).reserve (Finset.empty_subset K)
  have hK : K ∪ K ∪ K = K := by simp
  let child := (add true).followed (p (underQuote emit)) |>.followed (add false)
  let core := readMany k counter (hK ▸ child) hk (fun a => by simpa using hp a)
  let done_ : Reader (fun _ : List α => []) (fun _ => emit false) (insert k K) :=
    (Reader.literal _).reserve (Finset.empty_subset _)
  let total := core.followed done_
  have hKK : insert k K ∪ insert k K = insert k K := Finset.union_self _
  apply (hKK ▸ total).castCode
  · intro xs
    have hw (as : List α) : wire (as.flatMap raw) = as.flatMap (fun a => wire (raw a)) := by
      induction as with | nil => rfl | cons a as ih => simp [ih]
    simp [fieldList,hw]
  · intro xs
    induction xs with
    | nil => simp [listCode]
    | cons a xs ih => simp [listCode,pairBits,flatMap_quote,List.append_assoc] at ih ⊢; exact ih

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketBinaryCount.lean
section

/-! # Reading a binary list length into a private unary counter

The input digits are most significant first. Each digit doubles the current
unary count with one scratch stack, then adds its low bit. The source, output
and the two other lexical counters stay available to the enclosing reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

private def twice (k : Fin 3) : Program Register :=
  .seq (.push (.counter k) true) (.push (.counter k) true)

private def doubleBack (k : Fin 3) : Program Register :=
  .loop .scratch (twice k) (twice k)

private def digitStep (k : Fin 3) (b : Bool) : Program Register :=
  .seq (reverseMove (.counter k) .scratch)
    (.seq (doubleBack k) (if b then .push (.counter k) true else .skip))

/-- Consume the most-significant-first digit stack and build a unary count in slot `k`. -/
def countCode (k : Fin 3) : Program Register := .loop .digits (digitStep k false) (digitStep k true)

private def work (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) : Store Register
  | .digits => bits
  | .scratch => List.replicate t true
  | .counter i => if i = k then List.replicate n true else base (.counter i)
  | r => base r

private theorem write_count (base : Store Register) (k : Fin 3) (bits : List Bool) (n t m : ℕ) :
    Function.update (work base k bits n t) (.counter k) (List.replicate m true) = work base k bits m t := by
  funext r
  cases r <;> simp [Function.update,work]
  rename_i i
  split <;> simp_all

private theorem write_scratch (base : Store Register) (k : Fin 3) (bits : List Bool) (n t m : ℕ) :
    Function.update (work base k bits n t) .scratch (List.replicate m true) = work base k bits n m := by
  funext r; cases r <;> simp [work, Function.update]

private theorem write_digits (base : Store Register) (k : Fin 3) (a b : List Bool) (n t : ℕ) :
    Function.update (work base k a n t) .digits b = work base k b n t := by
  funext r; cases r <;> simp [work, Function.update]

private theorem push_one (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) :
    Runs (.push (.counter k) true) (work base k bits n t) (work base k bits (n+1) t) 1 := by
  have a := Runs.push (work base k bits n t) (.counter k) true
  have h : true :: work base k bits n t (.counter k) = List.replicate (n+1) true := by
    simp [work,List.replicate_succ]
  rw [h, write_count] at a
  exact a

private theorem doubleBack_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) :
    Runs (doubleBack k) (work base k bits n t) (work base k bits (n+2*t) 0) (3*t+1) := by
  induction t generalizing n with
  | zero =>
    simpa only [doubleBack,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using
      (Runs.loop_nil (k := Register.scratch) (p := twice k) (q := twice k) (s := work base k bits n 0) rfl)
  | succ t ih =>
    have h := (push_one base k bits n t).seq (push_one base k bits (n+1) t)
    have step : Runs (twice k)
        (Function.update (work base k bits n (t+1)) .scratch (List.replicate t true))
        (work base k bits (n+2) t) 2 := by rw [write_scratch]; exact h
    have loop := Runs.loop_true (p := twice k) (q := twice k)
      (show work base k bits n (t+1) .scratch = true :: List.replicate t true by simp [work,List.replicate_succ])
      step (ih (n+2))
    rw [show n+2*(t+1) = n+2+2*t by omega, show 3*(t+1)+1 = (3*t+1)+2+1 by omega]
    exact loop

private theorem digitStep_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n : ℕ) (b : Bool) :
    Runs (digitStep k b) (work base k bits n 0) (work base k bits (Nat.bit b n) 0) (5*n+3) := by
  have move := reverseMove_runs (Register.counter k) .scratch (by intro h; cases h) (work base k bits n 0)
  have src : work base k bits n 0 (.counter k) = List.replicate n true := by simp [work]
  rw [src, List.reverse_replicate, show work base k bits n 0 .scratch = [] from rfl, List.append_nil,
    show ([] : List Bool) = List.replicate 0 true from rfl, write_count, write_scratch, List.length_replicate] at move
  have back := doubleBack_runs base k bits 0 n
  rw [Nat.zero_add] at back
  cases b with
  | false =>
    have done := move.seq (back.seq (Runs.skip (work base k bits (2*n) 0)))
    rw [show 5*n+3 = (1+(3*n+1))+(2*n+1) by omega]
    exact done
  | true =>
    have done := move.seq (back.seq (push_one base k bits (2*n) 0))
    rw [show 5*n+3 = (1+(3*n+1))+(2*n+1) by omega]
    exact done

private def value (n : ℕ) (bits : List Bool) : ℕ := bits.foldl (fun a b => Nat.bit b a) n

private theorem value_ge (n : ℕ) (bits : List Bool) : n ≤ value n bits := by
  induction bits generalizing n with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact (show n ≤ Nat.bit b n by cases b <;> simp [Nat.bit] <;> omega).trans (ih _)

private theorem count_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n : ℕ) :
    ∃ c ≤ (5*value n bits+4)*bits.length+1,
      Runs (countCode k) (work base k bits n 0) (work base k [] (value n bits) 0) c := by
  induction bits generalizing n with
  | nil => exact ⟨1,by simp,Runs.loop_nil rfl⟩
  | cons b bs ih =>
    let v := value (Nat.bit b n) bs
    obtain ⟨c,hc,tail⟩ := ih (Nat.bit b n)
    have step := digitStep_runs base k bs n b
    rw [← write_digits base k (b::bs) bs n 0] at step
    have hn := value_ge n (b::bs)
    change n ≤ v at hn
    refine ⟨c+(5*n+3)+1,?_,?_⟩
    · change c+(5*n+3)+1 ≤ (5*v+4)*(bs.length+1)+1
      change c ≤ (5*v+4)*bs.length+1 at hc
      rw [Nat.mul_add,Nat.mul_one]
      omega
    · cases b
      · exact Runs.loop_false rfl step tail
      · exact Runs.loop_true rfl step tail

private theorem value_bits (n : ℕ) : value 0 n.bits.reverse = n ∧ n.bits.length ≤ n := by
  induction n using Nat.binaryRec' with
  | zero => exact ⟨rfl,le_rfl⟩
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    simp only [value,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_cons]
    constructor
    · exact congrArg (Nat.bit b) ih.1
    · cases b <;> simp [Nat.bit] at hn ⊢ <;> omega

/-- The decoder runs on the actual bank and returns exactly one unary token
per list element, within the clock expected by the nested packet reader. -/
theorem countCode_runs (k : Fin 3) (n : ℕ) (src out : List Bool) (ct : Fin 3 → List Bool) (hc : ct k = []) :
    ∃ c ≤ 20*(n+1)^2, Runs (countCode k) (Function.update (bank src out ct) .digits n.bits.reverse)
      (bank src out (Function.update ct k (List.replicate n true))) c := by
  obtain ⟨a,ha,run⟩ := count_runs (bank src out ct) k n.bits.reverse 0
  obtain ⟨hv,hl⟩ := value_bits n
  rw [hv, List.length_reverse] at ha
  rw [hv] at run
  have initial : Function.update (bank src out ct) .digits n.bits.reverse =
      work (bank src out ct) k n.bits.reverse 0 0 := by
    funext r; cases r <;> simp [work, bank, Function.update]
    rintro rfl
    exact hc
  have final : work (bank src out ct) k [] n 0 = bank src out (Function.update ct k (List.replicate n true)) := by
    funext r; cases r <;> simp [work, bank, Function.update]
  refine ⟨a,?_,initial.symm ▸ final ▸ run⟩
  exact ha.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left (5*n+4) hl) 1).trans (by nlinarith))

/-- The decoder supplies the count header for any of the three nesting levels. -/
def binaryCountRoutine (k : Fin 3) : CountRoutine k := ⟨countCode k,20,countCode_runs k⟩

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketReadTags.lean
section

/-! # Literal binary constructor-tag dispatch for the sparse packet reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

private theorem headF (p q : Program Register) {src out : List Bool} {ct : Fin 3 → List Bool}
    {s : Store Register} {c : ℕ} (r : Runs p (bank src out ct) s c) :
    Runs (.cases .input .skip p q) (bank (false :: src) out ct) s (c+1) := by
  apply Runs.cases_false (k := Register.input) (s := bank (false::src) out ct) (xs := src) rfl
  have he : Function.update (bank (false::src) out ct) .input src = bank src out ct := by
    funext k; cases k <;> rfl
  exact he.symm ▸ r

private theorem headT (p q : Program Register) {src out : List Bool} {ct : Fin 3 → List Bool}
    {s : Store Register} {c : ℕ} (r : Runs q (bank src out ct) s c) :
    Runs (.cases .input .skip p q) (bank (true :: src) out ct) s (c+1) := by
  apply Runs.cases_true (k := Register.input) (s := bank (true::src) out ct) (xs := src) rfl
  have he : Function.update (bank (true::src) out ct) .input src = bank src out ct := by
    funext k; cases k <;> rfl
  exact he.symm ▸ r

/-- Literal trie for the marker, little-endian bits, and terminating marker of tags zero to three. -/
def tagDispatch (p : Fin 4 → Program Register) : Program Register :=
  let node (f t : Program Register) := Program.cases Register.input .skip f t
  let tt (r : Program Register) := node .skip (node .skip r)
  node .skip (node (node (node (tt (p 2)) .skip) (node (tt (p 3)) (p 1))) (p 0))

/-- Every tag consumes its entire serialized numeral and executes exactly its selected branch. -/
theorem tagDispatch_run (p : Fin 4 → Program Register) (i : Fin 4) (src out : List Bool)
    (ct : Fin 3 → List Bool) (s : Store Register) (c : ℕ) (r : Runs (p i) (bank src out ct) s c) :
    Runs (tagDispatch p) (bank (wire [i.val] ++ src) out ct) s (c+(wire [i.val]).length) := by
  fin_cases i
  · exact headT _ _ (headT _ _ r)
  · exact headT _ _ (headF _ _ (headT _ _ (headT _ _ r)))
  · exact headT _ _ (headF _ _ (headF _ _ (headF _ _ (headT _ _ (headT _ _ r)))))
  · exact headT _ _ (headF _ _ (headT _ _ (headF _ _ (headT _ _ (headT _ _ r)))))

private theorem tag_cost (k : Fin 4) (n C c : ℕ) (hc : c ≤ C*(n+1)^2) :
    c+(wire [k.val]).length ≤ (C+1)*((wire [k.val]).length+n+1)^2 := by
  let t := (wire [k.val]).length
  have h₁ := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show n+1 ≤ t+n+1 by omega) 2)
  have h₂ : t ≤ (t+n+1)^2 := by nlinarith only [Nat.zero_le ((t+n)^2),Nat.zero_le t,Nat.zero_le n]
  change c+t ≤ (C+1)*(t+n+1)^2
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Weaken a typed reader's clean-counter precondition for composition with other constructors. -/
def typedReserve {α : Type} {raw : α → List ℕ} {enc : α → List Bool} {K L : Finset (Fin 3)}
    (p : TypedReader raw enc K) (hk : K ⊆ L) : TypedReader raw enc L :=
  fun emit => (p emit).reserve hk

/-- Tagged sum of four literal packet payloads in the public constructor order. -/
def tagFields {α β γ δ : Type} (f : α → List ℕ) (g : β → List ℕ) (h : γ → List ℕ)
    (j : δ → List ℕ) : α ⊕ β ⊕ γ ⊕ δ → List ℕ :=
  Sum.elim (fun a => 0 :: f a) (Sum.elim (fun b => 1 :: g b) (Sum.elim (fun c => 2 :: h c) (fun d => 3 :: j d)))

private def withPrefix {α : Type} {raw : α → List ℕ} {enc : α → List Bool} {K : Finset (Fin 3)}
    (p : TypedReader raw enc K) (bs : List Bool) (emit : Emit) :
    Reader (fun x => wire (raw x)) (fun x => (bs ++ enc x).flatMap emit) K := by
  let lit : Reader (fun _ : α => []) (fun _ => bs.flatMap emit) K :=
    (Reader.literal _).reserve (Finset.empty_subset K)
  let r := lit.followed (p emit)
  exact ((Finset.union_self K) ▸ r).castCode (fun _ => rfl) (fun _ => List.flatMap_append.symm)

/-- A fixed bit-stack switch decodes all four constructor tags and emits their exact nested
sum prefixes under the caller's quote depth. -/
def typedTagged4 {α β γ δ : Type} {K : Finset (Fin 3)}
    {fa : α → List ℕ} {fb : β → List ℕ} {fc : γ → List ℕ} {fd : δ → List ℕ}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {ed : δ → List Bool}
    (pa : TypedReader fa ea K) (pb : TypedReader fb eb K) (pc : TypedReader fc ec K) (pd : TypedReader fd ed K) :
    TypedReader (tagFields fa fb fc fd) (sumCode ea (sumCode eb (sumCode ec ed))) K := by
  intro emit
  let a := withPrefix pa [false] emit
  let b := withPrefix pb [true,false] emit
  let c := withPrefix pc [true,true,false] emit
  let d := withPrefix pd [true,true,true] emit
  let progs : Fin 4 → Program Register := ![a.program,b.program,c.program,d.program]
  let C := a.scale + b.scale + c.scale + d.scale
  refine ⟨tagDispatch progs,C+1,?_⟩
  intro x rest out ct hk
  have call {σ : Type} {raw : σ → List ℕ} {enc : σ → List Bool}
      (i : Fin 4) (p : Reader (fun x => wire (raw x)) enc K) (x : σ)
      (he : progs i = p.program) (hs : p.scale ≤ C) :
      ∃ u ≤ (C+1)*((wire (i.val::raw x)).length+1)^2,
        Runs (tagDispatch progs) (bank (wire (i.val::raw x) ++ rest) out ct)
          (bank rest ((enc x).reverse ++ out) ct) u := by
    obtain ⟨t,ht,hr⟩ := p.runs x rest out ct hk
    have hW : wire (i.val::raw x) = wire [i.val] ++ wire (raw x) := wire_append [i.val] _
    have hrun := tagDispatch_run progs i (wire (raw x) ++ rest) out ct _ t (he.symm ▸ hr)
    refine ⟨t+(wire [i.val]).length,?_,?_⟩
    · rw [hW,List.length_append]
      exact tag_cost i _ _ _ (ht.trans (Nat.mul_le_mul_right _ hs))
    · simpa only [hW,List.append_assoc] using hrun
  rcases x with x | (x | (x | x))
  · exact call 0 a x rfl (by dsimp only [C]; omega)
  · exact call 1 b x rfl (by dsimp only [C]; omega)
  · exact call 2 c x rfl (by dsimp only [C]; omega)
  · exact call 3 d x rfl (by dsimp only [C]; omega)

/-- Boolean table rows consume a literal zero or one numeral, and emit the actual Boolean bit. -/
def typedBoolean : TypedReader (fun b : Bool => [b.toNat]) Procedure.boolCode ∅ := by
  intro emit
  let f : Reader (fun _ : Unit => []) (fun _ => emit false) ∅ := Reader.literal _
  let t : Reader (fun _ : Unit => []) (fun _ => emit true) ∅ := Reader.literal _
  let ps : Fin 4 → Program Register := ![f.program,t.program,.skip,.skip]
  refine ⟨tagDispatch ps,f.scale+t.scale+7,?_⟩
  intro b rest out ct _
  cases b with
  | false =>
    obtain ⟨c,h,r⟩ := f.runs () rest out ct (by simp)
    have run := tagDispatch_run ps 0 rest out ct _ c r
    refine ⟨c+2,?_,?_⟩
    · change c ≤ f.scale*(0+1)^2 at h
      change c+2 ≤ (f.scale+t.scale+7)*(2+1)^2
      omega
    · simpa [Procedure.boolCode] using run
  | true =>
    obtain ⟨c,h,r⟩ := t.runs () rest out ct (by simp)
    have run := tagDispatch_run ps 1 rest out ct _ c r
    refine ⟨c+4,?_,?_⟩
    · change c ≤ t.scale*(0+1)^2 at h
      change c+4 ≤ (f.scale+t.scale+7)*(4+1)^2
      omega
    · simpa [Procedure.boolCode] using run

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end
