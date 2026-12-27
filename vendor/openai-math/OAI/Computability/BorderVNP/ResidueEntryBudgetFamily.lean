-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedChoiceMux
import OAI.Computability.BorderVNP.ResidueJetChange
import OAI.Computability.BorderVNP.ParseBatchRecordsValid
import OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange
import OAI.Computability.BorderVNP.ResidueEntryBasis
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost

-- OAI/Computability/BorderVNP/DiagonalResidueRAMBoardNetwork.lean
section

/-!
# The complete padded-pin query preprocessor

One advised Boolean network takes the actual two pin fields and the unsigned
team subtotals. Invalid pins produce zero. Valid pins select the exact joint
input of the field verifier, including a multiword addition of the advised
box radius.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ResiduePins ExactQuantumFactoring BooleanNetwork BitArithmetic
open scoped Classical

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

local notation "Source" => Physical h pin tally J ⊕ G
local notation "Target" => Query (Fin h) idx D J m ⊕ G

/-- All joint input pins, numbered exactly as in the chart verifier. -/
noncomputable def inputNet (H : ℕ) : BooleanNetwork (Fintype.card Source) (Fintype.card Target) :=
  vector (fun i => queryBit H ((Fintype.equivFin Target).symm i))

/-- Reject each invalid padded pin, and otherwise run the field verifier on
the prepared input. -/
noncomputable def guarded (H : ℕ) (N : BooleanNetwork (Fintype.card Target) 1) :
    BooleanNetwork (Fintype.card Source) 1 :=
  (((pinBits false).comp (Pins.guard h pin D H)).band ((pinBits true).comp (Pins.guard h pin D H))).band
    ((inputNet H).comp N)

/-- All preprocessed input bits, including the private guesses, agree with the
joint verifier input on a valid pin pair. -/
theorem inputNet_value (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i j : Index (Fin D) (Fin h) H) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool) :
    let raw := physicalInput (tally := tally) ((boxPinCodec h hβ hH).encode i) ((boxPinCodec h hβ hH).encode j) μ δ
    (inputNet (idx := idx) (m := m) H).eval (number (Sum.elim raw guess)) =
      number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess) := by
  intro raw
  funext t
  rw [inputNet,eval_vector]
  exact queryBit_value hβ hH i j μ δ hm hd guess _

private theorem sideBits (side : Bool) (row col : Fin ((h+2)*pin) → Bool)
    (μ : Fin h → ℕ) (δ : J → ℕ) (guess : G → Bool) :
    (pinBits side).eval (number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)) =
      if side then col else row := by
  rw [pinBits,route_eval]
  cases side <;> rfl

/-- Full semantics on every pair of raw external pins, including out-of-box
words. The offsets and basis addresses come from the actual decoded indices. -/
theorem guarded_eval (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin) (N : BooleanNetwork (Fintype.card Target) 1)
    (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool) :
    let codec := boxPinCodec h hβ hH
    let raw := physicalInput (tally := tally) row col μ δ
    (guarded H N).eval (number (Sum.elim raw guess)) 0 =
      (codec.decode row).elim false fun i => (codec.decode col).elim false fun j =>
        N.eval (number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess)) 0 := by
  intro codec raw
  simp only [guarded, eval_band, eval_comp]
  rw [show (pinBits false).eval (number (Sum.elim raw guess)) = row from sideBits false row col μ δ guess,
      show (pinBits true).eval (number (Sum.elim raw guess)) = col from sideBits true row col μ δ guess]
  have check (b : Fin ((h+2)*pin) → Bool) : (Pins.guard h pin D H).eval b 0 = (codec.decode b).isSome :=
    Bool.eq_iff_iff.mpr (Pins.guard_correct hβ hH b)
  rw [check,check]
  cases hr : codec.decode row with
  | none => rfl
  | some i =>
    cases hc : codec.decode col with
    | none => rfl
    | some j =>
      obtain rfl := (codec.decode_eq_some row i).mp hr
      obtain rfl := (codec.decode_eq_some col j).mp hc
      rw [inputNet_value hβ hH i j μ δ hm hd guess]
      rfl

/-- A single output pin needs at most one width-indexed addition and two width
conversions. Constant zero, source selection and endianness use no extra gates. -/
theorem queryBit_count (H : ℕ) (t : Target) :
    ((queryBit H t : BooleanNetwork (Fintype.card Source) 1).net.count) ≤
      100*(idx+m+Nat.clog 2 D+1) := by
  have off (i : Option (Fin h)) :
      ((offsetNet idx H i : BooleanNetwork (Fintype.card Source) idx).net.count) ≤ 88*idx+6 := by
    cases i with
    | none => simp [offsetNet,literal,wordConstant_count]; omega
    | some j =>
      have hw := resizeWord_count tally idx
      have hAdd := add_count idx
      simp only [offsetNet,count_comp,count_pair,tallyBits,route_count,literal,wordConstant_count]
      omega
  rcases t with (⟨tag,i,j⟩ | (⟨side,j⟩ | ⟨l,j⟩)) | g
  · by_cases one : tag = 1
    · rw [queryBit,ite_eq_left one]
      simp only [pick,count_rewire]
      exact (off i).trans (by omega)
    · rw [queryBit,ite_eq_right one]
      simp only [pick,count_rewire, count_comp, pinBits,route_count, Pins.field,count_select]
      have := resizeWord_count pin idx
      omega
  · simp only [queryBit,pick,count_rewire,count_comp,pinBits,route_count,Pins.field,count_select]
    have := resizeWord_count pin (Nat.clog 2 D)
    omega
  · simp only [queryBit,pick,count_rewire,count_comp,tallyBits,route_count]
    have := resizeWord_count tally m
    omega
  · simp [queryBit]

/-- The physical-board preprocessing and both range guards have an explicit
polynomial budget, with one occurrence of the shared chart verifier. -/
theorem guarded_count (H : ℕ) (N : BooleanNetwork (Fintype.card Target) 1) :
    ((guarded H N : BooleanNetwork (Fintype.card Source) 1).net.count) ≤
      N.net.count + Fintype.card Target*(100*(idx+m+Nat.clog 2 D+1)) +
        2*((h+3)*(100*pin+25)) + 2 := by
  have hin := count_vector_le
    (fun t => (queryBit H ((Fintype.equivFin Target).symm t) : BooleanNetwork (Fintype.card Source) 1))
    (fun t => queryBit_count H ((Fintype.equivFin Target).symm t))
  have hguard := Pins.guard_count h pin D H
  simp only [guarded,inputNet,count_band,count_comp,pinBits,route_count]
  omega

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierLeavesEncoding.lean
section

/-!
# Padded leaf keys for a preorder query block

A key uses a dummy tag, the selected bit and the binary position. Internal
records and the unused sorting lanes have a single, fixed dummy code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP BorderVNP.ParseRecords BorderVNP.ParseBatchSort

variable {α : Type*} {m g n rows cap : ℕ}

/-- Fill unused sorting lanes with one fixed value. -/
def pad (rows : Fin rows → α) (dummy : α) (i : Fin cap) : α :=
  if h : i.val < _ then rows ⟨i.val,h⟩ else dummy

private theorem ofFn_pad (a : Fin rows → α) (z : α) (h : rows ≤ cap) :
    List.ofFn (pad (cap := cap) a z) = List.ofFn a ++ List.replicate (cap-rows) z := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj hk
    simp only [List.getElem_ofFn, pad, List.getElem_append, List.length_ofFn]
    split <;> simp_all

/-- The numeric position in a canonical record fits the word width. -/
theorem position_lt (g n : ℕ) (i : Fin m) : i.val < 2 ^ recordWidth m g n :=
  i.isLt.trans_le ((le_max_left ..).trans ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))

/-- The prefix discriminates dummy keys and the selected bit. The position field
retains the same bit order as the physical record. -/
def keyBits (g n : ℕ) : Option (Fin m × Bool) → Fin (recordWidth m g n + 2) → Bool
  | none => Fin.cons true (fun _ => false)
  | some (i, b) => Fin.cons false (Fin.cons b (RAMSerialization.wordBits _ ⟨i.val, position_lt g n i⟩))

/-- Distinct labels, including the dummy, have distinct binary keys. -/
theorem keyBits_injective (m g n : ℕ) : Function.Injective (@keyBits m g n) := by
  rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) e
  · rfl
  · have h := congrFun e 0; simp [keyBits] at h
  · have h := congrFun e 0; simp [keyBits] at h
  · have h := Fin.cons_inj.mp e
    have ht := Fin.cons_inj.mp h.2
    have hij : i = j := Fin.ext (congrArg (fun z : Fin (2 ^ recordWidth m g n) => z.val) ((RAMSerialization.wordBits _).injective ht.2))
    rw [hij, ht.1]

/-- The two sorting arrays contain the same padded words exactly when the queried
variables have the multiset prescribed by the actual leaf records. -/
theorem padded_keys_iff (d : Fin n) (q : Fin m → Fin m × Bool)
    (records : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ cap) :
    (List.ofFn fun i : Fin cap => value (keyBits g n (pad (terminal ∘ records) none i))).Perm
      (List.ofFn fun i : Fin cap => value (keyBits g n (pad (some ∘ q) none i))) ↔
        Matches d q (List.ofFn records) := by
  let K := value ∘ (@keyBits m g n)
  have hK : Function.Injective K := (value_injective _).comp (keyBits_injective m g n)
  have hrep : Multiset.replicate (cap - m) (none : Option (Fin m × Bool)) =
      Multiset.replicate d.val none + Multiset.replicate (cap - rows) none := by
    rw [← Multiset.replicate_add]
    congr 1; omega
  change (List.ofFn (K ∘ pad (cap := cap) (terminal ∘ records) none)).Perm
    (List.ofFn (K ∘ pad (cap := cap) (some ∘ q) none)) ↔ _
  rw [← List.map_ofFn, ← List.map_ofFn, ← Multiset.coe_eq_coe]
  change Multiset.map K (List.ofFn (pad (cap := cap) (terminal ∘ records) none)) =
    Multiset.map K (List.ofFn (pad (cap := cap) (some ∘ q) none)) ↔ _
  rw [(Multiset.map_injective hK).eq_iff, ofFn_pad _ _ hcap, ofFn_pad _ _ (by omega : m ≤ cap)]
  simp only [← Multiset.coe_add, Multiset.coe_replicate]
  change _ ↔ (List.map terminal (List.ofFn records) : Multiset (Option (Fin m × Bool))) =
    Multiset.replicate d.val none + Multiset.map some (List.ofFn q)
  rw [hrep, ← add_assoc, add_left_inj]
  simp [List.map_ofFn, Function.comp_def, add_comm]

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierLeaves.lean
section

/-!
# Circuit for the leaf check in Lemma 2.3

The free wires are the query and the guessed preorder record bits. Each sorting
lane selects just the tag, selected bit and position field of its record.
No bits are guessed for the padding or for the reference query array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {m g n rows b : ℕ}

/-- Query bits followed by all guessed bits of the preorder records. -/
abbrev Inputs (m g n rows : ℕ) := Fin m ⊕ (Fin rows × BitSlot (recordWidth m g n))

private def rowExpr (m g n rows : ℕ) (i : Fin rows) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  Fin.cons (.input (.inr (i, .inl false)))
    (Fin.cons (.input (.inr (i, .inl true))) fun j => .input (.inr (i, .inr (5, j))))

private def queryExpr (g n rows : ℕ) (i : Fin m) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  Fin.cons (.const false) (Fin.cons (.input (.inl i)) fun j =>
    .const (RAMSerialization.wordBits _ ⟨i.val, position_lt g n i⟩ j))

private def dummyExpr (m g n rows : ℕ) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  fun j => .const (keyBits (m := m) g n none j)

private def prepare (m g n rows b : ℕ) :
    SortInputs b (recordWidth m g n + 2) → Expr (Inputs m g n rows)
  | .inl (i, j) => if h : i.val < rows then rowExpr m g n rows ⟨i.val,h⟩ j else dummyExpr m g n rows j
  | .inr (i, j) => if h : i.val < m then queryExpr g n rows ⟨i.val,h⟩ j else dummyExpr m g n rows j

/-- The shared-gate Boolean verifier for the leaf multiset. Its two sort arrays
are filled deterministically with record labels and the external query. -/
noncomputable def frame (m g n rows b : ℕ) : Frame (Inputs m g n rows) Unit :=
  (compareFrame b (recordWidth m g n + 2)).subst ((Frame.initial id).step (prepare m g n rows b))

/-- Canonical input values used to state the correspondence with typed records. -/
def inputBits (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) : Inputs m g n rows → Bool :=
  Sum.elim q (fun a => packBits (r a.1) a.2)

private theorem rowExpr_eval (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin rows) :
    (fun j => (rowExpr m g n rows i j).eval (inputBits q r)) = keyBits g n (terminal (r i)) := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
  all_goals
    rcases hr : r i with ⟨a,v,bit⟩ | ⟨d,a,l,u,v⟩ <;>
      simp [rowExpr, StatementCircuit.Expr.eval, inputBits, hr, packBits, terminal, pack, keyBits,
        Fields.word, RAMSerialization.wordBits_zero]

private theorem queryExpr_eval (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin m) :
    (fun j => (queryExpr g n rows i j).eval (inputBits q r)) = keyBits g n (some (i, q i)) := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j <;>
    simp [queryExpr, StatementCircuit.Expr.eval, inputBits, keyBits]

private theorem prepare_left (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin (2^b)) :
    (fun j => (prepare m g n rows b (.inl (i,j))).eval (inputBits q r)) =
      keyBits g n (pad (terminal ∘ r) none i) := by
  by_cases h : i.val < rows
  · simpa only [prepare, h, ↓reduceDIte, pad, Function.comp_apply] using rowExpr_eval q r ⟨i.val,h⟩
  · simp [prepare, h, pad, dummyExpr, StatementCircuit.Expr.eval]

private theorem prepare_right (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin (2^b)) :
    (fun j => (prepare m g n rows b (.inr (i,j))).eval (inputBits q r)) =
      keyBits g n (pad (fun t => some (t, q t)) none i) := by
  by_cases h : i.val < m
  · simpa only [prepare, h, ↓reduceDIte, pad] using queryExpr_eval q r ⟨i.val,h⟩
  · simp [prepare, h, pad, dummyExpr, StatementCircuit.Expr.eval]

/-- On canonical preorder records the concrete Boolean circuit accepts exactly the
multiset of leaves requested by the external query, with all multiplicities. -/
theorem frame_eval (d : Fin n) (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ 2^b) :
    (frame m g n rows b).eval (inputBits q r) () = true ↔
      Matches d (fun i => (i, q i)) (List.ofFn r) := by
  have hinput : (Frame.initial id).eval (inputBits q r) = inputBits q r := by
    funext t
    simp
  simp only [frame, Frame.subst_eval, compareFrame_eval, Frame.step_eval, hinput]
  simp_rw [prepare_left, prepare_right]
  exact padded_keys_iff d (fun i => (i, q i)) r hd hm hcap

/-- Arbitrary guessed bit strings that pass the format checks agree with the
canonical input. In particular, unused bits create no extra accepting encodings. -/
theorem frame_eval_of_unpacked (d : Fin n) (x : Inputs m g n rows → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hr : ∀ i, unpack m g n (fieldsOfBits (fun j => x (.inr (i,j)))) = some (r i))
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ 2^b) :
    (frame m g n rows b).eval x () = true ↔
      Matches d (fun i => (i, x (.inl i))) (List.ofFn r) := by
  have hx : x = inputBits (fun i => x (.inl i)) r := by
    funext i
    rcases i with t | ⟨i,j⟩
    · rfl
    · exact congrFun (unpack_bits_iff.mp (hr i)) j
  conv_lhs => rw [hx]
  exact frame_eval d _ r hd hm hcap

private theorem prepare_size (t : SortInputs b (recordWidth m g n + 2)) :
    (prepare m g n rows b t).size ≤ 1 := by
  rcases t with ⟨i,j⟩ | ⟨i,j⟩ <;> simp only [prepare] <;> split
  all_goals
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j <;>
      simp [rowExpr, queryExpr, dummyExpr, StatementCircuit.Expr.size]

/-- Near-linear gate count at a power-of-two row bound. The additive cost is
the wiring of the two key blocks and the scan after sorting. -/
theorem frame_size (m g n rows b : ℕ) :
    let w := recordWidth m g n + 2
    (frame m g n rows b).size ≤ 2 * (b^2 * (2^b * (24*w+1))) + 12 * (2^b * w) + 2 := by
  let w := recordWidth m g n + 2
  have h := Frame.step_size_le (Frame.initial (id : Inputs m g n rows → Inputs m g n rows))
    (prepare m g n rows b) 1 (fun t => prepare_size t)
  simp only [Frame.initial_size, zero_add, mul_one, SortInputs, Pins, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin] at h
  have hs := compareFrame_size b w
  dsimp only
  rw [frame, Frame.subst_size]
  dsimp only [w] at hs
  omega

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierLeavesQuery.lean
section

/-!
# Ordered parse choices after the physical leaf test

Successful decoding determines one word per row. Replacing the mathematical
multiset predicate by the compiled gate test thus preserves the parse bijection.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.ParseGrammar BorderVNP.ParseRecords

variable {m g n b : ℕ}

/-- After the raw records are decoded, the circuit tests the leaf predicate on their
actual decoded list. -/
theorem frame_eval_of_readBlock (d : Fin n) (q : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool)
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)}
    (hread : readBlock m g n (List.ofFn bs) = some rs)
    (hm : m = d.val+1) (hcap : 2*d.val+1 ≤ 2^b) :
    (frame m g n (2*d.val+1) b).eval (Sum.elim q (fun ij => bs ij.1 ij.2)) () = true ↔
      Matches d (fun i => (i,q i)) rs := by
  have hc := readBlock_eq_some_iff.mp hread
  have hl : 2*d.val+1 = rs.length := by simpa using congrArg List.length hc
  let a (i : Fin (2*d.val+1)) := rs[i.val]'(hl ▸ i.isLt)
  have ha : List.ofFn a = rs := by
    apply List.ext_getElem
    · simpa using hl
    · intro j hj hk; simp only [List.getElem_ofFn, a]
  rw [← ha, List.map_ofFn] at hc
  have hraw : ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i) := fun i =>
    unpack_bits_iff.mpr (congrFun (List.ofFn_injective hc) i)
  simpa only [ha, Sum.elim_inl] using frame_eval_of_unpacked d (Sum.elim q (fun ij => bs ij.1 ij.2))
    a hraw rfl hm hcap

/-- Valid raw guesses using the physical leaf check are counted once for each ordered
parse contributing the queried monomial. No sorting permutation is a witness. -/
noncomputable def queryEquiv (d : Fin n) (h : Fin g) (q : Fin m → Bool)
    (hm : m = d.val+1) (hcap : 2*d.val+1 ≤ 2^b) :
    ParseChoice (Fin g) d q ≃
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool //
        ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs ∧
          (frame m g n (2*d.val+1) b).eval (Sum.elim q (fun ij => bs ij.1 ij.2)) () = true} := by
  refine (queryBitsEquiv d h q).trans (Equiv.subtypeEquivRight fun bs => ?_)
  constructor
  · rintro ⟨rs, hd, hv, hm'⟩
    exact ⟨rs, hd, hv, (frame_eval_of_readBlock d q bs hd hm hcap).mpr hm'⟩
  · rintro ⟨rs, hd, hv, hf⟩
    exact ⟨rs, hd, hv, (frame_eval_of_readBlock d q bs hd hm hcap).mp hf⟩

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierLeavesBatch.lean
section

/-! # Near-linear leaf checks on a batch of coefficient queries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords

variable {m g n r : ℕ}

/-- The one-tree gate bound when the sorting lanes and record words fit the logarithmic
width of the query batch. -/
theorem frame_size_per_query (d : Fin n) (hm : m = d.val + 1) (hr : 0 < r)
    (hwidth : max m (max g n) + 1 ≤ 2*m*r) :
    (frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size ≤
      600*m*(Nat.clog 2 (2*m*r)+3)^3 := by
  let rows := 2*d.val+1
  let b := Nat.clog 2 rows
  let L := Nat.clog 2 (2*m*r)
  have hrows : rows ≤ 2*m := by dsimp [rows]; omega
  have hcap : 2^b ≤ 4*m :=
    (TeamSorting.padding_lt_twice (show 0 < rows by dsimp [rows]; omega)).le.trans
      ((Nat.mul_le_mul_left 2 hrows).trans_eq (by ring))
  have hb : b ≤ L := Nat.clog_mono_right 2 (hrows.trans (Nat.le_mul_of_pos_right _ hr))
  have hw : recordWidth m g n ≤ L := Nat.clog_mono_right 2 hwidth
  apply (frame_size m g n rows b).trans
  change 2 * (b^2 * (2^b * (24*(recordWidth m g n + 2)+1))) +
    12*(2^b*(recordWidth m g n + 2))+2 ≤ 600*m*(L+3)^3
  calc
    _ ≤ 2 * (L^2 * (4*m * (24*(L+2)+1))) + 12*(4*m*(L+2))+2 := by gcongr
    _ ≤ 600*m*(L+3)^3 := by ring_nf; omega

/-- A single shared-gate frame checks all r leaf multisets. For logarithmic-width
table fields, it uses at most 1 + 600 m r (⌈log₂(2mr)⌉+3)³ gates. Each query
sees only its own preorder block. -/
theorem exists_batch (d : Fin n) (hm : m = d.val+1) (hr : 0 < r)
    (hwidth : max m (max g n) + 1 ≤ 2*m*r) :
    ∃ f : Frame (Fin r × Inputs m g n (2*d.val+1)) (Fin r),
      f.size ≤ 1 + 600*(m*r)*(Nat.clog 2 (2*m*r)+3)^3 ∧
      ∀ x t (a : Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n),
        (∀ i, unpack m g n (fieldsOfBits (fun j => x (t,.inr (i,j)))) = some (a i)) →
        (f.eval x t = true ↔ Matches d (fun i => (i,x (t,.inl i))) (List.ofFn a)) := by
  let rows := 2*d.val+1
  let F := frame m g n rows (Nat.clog 2 rows)
  let one (t : Fin r) := F.subst (Frame.initial (fun i => (t,i)))
  obtain ⟨p, hp, he⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin r => Unit) one
  refine ⟨p.select (fun t => ⟨t,()⟩), ?_, ?_⟩
  · rw [Frame.select_size]
    simp only [one, Frame.subst_size, Frame.initial_size, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hp
    refine hp.trans (Nat.add_le_add_left ?_ 1)
    exact (Nat.mul_le_mul_left r (frame_size_per_query d hm hr hwidth)).trans_eq (by ring)
  · intro x t a ha
    rw [Frame.select_eval, he]
    let wire : Inputs m g n rows → Fin r × Inputs m g n rows := fun i => (t,i)
    have e : (Frame.initial wire).eval x = fun i => x (t,i) := by
      funext i; simp [wire]
    change (F.subst (Frame.initial wire)).eval x () = true ↔ _
    rw [Frame.subst_eval, e]
    exact frame_eval_of_unpacked (b := Nat.clog 2 rows) d (fun i => x (t,i)) a ha rfl hm
      (Nat.le_pow_clog (by decide) rows)

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDeckChoice.lean
section

/-! # First minimizing child in a batch of unsigned exact scores -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckChoice

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m w : ℕ}

/-- Earlier candidates must be strictly more expensive. Later candidates may tie. -/
def wins (i : Fin m) : Expr (Fin m × Fin w) := every (fun j : Fin m =>
  if j < i then .not (leExpr (fun k => (j,k)) (fun k => (i,k)))
  else leExpr (fun k => (i,k)) (fun k => (j,k)))

/-- One-hot first-minimum selector with the original list order for ties. -/
noncomputable def firstMin (m w : ℕ) : Frame (Fin m × Fin w) (Fin m) :=
  (Frame.initial id).step wins

theorem firstMin_size (m w : ℕ) : (firstMin m w).size ≤ m * ((15*w+3)*m+1) := by
  apply (Frame.step_size_le _ _ ((15*w+3)*m+1) ?_).trans (by simp)
  intro i
  apply every_size _ (15*w+2)
  intro j
  split <;> simp [StatementCircuit.Expr.size, leExpr_size]

/-- The selector agrees with the manuscript's first-minimum list routine, including ties. -/
theorem firstMin_eval (z : Fin m × Fin w → Bool) (i : Fin m) :
    (firstMin m w).eval z i = true ↔ (List.finRange m).argmin (fun l => value (fun d => z (l,d))) = some i := by
  let f (j : Fin m) := value (fun d => z (j,d))
  have hi : (Frame.initial (id : Fin m × Fin w → _)).eval z = z := funext (Frame.initial_eval id z)
  have check (j : Fin m) :
      ((if j < i then StatementCircuit.Expr.not (leExpr (fun d : Fin w => (j,d)) (fun d => (i,d)))
        else leExpr (fun d => (i,d)) (fun d => (j,d)))).eval z = true ↔
      if j < i then f i < f j else f i ≤ f j := by
    by_cases h : j < i <;> simp [h, StatementCircuit.Expr.eval, leExpr_eval, f, Function.comp_def]
  simp only [firstMin, Frame.step_eval, hi, wins, every_eval, check, List.argmin_eq_some_iff,
    List.mem_finRange, true_and, true_implies, List.idxOf_finRange]
  change (∀ j, if j < i then f i < f j else f i ≤ f j) ↔
    (∀ j, f i ≤ f j) ∧ ∀ j, f j ≤ f i → i.val ≤ j.val
  constructor
  · intro h
    constructor
    · intro j
      by_cases hji : j < i
      · exact (show f i < f j by simpa [hji] using h j).le
      · simpa [hji] using h j
    · intro j hj
      by_contra! hji
      have hlt : j < i := hji
      exact (not_lt_of_ge hj) (by simpa [hlt] using h j)
  · rintro ⟨hm,ht⟩ j
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      exact lt_of_not_ge (fun h => hji.not_ge (ht j h))
    · simpa [hji] using hm j

/-- Applying a function to an ordered child list commutes with choosing its minimum,
when the compared scores are transported exactly. -/
theorem argmin_map {T S : Type*} [LinearOrder S] (g : Fin m → T) (s : T → S) :
    (List.ofFn g).argmin s = ((List.finRange m).argmin (s ∘ g)).map g := by
  have aux (l : List (Fin m)) : (l.map g).argmin s = (l.argmin (s ∘ g)).map g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.argmin_cons, ih, List.argmin_cons]
      cases l.argmin (s ∘ g) with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Function.comp_apply]
        split <;> rfl
  simpa [List.finRange, List.map_ofFn, Function.comp_def] using aux (List.finRange m)

/-- Identical weak orders, including ties, give the same first list minimum. -/
theorem argmin_congr {T R S : Type*} [LinearOrder R] [LinearOrder S]
    (a : T → R) (b : T → S) (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) (l : List T) :
    l.argmin a = l.argmin b := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.argmin_cons, List.argmin_cons, ih]
    cases l.argmin b with
    | none => rfl
    | some j =>
      change (if a j < a v then some j else some v) = if b j < b v then some j else some v
      have hlt : a j < a v ↔ b j < b v := by simpa only [not_le] using (h v j).not
      simp only [hlt]

end PackedDeckChoice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryBudget.lean
section

/-! # Polynomial resource bounds for the shared §10.2 matrix-entry checker

Count the fixed input wires, the Boolean expansion of the field DAG, grid range checks
and the selected basis functional. The advice is the gate description consumed by the
fixed word-RAM interpreter. Its word width suffices for the entire description and the
valuation array at the same time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueFourier ResidueEntryField ResidueEntryInput

/-- Query bit count for the three exponents, two basis addresses and gadget multiplicities. -/
def queryWidth (h idx D labels m : ℕ) := 3*(h*idx) + 2*Nat.clog 2 D + labels*m

/-- Private grid and threshold guess width. -/
def guessWidth (h d w b : ℕ) := h*(d*w)+b

/-- Number of field inputs to the joint gadget DAG. -/
def fieldArity (h idx labels m : ℕ) := h + (h*idx+3) + labels*m

/-- Arity counts the exact number of live field input registers. -/
theorem gadget_card (σ J : Type*) [Fintype σ] [Fintype J] (idx m : ℕ) :
    Fintype.card (GadgetInput σ idx J m) = fieldArity (Fintype.card (Option σ)) idx (Fintype.card J) m := by
  simp only [GadgetInput,EntryInput,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,fieldArity]

/-- Number of gates in the shared field DAG including its input-controlled gadget product. -/
def gadgetBudget (charts h s qBits fieldBits idx labels m : ℕ) :=
  entryGateBudget charts h s qBits fieldBits idx + labels*(5*m+1)+1

/-- Boolean cost of verifying that each interpolation coordinate is nonzero and canonical. -/
def guardBudget (h d w : ℕ) := h*((d*(49*w+9)+d*(49*w+12)+3)+1)+1

/-- Boolean cost of selecting the addressed prime-field projection. -/
def projectBudget (D d w : ℕ) :=
  ResidueEntryBasis.lookupBudget D w (Nat.clog 2 D) (w+d*(w+limbCost w+limbCost w))

/-- Gate budget of the complete joint checker, with the Fourier/gadget arithmetic DAG
supplied at gate count `dag`. The result measures AND/NOT transcript gates. -/
def jointBudget (h idx D d w labels m dag : ℕ) :=
  fieldArity h idx labels m * (d*w) * ResidueEntryInput.budget h idx D d w +
    dag*stepCost d w + d*w*w + guardBudget h d w + projectBudget D d w + 49*w + 9

/-- A valid upper bound for the field DAG may replace its actual gate count. -/
theorem jointBudget_mono_dag (h idx D d w labels m : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    jointBudget h idx D d w labels m k ≤ jointBudget h idx D d w labels m k' := by
  unfold jointBudget
  gcongr

/-- A sufficient width for two disjoint banks starting at zero, including
all six header words and the two Boolean constants. -/
def ramWidth (u v g : ℕ) := Nat.clog 2 (u+v+4*g+16)

/-- The complete binary advice length for three addressed gate fields and six header words. -/
def adviceBits (u v g : ℕ) := DiagonalResidueRAM.adviceWords g * ramWidth u v g

/-- Placing the valuation bank immediately after the advice bank leaves all query,
guess and gate addresses representable in the chosen width. -/
theorem addresses_fit (u v g : ℕ) :
    DiagonalResidueRAM.adviceWords g + 2 + u + v + g < 2^ramWidth u v g := by
  apply lt_of_lt_of_le _ (Nat.le_pow_clog Nat.one_lt_two _)
  unfold DiagonalResidueRAM.adviceWords
  omega

/-- Neither address in any serialized gate record is truncated by the chosen RAM width. -/
theorem rows_fit {u v g : ℕ} (c : BooleanTranscript.Circuit (Fin u ⊕ Fin v) g) (i : Fin g) :
    let row := DiagonalResidueRAM.rows (DiagonalResidueRAM.adviceWords g) c.program i
    row.left < 2^ramWidth u v g ∧ row.right < 2^ramWidth u v g := by
  have ha := DiagonalResidueRAM.rows_addresses (DiagonalResidueRAM.adviceWords g) c.program i
  exact ⟨ha.1.trans (addresses_fit u v g),ha.2.trans (addresses_fit u v g)⟩

/-- The serialized gate records of any instantiated checker, including its header,
have precisely the charged binary length. -/
theorem advice_length {u v g : ℕ} (c : BooleanTranscript.Circuit (Fin u ⊕ Fin v) g) :
    ((DiagonalResidueRAM.adviceData (w := ramWidth u v g)
      (List.ofFn (DiagonalResidueRAM.rows (DiagonalResidueRAM.adviceWords g) c.program))).length + 6) *
        ramWidth u v g = adviceBits u v g := by
  rw [DiagonalResidueRAM.adviceData_length,List.length_ofFn]
  rfl

/-- Polynomial counts of coordinates, bits and labels give polynomial public input width. -/
theorem polynomiallyBounded_queryWidth {h idx D labels m : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hi : PolynomiallyBounded idx) (hD : PolynomiallyBounded D)
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded fun n => queryWidth (h n) (idx n) (D n) (labels n) (m n) :=
  (((PolynomiallyBounded.const 3).mul (hh.mul hi)).add ((PolynomiallyBounded.const 2).mul hD.clog)).add (hL.mul hm)

/-- The full tuple of guesses has polynomial bit length. -/
theorem polynomiallyBounded_guessWidth {h d w b : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w)
    (hb : PolynomiallyBounded b) :
    PolynomiallyBounded fun n => guessWidth (h n) (d n) (w n) (b n) :=
  (hh.mul (hd.mul hw)).add hb

/-- The arithmetic gate bound is polynomial in the chart gate count, dimensions and
binary widths of the extraction power, interpolation field and input multiplicities. -/
theorem polynomiallyBounded_gadgetBudget {charts h s qBits fieldBits idx labels m : ℕ → ℕ}
    (hc : PolynomiallyBounded charts) (hh : PolynomiallyBounded h) (hs : PolynomiallyBounded s)
    (hq : PolynomiallyBounded qBits) (hf : PolynomiallyBounded fieldBits) (hi : PolynomiallyBounded idx)
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded fun n => gadgetBudget (charts n) (h n) (s n) (qBits n) (fieldBits n)
      (idx n) (labels n) (m n) :=
  ((polynomiallyBounded_entryGateBudget hc hh hs hq hf hi).add
    (hL.mul (((PolynomiallyBounded.const 5).mul hm).add (PolynomiallyBounded.const 1)))).add
    (PolynomiallyBounded.const 1)

/-- Polynomial Boolean cost of an extension-field step, including the multiplication table. -/
theorem polynomiallyBounded_stepCost {d w : ℕ → ℕ}
    (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w) :
    PolynomiallyBounded fun n => stepCost (d n) (w n) := by
  refine ((PolynomiallyBounded.const 20000).mul (((hd.add hw).add (.const 2)).pow 6)).of_le ?_
  intro n
  exact stepCost_le (Nat.le_add_right _ _) (by omega : w n ≤ d n + w n + 1)

/-- Polynomiality of the complete checker gate budget. -/
theorem polynomiallyBounded_jointBudget {h idx D d w labels m dag : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hi : PolynomiallyBounded idx) (hD : PolynomiallyBounded D)
    (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w) (hL : PolynomiallyBounded labels)
    (hm : PolynomiallyBounded m) (hg : PolynomiallyBounded dag) :
    PolynomiallyBounded fun n => jointBudget (h n) (idx n) (D n) (d n) (w n) (labels n) (m n) (dag n) := by
  let c := PolynomiallyBounded.const
  let ar := (hh.add ((hh.mul hi).add (c 3))).add (hL.mul hm)
  let dw := hd.mul hw
  let limb := (c 2000).mul ((hw.add (c 1)).pow 2)
  let sw := (c 49).mul hw
  let guard := (hh.mul ((((hd.mul (sw.add (c 9))).add (hd.mul (sw.add (c 12)))).add (c 3)).add (c 1))).add (c 1)
  let proj := ResidueEntryBasis.polynomiallyBounded_lookupBudget hD hw hD.clog
    (hw.add (hd.mul ((hw.add limb).add limb)))
  let ins := ResidueEntryInput.polynomiallyBounded_budget hh hi hD hd hw
  exact (((((((ar.mul dw).mul ins).add (hg.mul (polynomiallyBounded_stepCost hd hw))).add
    (dw.mul hw)).add guard).add proj).add sw).add (c 9)

/-- The full fixed description has polynomial bit length whenever the number of
public bits, private bits and shared gates is polynomially bounded. -/
theorem polynomiallyBounded_adviceBits {u v g : ℕ → ℕ}
    (hu : PolynomiallyBounded u) (hv : PolynomiallyBounded v) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded fun n => adviceBits (u n) (v n) (g n) :=
  let c := PolynomiallyBounded.const
  (((c 3).mul hg).add (c 6)).mul ((((hu.add hv).add ((c 4).mul hg)).add (c 16)).clog)

/-- Monotonicity of the advice-bit charge in the number of gates. -/
theorem adviceBits_mono (u v : ℕ) {g g' : ℕ} (h : g ≤ g') :
    adviceBits u v g ≤ adviceBits u v g' := by
  unfold adviceBits DiagonalResidueRAM.adviceWords ramWidth
  apply Nat.mul_le_mul
  · omega
  · exact Nat.clog_mono_right _ (by omega)

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryBudgetJoint.lean
section

/-! # The complete Boolean entry verifier satisfies the polynomial budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueFourier ResidueEntryInput ResidueEntryOutput ResidueEntryVerifierCore
open ExactQuantumFactoring BooleanNetwork ResidueEntryField

variable {σ J K : Type*} [Fintype σ] [Fintype J] [Field K]
  {idx D d w m b p dag : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

/-- Bound the actual numbered tape verifier using its gate-free grid, threshold and
column address routing, the index preprocessor, and the shared arithmetic DAG. -/
theorem joint_count (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (GadgetInput σ idx J m) dag) (u : Fin D → K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (verifier B hp C (fieldNet (b := b) q H width B u) (valid p) yNet (project w B π)).net.count ≤
      jointBudget (Fintype.card (Option σ)) idx D d w (Fintype.card J) m dag := by
  let h := Fintype.card (Option σ)
  have hb := build_count B hp C (fieldNet (b := b) q H width B u)
    (valid p) yNet (project w B π) (ResidueEntryInput.budget h idx D d w) (fieldNet_count q H width B u)
  have hv := valid_count (σ := σ) (idx := idx) (D := D) (J := J) (m := m)
    (d := d) (w := w) (b := b) p
  have hπ := project_count (σ := σ) (idx := idx) (J := J) (m := m) (b := b) (w := w) B π
  simp only [yNet_count,Nat.add_zero,gadget_card] at hb
  apply hb.trans
  dsimp only [jointBudget,guardBudget,projectBudget,h]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left hv _) hπ) _) _

/-- A DAG gate upper bound controls both the instantiated Boolean circuit and its
complete serialized advice on the exact query and guess types. -/
theorem joint_resources (q H width k : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (GadgetInput σ idx J m) dag) (u : Fin D → K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (hk : dag ≤ k) :
    let g := (verifier B hp C (fieldNet (b := b) q H width B u) (valid p) yNet (project w B π)).net.count
    let h := Fintype.card (Option σ)
    let L := Fintype.card J
    let T := jointBudget h idx D d w L m k
    g ≤ T ∧ adviceBits (Fintype.card (Query σ idx D J m)) (Fintype.card (Guess σ d w b)) g ≤
      adviceBits (queryWidth h idx D L m) (guessWidth h d w b) T := by
  dsimp only
  have h := (joint_count (b := b) q H width B hp C u π).trans (jointBudget_mono_dag _ _ _ _ _ _ _ hk)
  refine ⟨h,?_⟩
  rw [ResidueEntryInput.query_card,ResidueEntryInput.guess_card]
  exact adviceBits_mono _ _ h

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryVerifier.lean
section

/-! # The single advised matrix-entry circuit

At one scale, the shared binary verifier is selected before the substituted row, live
column, gadget multiplicities and parameter exponents. Summing its Boolean outputs over
all private guesses gives the actual prime-field matrix entry of §10.2. The gate budget
only charges binary lengths and the dimensions of the chart, field bases, and gadget list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ResiduePins ResidueFourier ResidueBox ResidueIndex ResidueEntryInput ResidueEntryBudget
open ResidueEntryOutput ResidueEntryVerifierCore ResidueEntryField
open VPVNP ExactQuantumFactoring
open scoped BigOperators Classical

variable {σ ι J E K : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Field K] [Fintype K]
variable {p idx D d w m : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Count the accepted tapes of any field DAG giving the true summand at a fixed query. -/
theorem counted_scalar (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (hπ : ∀ j, (π j).comp φ.toLinearMap = BE.coord j)
    (hp : p < 2^w) (q H width : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) (a : E)
    {gates : ℕ} (C : Circuit K (GadgetInput σ idx J m) gates) (i j : Index (Fin D) σ H)
    (μ : Exponent σ) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id (Sum.elim
      (queryAssignment q H width idx x (ResidueIndex.encode idx H i.2.val μ j.2.val) 1 (φ (BE i.1)))
      (fun (l,b) => if (δ l).testBit b.val then 1 else 0)) =
        pathSummand φ q g a (BE i.1) i.2.val μ j.2.val x) :
    let b := Nat.clog 2 p
    let query := encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ
    let F := build BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
    (∑ guess : Guess σ d w b → Bool, if F.eval (number (Sum.elim query guess)) then
      (1 : ZMod p) else 0) = weights BE H q hq g (.id E) μ a i j := by
  intro b query F
  let R (x : Option σ → Kˣ) := π j.1 (pathSummand φ q g a (BE i.1) i.2.val μ j.2.val x)
  let S (z : Option σ → LimbWords d w) (y : Fin (2^b)) : ZMod p :=
    if y.val < (packedValue BK R z).val then 1 else 0
  let e := guessEquiv σ d w b
  have hb : b ≤ w := Nat.clog_le_of_le_pow hp.le
  have hbit (z : Option σ → LimbWords d w) (y : Fin (2^b)) :
      (if F.eval (number (Sum.elim query (e.symm (z,y)))) then (1 : ZMod p) else 0) = S z y := by
    let grid := fun s => (limbWords d w).symm (z s)
    let bits := ((bitsEquiv b).trans BitVec.equivFin.toEquiv).symm y
    have hv := build_eval_scalar hp hb BK φ.toRingHom BE π C q H width g a i.2.val μ j.2.val
      i.1 j.1 δ hc grid bits
    have hval : value bits = y.val := congrArg Fin.val
      (((bitsEquiv b).trans BitVec.equivFin.toEquiv).apply_symm_apply y)
    have he : F.eval (number (Sum.elim query (e.symm (z,y)))) = true ↔
        y.val < (packedValue BK R z).val := by
      rw [show e.symm (z,y) = encodeGuess grid bits from rfl]
      dsimp only [F, query, R]
      simp only [hval, grid, Equiv.apply_symm_apply] at hv
      exact hv
    exact if_congr he rfl rfl
  calc
    _ = ∑ zy : (Option σ → LimbWords d w) × Fin (2^b), S zy.1 zy.2 := by
      rw [← e.symm.sum_comp (fun guess =>
        if F.eval (number (Sum.elim query guess)) then (1 : ZMod p) else 0)]
      exact Finset.sum_congr rfl fun zy _ => hbit zy.1 zy.2
    _ = ∑ z, ∑ y, S z y := Fintype.sum_prod_type _
    _ = _ := (packed_entry_count BK hp.le φ (BE.coord j.1) (π j.1) (hπ j.1) q hq g
      a (BE i.1) i.2.val μ j.2.val hwidth).symm

/-- A single shared binary network for all pins, exponents and gadget products. Its accepting
path count, reduced in the prime field, is the specified entry of the matrix in (10.1). -/
theorem exists_reader_network (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size
      idx (Fintype.card J) m
    ∃ N : BooleanNetwork (Fintype.card (Input σ idx D J m d w b)) 1,
      N.net.count ≤ jointBudget h idx D d w (Fintype.card J) m dag ∧
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if N.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) 0 then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  choose π hπ using fun j => exists_coordinate_extension p φ (BE.coord j)
  obtain ⟨k, hk, C, hC⟩ := exists_gadgetEntryCircuit φ.toRingHom q H width idx s m hq hidx g hdeg hg gadgets
  let N := verifier BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
  refine ⟨N, (joint_count (b := b) q H width BK hp C (φ ∘ BE) π).trans
    (jointBudget_mono_dag h idx D d w (Fintype.card J) m hk), ?_⟩
  intro i j μ hm δ hδ
  have hs := counted_scalar BE BK φ π hπ hp q H width hq g (hdeg ▸ hfield) (∏ l, gadgets l ^ δ l) C i j μ δ
    (fun x => hC (BE i.1) i.2.val μ j.2.val (fits_of_inBox i.2.property) hm
      (fits_of_inBox j.2.property) x δ hδ)
  simpa only [build, Transcript.circuit_eval] using hs

/-- A single binary circuit for all pins, exponents and gadget products. Its accepting
path count, reduced in the prime field, is the specified entry of the matrix in (10.1). -/
theorem exists_reader (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size
      idx (Fintype.card J) m
    ∃ gates ≤ jointBudget h idx D d w (Fintype.card J) m dag,
      ∃ c : BooleanTranscript.Circuit (Fin (Fintype.card (Input σ idx D J m d w b))) gates,
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if c.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  obtain ⟨N, hN, hcount⟩ := exists_reader_network (idx := idx) (m := m) BE BK φ hp q H width s hq hidx
    g hdeg hfield hg gadgets
  refine ⟨N.net.count, hN, Transcript.circuit N 0, ?_⟩
  intro i j μ hm δ hδ
  simpa only [Transcript.circuit_eval] using hcount i j μ hm δ hδ

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMEntry.lean
section

/-! # The actual finite-opcode processor for the §10.2 residue matrix entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryInput ResidueEntryBudget
open scoped BigOperators Classical

variable {σ ι J E K : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Field K] [Fintype K]
variable {p idx D d w m : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

set_option maxHeartbeats 2000000 in
/-- Once per chart, choose the Boolean advice for the finite opcode table.
For every queried pair of pins and every vector of parameter and gadget
multiplicities, the prime-field reduction of the actual number of native
accepting traces equals the specified residue matrix entry. -/
theorem exists_native_entry (BE : Module.Basis (Fin D) (ZMod p) E)
    (BK : Module.Basis (Fin d) (ZMod p) K) (φ : E →ₐ[ZMod p] K)
    (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size idx (Fintype.card J) m
    ∃ k ≤ jointBudget h idx D d w (Fintype.card J) m dag,
      ∃ C : BooleanTranscript.Circuit (Fin (Fintype.card (Input σ idx D J m d w b))) k,
        ∀ (wordWidth : ℕ) (pub : Arg → Word wordWidth) (mac : TeamOpcode.Macros wordWidth 8)
          (base advice : ℕ) (state : Bank wordWidth) (mem : Memory wordWidth),
        gateBase base (Fintype.card (Query σ idx D J m)) (Fintype.card (Guess σ d w b)) + k ≤ advice →
        advice + 3*k < 2^wordWidth →
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          let query := encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ
          (Nat.card (typedPaths (G := Guess σ d w b) pub mac base advice C query state mem) : ZMod p) =
            weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  obtain ⟨k,hk,C,count⟩ := ResidueEntryVerifier.exists_reader (idx := idx) (m := m) BE BK φ hp q H width s
    hq hidx g hdeg hfield hg gadgets
  refine ⟨k,hk,C,?_⟩
  intro W pub mac base advice state mem hspace hlimit i j μ hm δ hδ query
  have hh := typed_count (Q := Query σ idx D J m) (G := Guess σ d w b)
    pub mac base advice C query state mem ⟨hspace,hlimit⟩
  have cast := congrArg (fun z : ℤ => (z : ZMod p)) hh
  push_cast at cast
  refine cast.trans (Eq.trans ?_ (count i j μ hm δ hδ))
  apply Finset.sum_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMPhysical.lean
section

/-!
# A fixed native reader for every padded residue matrix entry

The advised circuit takes exactly the received binary pins and the team's
unsigned multiplicities. It supplies its own validity tests, offset additions
and field arithmetic. Advice is chosen before any of these inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryInput ResidueEntryBudget ResidueEntryField Diagonal ExactQuantumFactoring
open scoped BigOperators Classical

variable {h p idx D d w m pin tally : ℕ} {ι J E K : Type*} [Fintype ι] [Fintype J]
  [Field E] [Field K] [Fintype K] [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Boolean gates for the padded-pin guards, exponent offset, bit wiring and
the shared field verifier together. All charged dimensions are word lengths
or field-basis ranks, never the cardinality of the matrix index set. -/
def boardBudget (h idx D m pin namedBits fieldGates : ℕ) : ℕ :=
  fieldGates + namedBits * (100*(idx+m+Nat.clog 2 D+1)) + 2*((h+3)*(100*pin+25)) + 2

set_option maxHeartbeats 2000000 in
/-- Count of the actual native accepting paths on two external pin strings and the
serialized natural-valued team subtotals. The right side vanishes for any rejected
pin. A single choice of the polynomial-size advised circuit covers all inputs,
initial scratch and admissible memory placements. -/
theorem exists_physical_entry (BE : Module.Basis (Fin D) (ZMod p) E)
    (BK : Module.Basis (Fin d) (ZMod p) K) (φ : E →ₐ[ZMod p] K)
    (hp : p < 2^w) (q H width s : ℕ) (hq : 0 < q) (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option (Fin h)) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let b := Nat.clog 2 p
    let G := Guess (Fin h) d w b
    let P := Board.Physical h pin tally J
    let I := Input (Fin h) idx D J m d w b
    let h' := Fintype.card (Option (Fin h))
    let dag := gadgetBudget (Fintype.card ι) h' s (q-1).size (Fintype.card Kˣ-1).size idx (Fintype.card J) m
    let T := jointBudget h' idx D d w (Fintype.card J) m dag
    ∃ k ≤ boardBudget h idx D m pin (Fintype.card I) T,
      ∃ C : BooleanTranscript.Circuit (Fin (Fintype.card (P ⊕ G))) k,
        ∀ (W : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
          (base advice : ℕ) (state : Bank W) (mem : Memory W),
        gateBase base (Fintype.card P) (Fintype.card G) + k ≤ advice → advice+3*k < 2^W →
        ∀ (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ),
          Fits H (parameterShift μ) → (∀ i, μ i < 2^tally) →
          (∀ l, δ l < 2^m) → (∀ l, δ l < 2^tally) →
          let codec := boxPinCodec h hβ hH
          let raw := Board.physicalInput (tally := tally) row col μ δ
          (Nat.card (typedPaths (G := G) pub mac base advice C raw state mem) : ZMod p) =
            (codec.decode row).elim 0 fun i => (codec.decode col).elim 0 fun j =>
              weights BE H q hq g (.id E) (parameterShift μ) (∏ l, gadgets l ^ δ l) i j := by
  intro b G P I h' dag T
  obtain ⟨N,hn,hcount⟩ := ResidueEntryVerifier.exists_reader_network (idx := idx) (m := m) BE BK φ hp q H width s
    hq hidx g hdeg hfield hg gadgets
  let A : BooleanNetwork (Fintype.card (P ⊕ G)) 1 := Board.guarded H N
  let C := Transcript.circuit A 0
  refine ⟨A.net.count,?_,C,?_⟩
  · have hb : N.net.count ≤ T := hn
    exact (Board.guarded_count H N).trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right hb _) _) _)
  intro W pub mac base advice state mem hspace hlim row col μ δ hm hu hd ht codec raw
  have hc := typed_count (Q := P) (G := G) pub mac base advice C raw state mem ⟨hspace,hlim⟩
  have cc := congrArg (fun z : ℤ => (z : ZMod p)) hc
  push_cast at cc
  refine cc.trans ?_
  simp only [C, Transcript.circuit_eval]
  have valueAt (y : G → Bool) := Board.guarded_eval hβ hH N row col μ δ hu ht y
  have val' (y : G → Bool) :
      A.eval (Sum.elim raw y ∘ (Fintype.equivFin (P ⊕ G)).symm) 0 =
      (codec.decode row).elim false fun i => (codec.decode col).elim false fun j =>
        N.eval (number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) y)) 0 := valueAt y
  simp_rw [val']
  cases er : codec.decode row with
  | none => simp
  | some i =>
    cases ec : codec.decode col with
    | none => simp
    | some j =>
      simp only [Option.elim_some]
      refine Eq.trans ?_ (hcount i j (parameterShift μ) hm δ hd)
      exact Finset.sum_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMSources.lean
section

/-!
# Addressing actual literal and tally inputs of the native reader

The query operands may lie in three separated physical regions: the row
pin, the column pin, and the team's unsigned coordinate/gadget tallies.
Only polynomially many bit source addresses are stored. The literal advice
may be delivered strided, one bit per processor, before the native pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput

variable {h pin tally w : ℕ} {J : Type*} [Fintype J]

/-- The actual shared source address of each query wire. The tally bank holds
parameter counts first and then numbered gadget counts. -/
noncomputable def sourceAddress (row col tallies : ℕ) : Board.Physical h pin tally J → ℕ
  | .inl (side,j) => (if side then col else row)+j.val
  | .inr (.inl i,j) => tallies+i.val*tally+j.val
  | .inr (.inr l,j) => tallies+(h+(Fintype.equivFin J l).val)*tally+j.val

/-- Every operand in the gather list reads its prescribed bit directly from
one of the two delivered pin fields or the contiguous native tally output. -/
theorem sourceAddress_value (m : Memory w) (row col tallies : ℕ)
    (r c : Fin ((h+2)*pin) → Bool) (μ : Fin h → ℕ) (δ : J → ℕ)
    (hr : ∀ j, m (row+j.val) = wordBit w (r j))
    (hc : ∀ j, m (col+j.val) = wordBit w (c j))
    (hm : ∀ (i : Fin h) (j : Fin tally), m (tallies+i.val*tally+j.val) = wordBit w ((μ i).testBit j.val))
    (hd : ∀ (l : J) (j : Fin tally),
      m (tallies+(h+(Fintype.equivFin J l).val)*tally+j.val) = wordBit w ((δ l).testBit j.val)) :
    ∀ i : Fin (Fintype.card (Board.Physical h pin tally J)),
      m (sourceAddress row col tallies ((Fintype.equivFin _).symm i)) =
        wordBit w (number (Board.physicalInput r c μ δ) i) := by
  intro i
  obtain ⟨a,rfl⟩ := (Fintype.equivFin (Board.Physical h pin tally J)).surjective i
  simp only [number,Function.comp_apply,Equiv.symm_apply_apply]
  rcases a with ⟨s,j⟩ | ⟨i | l,j⟩
  · cases s
    · exact hr j
    · exact hc j
  · exact hm i j
  · exact hd l j

private theorem bits_at (m : Memory w) (p : ℕ) (bs : List Bool)
    (h : ∀ i : Fin bs.length, (m (p+i.val)).val = (bs[i.val]).toNat) :
    DiagonalTallyBits.BitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨h ⟨0,by simp⟩,ih (p+1) (fun i => by
      have h' := h ⟨i.val+1,by simp⟩
      simpa [Nat.add_assoc,Nat.add_comm 1] using h')⟩

/-- The packing contract follows from the actual chronological binary words
in the dense array, including at a word boundary. -/
theorem wordsAt_of_flat (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ i : Fin xs.flatten.length, (m (p+i.val)).val = (xs.flatten[i.val]).toNat) :
    DiagonalTallyBits.WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨bits_at m p b ?_,ih (p+b.length) ?_⟩
    · intro i
      have hb := h ⟨i.val,by simp; omega⟩
      simpa [List.getElem_append_left i.isLt] using hb
    · intro i
      have hb := h ⟨b.length+i.val,by simp only [List.flatten_cons,List.length_append]; omega⟩
      simpa [Nat.add_assoc,List.getElem_append_right] using hb

/-- The literal-copy kernel's exact memory image supplies the native pack's
entire advised prefix. Extra bits beyond that prefix can carry the pin test. -/
theorem wordsAt_of_delivered (f : BroadcastFrame) (a : AdviceLayout)
    (original after : Memory w) (xs : List (List Bool)) (hlen : xs.flatten.length ≤ a.count)
    (image : readings after = a.copied f (readings original) a.count)
    (physical : ∀ i : Fin xs.flatten.length,
      (original (a.src f i.val)).val = (xs.flatten[i.val]).toNat) :
    DiagonalTallyBits.WordsAt after a.dst xs := by
  apply wordsAt_of_flat
  intro i
  exact (congrFun image (a.dst+i.val)).trans
    ((a.copied_at f (readings original) (i.isLt.trans_le hlen)).trans (physical i))

/-- The exact bit length of the advised payload at physical word width. -/
theorem payloadBits_length {u v k : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    ((payload w base start c src).map BurstRAM.wordBits).flatten.length = (6+3*k+u)*w := by
  let data := payload w base start c src
  have all (xs : List (Word w)) : (xs.map BurstRAM.wordBits).flatten.length = xs.length*w := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [BurstRAM.wordBits,ih,Nat.add_mul,Nat.add_comm]
  exact (all data).trans (congrArg (·*w) (payload_length base start c src))

/-- Polynomial overhead for both staging and evaluation in the complete fixed
instruction table. -/
theorem staged_ticks_le {u v k w B : ℕ} (hu : u ≤ B) (hv : v ≤ B) (hk : k ≤ B) (hw : w ≤ B) :
    prepareTicks u k w + ticks k v ≤ 128*(B+1)^2 := by
  have hp := DiagonalTallyBits.ticks_le (6+3*k+u) w
  have scale := Nat.mul_le_mul (show 8*(6+3*k+u) ≤ 8*(6+4*B) by omega) (Nat.add_le_add_right hw 1)
  unfold prepareTicks ticks
  nlinarith

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAExtendedFrame.lean
section

/-!
# Installing the second part of the evaluator's scratch frame

The distributed literal stream starts with the residue reader's payload.
The next 81 words, at the physical width, initialize frame positions 31
through 111. The reference column follows in the same stream. This routine
packs only the 81 words, and all other shared words retain their contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExtendedFrame

open VPVNP VPVNP.BurstRAM
open DiagonalTallyBits

/-- Read the delivered bit-bank base, residue payload word count, and machine
width. Compute the suffix address and initialize the ordinary packing ABI. -/
def setup : Code := .block [
  readFrame 48 62 63 28, readFrame 49 62 63 29, readFrame 52 62 63 30,
  .binary .mul 49 49 52, .binary .add 50 48 49, .publicWord 53 0,
  .constant 51 31, .binary .add 53 53 51, .constant 51 81, .constant 63 1]

/-- The fixed instruction fragment installing frame slots 31 through 111. -/
def install : Code := .seq setup pack

/-- The three length-only parameters installed by the preceding ordinary boot. -/
def Loaded (pub : Arg → ℕ) (mem : ℕ → ℕ) (dense entryWords width : ℕ) : Prop :=
  frameField pub mem 28 = dense ∧ frameField pub mem 29 = entryWords ∧ frameField pub mem 30 = width

/-- The dense suffix is in RAM after the entire extended frame. -/
structure Fits (w frame dense entryWords : ℕ) : Prop where
  /-- One sentinel beyond the frame also fits. -/
  frameBound : frame+112 < 2^w
  /-- Actual source and destination do not overlap. -/
  separate : frame+112 ≤ dense
  /-- All 81 machine-word encodings and their end sentinel fit. -/
  inputBound : dense+entryWords*w+81*w < 2^w

private theorem readFrame_safe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := {decide:=true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

private theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense entryWords : ℕ)
    (loaded : Loaded (readings pub) (readings m) dense entryWords w)
    (fit : Fits w (pub 0).val dense entryWords) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      readings t 50 = dense+entryWords*w ∧ readings t 53 = (pub 0).val+31 ∧
      readings t 51 = 81 ∧ readings t 52 = w ∧ readings t 63 = 1 := by
  obtain ⟨h28,h29,h30⟩ := loaded
  have bound : readings pub 0+112 < 2^w := fit.frameBound
  have source := fit.inputBound
  have hw : w ≠ 0 := by rintro rfl; simp at bound
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrame_safe,
      readFrameFixed,addressOp,addressOpFits,h28,h29,h30]
    omega
  obtain ⟨es,t,run,cost,he⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,run,cost,?_⟩
  rw [he]
  simp (config := {decide:=true}) [setup,Code.block,Code.evalNat,readFrameFixed,addressOp,h28,h29,h30,readings]

/-- Exact scratch image after the fixed-width words have been decoded. -/
def installed {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w) : Memory w :=
  outputMemory m (frame+31) ((List.ofFn fields).map BurstRAM.wordBits)

/-- Every addressed frame word receives its own decoded field. -/
theorem installed_at {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (i : Fin 81) : installed m frame fields (frame+31+i.val) = fields i := by
  have all := DiagonalResidueRAM.words_after_pack m (frame+31) (List.ofFn fields)
  exact (all ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩).trans (by simp only [List.getElem_ofFn])

/-- All addresses outside the new frame preserve their former contents. -/
theorem installed_outside {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (a : ℕ) (h : a < frame+31 ∨ frame+112 ≤ a) : installed m frame fields a = m a :=
  outputMemory_outside m _ a _ (by simpa [Nat.add_assoc] using h)

/-- Actual native instructions install all 81 scalar fields, preserve the
other words, spend O(w) ticks and take no private guesses or negative signs. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense entryWords : ℕ) (fields : Fin 81 → Word w)
    (loaded : Loaded (readings pub) (readings m) dense entryWords w)
    (fit : Fits w (pub 0).val dense entryWords)
    (input : WordsAt m (dense+entryWords*w) ((List.ofFn fields).map BurstRAM.wordBits)) :
    ∃ es t, Runs pub mac install s m es t (installed m (pub 0).val fields) ∧
      traceCost es ≤ setup.slots+8*81*(w+1)+8 ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  obtain ⟨fs,t,first,cost,h50,h53,h51,h52,h63⟩ := setup_run pub mac s m dense entryWords loaded fit
  let xs := (List.ofFn fields).map BurstRAM.wordBits
  have length : xs.length = 81 := by simp [xs]
  have wordLengths : ∀ b ∈ xs, b.length = w := by
    intro b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    simp [BurstRAM.wordBits]
  obtain ⟨gs,z,last,trace,_,_,_⟩ := pack_runs pub mac t m xs h50 h53 (h51.trans length.symm) h52
    h63 le_rfl wordLengths (by rw [length]; exact fit.inputBound)
    (by rw [length]; exact fit.frameBound) (Or.inr (by rw [length]; have := fit.separate; omega)) input
  let run : Runs pub mac install s m (fs++gs) z (installed m (pub 0).val fields) := first.seq last
  refine ⟨_,z,run,?_,run.unsigned_events (by decide)⟩
  have len := last.deterministic_cost (by decide)
  have bound := ticks_le 81 w
  have ct := trace.1
  rw [length] at ct
  change RAMBuckets.cost _ (fs++gs) ≤ _
  rw [RAMBuckets.cost_append]
  change traceCost fs + traceCost gs ≤ _
  omega

/-- If the 81-word suffix was placed in the specified processor literals, the
actual advice copy satisfies the input premise of the decoder. -/
theorem suffix_delivered {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout)
    (before after : Memory w) (entryWords : ℕ) (fields : Fin 81 → Word w)
    (image : readings after = a.copied f (readings before) a.count)
    (room : entryWords*w + (((List.ofFn fields).map BurstRAM.wordBits).flatten.length) ≤ a.count)
    (bits : ∀ i : Fin (((List.ofFn fields).map BurstRAM.wordBits).flatten.length),
      (before (a.src f (entryWords*w+i.val))).val =
        (((List.ofFn fields).map BurstRAM.wordBits).flatten[i.val]).toNat) :
    WordsAt after (a.dst+entryWords*w) ((List.ofFn fields).map BurstRAM.wordBits) := by
  apply DiagonalResidueRAM.wordsAt_of_flat
  intro i
  have hi := i.isLt
  change readings after (a.dst+entryWords*w+i.val) = _
  rw [Nat.add_assoc,image,a.copied_at f (readings before) (by omega)]
  exact bits i

end RoutingISA.ExtendedFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryBudgetFamily.lean
section

/-! # Singly exponential coefficient and exponent bounds suffice for short matrix entries

The available hypotheses are on binary sizes of the field cardinality, extraction power,
chart radius and interval. They yield polynomial query and guess lengths, gate count and
serialized advice length simultaneously in the manuscript's size parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueEntryField

/-- If the coefficient field embeds in the interpolation field, both basis dimensions
and the modulus fit the one interpolation-field bit bound. -/
theorem field_dimensions {p D d : ℕ} [Fact p.Prime] {E K : Type*} [Field E] [Field K]
    [Fintype E] [Fintype K] [Algebra (ZMod p) E] [Algebra (ZMod p) K] (φ : E →+* K)
    (B₀ : Module.Basis (Fin D) (ZMod p) E) (B : Module.Basis (Fin d) (ZMod p) K) :
    D ≤ Nat.clog 2 (Fintype.card K) ∧ d ≤ Nat.clog 2 (Fintype.card K) ∧ p ≤ Fintype.card K := by
  have hk := Nat.le_pow_clog Nat.one_lt_two (Fintype.card K)
  have he := (Fintype.card_le_of_injective φ φ.injective).trans hk
  exact ⟨(dimensions_le B₀ he).1,(dimensions_le B hk).1,by
    simpa only [ZMod.card] using Fintype.card_le_of_injective _ (algebraMap (ZMod p) K).injective⟩

private theorem size_pred_le_clog (n : ℕ) : (n-1).size ≤ Nat.clog 2 n := by
  apply Nat.size_le.mpr
  have := Nat.le_pow_clog Nat.one_lt_two n
  have : 0 < 2^Nat.clog 2 n := by positivity
  omega

/-- Under the paper's dimension and logarithmic cardinality/radius bounds all four
entry resources are polynomially bounded in the original index. Here `card` is the
interpolation field's cardinality, so `(card-1-1).size` is the width of the Fermat
exponent used by the circuit for the inverse of a nonzero grid element. -/
theorem polynomiallyBounded_paperResources {h charts s q H width card D d p labels m : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hc : PolynomiallyBounded charts) (hs : PolynomiallyBounded s)
    (hq : PolynomiallyBounded fun n => Nat.clog 2 (q n))
    (hH : PolynomiallyBounded fun n => Nat.clog 2 (H n))
    (hwidth : PolynomiallyBounded fun n => Nat.clog 2 (width n))
    (hf : PolynomiallyBounded fun n => Nat.clog 2 (card n))
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m)
    (hfield : ∀ n, D n ≤ Nat.clog 2 (card n) ∧ d n ≤ Nat.clog 2 (card n) ∧ p n ≤ card n) :
    let idx := fun n => ResidueIndex.workWidth (q n) (H n) (width n)
    let b := fun n => Nat.clog 2 (p n)
    let w := fun n => b n + 1
    let dag := fun n => gadgetBudget (charts n) (h n) (s n) (q n - 1).size (card n - 1 - 1).size
      (idx n) (labels n) (m n)
    let gates := fun n => jointBudget (h n) (idx n) (D n) (d n) (w n) (labels n) (m n) (dag n)
    let u := fun n => queryWidth (h n) (idx n) (D n) (labels n) (m n)
    let v := fun n => guessWidth (h n) (d n) (w n) (b n)
    PolynomiallyBounded u ∧ PolynomiallyBounded v ∧ PolynomiallyBounded gates ∧
      PolynomiallyBounded fun n => adviceBits (u n) (v n) (gates n) := by
  have hi := ResidueIndex.polynomiallyBounded_workWidth hq hH hwidth
  have hb := hf.of_le (fun n => Nat.clog_mono_right 2 (hfield n).2.2)
  have hw := hb.add (.const 1)
  have hD := hf.of_le fun n => (hfield n).1
  have hd := hf.of_le fun n => (hfield n).2.1
  have hqbits := hq.of_le fun n => size_pred_le_clog (q n)
  have hfbits := hf.of_le fun n => (Nat.size_le_size (show card n-1-1 ≤ card n-1 by omega)).trans
    (size_pred_le_clog (card n))
  have hdag := polynomiallyBounded_gadgetBudget hc hh hs hqbits hfbits hi hL hm
  have hgate := polynomiallyBounded_jointBudget hh hi hD hd hw hL hm hdag
  have hu := polynomiallyBounded_queryWidth hh hi hD hL hm
  have hv := polynomiallyBounded_guessWidth hh hd hw hb
  exact ⟨hu,hv,hgate,polynomiallyBounded_adviceBits hu hv hgate⟩

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI

end
